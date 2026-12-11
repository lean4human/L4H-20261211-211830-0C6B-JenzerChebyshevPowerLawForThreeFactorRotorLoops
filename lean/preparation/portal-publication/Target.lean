import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Algebra.CharP.Invertible
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.QuadraticForm.Radical

def wishpool_target_prop : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (q : QuadraticForm ℝ V),
    q.Nondegenerate →
    ∀ (B : Fin 3 → CliffordAlgebra q),
      (∀ i, CliffordAlgebra.equivExterior q (B i) ∈ ExteriorAlgebra.exteriorPower ℝ 2 V) →
      (∀ i, B i ^ 2 = -1) →
      (∀ i j, i ≠ j → B i * B j = -(B j * B i)) →
      ∀ (θ : Fin 3 → ℝ) (n : ℕ),
        let rotor (i : Fin 3) : CliffordAlgebra q :=
          algebraMap ℝ (CliffordAlgebra q) (Real.cos (θ i / 2)) +
            Real.sin (θ i / 2) • B i
        let indices := List.finRange 3
        let rotorLoop :=
          (indices.map rotor).prod *
            (indices.map (fun i => CliffordAlgebra.reverse (rotor i))).prod
        let scalarPart (x : CliffordAlgebra q) : ℝ :=
          ExteriorAlgebra.algebraMapInv (CliffordAlgebra.equivExterior q x)
        let a := scalarPart rotorLoop
        let chebyshevValues : ℝ × ℝ :=
          Nat.rec (1, a) (fun _ values => (values.2, 2 * a * values.2 - values.1)) n
        scalarPart (rotorLoop ^ n) = chebyshevValues.1
