import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import RotorCoordinates
import D5.S3.QuadraticForms.JenzerPermutedRotorLoopAlgebra

open CliffordAlgebra
open D5.S3.QuadraticForms.JenzerPermutedRotorLoopAlgebra

namespace ThreeRotor

variable {V : Type} [AddCommGroup V] [Module ℝ V]

noncomputable def scalarMap (q : QuadraticForm ℝ V) : CliffordAlgebra q →ₗ[ℝ] ℝ :=
  (ExteriorAlgebra.algebraMapInv : ExteriorAlgebra ℝ V →ₐ[ℝ] ℝ).toLinearMap.comp
    (equivExterior q).toLinearMap

theorem scalarMap_one (q : QuadraticForm ℝ V) : scalarMap q 1 = 1 := by
  change ExteriorAlgebra.algebraMapInv
    (changeForm (changeForm.associated_neg_proof (Q := q)) 1) = _
  rw [changeForm_one, map_one]

theorem scalarMap_cyclic (q : QuadraticForm ℝ V) (a b : CliffordAlgebra q) :
    scalarMap q (a * b) = scalarMap q (b * a) := by
  exact NativeBridge.scalar_cyclic q a b

theorem scalarMap_pair (q : QuadraticForm ℝ V) (a b : CliffordAlgebra q)
    (h : b * a = -(a * b)) : scalarMap q (a * b) = 0 := by
  have hφ := scalarMap_cyclic q a b
  rw [h, map_neg] at hφ
  linarith

theorem scalarMap_generator (q : QuadraticForm ℝ V) (a b : CliffordAlgebra q)
    (h : b * a = -(a * b)) (hb : b * b = -1) : scalarMap q a = 0 := by
  have e := scalarMap_cyclic q (a * b) b
  have e₁ : (a * b) * b = -a := by rw [mul_assoc, hb, mul_neg, mul_one]
  have e₂ : b * (a * b) = a := by rw [← mul_assoc, h, neg_mul, e₁, neg_neg]
  rw [e₁, e₂, map_neg] at e
  linarith

theorem scalarMap_coordinateValue (q : QuadraticForm ℝ V) (a : Coordinates)
    (x y z : CliffordAlgebra q) (ht : a.triple = 0)
    (xx : x * x = -1) (yy : y * y = -1)
    (yx : y * x = -(x * y)) (zx : z * x = -(x * z)) (zy : z * y = -(y * z)) :
    scalarMap q (a.value x y z) = a.scalar := by
  have xy : x * y = -(y * x) := by rw [yx, neg_neg]
  have xz : x * z = -(z * x) := by rw [zx, neg_neg]
  simp [Coordinates.value, ht, scalarMap_one, scalarMap_pair q x y yx,
    scalarMap_pair q x z zx, scalarMap_pair q y z zy,
    scalarMap_generator q x y yx yy, scalarMap_generator q y x xy xx,
    scalarMap_generator q z x xz xx]

theorem Coordinates.add_reverse (q : QuadraticForm ℝ V) (a : Coordinates)
    (x y z : CliffordAlgebra q) (ht : a.triple = 0)
    (rx : reverse x = -x) (ry : reverse y = -y) (rz : reverse z = -z)
    (yx : y * x = -(x * y)) (zx : z * x = -(x * z)) (zy : z * y = -(y * z)) :
    a.value x y z + reverse (a.value x y z) = (2 * a.scalar) • (1 : CliffordAlgebra q) := by
  simp only [value, ht, zero_smul, add_zero, map_add, map_smul, reverse.map_one,
    reverse.map_mul, rx, ry, rz, neg_mul_neg, yx, zx, zy]
  module

theorem reverse_of_gradeTwo (q : QuadraticForm ℝ V) (x : CliffordAlgebra q)
    (hx : IsBivector q x) : reverse x = -x := by
  let B : Fin 1 → CliffordAlgebra q := fun _ => x
  let angles : Fin 1 → ℝ := fun _ => Real.pi
  have h := NativeGrade.reverse_rotor q B (fun _ => hx) angles 0
  simpa [D5.S3.QuadraticForms.JenzerPermutedRotorLoopAlgebra.rotor, c, s, B, angles,
    Real.cos_pi_div_two, Real.sin_pi_div_two] using h

theorem power_recurrence {A : Type*} [Ring A] [Algebra ℝ A]
    (F : A →ₗ[ℝ] ℝ) (h₁ : F 1 = 1) (r : A)
    (hquad : r * r = (2 * F r) • r - 1) (n : ℕ) :
    F (r ^ n) = (Nat.rec (motive := fun _ => ℝ × ℝ) (1, F r)
      (fun _ (values : ℝ × ℝ) => (values.2, 2 * F r * values.2 - values.1)) n).1 := by
  let values : ℕ → ℝ × ℝ := Nat.rec (motive := fun _ => ℝ × ℝ) (1, F r)
    (fun _ values => (values.2, 2 * F r * values.2 - values.1))
  have hrec (k : ℕ) : F (r ^ (k + 2)) = 2 * F r * F (r ^ (k + 1)) - F (r ^ k) := by
    rw [pow_add _ k 2, pow_two, hquad, mul_sub, mul_smul_comm, mul_one, ← pow_succ,
      map_sub, map_smul, smul_eq_mul]
  have h (k : ℕ) : F (r ^ k) = (values k).1 ∧ F (r ^ (k + 1)) = (values k).2 := by
    induction k with
    | zero =>
      simp [values, h₁]
    | succ k ih =>
      change F (r ^ (k + 1)) = (values k).2 ∧
        F (r ^ (k + 2)) = 2 * F r * (values k).2 - (values k).1
      exact ⟨ih.2, by rw [hrec, ih.1, ih.2]⟩
  exact (h n).1

end ThreeRotor
