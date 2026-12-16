-- trureturing-ref: 9feb9b49f7bcf32d658388f0b7d44977ae50205f
import Target
import RotorBridge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open CliffordAlgebra

private theorem rotorCancel {A : Type*} [Monoid A] {a b : A}
    (h : a * b = 1) (c : A) : a * (b * c) = c := by
  rw [← mul_assoc, h, one_mul]

theorem wishpool_solution : wishpool_target_prop := by
  intro V _ _ _ q _ B grade square anticommute θ n
  let c (i : Fin 3) := Real.cos (θ i / 2)
  let s (i : Fin 3) := Real.sin (θ i / 2)
  let plus (i : Fin 3) := ThreeRotor.rotor (c i) (s i) (B i)
  let minus (i : Fin 3) := ThreeRotor.rotor (c i) (-s i) (B i)
  have bladeReverse (i : Fin 3) : reverse (B i) = -(B i) :=
    ThreeRotor.reverse_of_gradeTwo q (B i) (grade i)
  have revPlus (i : Fin 3) : reverse (plus i) = minus i := by
    simp [plus, minus, ThreeRotor.rotor, bladeReverse]
  have revMinus (i : Fin 3) : reverse (minus i) = plus i := by
    rw [← revPlus, reverse_reverse]
  have sq (i : Fin 3) : B i * B i = -1 := by simpa only [pow_two] using square i
  have trig (i : Fin 3) : c i ^ 2 + s i ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have cancelPlus (i : Fin 3) : plus i * minus i = 1 :=
    ThreeRotor.rotor_mul_rotor_neg (c i) (s i) (B i) (sq i) (trig i)
  have cancelMinus (i : Fin 3) : minus i * plus i = 1 :=
    ThreeRotor.rotor_neg_mul_rotor (c i) (s i) (B i) (sq i) (trig i)
  let r : CliffordAlgebra q := (plus 0 * plus 1 * plus 2) * (minus 0 * minus 1 * minus 2)
  have inv : r * reverse r = 1 := by
    simp only [r, reverse.map_mul, revPlus, revMinus, mul_assoc,
      rotorCancel (cancelMinus 2), rotorCancel (cancelMinus 1), rotorCancel (cancelMinus 0),
      rotorCancel (cancelPlus 2), rotorCancel (cancelPlus 1), cancelPlus 0]
  have yx : B 1 * B 0 = -(B 0 * B 1) := anticommute 1 0 (by decide)
  have zx : B 2 * B 0 = -(B 0 * B 2) := anticommute 2 0 (by decide)
  have zy : B 2 * B 1 = -(B 1 * B 2) := anticommute 2 1 (by decide)
  let a := ThreeRotor.loopCoordinates (c 0) (s 0) (c 1) (s 1) (c 2) (s 2)
  have hr : r = a.value (B 0) (B 1) (B 2) :=
    ThreeRotor.loop_eq (B 0) (B 1) (B 2) _ _ _ _ _ _ (sq 0) (sq 1) (sq 2) yx zx zy
  have ht : a.triple = 0 := ThreeRotor.loopCoordinates_triple _ _ _ _ _ _
  have hscalar : ThreeRotor.scalarMap q r = a.scalar :=
    hr ▸ ThreeRotor.scalarMap_coordinateValue q a (B 0) (B 1) (B 2)
      ht (sq 0) (sq 1) yx zx zy
  have hsum : r + reverse r = (2 * ThreeRotor.scalarMap q r) • (1 : CliffordAlgebra q) := by
    rw [hscalar, hr]
    exact ThreeRotor.Coordinates.add_reverse q a (B 0) (B 1) (B 2) ht
      (bladeReverse 0) (bladeReverse 1) (bladeReverse 2) yx zx zy
  have hquad : r * r = (2 * ThreeRotor.scalarMap q r) • r - 1 := by
    have h := congrArg (fun t => r * t) hsum
    simp only [mul_add, inv, mul_smul_comm, mul_one] at h
    exact eq_sub_of_add_eq h
  have hp := ThreeRotor.power_recurrence (ThreeRotor.scalarMap q) (ThreeRotor.scalarMap_one q)
    r hquad n
  let targetRotor (i : Fin 3) :=
    algebraMap ℝ (CliffordAlgebra q) (c i) + s i • B i
  have hrot (i : Fin 3) : targetRotor i = plus i := by
    simp only [targetRotor, plus, ThreeRotor.rotor, Algebra.algebraMap_eq_smul_one]
  have hi : (1 : Fin 2).succ = (2 : Fin 3) := by decide
  have hloop :
     ((List.finRange 3).map targetRotor).prod *
      ((List.finRange 3).map (fun i => reverse (targetRotor i))).prod = r := by
    simp only [hrot, revPlus, List.finRange_succ, List.finRange_zero, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      r, mul_assoc, Fin.succ_zero_eq_one, hi]
  change ThreeRotor.scalarMap q
      ((((List.finRange 3).map targetRotor).prod *
        ((List.finRange 3).map (fun i => reverse (targetRotor i))).prod) ^ n) =
      _
  rw [hloop]
  exact hp
