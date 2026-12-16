import Mathlib.Tactic.Module
import Mathlib.Basic.Real.Basic

namespace ThreeRotor

structure Coordinates where
  scalar : ℝ
  onlyX : ℝ
  onlyY : ℝ
  pairXY : ℝ
  onlyZ : ℝ
  pairXZ : ℝ
  pairYZ : ℝ
  triple : ℝ

variable {A : Type*} [Ring A] [Algebra ℝ A]

noncomputable def Coordinates.value (a : Coordinates) (x y z : A) : A :=
  a.scalar • (1 : A) + a.onlyX • x + a.onlyY • y + a.pairXY • (x * y) +
    a.onlyZ • z + a.pairXZ • (x * z) + a.pairYZ • (y * z) + a.triple • (x * y * z)

theorem Coordinates.mulX (a : Coordinates) (x y z : A)
    (xx : x * x = -1) (yx : y * x = -(x * y)) (zx : z * x = -(x * z)) :
    a.value x y z * x =
      (Coordinates.mk (-a.onlyX) a.scalar a.pairXY (-a.onlyY) a.pairXZ (-a.onlyZ)
        (-a.triple) a.pairYZ).value x y z := by
  have xyx : (x * y) * x = y := by rw [mul_assoc, yx, mul_neg, ← mul_assoc, xx]; simp
  have xzx : (x * z) * x = z := by rw [mul_assoc, zx, mul_neg, ← mul_assoc, xx]; simp
  have yzx : (y * z) * x = x * y * z := by
    rw [mul_assoc, zx, mul_neg, ← mul_assoc, yx, neg_mul, neg_neg]
  have xyzx : (x * y * z) * x = -(y * z) := by
    rw [mul_assoc, zx, mul_neg, ← mul_assoc, xyx]
  simp only [value, add_mul, smul_mul_assoc, one_mul, xx, yx, zx, xyx, xzx, yzx, xyzx]
  module

theorem Coordinates.mulY (a : Coordinates) (x y z : A)
    (yy : y * y = -1) (zy : z * y = -(y * z)) :
    a.value x y z * y =
      (Coordinates.mk (-a.onlyY) (-a.pairXY) a.scalar a.onlyX a.pairYZ a.triple
        (-a.onlyZ) (-a.pairXZ)).value x y z := by
  have xyy : (x * y) * y = -x := by rw [mul_assoc, yy]; simp
  have yzy : (y * z) * y = z := by rw [mul_assoc, zy, mul_neg, ← mul_assoc, yy]; simp
  have xzy : (x * z) * y = -(x * y * z) := by rw [mul_assoc, zy, mul_neg, ← mul_assoc]
  have xyzy : (x * y * z) * y = x * z := by
    rw [mul_assoc, zy, mul_neg, ← mul_assoc, xyy, neg_mul, neg_neg]
  simp only [value, add_mul, smul_mul_assoc, one_mul, yy, zy, xyy, yzy, xzy, xyzy]
  module

theorem Coordinates.mulZ (a : Coordinates) (x y z : A) (zz : z * z = -1) :
    a.value x y z * z =
      (Coordinates.mk (-a.onlyZ) (-a.pairXZ) (-a.pairYZ) (-a.triple)
        a.scalar a.onlyX a.onlyY a.pairXY).value x y z := by
  have xzz : (x * z) * z = -x := by rw [mul_assoc, zz]; simp
  have yzz : (y * z) * z = -y := by rw [mul_assoc, zz]; simp
  have xyzz : (x * y * z) * z = -(x * y) := by rw [mul_assoc, zz]; simp
  simp only [value, add_mul, smul_mul_assoc, one_mul, zz, xzz, yzz, xyzz]
  module

noncomputable def rotor (c s : ℝ) (b : A) : A := c • (1 : A) + s • b

noncomputable def Coordinates.stepX (a : Coordinates) (c s : ℝ) : Coordinates :=
  ⟨c * a.scalar - s * a.onlyX, c * a.onlyX + s * a.scalar,
   c * a.onlyY + s * a.pairXY, c * a.pairXY - s * a.onlyY,
   c * a.onlyZ + s * a.pairXZ, c * a.pairXZ - s * a.onlyZ,
   c * a.pairYZ - s * a.triple, c * a.triple + s * a.pairYZ⟩

noncomputable def Coordinates.stepY (a : Coordinates) (c s : ℝ) : Coordinates :=
  ⟨c * a.scalar - s * a.onlyY, c * a.onlyX - s * a.pairXY,
   c * a.onlyY + s * a.scalar, c * a.pairXY + s * a.onlyX,
   c * a.onlyZ + s * a.pairYZ, c * a.pairXZ + s * a.triple,
   c * a.pairYZ - s * a.onlyZ, c * a.triple - s * a.pairXZ⟩

noncomputable def Coordinates.stepZ (a : Coordinates) (c s : ℝ) : Coordinates :=
  ⟨c * a.scalar - s * a.onlyZ, c * a.onlyX - s * a.pairXZ,
   c * a.onlyY - s * a.pairYZ, c * a.pairXY - s * a.triple,
   c * a.onlyZ + s * a.scalar, c * a.pairXZ + s * a.onlyX,
   c * a.pairYZ + s * a.onlyY, c * a.triple + s * a.pairXY⟩

theorem Coordinates.mulRotorX (a : Coordinates) (x y z : A) (c s : ℝ)
    (xx : x * x = -1) (yx : y * x = -(x * y)) (zx : z * x = -(x * z)) :
    a.value x y z * rotor c s x = (a.stepX c s).value x y z := by
  simp only [rotor, mul_add, mul_smul_comm, mul_one]
  rw [a.mulX x y z xx yx zx]
  simp only [value, stepX]
  module

theorem Coordinates.mulRotorY (a : Coordinates) (x y z : A) (c s : ℝ)
    (yy : y * y = -1) (zy : z * y = -(y * z)) :
    a.value x y z * rotor c s y = (a.stepY c s).value x y z := by
  simp only [rotor, mul_add, mul_smul_comm, mul_one]
  rw [a.mulY x y z yy zy]
  simp only [value, stepY]
  module

theorem Coordinates.mulRotorZ (a : Coordinates) (x y z : A) (c s : ℝ)
    (zz : z * z = -1) :
    a.value x y z * rotor c s z = (a.stepZ c s).value x y z := by
  simp only [rotor, mul_add, mul_smul_comm, mul_one]
  rw [a.mulZ x y z zz]
  simp only [value, stepZ]
  module

noncomputable def loopCoordinates (cx sx cy sy cz sz : ℝ) : Coordinates :=
  let a : Coordinates := ⟨cx, sx, 0, 0, 0, 0, 0, 0⟩
  ((((a.stepY cy sy).stepZ cz sz).stepX cx (-sx)).stepY cy (-sy)).stepZ cz (-sz)

theorem loopCoordinates_triple (cx sx cy sy cz sz : ℝ) :
    (loopCoordinates cx sx cy sy cz sz).triple = 0 := by
  simp only [loopCoordinates, Coordinates.stepX, Coordinates.stepY, Coordinates.stepZ]
  ring

theorem loop_eq (x y z : A) (cx sx cy sy cz sz : ℝ)
    (xx : x * x = -1) (yy : y * y = -1) (zz : z * z = -1)
    (yx : y * x = -(x * y)) (zx : z * x = -(x * z)) (zy : z * y = -(y * z)) :
    (rotor cx sx x * rotor cy sy y * rotor cz sz z) *
      (rotor cx (-sx) x * rotor cy (-sy) y * rotor cz (-sz) z) =
      (loopCoordinates cx sx cy sy cz sz).value x y z := by
  let a : Coordinates := ⟨cx, sx, 0, 0, 0, 0, 0, 0⟩
  have hrotor : rotor cx sx x = a.value x y z := by simp [a, rotor, Coordinates.value]
  rw [← mul_assoc, ← mul_assoc, hrotor,
    Coordinates.mulRotorY _ _ _ _ _ _ yy zy, Coordinates.mulRotorZ _ _ _ _ _ _ zz,
    Coordinates.mulRotorX _ _ _ _ _ _ xx yx zx, Coordinates.mulRotorY _ _ _ _ _ _ yy zy,
    Coordinates.mulRotorZ _ _ _ _ _ _ zz]
  rfl

theorem rotor_mul_rotor_neg (c s : ℝ) (x : A) (xx : x * x = -1)
    (norm : c ^ 2 + s ^ 2 = 1) : rotor c s x * rotor c (-s) x = 1 := by
  calc
    _ = (c ^ 2 + s ^ 2) • (1 : A) := by
      simp only [rotor, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, xx]
      module
    _ = 1 := by rw [norm, one_smul]

theorem rotor_neg_mul_rotor (c s : ℝ) (x : A) (xx : x * x = -1)
    (norm : c ^ 2 + s ^ 2 = 1) : rotor c (-s) x * rotor c s x = 1 := by
  simpa only [neg_neg] using rotor_mul_rotor_neg c (-s) x xx (by simpa [neg_sq] using norm)

end ThreeRotor
