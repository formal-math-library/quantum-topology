/-
A simple two-dimensional complex representation of the dihedral group of order six.
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.LinearAlgebra.Trace
import Mathlib.RepresentationTheory.FinGroupCharZero

/-!
# The plane representation of the dihedral group of order six

In Mathlib's terms alone: the dihedral group `DihedralGroup 3` (the symmetric group on three
letters) acts on the complex plane by integer matrices, and this representation is a simple
object of dimension two of `FDRep ℂ (DihedralGroup 3)`.

The rotation `r 1` acts by a matrix of order three with trace `-1`, and the reflections act
by matrices of trace `0`. So the character `χ` has `∑ g, χ g * χ g⁻¹ = 4 + 1 + 1 = 6`, the
order of the group, which is Mathlib's criterion for simplicity.

* `TensorCat.dihedralThreeRep`: the representation.
* `TensorCat.dihedralThreeRep_simple`, `TensorCat.dihedralThreeRep_finrank`.
-/

namespace TensorCat

open CategoryTheory

/-- The integer matrices of the plane representation of the dihedral group of order six:
the rotation `r 1` acts by a matrix of order three, and the reflection `sr 0` swaps the two
coordinates. -/
def dihedralThreeMatrix : DihedralGroup 3 → Matrix (Fin 2) (Fin 2) ℤ
  | DihedralGroup.r i => ![!![1, 0; 0, 1], !![0, -1; 1, -1], !![-1, 1; -1, 0]] i
  | DihedralGroup.sr i => ![!![0, 1; 1, 0], !![1, -1; 0, -1], !![-1, 0; -1, 1]] i

/-- The unit element acts by the identity matrix. -/
theorem dihedralThreeMatrix_one : dihedralThreeMatrix 1 = 1 := by
  decide

/-- The matrices multiply as the group elements do. -/
theorem dihedralThreeMatrix_mul (a b : DihedralGroup 3) :
    dihedralThreeMatrix (a * b) = dihedralThreeMatrix a * dihedralThreeMatrix b := by
  revert a b
  decide

/-- The traces `t g` of the six matrices satisfy `∑ g, t g * t g⁻¹ = 6`. -/
theorem dihedralThreeMatrix_sum_trace :
    ∑ g : DihedralGroup 3, (dihedralThreeMatrix g).trace * (dihedralThreeMatrix g⁻¹).trace = 6 := by
  decide

/-- The plane representation of the dihedral group of order six over the complex numbers:
a group element acts by its integer matrix. -/
noncomputable def dihedralThreeRep : Representation ℂ (DihedralGroup 3) (Fin 2 → ℂ) where
  toFun g := Matrix.toLin' ((Int.castRingHom ℂ).mapMatrix (dihedralThreeMatrix g))
  map_one' := by
    rw [dihedralThreeMatrix_one, map_one, Matrix.toLin'_one]
    rfl
  map_mul' a b := by
    rw [dihedralThreeMatrix_mul, map_mul, Matrix.toLin'_mul]
    rfl

/-- The character of the plane representation is the trace of the integer matrix. -/
theorem dihedralThreeRep_character (g : DihedralGroup 3) :
    (FDRep.of dihedralThreeRep).character g = ((dihedralThreeMatrix g).trace : ℤ) := by
  change LinearMap.trace ℂ _
    (Matrix.toLin' ((Int.castRingHom ℂ).mapMatrix (dihedralThreeMatrix g))) = _
  rw [Matrix.trace_toLin'_eq]
  exact (AddMonoidHom.map_trace (Int.castRingHom ℂ) (dihedralThreeMatrix g)).symm

/-- The plane representation of the dihedral group of order six is a simple object. -/
theorem dihedralThreeRep_simple : Simple (FDRep.of dihedralThreeRep) := by
  rw [FDRep.simple_iff_char_is_norm_one]
  simp only [dihedralThreeRep_character]
  rw [Nat.card_eq_fintype_card, DihedralGroup.card]
  have h := congrArg (Int.cast : ℤ → ℂ) dihedralThreeMatrix_sum_trace
  push_cast at h
  rw [h]
  norm_num

/-- The plane representation of the dihedral group of order six has dimension two. -/
theorem dihedralThreeRep_finrank : Module.finrank ℂ (FDRep.of dihedralThreeRep) = 2 := by
  change Module.finrank ℂ (Fin 2 → ℂ) = 2
  simp

end TensorCat
