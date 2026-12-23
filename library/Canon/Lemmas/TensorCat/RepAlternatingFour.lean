/-
The three-dimensional simple complex representation of the alternating group on four letters.
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.LinearAlgebra.Trace
import Mathlib.RepresentationTheory.FinGroupCharZero

/-!
# The standard representation of the alternating group on four letters

In Mathlib's terms alone: `alternatingGroup (Fin 4)` acts on `ℂ³`, the permutation representation
on four letters modulo the invariant line, written in the basis `e i - e 3` of the vectors with
coordinate sum zero, by integer matrices. This representation `V` is a simple object of
`FDRep ℂ (alternatingGroup (Fin 4))` and occurs twice in its own tensor square:
`Hom(V, V ⊗ V)` has dimension two.

* `TensorCat.alternatingFourRep`: the representation.
* `TensorCat.alternatingFourRep_simple`, `TensorCat.alternatingFourRep_finrank_hom_tensor`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- The integer matrices of the standard representation of the alternating group on four
letters: the coordinates of `g (e j - e 3) = e (g j) - e (g 3)` in the basis `e i - e 3`. -/
def alternatingFourMatrix (g : alternatingGroup (Fin 4)) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j => (if g.1 j.castSucc = i.castSucc then 1 else 0) -
    if g.1 3 = i.castSucc then 1 else 0

/-- The unit element acts by the identity matrix. -/
theorem alternatingFourMatrix_one : alternatingFourMatrix 1 = 1 := by
  decide

/-- The matrices multiply as the group elements do. -/
theorem alternatingFourMatrix_mul (a b : alternatingGroup (Fin 4)) :
    alternatingFourMatrix (a * b) = alternatingFourMatrix a * alternatingFourMatrix b := by
  revert a b
  decide +kernel

/-- The traces `t g` of the twelve matrices satisfy `∑ g, t g * t g⁻¹ = 12`. -/
theorem alternatingFourMatrix_sum_trace :
    ∑ g, (alternatingFourMatrix g).trace * (alternatingFourMatrix g⁻¹).trace = 12 := by
  decide +kernel

/-- The traces `t g` of the twelve matrices satisfy `∑ g, t g * t g * t g⁻¹ = 24`. -/
theorem alternatingFourMatrix_sum_trace_sq :
    ∑ g, (alternatingFourMatrix g).trace * (alternatingFourMatrix g).trace *
      (alternatingFourMatrix g⁻¹).trace = 24 := by
  decide +kernel

/-- The standard representation of the alternating group on four letters over the complex
numbers: a group element acts by its integer matrix. -/
noncomputable def alternatingFourRep :
    Representation ℂ (alternatingGroup (Fin 4)) (Fin 3 → ℂ) where
  toFun g := Matrix.toLin' ((Int.castRingHom ℂ).mapMatrix (alternatingFourMatrix g))
  map_one' := by
    rw [alternatingFourMatrix_one, map_one, Matrix.toLin'_one]
    rfl
  map_mul' a b := by
    rw [alternatingFourMatrix_mul, map_mul, Matrix.toLin'_mul]
    rfl

/-- The character of the standard representation is the trace of the integer matrix. -/
theorem alternatingFourRep_character (g : alternatingGroup (Fin 4)) :
    (FDRep.of alternatingFourRep).character g = ((alternatingFourMatrix g).trace : ℤ) := by
  change LinearMap.trace ℂ _
    (Matrix.toLin' ((Int.castRingHom ℂ).mapMatrix (alternatingFourMatrix g))) = _
  rw [Matrix.trace_toLin'_eq]
  exact (AddMonoidHom.map_trace (Int.castRingHom ℂ) (alternatingFourMatrix g)).symm

/-- The alternating group on four letters has twelve elements. -/
theorem nat_card_alternatingFour : Nat.card (alternatingGroup (Fin 4)) = 12 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

/-- The standard representation of the alternating group on four letters is a simple object. -/
theorem alternatingFourRep_simple : Simple (FDRep.of alternatingFourRep) := by
  rw [FDRep.simple_iff_char_is_norm_one]
  simp only [alternatingFourRep_character]
  rw [nat_card_alternatingFour]
  exact_mod_cast alternatingFourMatrix_sum_trace

/-- The standard representation `V` of the alternating group on four letters occurs twice in
`V ⊗ V`. -/
theorem alternatingFourRep_finrank_hom_tensor :
    Module.finrank ℂ (FDRep.of alternatingFourRep ⟶
      FDRep.of alternatingFourRep ⊗ FDRep.of alternatingFourRep) = 2 := by
  refine Nat.cast_injective (R := ℂ) ?_
  have h : ∑ g, ((alternatingFourMatrix g).trace : ℂ) * (alternatingFourMatrix g).trace *
      (alternatingFourMatrix g⁻¹).trace = 24 := by
    exact_mod_cast alternatingFourMatrix_sum_trace_sq
  rw [← FDRep.scalar_product_char_eq_finrank_equivariant]
  simp only [FDRep.char_tensor, Pi.mul_apply, alternatingFourRep_character]
  rw [h, nat_card_alternatingFour]
  norm_num

end TensorCat
