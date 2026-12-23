/-
The grading of the Verlinde category when the parameter is not a root of unity.
-/
import Canon.Lemmas.VerlindeSL.GenericParameter
import Canon.Lemmas.VerlindeSL.HomogeneousObjects

/-!
# The grading of the comodules by the characters of the centre

When `q` is not a root of unity, the comodules of the quantum function algebra `O_q(SL_n)` are
graded by the characters of the centre of `SL_n`.  The grading of the Verlinde category is this one.

## Main result

* `VerlindeSL.grading_component_iff_of_not_isOfFinOrder`: the two gradings agree.
-/

open CategoryTheory

namespace VerlindeSL

open QuantumGroup

variable {q : ℂˣ} {n : ℕ} [NeZero n]

/-- **When `q` is not a root of unity**, the grading is that of the comodules of `O_q(SL_n)` by the
characters of the centre: an object has degree `a` exactly when the centre of `SL_n` acts on it
through the character `ζ ↦ ζ ^ a`. -/
theorem grading_component_iff_of_not_isOfFinOrder (hq : ¬ IsOfFinOrder q)
    {a : Multiplicative (ZMod n)} {X : (Ver q n).1} :
    (grading q n).component a X ↔ (OqSL.centerGrading q n).component a X.as.obj := by
  refine ⟨fun h => ?_, fun h => (tiltingGrading q n).quotient_component_obj _ (X := X.as) h⟩
  have h' : (tiltingGrading q n).proj a X.as = 𝟙 X.as := sub_eq_zero.1
    ((mem_negligibleIdeal_iff_eq_zero_of_not_isOfFinOrder hq).1
      ((TensorIdeal.quotientFunctor_map_eq_iff _ _ _).1 h))
  exact (tiltingGrading q n).of_splitting_proj (𝟙 X.as) (𝟙 X.as) (by simp) (by simp [h'])

end VerlindeSL
