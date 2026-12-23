import Canon.Lemmas.CoendAlgebra.VectCoend
import Canon.Lemmas.ModifiedTrace.VecValues
import Canon.Lemmas.TensorCat.DualCoend

/-!
# The coend of `X ⊗ X∨` of finite-dimensional complex vector spaces

* `Lyubashenko.isDualCoend_vect`: it is the unit object, with the evaluations.
* `Lyubashenko.not_isZero_unit_vect`: the unit object is not zero.
-/

open CategoryTheory MonoidalCategory CategoryTheory.VectCoend

namespace Lyubashenko

attribute [local instance] VectCoend.rigidV VectCoend.dualUnit

/-- In finite-dimensional complex vector spaces the unit object with the evaluations is the
coend of `X ⊗ X∨`. -/
theorem isDualCoend_vect :
    TensorCat.IsDualCoend (𝟭 VectCoend.V) (𝟙_ VectCoend.V)
      fun L => ε_ (ᘁL : VectCoend.V) L :=
  (TensorCat.isDualCoend_id_iff_isColimit VectCoend.cowedgeV).2 ⟨VectCoend.isColimit_cowedgeV⟩

/-- The unit object of finite-dimensional complex vector spaces is not a zero object. -/
theorem not_isZero_unit_vect : ¬ Limits.IsZero (𝟙_ VectCoend.V) := fun h => by
  have := congrArg (fun f : 𝟙_ VectCoend.V ⟶ 𝟙_ VectCoend.V => f.hom.hom (by exact (1 : ℂ)))
    ((Limits.IsZero.iff_id_eq_zero _).1 h)
  exact one_ne_zero (α := ℂ) this

end Lyubashenko
