/-
Finite-dimensional vector spaces as a fusion category.
-/
import Canon.TensorCat.Basic
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Lemmas.TensorCat.Vec

/-!
# The category of finite-dimensional vector spaces is a fusion category

For a field `k`, Mathlib's category `FGModuleCat k` of finite-dimensional vector spaces, with
its tensor product, satisfies every class of `Canon.TensorCat.Basic`: every object has finite
length and is a direct sum of copies of `k`, the only simple object up to isomorphism; every
object is projective; the endomorphisms of the unit object `k` are the scalars.

## Main results

* `TensorCat.fgModuleCat_hasFiniteLength`, `TensorCat.fgModuleCat_isSemisimpleObject`,
  `TensorCat.fgModuleCat_isSemisimple`
* `TensorCat.fgModuleCat_isLocallyFinite`, `TensorCat.fgModuleCat_isFiniteAbelian`
* `TensorCat.fgModuleCat_isMultitensor`, `TensorCat.fgModuleCat_isTensor`,
  `TensorCat.fgModuleCat_isMultifusion`, `TensorCat.fgModuleCat_isFusion`
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe u

variable {k : Type u} [Field k]

/-- Every finite-dimensional vector space has finite length: a space of positive dimension
maps onto the ground field, a simple object, with a kernel of smaller dimension. -/
theorem fgModuleCat_hasFiniteLength (V : FGModuleCat.{u} k) : HasFiniteLength V :=
  fgModuleCat_induction_simple_extension HasFiniteLength.zero HasFiniteLength.step V

/-- Every finite-dimensional vector space is a finite direct sum of copies of the ground
field, hence a semisimple object. -/
theorem fgModuleCat_isSemisimpleObject (V : FGModuleCat.{u} k) : IsSemisimpleObject V :=
  .of_bicone (fgModuleCat_exists_bicone_simple V)

/-- The category of finite-dimensional vector spaces is semisimple. -/
theorem fgModuleCat_isSemisimple : IsSemisimple (FGModuleCat.{u} k) :=
  ⟨fgModuleCat_isSemisimpleObject⟩

/-- The category of finite-dimensional vector spaces is locally finite. -/
theorem fgModuleCat_isLocallyFinite : IsLocallyFinite k (FGModuleCat.{u} k) where
  abelian := ⟨inferInstance, rfl⟩
  finite_hom _ _ := inferInstance
  hasFiniteLength := fgModuleCat_hasFiniteLength

/-- The category of finite-dimensional vector spaces is a finite abelian category, with one
isomorphism class of simple objects. -/
theorem fgModuleCat_isFiniteAbelian : IsFiniteAbelian k (FGModuleCat.{u} k) where
  toIsLocallyFinite := fgModuleCat_isLocallyFinite
  enoughProjectives := fgModuleCat_enoughProjectives
  finite_simples := fgModuleCat_finite_simples

/-- The category of finite-dimensional vector spaces is a multitensor category. -/
theorem fgModuleCat_isMultitensor : IsMultitensor k (FGModuleCat.{u} k) where
  toIsLocallyFinite := fgModuleCat_isLocallyFinite
  rigid := fgModuleCat_nonempty_rigidCategory
  monoidalPreadditiveB := inferInstance
  monoidalLinear := inferInstance

/-- The category of finite-dimensional vector spaces is a tensor category. -/
theorem fgModuleCat_isTensor : IsTensor k (FGModuleCat.{u} k) where
  toIsMultitensor := fgModuleCat_isMultitensor
  unit_end := fgModuleCat_unit_end

/-- The category of finite-dimensional vector spaces is a multifusion category. -/
theorem fgModuleCat_isMultifusion : IsMultifusion k (FGModuleCat.{u} k) where
  toIsMultitensor := fgModuleCat_isMultitensor
  enoughProjectives := fgModuleCat_enoughProjectives
  finite_simples := fgModuleCat_finite_simples
  isSemisimpleObject := fgModuleCat_isSemisimpleObject

/-- The category of finite-dimensional vector spaces is a fusion category. -/
theorem fgModuleCat_isFusion : IsFusion k (FGModuleCat.{u} k) where
  toIsMultifusion := fgModuleCat_isMultifusion
  unit_end := fgModuleCat_unit_end

end TensorCat
