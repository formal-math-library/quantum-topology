import Canon.Bridge.Proofs.StateSum.Category
import Canon.Other.Proofs.QuantumInvariant.StateSum.BarrettWestbury

/-!
# Finite semisimple spherical categories and their dimension

`Canon.IsFiniteSemisimpleSpherical` is stated with `Canon.PivotalCategory`, and the published
notion `CategoryTheory.IsFiniteSemisimpleSpherical` with `CategoryTheory.PivotalCategoryB`.  The two
classes of pivotal structures have the same fields, and for two structures with the same pivotal
isomorphisms the two notions agree.  So do the two dimensions of such a category.

## Main results

* `Published3.Links.SphericalCategory.isAdditiveSpherical_iff`
* `Published3.Links.SphericalCategory.isFiniteSemisimpleSpherical_iff`
* `Published3.Links.SphericalCategory.categoryDimension_eq`
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace Published3.Links.SphericalCategory

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Canon.PivotalCategory C] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- For the same pivotal isomorphisms, the two notions of an additive spherical category agree. -/
theorem isAdditiveSpherical_iff
    (hp : ∀ X : C, Canon.PivotalCategory.pivotalIso X = PivotalCategoryB.pivotalIso X) :
    Canon.IsAdditiveSpherical k C ↔ IsAdditiveSpherical k C where
  mp h :=
    { leftTrace_eq_rightTrace := fun f => by
        rw [← PivotalCategoryB.other_catTrace_eq_rightTrace hp, h.trace_eq,
          PivotalCategoryB.other_rightCatTrace_eq_leftTrace hp]
      algebraMap_bijective := by
        rw [show ⇑(algebraMap k (End (𝟙_ C))) = fun c : k => c • 𝟙 (𝟙_ C) from
          funext fun c => Algebra.algebraMap_eq_smul_one c]
        exact h.unit_bijective
      finite_hom := h.finiteDimensional }
  mpr _ := IsAdditiveSpherical.toOther hp

/-- For the same pivotal isomorphisms, the two notions of a finite semisimple spherical category
agree. -/
theorem isFiniteSemisimpleSpherical_iff
    (hp : ∀ X : C, Canon.PivotalCategory.pivotalIso X = PivotalCategoryB.pivotalIso X) :
    Canon.IsFiniteSemisimpleSpherical k C ↔ IsFiniteSemisimpleSpherical k C := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := (isAdditiveSpherical_iff hp).1 h.toIsAdditiveSpherical
    exact IsFiniteSemisimpleSpherical.of_other hp
  · have := h.1.1
    exact IsFiniteSemisimpleSpherical.toOther hp h

/-- For the same pivotal isomorphisms, the dimension of a finite semisimple spherical category,
computed from a complete family of simple objects, is the sum of the squares of the dimensions over
the isomorphism classes of simple objects. -/
theorem categoryDimension_eq [Canon.IsFiniteSemisimpleSpherical k C] [IsAdditiveSpherical k C]
    (hp : ∀ X : C, Canon.PivotalCategory.pivotalIso X = PivotalCategoryB.pivotalIso X)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → C} (hS : Canon.IsCompleteSimpleFamily k S) :
    Canon.StateSum.categoryDimension k S hS = IsAdditiveSpherical.categoryDim k C :=
  (IsAdditiveSpherical.categoryDim_eq_other hp hS).symm

end Published3.Links.SphericalCategory
