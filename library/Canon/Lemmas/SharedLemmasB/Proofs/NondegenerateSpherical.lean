import Canon.Bridge.Proofs.StateSum.Category
import Canon.CategoryTheory.Monoidal.Spherical.Basic

/-!
# Non-degenerate spherical categories: the definitions agree

A spherical category is non-degenerate when only the zero morphism pairs to zero, under the trace,
with every morphism in the opposite direction. The condition is defined over right duals by
`Canon.IsNondegenerateSpherical` and by `CategoryTheory.IsNonDegenerate`, and over left duals,
together with the conditions of an additive spherical category, by
`CategoryTheory.PivotalCategory.IsNondegenerateSpherical`.

## Main results

* `SharedLemmasB.NondegenerateSpherical.iff_isNonDegenerate`: the two conditions over right duals
  agree.
* `SharedLemmasB.NondegenerateSpherical.isAdditiveSpherical_iff`: the two notions of an additive
  spherical category over right duals agree.
* `SharedLemmasB.NondegenerateSpherical.iff_leftDuals`: the condition over left duals says that the
  category is additive spherical and non-degenerate over right duals.
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace SharedLemmasB.NondegenerateSpherical

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]

section RightDuals

variable [RightRigidCategory C] [PivotalCategoryB C] [Canon.PivotalCategory C]

/-- With the same pivotal isomorphisms, the two conditions on a spherical category with right duals
agree. -/
theorem iff_isNonDegenerate [MonoidalPreadditive C] [CategoryTheory.IsSpherical C]
    (hp : ∀ X : C, Canon.PivotalCategory.pivotalIso X = PivotalCategoryB.pivotalIso X) :
    Canon.IsNondegenerateSpherical C ↔ CategoryTheory.IsNonDegenerate C := by
  have e {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) :
      Canon.catTrace (g ≫ f) = PivotalCategoryB.leftTrace (f ≫ g) := by
    rw [PivotalCategoryB.other_catTrace_eq_leftTrace hp, PivotalCategoryB.leftTrace_comp_comm]
  refine ⟨fun h X Y => ⟨fun f hf => h f fun g => (e f g).trans (hf g), fun g hg => h g fun f => ?_⟩,
    fun h X Y f hf => (h X Y).1 f fun g => (e f g).symm.trans (hf g)⟩
  rw [PivotalCategoryB.other_catTrace_eq_leftTrace hp]
  exact hg f

/-- With the same pivotal isomorphisms, the two notions of an additive spherical category with
right duals agree. -/
theorem isAdditiveSpherical_iff {k : Type w} [Field k] [Linear k C] [MonoidalPreadditive C]
    [MonoidalLinear k C]
    (hp : ∀ X : C, Canon.PivotalCategory.pivotalIso X = PivotalCategoryB.pivotalIso X) :
    Canon.IsAdditiveSpherical k C ↔ CategoryTheory.IsAdditiveSpherical k C := by
  refine ⟨fun h => ?_, fun _ => IsAdditiveSpherical.toOther hp⟩
  exact
    { leftTrace_eq_rightTrace := fun f => by
        rw [← PivotalCategoryB.other_rightCatTrace_eq_leftTrace hp,
          ← PivotalCategoryB.other_catTrace_eq_rightTrace hp, h.trace_eq]
      algebraMap_bijective := by
        have e : ⇑(algebraMap k (End (𝟙_ C))) = fun c : k => c • 𝟙 (𝟙_ C) :=
          funext fun c => Algebra.algebraMap_eq_smul_one c
        rw [e]
        exact h.unit_bijective
      finite_hom := h.finiteDimensional }

end RightDuals

/-- In a category with left and right duals and the same traces over both, the condition over left
duals says that the category is additive spherical and non-degenerate over right duals. -/
theorem iff_leftDuals [RigidCategory C] [CategoryTheory.PivotalCategory C] [PivotalCategoryB C]
    [Canon.PivotalCategory C] {k : Type w} [Field k] [Linear k C] [MonoidalPreadditive C]
    [MonoidalLinear k C]
    (hl : ∀ {X : C} (f : X ⟶ X), PivotalCategory.leftTrace f = PivotalCategoryB.leftTrace f)
    (hr : ∀ {X : C} (f : X ⟶ X), PivotalCategory.rightTrace f = PivotalCategoryB.rightTrace f)
    (hp : ∀ X : C, Canon.PivotalCategory.pivotalIso X = PivotalCategoryB.pivotalIso X) :
    CategoryTheory.PivotalCategory.IsNondegenerateSpherical C k ↔
      Canon.IsAdditiveSpherical k C ∧ Canon.IsNondegenerateSpherical C := by
  have e : ⇑(algebraMap k (End (𝟙_ C))) = fun c : k => c • 𝟙 (𝟙_ C) :=
    funext fun c => Algebra.algebraMap_eq_smul_one c
  rw [isAdditiveSpherical_iff hp]
  constructor
  · intro h
    have ha : CategoryTheory.IsAdditiveSpherical k C :=
      { leftTrace_eq_rightTrace := fun f => by rw [← hl, ← hr, h.leftTrace_eq_rightTrace f]
        algebraMap_bijective := e ▸ h.bijective_smul_id
        finite_hom := h.finiteDimensional_hom }
    exact ⟨ha, (iff_isNonDegenerate hp).2 fun X Y =>
      ⟨fun f hf => (h.nondegenerate X Y).1 f fun g => (hl (f ≫ g)).trans (hf g),
        fun g hg => (h.nondegenerate X Y).2 g fun f => (hl (f ≫ g)).trans (hg f)⟩⟩
  · rintro ⟨ha, hn⟩
    have hn' := (iff_isNonDegenerate hp).1 hn
    exact
      { leftTrace_eq_rightTrace := fun f => by rw [hl, hr, IsSpherical.leftTrace_eq_rightTrace]
        bijective_smul_id := e ▸ ha.algebraMap_bijective
        finiteDimensional_hom := ha.finite_hom
        nondegenerate := fun X Y =>
          ⟨fun f hf => (hn' X Y).1 f fun g => (hl (f ≫ g)).symm.trans (hf g),
            fun g hg => (hn' X Y).2 g fun f => (hl (f ≫ g)).symm.trans (hg f)⟩ }

end SharedLemmasB.NondegenerateSpherical
