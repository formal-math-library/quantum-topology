/-
Periodic relative spherical categories whose only translation is the unit object.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.BasicData
import Canon.Lemmas.RelativeModular.CentralRealization
import Canon.RelativeModular.Spherical.Periodic

/-!
# Periodic relative spherical categories without translations

When the unit object is the only translation, a periodic relative spherical category is a category
as in the construction of the state sum of Geer, Patureau-Mirand and Turaev, without the ribbon
structure of the relative modular categories.

## Main result

* `RelativeModular.isPeriodicRelativeSpherical_unit_iff`
-/

namespace RelativeModular

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open FurtherTheory (BasicData IsTrivalentAmbidextrous)

universe w₂ w₁ w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {G : Type w₁} [AddCommGroup G] {𝒞 : G → ObjectProperty C} {X : Set G}
  {I : Type w₂} {V : I → C} {D : BasicData k V} {d : C → k} {b : I → k}

/-- When the unit object is the only translation the conditions are those on the category in the
construction of the state sum: `𝒞` is a grading with the unit object in degree `0`, the set `X` is
symmetric and small, for `g ∉ X` finitely many `V i` have degree `g`, the modified dimension is not
zero on them, every object of degree `g` is a direct sum of finitely many of them, and the weight is
symmetric and multiplicative. -/
theorem isPeriodicRelativeSpherical_unit_iff :
    IsPeriodicRelativeSpherical D 𝒞 X (.singleton (𝟙_ (Center C))) d b ↔
      ModifiedTrace.IsSimple k (𝟙_ C) ∧
        IsTrivalentAmbidextrous k (fun W => ∃ i, Nonempty (W ≅ V i)) d ∧
          IsGrading 𝒞 ∧ 𝒞 0 (𝟙_ C) ∧ IsSmallSymmetric X ∧ (∀ i, b (D.star i) = b i) ∧
            ∀ g, g ∉ X →
              {i | 𝒞 g (V i)}.Finite ∧ (∀ i, 𝒞 g (V i) → d (V i) ≠ 0) ∧
                (∀ W, 𝒞 g W → ∃ (n : ℕ) (s : Fin n → {i | 𝒞 g (V i)})
                  (b : Bicone fun q => V (s q)), b.pt = W ∧ Nonempty b.IsBilimit) ∧
                ∀ g', g' ∉ X → g + g' ∉ X → ∀ i, 𝒞 (g + g') (V i) →
                  b i = ∑ᶠ j : {j | 𝒞 g (V j)}, ∑ᶠ j' : {j' | 𝒞 g' (V j')},
                    b j * b j' * (Module.finrank k (V i ⟶ V j ⊗ V j') : k) := by
  have hindex {i j : I} (e : V i ≅ 𝟙_ C ⊗ V j) : i = j :=
    BasicData.index_eq_of_iso D.isSimple D.hom_eq_zero (e ≪≫ λ_ _)
  have hiso (i j : I) : (∃ E, ObjectProperty.singleton (𝟙_ (Center C)) E ∧
      Nonempty (V i ≅ E.1 ⊗ V j)) ↔ i = j := by
    simp only [ObjectProperty.singleton_iff, exists_eq_left']
    exact ⟨fun ⟨e⟩ => hindex e, fun h => h ▸ ⟨(λ_ _).symm⟩⟩
  refine ⟨fun h => ?_, fun ⟨h1, ht, h𝒞, h0, hX, hb, hI⟩ => ?_⟩
  · obtain ⟨s, hs⟩ := h.exists_representatives
    have hsg (g : G) (hg : g ∉ X) : (s g : Set I) = {i | 𝒞 g (V i)} :=
      Set.ext fun j => ⟨(hs g hg).1 j, fun hj => by
        obtain ⟨j', ⟨hj', e⟩, -⟩ := (hs g hg).2.1 j hj
        exact (hiso _ _).1 e ▸ hj'⟩
    refine ⟨h.unit_simple, h.isTrivalentAmbidextrous, h.grading, h.unit_mem, h.small,
      h.weight_star, fun g hg => ⟨hsg g hg ▸ (s g).finite_toSet, h.dim_ne_zero g hg,
        h.exists_bicone g hg, fun g' hg' hgg i hi => ?_⟩⟩
    rw [(hs g hg).2.2 g' hg' hgg i hi, ← finsum_mem_coe_finset, hsg g hg,
      ← finsum_set_coe_eq_finsum_mem]
  · exact {
      unit_simple := h1
      grading := h𝒞
      unit_mem := h0
      small := hX
      isTrivalentAmbidextrous := ht
      exists_bicone := fun g hg => (hI g hg).2.2.1
      dim_ne_zero := fun g hg => (hI g hg).2.1
      exists_realization := ⟨Unit, _, _, isCentralRealization_unit C Unit, rfl, fun _ => h0⟩
      dim_translate := fun i j E hE h => congrArg (d ∘ V) ((hiso i j).1 ⟨E, hE, h⟩)
      weight_translate := fun i j E hE h => congrArg b ((hiso i j).1 ⟨E, hE, h⟩)
      weight_star := hb
      exists_representatives := by
        classical
        refine ⟨fun g => if hg : g ∉ X then (hI g hg).1.toFinset else ∅, fun g hg => ?_⟩
        simp only [hg, not_false_eq_true, dite_true, Set.Finite.mem_toFinset]
        refine ⟨fun j hj => hj, fun i hi => ⟨i, ⟨hi, (hiso _ _).2 rfl⟩,
          fun j ⟨_, e⟩ => ((hiso _ _).1 e).symm⟩, fun g' hg' hgg i hi => ?_⟩
        exact ((hI g hg).2.2.2 g' hg' hgg i hi).trans ((finsum_set_coe_eq_finsum_mem (f := fun j =>
          ∑ᶠ j' : {j' | 𝒞 g' (V j')}, b j * b j' * (Module.finrank k (V i ⟶ V j ⊗ V j') : k))
            {j | 𝒞 g (V j)}).trans (finsum_mem_eq_finite_toFinset_sum _ (hI g hg).1)) }

end RelativeModular
