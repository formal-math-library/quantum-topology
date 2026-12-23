import Canon.Lemmas.CategoryTheory.Triangulated.CompactThick
import Mathlib.CategoryTheory.Retract

/-!
# Compact objects of a subcategory of summands

Let every object of an additive category have a summand in a full subcategory through which all maps
from and to the subcategory factor.  An object that is compact in the subcategory is compact in the
whole category.

Original citation: Neeman, Triangulated categories.
See more: Stacks Project, Tag 07LS.

## Main results

* `SatakeTheory.CoarseFunctor.factorsFiniteSums_map_of_summands`: the statement.
-/

universe w

open CategoryTheory Limits Category Triangulated.CompactThick

namespace SatakeTheory.CoarseFunctor

/-- **Compactness in a subcategory of summands** is compactness in the whole category. -/
theorem factorsFiniteSums_map_of_summands {A B : Type*} [Category* A] [Category* B] [Preadditive A]
    [Preadditive B] [HasCoproducts.{w} A] (E : A ⥤ B) [E.Full] [E.Faithful] [E.Additive]
    (h : ∀ F : B, ∃ (G : A) (r : Retract (E.obj G) F), ∀ H : A,
      (∀ f : E.obj H ⟶ F, (f ≫ r.r) ≫ r.i = f) ∧ ∀ g : F ⟶ E.obj H, r.r ≫ r.i ≫ g = g) {y : A}
    (hy : factorsFiniteSums.{w} A y) : factorsFiniteSums.{w} B (E.obj y) := by
  intro J Y _ f
  choose G r hr using fun j => h (Y j)
  obtain ⟨G₀, r₀, hr₀⟩ := h (∐ Y)
  obtain ⟨f', hf'⟩ := E.map_surjective (f ≫ r₀.r)
  obtain ⟨v, hv⟩ := E.map_surjective
    (r₀.i ≫ Sigma.desc fun j => (r j).r ≫ E.map (Sigma.ι G j))
  choose u hu using fun j => E.map_surjective ((r j).i ≫ Sigma.ι Y j ≫ r₀.r)
  have huv : v ≫ Sigma.desc u = 𝟙 G₀ := by
    refine E.map_injective ?_
    have hd : (Sigma.desc fun j => (r j).r ≫ E.map (Sigma.ι G j)) ≫ E.map (Sigma.desc u) =
        r₀.r := by
      refine Sigma.hom_ext _ _ fun j => ?_
      rw [Sigma.ι_desc_assoc, assoc, ← E.map_comp, Sigma.ι_desc, hu]
      exact (hr j G₀).2 _
    rw [E.map_comp, hv, assoc, hd, r₀.retract, E.map_id]
  obtain ⟨s, hs⟩ := hy G (f' ≫ v)
  refine ⟨s, ?_⟩
  have hf : f = E.map (f' ≫ v) ≫ E.map (sigmaRestrict G s ≫ Sigma.desc u) ≫ r₀.i := by
    rw [← E.map_comp_assoc, ← assoc (f' ≫ v), hs, assoc, huv, comp_id, hf']
    exact ((hr₀ y).1 f).symm
  have hj : ∀ j ∈ s, E.map (sigmaProj G j ≫ u j) ≫ r₀.i ≫ sigmaRestrict Y s =
      E.map (sigmaProj G j ≫ u j) ≫ r₀.i := fun j hj => by
    have h₁ : E.map (u j) ≫ r₀.i = (r j).i ≫ Sigma.ι Y j := by
      rw [hu, ← assoc (r j).i]
      exact (hr₀ (G j)).1 _
    rw [E.map_comp, assoc, assoc, h₁, reassoc_of% h₁, ι_sigmaRestrict_of_mem Y hj]
  have hsum : E.map (sigmaRestrict G s ≫ Sigma.desc u) ≫ r₀.i ≫ sigmaRestrict Y s =
      E.map (sigmaRestrict G s ≫ Sigma.desc u) ≫ r₀.i := by
    have : sigmaRestrict G s ≫ Sigma.desc u = ∑ j ∈ s, sigmaProj G j ≫ u j := by
      simp [sigmaRestrict, Preadditive.sum_comp]
    rw [this, E.map_sum, Preadditive.sum_comp, Preadditive.sum_comp]
    exact Finset.sum_congr rfl hj
  rw [hf, assoc, assoc, hsum]

end SatakeTheory.CoarseFunctor
