import Mathlib.Algebra.Group.Int.Defs
import Mathlib.CategoryTheory.Shift.CommShift

/-!
# Functors that are bijective on maps up to torsion

The endomorphisms of an object move the maps to its image under a functor.  A second functor may be
bijective on these maps up to endomorphisms that are not zero.

## Main definitions and results

* `SatakeTheory.MainEquivalence.IsBijectiveUpToTorsion`
* `SatakeTheory.MainEquivalence.IsBijectiveUpToTorsion.of_iso`
-/

open CategoryTheory Limits

namespace SatakeTheory.MainEquivalence

variable {C C' D E : Type*} [Category* C] [Category* C'] [Category* D] [Category* E]
  [HasZeroMorphisms C] [HasZeroMorphisms C'] [HasZeroMorphisms D] [HasZeroMorphisms E]
  [HasShift D ℤ]

/-- The functor `e` is **bijective up to torsion** on the maps from the shifts of `X` to the image
of `M`: up to endomorphisms of `M` that are not zero. -/
def IsBijectiveUpToTorsion (e : D ⥤ E) (X : D) (F : C ⥤ D) (M : C) : Prop :=
  ∀ i : ℤ, (∀ g : X⟦i⟧ ⟶ F.obj M, e.map g = 0 → ∃ f : M ⟶ M, f ≠ 0 ∧ g ≫ F.map f = 0) ∧
    ∀ g : e.obj (X⟦i⟧) ⟶ e.obj (F.obj M), ∃ f : M ⟶ M, f ≠ 0 ∧ ∃ g', e.map g' = g ≫ e.map (F.map f)

/-- The notion depends only on the image and the endomorphisms of the object. -/
theorem IsBijectiveUpToTorsion.of_iso {e : D ⥤ E} {X : D} {F : C ⥤ D} {M : C} {F' : C' ⥤ D}
    {M' : C'} (h : IsBijectiveUpToTorsion e X F M) (i : F.obj M ≅ F'.obj M')
    (hi : ∀ f : M ⟶ M, f ≠ 0 → ∃ f' : M' ⟶ M', f' ≠ 0 ∧ F.map f ≫ i.hom = i.hom ≫ F'.map f') :
    IsBijectiveUpToTorsion e X F' M' := by
  refine fun n => ⟨fun g hg => ?_, fun g => ?_⟩
  · obtain ⟨f, hf, h₁⟩ := (h n).1 (g ≫ i.inv) (by rw [e.map_comp, hg, zero_comp])
    obtain ⟨f', hf', h₂⟩ := hi f hf
    refine ⟨f', hf', ?_⟩
    rw [← cancel_mono i.inv, zero_comp, ← h₁, Category.assoc, Category.assoc]
    congr 1
    rw [← cancel_mono i.hom, Category.assoc, Category.assoc, i.inv_hom_id, Category.comp_id, h₂,
      i.inv_hom_id_assoc]
  · obtain ⟨f, hf, g', h₁⟩ := (h n).2 (g ≫ e.map i.inv)
    obtain ⟨f', hf', h₂⟩ := hi f hf
    refine ⟨f', hf', g' ≫ i.hom, ?_⟩
    rw [e.map_comp, h₁, Category.assoc, Category.assoc, ← e.map_comp, ← e.map_comp, h₂,
      i.inv_hom_id_assoc]

end SatakeTheory.MainEquivalence
