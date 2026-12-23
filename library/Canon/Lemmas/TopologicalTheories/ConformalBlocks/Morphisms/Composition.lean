/-
Composition of the images of sections under morphisms.
-/
import Canon.TopologicalTheories.ConformalBlocks.VacuaFunctor
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Pushforward
import Canon.Lemmas.FurtherNotions.Ghost.GhostFactor

/-!
# Composition of the images of sections

The actions of morphisms on a power of the ghost theory multiply under composition.  Hence images of
sections compose, and when images are unique the identity fixes every section.

## Main results

* `FarTopology.ConformalBlocks.IsSectionImage.comp`: images compose.
* `FarTopology.ConformalBlocks.isSectionImage_id`: the identity fixes sections.
-/

open BordismB BordismB.MarkedSurface CategoryTheory CFT
open scoped TensorProduct Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {X Y Z : MarkedSurface.Labeled (LevelLabel hN K)} {m : ℕ}

/-- **Images of sections compose.** -/
theorem IsSectionImage.comp {f : X ⟶ Y} {g : Y ⟶ Z} {Φ : sectionSpace X} {Ψ : sectionSpace Y}
    {Ω : sectionSpace Z} (h₁ : IsSectionImage f Φ Ψ) (h₂ : IsSectionImage g Ψ Ω) :
    IsSectionImage (f ≫ g) Φ Ω := by
  intro χ hχ m c c'' hc
  obtain ⟨φ, hφ⟩ := Quot.exists_rep f.toMorphism.isotopyClass
  set φi : Morphism.MarkedDiffeo Y.toMarkedSurface X.toMarkedSurface := ⟨φ.1.symm, φ.2.symm⟩
  let ψ := φi.trans χ
  have hψ : Quot.mk _ ψ = g.toMorphism.isotopyClass := by
    refine Eq.trans (show Quot.mk _ ψ = Morphism.compClass (Quot.mk _ χ)
      (Morphism.invClass (Quot.mk _ φ)) from rfl) ?_
    rw [hφ, hχ]
    refine (Morphism.compClass_assoc g.toMorphism.isotopyClass f.toMorphism.isotopyClass
      (Morphism.invClass f.toMorphism.isotopyClass)).trans ?_
    rw [Morphism.compClass_invClass, Morphism.compClass_oneClass]
  set c' := c.image φ
  have hc₁ : PointedCurve.IsImage φ c c' := c.isImage_image φ
  have hc₂ : PointedCurve.IsImage ψ c' c'' := hc₁.symm.trans hc
  have e₁ := (isPushforward_iff _).1 (h₁ φ hφ m c c' hc₁)
  have e₂ := (isPushforward_iff _).1 (h₂ ψ hψ m c' c'' hc₂)
  rw [e₁, ← map_smul, smul_smul, mul_comm, ← ghostFactor_comp _ _ hψ hc₂] at e₂
  intro u u'' hu hu'
  have hχ' : φ.trans ψ = χ := Subtype.ext (Diffeomorph.ext fun x => congrArg χ.1
    (φ.1.symm_apply_apply x))
  have e := IsPushforward.trans _ _ ((isPushforward_iff _).2 rfl) ((isPushforward_iff _).2 e₂)
  revert hu hu' u u''
  revert hχ
  rw [← hχ']
  exact fun _ u u'' => e u u''

/-- Sections with the same image are equal. -/
theorem IsSectionImage.injective {f : X ⟶ Y} {Φ Φ' : sectionSpace X} {Ψ : sectionSpace Y}
    (h : IsSectionImage f Φ Ψ) (h' : IsSectionImage f Φ' Ψ) : Φ = Φ' := by
  refine Subtype.ext (funext fun m => funext fun c => ?_)
  obtain ⟨φ, hφ⟩ := Quot.exists_rep f.toMorphism.isotopyClass
  have e := (isPushforward_iff _).1 (h φ hφ m c _ (c.isImage_image φ))
  have e' := (isPushforward_iff _).1 (h' φ hφ m c _ (c.isImage_image φ))
  exact smul_right_injective _ (Complex.exp_ne_zero _)
    ((pushForm hN φ _ _ _).injective (e.symm.trans e'))

/-- **The identity fixes every section**, when images exist and are unique. -/
theorem isSectionImage_id (hX : ∀ Φ : sectionSpace X, ∃! Ψ, IsSectionImage (𝟙 X) Φ Ψ)
    (Φ : sectionSpace X) : IsSectionImage (𝟙 X) Φ Φ := by
  obtain ⟨Ψ, hΨ, -⟩ := hX Φ
  obtain ⟨Ω, hΩ, hu⟩ := hX Ψ
  have h := IsSectionImage.comp hΨ hΩ
  rw [Category.id_comp] at h
  obtain rfl : Φ = Ψ := h.injective hΩ
  exact hΨ

end FarTopology.ConformalBlocks

end
