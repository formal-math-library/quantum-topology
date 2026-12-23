/-
The gluings of two open-closed cobordisms.
-/
import Canon.Lemmas.OpenClosedBordism.GluingUnique

/-!
# The gluings of two open-closed cobordisms

The smooth structure of a gluing is unique up to a diffeomorphism that is the identity on the ends,
so the gluings of two cobordisms make one class of equivalent cobordisms.

## Main results

* `OpenClosedBordism.exists_isGluing_iff_equiv_glue`: the gluings of `W₁` and `W₂` are the
  cobordisms equivalent to `glue W₁ W₂`.
-/

open Set Function Manifold
open scoped Manifold ContDiff

namespace OpenClosedBordism

variable {X Y Z : CompactOrientedCurve} {W₁ : OpenClosedBordism X Y} {W₂ : OpenClosedBordism Y Z}
  {V V' : OpenClosedBordism X Z}

/-- A cobordism equivalent to a gluing is a gluing, by the same maps followed by the equivalence. -/
theorem IsGluing.exists_of_equiv {j₁ : W₁.carrier → V.carrier} {j₂ : W₂.carrier → V.carrier}
    (h : IsGluing W₁ W₂ V j₁ j₂) (hV : V.Equiv V') : ∃ j₁ j₂, IsGluing W₁ W₂ V' j₁ j₂ := by
  obtain ⟨⟨c₁, c₂, hc₁, hc₂, ⟨hj₁, hj₂⟩, ⟨hi₁, hi₂⟩, ⟨hr, heq⟩, hl₁, hl₂, hb, hf₁, hf₂⟩, hin,
    hout⟩ := h
  obtain ⟨e, he, hein, heout⟩ := hV
  have hseam : BordismB.seamBicollar c₁ c₂ (e ∘ j₁) (e ∘ j₂) =
      e ∘ BordismB.seamBicollar c₁ c₂ j₁ j₂ := by
    funext p
    simp only [BordismB.seamBicollar, comp_apply, apply_ite e]
  refine ⟨e ∘ j₁, e ∘ j₂, ⟨c₁, c₂, hc₁, hc₂, ⟨e.continuous.comp hj₁, e.continuous.comp hj₂⟩,
    ⟨e.injective.comp hi₁, e.injective.comp hi₂⟩, ⟨?_, fun a b => ?_⟩, fun a ha => ?_,
    fun b hb' => ?_, fun y => ?_, hf₁, hf₂⟩, fun x => ?_, fun z => ?_⟩
  · rw [range_comp, range_comp, ← image_union, hr, image_univ]
    exact (EquivLike.surjective e).range_eq
  · exact e.injective.eq_iff.trans (heq a b)
  · obtain ⟨hd, ho⟩ := hl₁ a ha
    exact ⟨hd.comp quarterPlane V'.carrier (e.isLocalDiffeomorph _),
      (he _).comp ho (e.mdifferentiable (by simp) _) (hd.mdifferentiableAt (by simp))⟩
  · obtain ⟨hd, ho⟩ := hl₂ b hb'
    exact ⟨hd.comp quarterPlane V'.carrier (e.isLocalDiffeomorph _),
      (he _).comp ho (e.mdifferentiable (by simp) _) (hd.mdifferentiableAt (by simp))⟩
  · rw [hseam]
    exact (hb y).comp quarterPlane V'.carrier (e.isLocalDiffeomorph _)
  · rw [comp_apply, hin, hein]
  · rw [comp_apply, hout, heout]

/-- **The gluings of two cobordisms** are the cobordisms equivalent to `glue W₁ W₂`: the gluing
exists, and is unique up to an orientation-preserving diffeomorphism that fixes the ends. -/
theorem exists_isGluing_iff_equiv_glue :
    (∃ j₁ j₂, IsGluing W₁ W₂ V j₁ j₂) ↔ V.Equiv (glue W₁ W₂) :=
  ⟨fun ⟨_, _, h⟩ => h.equiv_of_equiv (isGluing_glue W₁ W₂) (.refl _) (.refl _),
    fun h => (isGluing_glue W₁ W₂).exists_of_equiv h.symm⟩

end OpenClosedBordism
