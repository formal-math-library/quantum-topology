/-
The pentagonator over strings with identities.
-/
import Canon.Lemmas.StatementNotions.SegalNerve.Associahedron
import Canon.Lemmas.StatementNotions.SegalNerve.UnitCells

/-!
# The pentagonator over strings with identities

If the unit cells of a tricategory lie over a string of arrows with an identity in the first or the
second place, then so does the pentagonator. In the second place this is an axiom of a tricategory.
In the first place it follows from this, by the axiom on composites of five.

* `StatementNotions.SegalTricategory.pentagon_of_middleOver`: an identity in the second place.
* `StatementNotions.SegalTricategory.pentagon_of_leftOver`: an identity in the first place.
-/

universe w v u u₀

noncomputable section

open CategoryTheory AlgebraicTricategory StatementNotions.Trifunctor
open Bicategory hiding idNat pasteNat
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions.SegalTricategory

variable {𝒯 : AlgebraicTricategory.{w, v, u, u₀}} {v₀ v₁ v₂ v₃ : 𝒯.Obj} {f₀₁ : 𝒯.Hom v₀ v₁}
  {f₀₂ : 𝒯.Hom v₀ v₂} {f₀₃ : 𝒯.Hom v₀ v₃} {f₁₂ : 𝒯.Hom v₁ v₂} {f₁₃ : 𝒯.Hom v₁ v₃}
  {f₂₃ : 𝒯.Hom v₂ v₃} {χ₀₁₂ : compObj 𝒯.comp f₀₁ f₁₂ ⟶ f₀₂} {χ₀₁₃ : compObj 𝒯.comp f₀₁ f₁₃ ⟶ f₀₃}
  {χ₀₂₃ : compObj 𝒯.comp f₀₂ f₂₃ ⟶ f₀₃} {χ₁₂₃ : compObj 𝒯.comp f₁₂ f₂₃ ⟶ f₁₃}
  {ω₀₁₂₃ : AssocCell χ₀₁₂ χ₀₂₃ χ₁₂₃ χ₀₁₃}

section Middle

variable {e₁ : 𝒯.Hom v₁ v₁} {ι₁ : idObj 𝒯.id v₁ ⟶ e₁} {χ₀₁₁ : compObj 𝒯.comp f₀₁ e₁ ⟶ f₀₁}
  {χ₁₁₂ : compObj 𝒯.comp e₁ f₁₂ ⟶ f₁₂} {χ₁₁₃ : compObj 𝒯.comp e₁ f₁₃ ⟶ f₁₃}
  {ω₀₁₁₂ : AssocCell χ₀₁₁ χ₀₁₂ χ₁₁₂ χ₀₁₂} {ω₀₁₁₃ : AssocCell χ₀₁₁ χ₀₁₃ χ₁₁₃ χ₀₁₃}
  {ω₁₁₂₃ : AssocCell χ₁₁₂ χ₁₂₃ χ₁₂₃ χ₁₁₃} {γ₁₂ : LeftCell ι₁ χ₁₁₂} {γ₁₃ : LeftCell ι₁ χ₁₁₃}
  {δ₀₁ : RightCell ι₁ χ₀₁₁}

/-- The pentagonator over a string with an identity in the second place. -/
theorem pentagon_of_middleOver (hι : Bicategory.IsEquivalence ι₁)
    (h₂ : MiddleOver ω₀₁₁₂ γ₁₂ δ₀₁) (h₃ : MiddleOver ω₀₁₁₃ γ₁₃ δ₀₁)
    (h : LeftOver ω₁₁₂₃ γ₁₂ γ₁₃) : Pentagon ω₀₁₁₂ ω₀₁₁₃ ω₀₁₂₃ ω₀₁₂₃ ω₁₁₂₃ := by
  have hid {a b : 𝒯.Obj} (f : 𝒯.Hom a b) := IsEquivalence.id f
  apply Pentagon.of_isEquivalence (hid f₀₁) hι (hid f₁₂) (hid f₂₃)
  unfold MiddleOver at h₂ h₃
  unfold LeftOver at h
  have hR := congrArg (TriangleComm
    (compTri
      (compTri (tensorTri χ₀₂₃ (assocTri 𝒯.associator ω₀₁₁₂ (𝟙 _) ι₁ (𝟙 _)) (λ_ (𝟙 _)))
        (assocTri 𝒯.associator ω₀₁₂₃ (𝟙 _) (compHom 𝒯.comp ι₁ (𝟙 _) ≫ χ₁₁₂) (𝟙 _)))
      (tensorTri χ₀₁₃ (λ_ (𝟙 _)) (tensorTri χ₁₂₃ (leftTri 𝒯.leftUnitor γ₁₂ (𝟙 _)) (λ_ (𝟙 _)))))
    (compTri (assocTri 𝒯.associator ω₀₁₂₃ (compHom 𝒯.comp (𝟙 _) ι₁ ≫ χ₀₁₁) (𝟙 _) (𝟙 _))
      (tensorTri χ₀₁₃ (rightTri 𝒯.rightUnitor δ₀₁ (𝟙 _)) (λ_ (compHom 𝒯.comp (𝟙 _) (𝟙 _) ≫ χ₁₂₃)))))
    (𝒯.unitPrisms.1 f₀₁ f₁₂ f₂₃)
  refine TriangleComm.elim_comp (hR.mpr (lies_over _ _ _)) (lies_over _ _ _) (lies_over _ _ _)
    fun hR => ?_
  exact TriangleComm.elim_comp_right hR (lies_over _ _ _) (lies_over _ _ _)
    TriangleComm.of_whiskerRight

end Middle

section First

variable {e₀ : 𝒯.Hom v₀ v₀} {ι₀ : idObj 𝒯.id v₀ ⟶ e₀} {χ₀₀₁ : compObj 𝒯.comp e₀ f₀₁ ⟶ f₀₁}
  {χ₀₀₂ : compObj 𝒯.comp e₀ f₀₂ ⟶ f₀₂} {χ₀₀₃ : compObj 𝒯.comp e₀ f₀₃ ⟶ f₀₃}
  {ω₀₀₁₂ : AssocCell χ₀₀₁ χ₀₁₂ χ₀₁₂ χ₀₀₂} {ω₀₀₁₃ : AssocCell χ₀₀₁ χ₀₁₃ χ₀₁₃ χ₀₀₃}
  {ω₀₀₂₃ : AssocCell χ₀₀₂ χ₀₂₃ χ₀₂₃ χ₀₀₃} {γ₀₁ : LeftCell ι₀ χ₀₀₁} {γ₀₂ : LeftCell ι₀ χ₀₀₂}
  {γ₀₃ : LeftCell ι₀ χ₀₀₃}

/-- The pentagonator over a string with an identity in the first place. -/
theorem pentagon_of_leftOver (hι : Bicategory.IsEquivalence ι₀)
    (h₀₀₁ : Bicategory.IsEquivalence χ₀₀₁) (h₀₀₃ : Bicategory.IsEquivalence χ₀₀₃)
    (h₀₁₃ : Bicategory.IsEquivalence χ₀₁₃) (h₁₂₃ : Bicategory.IsEquivalence χ₁₂₃)
    (h₁ : LeftOver ω₀₀₁₂ γ₀₁ γ₀₂) (h₂ : LeftOver ω₀₀₁₃ γ₀₁ γ₀₃) (h₃ : LeftOver ω₀₀₂₃ γ₀₂ γ₀₃) :
    Pentagon ω₀₀₁₂ ω₀₀₁₃ ω₀₀₂₃ ω₀₁₂₃ ω₀₁₂₃ := by
  have hid {a b : 𝒯.Obj} (f : 𝒯.Hom a b) := IsEquivalence.id f
  obtain ⟨ω, hω⟩ := exists_pentagon ω₀₀₁₂ ω₀₀₁₃ ω₀₀₂₃ ω₀₁₂₃ h₀₀₁
  obtain ⟨χ, ⟨δ⟩⟩ := (isEquivalence_compHom 𝒯.comp (hid e₀) hι).exists_comp_iso
    (rApp 𝒯.rightUnitor e₀)
  obtain ⟨m₁, hm₁⟩ := exists_middleOver χ₀₀₁ γ₀₁ δ hι
  obtain ⟨m₂, hm₂⟩ := exists_middleOver χ₀₀₂ γ₀₂ δ hι
  obtain ⟨m₃, hm₃⟩ := exists_middleOver χ₀₀₃ γ₀₃ δ hι
  have H := Pentagon.zeroth hω hω (pentagon_of_middleOver hι hm₂ hm₃ h₃)
    (pentagon_of_middleOver hι hm₁ hm₃ h₂) (pentagon_of_middleOver hι hm₁ hm₂ h₁)
    ι₀ ι₀ (𝟙 f₀₁) (𝟙 f₁₂) (𝟙 f₂₃)
  apply Pentagon.of_isEquivalence hι (hid f₀₁) (hid f₁₂) (hid f₂₃)
  exact of_tensorTri ((𝒯.id v₀).mapId pt ≪≫ (λ_ _).symm ≪≫ whiskerLeftIso _ (λ_ _).symm)
    (lies_over _ _ _) hι (isEquivalence_fold hι (isEquivalence_fold (hid _)
      (isEquivalence_fold (hid _) (hid _) h₁₂₃) h₀₁₃) h₀₀₃) h₀₀₃ H

end First

end StatementNotions.SegalTricategory
