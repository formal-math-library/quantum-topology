/-
The axioms of a trifunctor from cells over a string of arrows.
-/
import Canon.Lemmas.RefinedNotions.SegalForm.Over

/-!
# The axioms of a trifunctor at a string of arrows

If the pentagonator lies over the comparisons of four arrows, these satisfy (HTA1).  If the middle
unit cells lie over the comparisons of two arrows, these satisfy (HTA2).

* `RefinedNotions.SegalForm.PentagonOver.hta1` and `RefinedNotions.SegalForm.MiddleOver.hta2`.
-/

universe w v u u₀

open CategoryTheory AlgebraicTricategory
open Bicategory hiding idNat pasteNat
open StatementNotions StatementNotions.Trifunctor StatementNotions.SegalTricategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace RefinedNotions.SegalForm

variable {𝒯 : AlgebraicTricategory.{w, v, u, u₀}} {a b c d e : 𝒯.Obj}
  {f₀₁ : 𝒯.Hom a b} {f₁₂ : 𝒯.Hom b c} {f₂₃ : 𝒯.Hom c d} {f₃₄ : 𝒯.Hom d e} {f₀₂ : 𝒯.Hom a c}
  {f₁₃ : 𝒯.Hom b d} {f₂₄ : 𝒯.Hom c e} {f₀₃ : 𝒯.Hom a d} {f₁₄ : 𝒯.Hom b e} {f₀₄ : 𝒯.Hom a e}
  {χ₀₁₂ : compObj 𝒯.comp f₀₁ f₁₂ ⟶ f₀₂} {χ₀₁₃ : compObj 𝒯.comp f₀₁ f₁₃ ⟶ f₀₃}
  {χ₀₁₄ : compObj 𝒯.comp f₀₁ f₁₄ ⟶ f₀₄} {χ₀₂₃ : compObj 𝒯.comp f₀₂ f₂₃ ⟶ f₀₃}
  {χ₀₂₄ : compObj 𝒯.comp f₀₂ f₂₄ ⟶ f₀₄} {χ₀₃₄ : compObj 𝒯.comp f₀₃ f₃₄ ⟶ f₀₄}
  {χ₁₂₃ : compObj 𝒯.comp f₁₂ f₂₃ ⟶ f₁₃} {χ₁₂₄ : compObj 𝒯.comp f₁₂ f₂₄ ⟶ f₁₄}
  {χ₁₃₄ : compObj 𝒯.comp f₁₃ f₃₄ ⟶ f₁₄} {χ₂₃₄ : compObj 𝒯.comp f₂₃ f₃₄ ⟶ f₂₄}

/-- (HTA1) at a string whose comparisons the pentagonator respects. -/
theorem PentagonOver.hta1 {ω₀₁₂₃ : AssocCell χ₀₁₂ χ₀₂₃ χ₁₂₃ χ₀₁₃}
    {ω₀₁₂₄ : AssocCell χ₀₁₂ χ₀₂₄ χ₁₂₄ χ₀₁₄} {ω₀₁₃₄ : AssocCell χ₀₁₃ χ₀₃₄ χ₁₃₄ χ₀₁₄}
    {ω₀₂₃₄ : AssocCell χ₀₂₃ χ₀₃₄ χ₂₃₄ χ₀₂₄} {ω₁₂₃₄ : AssocCell χ₁₂₃ χ₁₃₄ χ₂₃₄ χ₁₂₄}
    (hπ : PentagonOver ω₀₁₂₃ ω₀₁₂₄ ω₀₁₃₄ ω₀₂₃₄ ω₁₂₃₄) :
    hta1Left ω₀₁₂₃ ω₀₁₃₄ ω₁₂₃₄ = hta1Right ω₀₁₂₄ ω₀₂₃₄ (Iso.refl _) := by
  unfold PentagonOver PentagonAt at hπ
  unfold hta1Left hta1Right
  exact eq_of_over (y := 𝟙 _)
    (n := compTri (compTri (assocTri 𝒯.associator ω₀₂₃₄ (compHom 𝒯.comp (𝟙 _) (𝟙 _) ≫ χ₀₁₂) (𝟙 _)
          (𝟙 _))
        (assocTri 𝒯.associator ω₀₁₂₄ (𝟙 _) (𝟙 _) (compHom 𝒯.comp (𝟙 _) (𝟙 _) ≫ χ₂₃₄)))
      (compTri (tensorTri χ₀₁₄ (λ_ (𝟙 _)) (tensorTri χ₁₂₄ (λ_ (𝟙 _)) (compositeTri χ₂₃₄)))
        (compTri (tensorTri χ₀₁₄ (λ_ (𝟙 _)) (compositeTri χ₁₂₄)) (compositeTri χ₀₁₄))))
    (n' := compTri (compTri (tensorTri χ₀₃₄ (tensorTri χ₀₂₃ (compositeTri χ₀₁₂) (λ_ (𝟙 _)))
          (λ_ (𝟙 _)))
        (tensorTri χ₀₃₄ (compositeTri χ₀₂₃) (λ_ (𝟙 _)))) (compositeTri χ₀₃₄))
    (IsEquivalence.id _)

variable {j : 𝒯.Hom b b} {ι₁ : idObj 𝒯.id b ⟶ j} {χ₀₁₁ : compObj 𝒯.comp f₀₁ j ⟶ f₀₁}
  {χ₁₁₂ : compObj 𝒯.comp j f₁₂ ⟶ f₁₂}

/-- (HTA2) at a string whose comparisons the middle unit cells respect. -/
theorem MiddleOver.hta2 {ω : AssocCell χ₀₁₁ χ₀₁₂ χ₁₁₂ χ₀₁₂} {γ : LeftCell ι₁ χ₁₁₂}
    {δ : RightCell ι₁ χ₀₁₁} (hμ : MiddleOver ω γ δ) :
    hta2Left χ₀₁₂ γ = hta2Right ω δ (Iso.refl _) := by
  unfold MiddleOver MiddleAt at hμ
  unfold hta2Left hta2Right
  exact eq_of_over (y := 𝟙 _) (n := compTri (assocTri 𝒯.associator ω (𝟙 _) ι₁ (𝟙 _))
      (compTri (compTri (tensorTri χ₀₁₂ (λ_ (𝟙 _)) (tensorTri χ₁₁₂ (ρ_ ι₁) (λ_ (𝟙 _))))
          (tensorTri χ₀₁₂ (λ_ (𝟙 _)) (compositeTri χ₁₁₂)))
        (compositeTri χ₀₁₂)))
    (n' := compTri (tensorTri χ₀₁₂ (rightTri 𝒯.rightUnitor δ (𝟙 _)) (λ_ (𝟙 _)))
      (compositeTri χ₀₁₂))
    (IsEquivalence.id _)

end RefinedNotions.SegalForm
