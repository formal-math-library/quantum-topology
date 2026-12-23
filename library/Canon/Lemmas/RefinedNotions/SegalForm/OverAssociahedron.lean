/-
The associahedron over a string of arrows.
-/
import Canon.Lemmas.RefinedNotions.SegalForm.OverNaturality

/-!
# The associahedron over a string

A string of five arrows has six faces with four arrows.  If the pentagonator of a tricategory lies
over the cells of five of them, then it lies over those of the sixth.

* `RefinedNotions.SegalForm.PentagonOver.of_faces`
-/

universe w v u u₀

open CategoryTheory AlgebraicTricategory
open Bicategory hiding idNat pasteNat
open StatementNotions StatementNotions.Trifunctor StatementNotions.SegalTricategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace RefinedNotions.SegalForm

variable {𝒯 : AlgebraicTricategory.{w, v, u, u₀}} {a b c d e o : 𝒯.Obj}
  {f₀₁ : 𝒯.Hom a b} {f₁₂ : 𝒯.Hom b c} {f₂₃ : 𝒯.Hom c d} {f₃₄ : 𝒯.Hom d e} {f₄₅ : 𝒯.Hom e o}
  {f₀₂ : 𝒯.Hom a c} {f₁₃ : 𝒯.Hom b d} {f₂₄ : 𝒯.Hom c e} {f₃₅ : 𝒯.Hom d o} {f₀₃ : 𝒯.Hom a d}
  {f₁₄ : 𝒯.Hom b e} {f₂₅ : 𝒯.Hom c o} {f₀₄ : 𝒯.Hom a e} {f₁₅ : 𝒯.Hom b o} {f₀₅ : 𝒯.Hom a o}
  {χ₀₁₂ : compObj 𝒯.comp f₀₁ f₁₂ ⟶ f₀₂} {χ₀₁₃ : compObj 𝒯.comp f₀₁ f₁₃ ⟶ f₀₃}
  {χ₀₁₄ : compObj 𝒯.comp f₀₁ f₁₄ ⟶ f₀₄} {χ₀₁₅ : compObj 𝒯.comp f₀₁ f₁₅ ⟶ f₀₅}
  {χ₀₂₃ : compObj 𝒯.comp f₀₂ f₂₃ ⟶ f₀₃} {χ₀₂₄ : compObj 𝒯.comp f₀₂ f₂₄ ⟶ f₀₄}
  {χ₀₂₅ : compObj 𝒯.comp f₀₂ f₂₅ ⟶ f₀₅} {χ₀₃₄ : compObj 𝒯.comp f₀₃ f₃₄ ⟶ f₀₄}
  {χ₀₃₅ : compObj 𝒯.comp f₀₃ f₃₅ ⟶ f₀₅} {χ₀₄₅ : compObj 𝒯.comp f₀₄ f₄₅ ⟶ f₀₅}
  {χ₁₂₃ : compObj 𝒯.comp f₁₂ f₂₃ ⟶ f₁₃} {χ₁₂₄ : compObj 𝒯.comp f₁₂ f₂₄ ⟶ f₁₄}
  {χ₁₂₅ : compObj 𝒯.comp f₁₂ f₂₅ ⟶ f₁₅} {χ₁₃₄ : compObj 𝒯.comp f₁₃ f₃₄ ⟶ f₁₄}
  {χ₁₃₅ : compObj 𝒯.comp f₁₃ f₃₅ ⟶ f₁₅} {χ₁₄₅ : compObj 𝒯.comp f₁₄ f₄₅ ⟶ f₁₅}
  {χ₂₃₄ : compObj 𝒯.comp f₂₃ f₃₄ ⟶ f₂₄} {χ₂₃₅ : compObj 𝒯.comp f₂₃ f₃₅ ⟶ f₂₅}
  {χ₂₄₅ : compObj 𝒯.comp f₂₄ f₄₅ ⟶ f₂₅} {χ₃₄₅ : compObj 𝒯.comp f₃₄ f₄₅ ⟶ f₃₅}
  {ω₀₁₂₃ : AssocCell χ₀₁₂ χ₀₂₃ χ₁₂₃ χ₀₁₃} {ω₀₁₂₄ : AssocCell χ₀₁₂ χ₀₂₄ χ₁₂₄ χ₀₁₄}
  {ω₀₁₂₅ : AssocCell χ₀₁₂ χ₀₂₅ χ₁₂₅ χ₀₁₅} {ω₀₁₃₄ : AssocCell χ₀₁₃ χ₀₃₄ χ₁₃₄ χ₀₁₄}
  {ω₀₁₃₅ : AssocCell χ₀₁₃ χ₀₃₅ χ₁₃₅ χ₀₁₅} {ω₀₁₄₅ : AssocCell χ₀₁₄ χ₀₄₅ χ₁₄₅ χ₀₁₅}
  {ω₀₂₃₄ : AssocCell χ₀₂₃ χ₀₃₄ χ₂₃₄ χ₀₂₄} {ω₀₂₃₅ : AssocCell χ₀₂₃ χ₀₃₅ χ₂₃₅ χ₀₂₅}
  {ω₀₂₄₅ : AssocCell χ₀₂₄ χ₀₄₅ χ₂₄₅ χ₀₂₅} {ω₀₃₄₅ : AssocCell χ₀₃₄ χ₀₄₅ χ₃₄₅ χ₀₃₅}
  {ω₁₂₃₄ : AssocCell χ₁₂₃ χ₁₃₄ χ₂₃₄ χ₁₂₄} {ω₁₂₃₅ : AssocCell χ₁₂₃ χ₁₃₅ χ₂₃₅ χ₁₂₅}
  {ω₁₂₄₅ : AssocCell χ₁₂₄ χ₁₄₅ χ₂₄₅ χ₁₂₅} {ω₁₃₄₅ : AssocCell χ₁₃₄ χ₁₄₅ χ₃₄₅ χ₁₃₅}
  {ω₂₃₄₅ : AssocCell χ₂₃₄ χ₂₄₅ χ₃₄₅ χ₂₃₅}

/-- **The associahedron over a string**: if the pentagonator lies over the cells of five of the six
faces, then it lies over those of the sixth. -/
theorem PentagonOver.of_faces (hχ : Bicategory.IsEquivalence χ₀₁₂)
    (h₀₁₂₃₄ : PentagonOver ω₀₁₂₃ ω₀₁₂₄ ω₀₁₃₄ ω₀₂₃₄ ω₁₂₃₄)
    (h₀₁₂₃₅ : PentagonOver ω₀₁₂₃ ω₀₁₂₅ ω₀₁₃₅ ω₀₂₃₅ ω₁₂₃₅)
    (h₀₁₂₄₅ : PentagonOver ω₀₁₂₄ ω₀₁₂₅ ω₀₁₄₅ ω₀₂₄₅ ω₁₂₄₅)
    (h₀₁₃₄₅ : PentagonOver ω₀₁₃₄ ω₀₁₃₅ ω₀₁₄₅ ω₀₃₄₅ ω₁₃₄₅)
    (h₁₂₃₄₅ : PentagonOver ω₁₂₃₄ ω₁₂₃₅ ω₁₂₄₅ ω₁₃₄₅ ω₂₃₄₅) :
    PentagonOver ω₀₂₃₄ ω₀₂₃₅ ω₀₂₄₅ ω₀₃₄₅ ω₂₃₄₅ := by
  have hK := 𝒯.associahedron f₀₁ f₁₂ f₂₃ f₃₄ f₄₅
  simp only [bicategoricalComp, ← Category.assoc] at hK
  unfold PentagonOver PentagonAt at h₀₁₂₃₄ h₀₁₂₃₅ h₀₁₂₄₅ h₀₁₃₄₅ h₁₂₃₄₅
  have hid {a b : 𝒯.Obj} (f : 𝒯.Hom a b) : Bicategory.IsEquivalence (𝟙 f) := .id _
  refine PentagonAt.over (x' := compHom 𝒯.comp (𝟙 f₀₁) (𝟙 f₁₂) ≫ χ₀₁₂) (y' := 𝟙 f₂₃) (z' := 𝟙 f₃₄)
    (w' := 𝟙 f₄₅) ?_ ?_ (hid _) (hid _) (hid _)
  · exact triangleComm_of_whiskerRight
      (assocTri 𝒯.associator ω₀₁₂₅ (𝟙 f₀₁) (𝟙 f₁₂) (compHom 𝒯.comp (𝟙 f₂₃)
        (compHom 𝒯.comp (𝟙 f₃₄) (𝟙 f₄₅) ≫ χ₃₄₅) ≫ χ₂₃₅))
      (triangleComm_of_eq hK (n := compTri
        (compTri (tensorTri χ₀₄₅ (tensorTri χ₀₃₄
            (assocTri 𝒯.associator ω₀₁₂₃ (𝟙 f₀₁) (𝟙 f₁₂) (𝟙 f₂₃)) (λ_ (𝟙 f₃₄))) (λ_ (𝟙 f₄₅)))
          (compTri (tensorTri χ₀₄₅ (assocTri 𝒯.associator ω₀₁₃₄ (𝟙 f₀₁)
              (compHom 𝒯.comp (𝟙 f₁₂) (𝟙 f₂₃) ≫ χ₁₂₃) (𝟙 f₃₄)) (λ_ (𝟙 f₄₅)))
            (tensorTri χ₀₄₅ (tensorTri χ₀₁₄ (λ_ (𝟙 f₀₁))
              (assocTri 𝒯.associator ω₁₂₃₄ (𝟙 f₁₂) (𝟙 f₂₃) (𝟙 f₃₄))) (λ_ (𝟙 f₄₅)))))
        (compTri (assocTri 𝒯.associator ω₀₁₄₅ (𝟙 f₀₁) (compHom 𝒯.comp (𝟙 f₁₂)
            (compHom 𝒯.comp (𝟙 f₂₃) (𝟙 f₃₄) ≫ χ₂₃₄) ≫ χ₁₂₄) (𝟙 f₄₅))
          (compTri (tensorTri χ₀₁₅ (λ_ (𝟙 f₀₁)) (assocTri 𝒯.associator ω₁₂₄₅ (𝟙 f₁₂)
              (compHom 𝒯.comp (𝟙 f₂₃) (𝟙 f₃₄) ≫ χ₂₃₄) (𝟙 f₄₅)))
            (tensorTri χ₀₁₅ (λ_ (𝟙 f₀₁)) (tensorTri χ₁₂₅ (λ_ (𝟙 f₁₂))
              (assocTri 𝒯.associator ω₂₃₄₅ (𝟙 f₂₃) (𝟙 f₃₄) (𝟙 f₄₅)))))))
        (triangleComm_of_over _ _) (triangleComm_of_over _ _))
  · exact isEquivalence_end hχ (hid _) (hid _)

end RefinedNotions.SegalForm
