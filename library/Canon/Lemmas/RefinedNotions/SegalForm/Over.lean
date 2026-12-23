/-
Cells of a tricategory over given cells of a string of arrows.
-/
import Canon.Lemmas.StatementNotions.SegalTricategory.StringAxioms

/-!
# Cells of a tricategory over given cells

The comparisons of the composites of three arrows of a string with the associator of a tricategory
may be chosen one by one.  Here the four kinds of cells of a tricategory lie over such given
comparisons.

* `RefinedNotions.SegalForm.PentagonOver`, `RefinedNotions.SegalForm.MiddleOver`,
  `RefinedNotions.SegalForm.LeftOver`, `RefinedNotions.SegalForm.RightOver`.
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

/-- The pentagonator at given ends lies over five associativity cells. -/
def PentagonAt (ω₀₁₂₃ : AssocCell χ₀₁₂ χ₀₂₃ χ₁₂₃ χ₀₁₃) (ω₀₁₂₄ : AssocCell χ₀₁₂ χ₀₂₄ χ₁₂₄ χ₀₁₄)
    (ω₀₁₃₄ : AssocCell χ₀₁₃ χ₀₃₄ χ₁₃₄ χ₀₁₄) (ω₀₂₃₄ : AssocCell χ₀₂₃ χ₀₃₄ χ₂₃₄ χ₀₂₄)
    (ω₁₂₃₄ : AssocCell χ₁₂₃ χ₁₃₄ χ₂₃₄ χ₁₂₄) {A : 𝒯.Hom a b} {B : 𝒯.Hom b c} {C : 𝒯.Hom c d}
    {D : 𝒯.Hom d e} (x : A ⟶ f₀₁) (y : B ⟶ f₁₂) (z : C ⟶ f₂₃) (w : D ⟶ f₃₄) : Prop :=
  TriangleComm
    (compTri (tensorTri χ₀₃₄ (assocTri 𝒯.associator ω₀₁₂₃ x y z) (λ_ w))
      (compTri (assocTri 𝒯.associator ω₀₁₃₄ x (compHom 𝒯.comp y z ≫ χ₁₂₃) w)
        (tensorTri χ₀₁₄ (λ_ x) (assocTri 𝒯.associator ω₁₂₃₄ y z w))))
    (compTri (assocTri 𝒯.associator ω₀₂₃₄ (compHom 𝒯.comp x y ≫ χ₀₁₂) z w)
      (assocTri 𝒯.associator ω₀₁₂₄ x y (compHom 𝒯.comp z w ≫ χ₂₃₄)))
    (𝒯.pentagonator A B C D).hom

/-- The pentagonator lies over five associativity cells. -/
def PentagonOver (ω₀₁₂₃ : AssocCell χ₀₁₂ χ₀₂₃ χ₁₂₃ χ₀₁₃) (ω₀₁₂₄ : AssocCell χ₀₁₂ χ₀₂₄ χ₁₂₄ χ₀₁₄)
    (ω₀₁₃₄ : AssocCell χ₀₁₃ χ₀₃₄ χ₁₃₄ χ₀₁₄) (ω₀₂₃₄ : AssocCell χ₀₂₃ χ₀₃₄ χ₂₃₄ χ₀₂₄)
    (ω₁₂₃₄ : AssocCell χ₁₂₃ χ₁₃₄ χ₂₃₄ χ₁₂₄) : Prop :=
  ∀ ⦃A : 𝒯.Hom a b⦄ ⦃B : 𝒯.Hom b c⦄ ⦃C : 𝒯.Hom c d⦄ ⦃D : 𝒯.Hom d e⦄ (x : A ⟶ f₀₁) (y : B ⟶ f₁₂)
    (z : C ⟶ f₂₃) (w : D ⟶ f₃₄), PentagonAt ω₀₁₂₃ ω₀₁₂₄ ω₀₁₃₄ ω₀₂₃₄ ω₁₂₃₄ x y z w

section Units

variable {i : 𝒯.Hom a a} {j : 𝒯.Hom b b} {k : 𝒯.Hom c c} {ι₀ : idObj 𝒯.id a ⟶ i}
  {ι₁ : idObj 𝒯.id b ⟶ j} {ι₂ : idObj 𝒯.id c ⟶ k} {χ₀₀₁ : compObj 𝒯.comp i f₀₁ ⟶ f₀₁}
  {χ₀₀₂ : compObj 𝒯.comp i f₀₂ ⟶ f₀₂} {χ₀₁₁ : compObj 𝒯.comp f₀₁ j ⟶ f₀₁}
  {χ₁₁₂ : compObj 𝒯.comp j f₁₂ ⟶ f₁₂} {χ₁₂₂ : compObj 𝒯.comp f₁₂ k ⟶ f₁₂}
  {χ₀₂₂ : compObj 𝒯.comp f₀₂ k ⟶ f₀₂}

/-- The middle unit cell at given ends lies over given cells. -/
def MiddleAt (ω₀₁₁₂ : AssocCell χ₀₁₁ χ₀₁₂ χ₁₁₂ χ₀₁₂) (γ₁₂ : LeftCell ι₁ χ₁₁₂)
    (δ₀₁ : RightCell ι₁ χ₀₁₁) {A : 𝒯.Hom a b} {B : 𝒯.Hom b c} (x : A ⟶ f₀₁) (y : B ⟶ f₁₂) : Prop :=
  TriangleComm
    (compTri (assocTri 𝒯.associator ω₀₁₁₂ x ι₁ y)
      (tensorTri χ₀₁₂ (λ_ x) (leftTri 𝒯.leftUnitor γ₁₂ y)))
    (tensorTri χ₀₁₂ (rightTri 𝒯.rightUnitor δ₀₁ x) (λ_ y)) (𝒯.middleUnit A B).hom

/-- The middle unit cells lie over given cells. -/
def MiddleOver (ω₀₁₁₂ : AssocCell χ₀₁₁ χ₀₁₂ χ₁₁₂ χ₀₁₂) (γ₁₂ : LeftCell ι₁ χ₁₁₂)
    (δ₀₁ : RightCell ι₁ χ₀₁₁) : Prop :=
  ∀ ⦃A : 𝒯.Hom a b⦄ ⦃B : 𝒯.Hom b c⦄ (x : A ⟶ f₀₁) (y : B ⟶ f₁₂), MiddleAt ω₀₁₁₂ γ₁₂ δ₀₁ x y

/-- The left unit cell at given ends lies over given cells. -/
def LeftAt (ω₀₀₁₂ : AssocCell χ₀₀₁ χ₀₁₂ χ₀₁₂ χ₀₀₂) (γ₀₁ : LeftCell ι₀ χ₀₀₁)
    (γ₀₂ : LeftCell ι₀ χ₀₀₂) {A : 𝒯.Hom a b} {B : 𝒯.Hom b c} (x : A ⟶ f₀₁) (y : B ⟶ f₁₂) : Prop :=
  TriangleComm
    (compTri (assocTri 𝒯.associator ω₀₀₁₂ ι₀ x y)
      (leftTri 𝒯.leftUnitor γ₀₂ (compHom 𝒯.comp x y ≫ χ₀₁₂)))
    (tensorTri χ₀₁₂ (leftTri 𝒯.leftUnitor γ₀₁ x) (λ_ y)) (𝒯.leftUnit A B).hom

/-- The left unit cells lie over given cells. -/
def LeftOver (ω₀₀₁₂ : AssocCell χ₀₀₁ χ₀₁₂ χ₀₁₂ χ₀₀₂) (γ₀₁ : LeftCell ι₀ χ₀₀₁)
    (γ₀₂ : LeftCell ι₀ χ₀₀₂) : Prop :=
  ∀ ⦃A : 𝒯.Hom a b⦄ ⦃B : 𝒯.Hom b c⦄ (x : A ⟶ f₀₁) (y : B ⟶ f₁₂), LeftAt ω₀₀₁₂ γ₀₁ γ₀₂ x y

/-- The right unit cell at given ends lies over given cells. -/
def RightAt (ω₀₁₂₂ : AssocCell χ₀₁₂ χ₀₂₂ χ₁₂₂ χ₀₁₂) (δ₁₂ : RightCell ι₂ χ₁₂₂)
    (δ₀₂ : RightCell ι₂ χ₀₂₂) {A : 𝒯.Hom a b} {B : 𝒯.Hom b c} (x : A ⟶ f₀₁) (y : B ⟶ f₁₂) : Prop :=
  TriangleComm
    (compTri (assocTri 𝒯.associator ω₀₁₂₂ x y ι₂)
      (tensorTri χ₀₁₂ (λ_ x) (rightTri 𝒯.rightUnitor δ₁₂ y)))
    (rightTri 𝒯.rightUnitor δ₀₂ (compHom 𝒯.comp x y ≫ χ₀₁₂)) (𝒯.rightUnit A B).hom

/-- The right unit cells lie over given cells. -/
def RightOver (ω₀₁₂₂ : AssocCell χ₀₁₂ χ₀₂₂ χ₁₂₂ χ₀₁₂) (δ₁₂ : RightCell ι₂ χ₁₂₂)
    (δ₀₂ : RightCell ι₂ χ₀₂₂) : Prop :=
  ∀ ⦃A : 𝒯.Hom a b⦄ ⦃B : 𝒯.Hom b c⦄ (x : A ⟶ f₀₁) (y : B ⟶ f₁₂), RightAt ω₀₁₂₂ δ₁₂ δ₀₂ x y

end Units

end RefinedNotions.SegalForm
