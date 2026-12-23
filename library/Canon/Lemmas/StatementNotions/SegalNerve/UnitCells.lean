/-
The unit cells of a tricategory over strings of two arrows.
-/
import Canon.Lemmas.StatementNotions.SegalNerve.Pentagon

/-!
# The unit cells of a tricategory over strings of two arrows

In a string of arrows with an identity, the left and middle unit cells of a tricategory determine
the comparison with the associator.

* `StatementNotions.SegalTricategory.LeftOver`, `StatementNotions.SegalTricategory.MiddleOver`: the unit
  cells lie over a string of two arrows.
* `StatementNotions.SegalTricategory.exists_leftOver`,
  `StatementNotions.SegalTricategory.exists_middleOver`: the comparison with the associator.
-/

universe w v u u₀

noncomputable section

open CategoryTheory AlgebraicTricategory StatementNotions.Trifunctor
open Bicategory hiding idNat pasteNat
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions.SegalTricategory

variable {𝒯 : AlgebraicTricategory.{w, v, u, u₀}} {v₀ v₁ v₂ : 𝒯.Obj} {f₀₁ : 𝒯.Hom v₀ v₁}
  {f₀₂ : 𝒯.Hom v₀ v₂} {f₁₂ : 𝒯.Hom v₁ v₂} {χ₀₁₂ : compObj 𝒯.comp f₀₁ f₁₂ ⟶ f₀₂}
  {A : 𝒯.Hom v₀ v₁} {B : 𝒯.Hom v₁ v₂} {x : A ⟶ f₀₁} {y : B ⟶ f₁₂}

section Left

variable {e₀ : 𝒯.Hom v₀ v₀} {ι₀ : idObj 𝒯.id v₀ ⟶ e₀} {χ₀₀₁ : compObj 𝒯.comp e₀ f₀₁ ⟶ f₀₁}
  {χ₀₀₂ : compObj 𝒯.comp e₀ f₀₂ ⟶ f₀₂}

/-- The left unit cells lie over a string of two arrows. -/
def LeftOver (ω₀₀₁₂ : AssocCell χ₀₀₁ χ₀₁₂ χ₀₁₂ χ₀₀₂) (γ₀₁ : LeftCell ι₀ χ₀₀₁)
    (γ₀₂ : LeftCell ι₀ χ₀₀₂) : Prop :=
  ∀ ⦃A : 𝒯.Hom v₀ v₁⦄ ⦃B : 𝒯.Hom v₁ v₂⦄ (x : A ⟶ f₀₁) (y : B ⟶ f₁₂), TriangleComm
    (compTri (assocTri 𝒯.associator ω₀₀₁₂ ι₀ x y)
      (leftTri 𝒯.leftUnitor γ₀₂ (compHom 𝒯.comp x y ≫ χ₀₁₂)))
    (tensorTri χ₀₁₂ (leftTri 𝒯.leftUnitor γ₀₁ x) (λ_ y)) (𝒯.leftUnit A B).hom

variable {ω₀₀₁₂ : AssocCell χ₀₀₁ χ₀₁₂ χ₀₁₂ χ₀₀₂} {γ₀₁ : LeftCell ι₀ χ₀₀₁} {γ₀₂ : LeftCell ι₀ χ₀₀₂}

/-- If the left unit cell lies over a string at arrows that are equivalent to those of the string,
then it does so at all arrows. -/
theorem LeftOver.of_isEquivalence (hx : Bicategory.IsEquivalence x)
    (hy : Bicategory.IsEquivalence y)
    (h : TriangleComm
      (compTri (assocTri 𝒯.associator ω₀₀₁₂ ι₀ x y)
        (leftTri 𝒯.leftUnitor γ₀₂ (compHom 𝒯.comp x y ≫ χ₀₁₂)))
      (tensorTri χ₀₁₂ (leftTri 𝒯.leftUnitor γ₀₁ x) (λ_ y)) (𝒯.leftUnit A B).hom) :
    LeftOver ω₀₀₁₂ γ₀₁ γ₀₂ := by
  intro A' B' x' y'
  obtain ⟨f, ⟨i⟩⟩ := exists_comp_iso_of_target hx x'
  obtain ⟨g, ⟨j⟩⟩ := exists_comp_iso_of_target hy y'
  have hR := congrArg (TriangleComm
    (compTri (tensorTri χ₀₁₂ (tensorTri χ₀₀₁ (unitTri ι₀) i) j)
      (compTri (assocTri 𝒯.associator ω₀₀₁₂ ι₀ x y)
        (leftTri 𝒯.leftUnitor γ₀₂ (compHom 𝒯.comp x y ≫ χ₀₁₂))))
    (compTri (tensorTri χ₀₁₂ (leftTri 𝒯.leftUnitor γ₀₁ x') (λ_ y')) (tensorTri χ₀₁₂ i j)))
    (𝒯.leftUnit_naturality f g)
  exact TriangleComm.elim (hR.mp (lies_over _ _ _)) (lies_over _ _ _) TriangleComm.of_whiskerRight

variable (χ₀₁₂ γ₀₁ γ₀₂) in
/-- The comparison with the associator at an identity in the first place. -/
theorem exists_leftOver (hι : Bicategory.IsEquivalence ι₀) :
    ∃ ω₀₀₁₂ : AssocCell χ₀₀₁ χ₀₁₂ χ₀₁₂ χ₀₀₂, LeftOver ω₀₀₁₂ γ₀₁ γ₀₂ := by
  have hid {a b : 𝒯.Obj} (f : 𝒯.Hom a b) := IsEquivalence.id f
  obtain ⟨N, hN⟩ := exists_compTri (𝒯.leftUnit f₀₁ f₁₂).symm
    (tensorTri χ₀₁₂ (leftTri 𝒯.leftUnitor γ₀₁ (𝟙 _)) (λ_ (𝟙 _)))
    (leftTri 𝒯.leftUnitor γ₀₂ (compHom 𝒯.comp (𝟙 _) (𝟙 _) ≫ χ₀₁₂))
  obtain ⟨ω, rfl⟩ := exists_assocTri hι (hid _) (hid _) N
  exact ⟨ω, LeftOver.of_isEquivalence (hid _) (hid _) hN.inv⟩

end Left

section Middle

variable {e₁ : 𝒯.Hom v₁ v₁} {ι₁ : idObj 𝒯.id v₁ ⟶ e₁} {χ₀₁₁ : compObj 𝒯.comp f₀₁ e₁ ⟶ f₀₁}
  {χ₁₁₂ : compObj 𝒯.comp e₁ f₁₂ ⟶ f₁₂}

/-- The middle unit cells lie over a string of two arrows. -/
def MiddleOver (ω₀₁₁₂ : AssocCell χ₀₁₁ χ₀₁₂ χ₁₁₂ χ₀₁₂) (γ₁₂ : LeftCell ι₁ χ₁₁₂)
    (δ₀₁ : RightCell ι₁ χ₀₁₁) : Prop :=
  ∀ ⦃A : 𝒯.Hom v₀ v₁⦄ ⦃B : 𝒯.Hom v₁ v₂⦄ (x : A ⟶ f₀₁) (y : B ⟶ f₁₂), TriangleComm
    (compTri (assocTri 𝒯.associator ω₀₁₁₂ x ι₁ y)
      (tensorTri χ₀₁₂ (λ_ x) (leftTri 𝒯.leftUnitor γ₁₂ y)))
    (tensorTri χ₀₁₂ (rightTri 𝒯.rightUnitor δ₀₁ x) (λ_ y)) (𝒯.middleUnit A B).hom

variable {ω₀₁₁₂ : AssocCell χ₀₁₁ χ₀₁₂ χ₁₁₂ χ₀₁₂} {γ₁₂ : LeftCell ι₁ χ₁₁₂} {δ₀₁ : RightCell ι₁ χ₀₁₁}

/-- If the middle unit cell lies over a string at arrows that are equivalent to those of the string,
then it does so at all arrows. -/
theorem MiddleOver.of_isEquivalence (hx : Bicategory.IsEquivalence x)
    (hy : Bicategory.IsEquivalence y)
    (h : TriangleComm
      (compTri (assocTri 𝒯.associator ω₀₁₁₂ x ι₁ y)
        (tensorTri χ₀₁₂ (λ_ x) (leftTri 𝒯.leftUnitor γ₁₂ y)))
      (tensorTri χ₀₁₂ (rightTri 𝒯.rightUnitor δ₀₁ x) (λ_ y)) (𝒯.middleUnit A B).hom) :
    MiddleOver ω₀₁₁₂ γ₁₂ δ₀₁ := by
  intro A' B' x' y'
  obtain ⟨f, ⟨i⟩⟩ := exists_comp_iso_of_target hx x'
  obtain ⟨g, ⟨j⟩⟩ := exists_comp_iso_of_target hy y'
  have hR := congrArg (TriangleComm
    (compTri (tensorTri χ₀₁₂ (tensorTri χ₀₁₁ i (unitTri ι₁)) j)
      (compTri (assocTri 𝒯.associator ω₀₁₁₂ x ι₁ y)
        (tensorTri χ₀₁₂ (λ_ x) (leftTri 𝒯.leftUnitor γ₁₂ y))))
    (compTri (tensorTri χ₀₁₂ (rightTri 𝒯.rightUnitor δ₀₁ x') (λ_ y')) (tensorTri χ₀₁₂ i j)))
    (𝒯.middleUnit_naturality f g)
  exact TriangleComm.elim (hR.mp (lies_over _ _ _)) (lies_over _ _ _) TriangleComm.of_whiskerRight

variable (χ₀₁₂ γ₁₂ δ₀₁) in
/-- The comparison with the associator at an identity in the second place. -/
theorem exists_middleOver (hι : Bicategory.IsEquivalence ι₁) :
    ∃ ω₀₁₁₂ : AssocCell χ₀₁₁ χ₀₁₂ χ₁₁₂ χ₀₁₂, MiddleOver ω₀₁₁₂ γ₁₂ δ₀₁ := by
  have hid {a b : 𝒯.Obj} (f : 𝒯.Hom a b) := IsEquivalence.id f
  obtain ⟨N, hN⟩ := exists_compTri (𝒯.middleUnit f₀₁ f₁₂).symm
    (tensorTri χ₀₁₂ (rightTri 𝒯.rightUnitor δ₀₁ (𝟙 _)) (λ_ (𝟙 _)))
    (tensorTri χ₀₁₂ (λ_ (𝟙 _)) (leftTri 𝒯.leftUnitor γ₁₂ (𝟙 _)))
  obtain ⟨ω, rfl⟩ := exists_assocTri (hid _) hι (hid _) N
  exact ⟨ω, MiddleOver.of_isEquivalence (hid _) (hid _) hN.inv⟩

end Middle

end StatementNotions.SegalTricategory
