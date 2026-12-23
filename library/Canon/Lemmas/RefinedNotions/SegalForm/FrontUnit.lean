/-
Strings of arrows with an identity in front.
-/
import Canon.Lemmas.Checks.MonoidalBicategory.UnitRedundancy
import Canon.Lemmas.RefinedNotions.SegalForm.OverCells
import Canon.Lemmas.StatementNotions.Tricategory.Indiscrete

/-!
# Strings of arrows with an identity in front

A string of arrows in a tricategory is given with an identity in front.  The comparisons of its
composites with the associator can be chosen so that the left unit cells of the tricategory lie over
them.  In a monoidal bicategory the pentagonator then lies over them too: this is the unit equation
with the unit object in the first place.

* `RefinedNotions.SegalForm.exists_leftOver`: the choice of the comparisons.
* `RefinedNotions.SegalForm.PentagonOver.of_left`: the pentagonator.
-/

universe w v u u₀

open CategoryTheory AlgebraicTricategory
open Bicategory hiding idNat pasteNat
open StatementNotions StatementNotions.Trifunctor StatementNotions.SegalTricategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace RefinedNotions.SegalForm

variable {𝒯 : AlgebraicTricategory.{w, v, u, u₀}} {a b c d e : 𝒯.Obj}
  {f₀₁ : 𝒯.Hom a b} {f₁₂ : 𝒯.Hom b c} {f₂₃ : 𝒯.Hom c d} {f₀₂ : 𝒯.Hom a c}
  {f₁₃ : 𝒯.Hom b d} {f₀₃ : 𝒯.Hom a d}
  {χ₀₁₂ : compObj 𝒯.comp f₀₁ f₁₂ ⟶ f₀₂} {χ₀₁₃ : compObj 𝒯.comp f₀₁ f₁₃ ⟶ f₀₃}
  {χ₀₂₃ : compObj 𝒯.comp f₀₂ f₂₃ ⟶ f₀₃} {χ₁₂₃ : compObj 𝒯.comp f₁₂ f₂₃ ⟶ f₁₃}

/-- The unit equation with the identity in the first place. -/
def LeftPrism (𝒯 : AlgebraicTricategory.{w, v, u, u₀}) : Prop :=
  ∀ {a b c d : 𝒯.Obj} (A : 𝒯.Hom a b) (B : 𝒯.Hom b c) (C : 𝒯.Hom c d),
    (compTensorator 𝒯.comp (assocApp 𝒯.associator (idObj 𝒯.id a) A B)
            (lApp 𝒯.leftUnitor (compObj 𝒯.comp A B)) (𝟙 C) (𝟙 C) ≪≫
          compHomIso 𝒯.comp (𝒯.leftUnit A B) (λ_ (𝟙 C))).inv ▷ assocApp 𝒯.associator A B C ⊗≫
      compHom 𝒯.comp (assocApp 𝒯.associator (idObj 𝒯.id a) A B) (𝟙 C) ◁
        (𝒯.leftUnit (compObj 𝒯.comp A B) C).inv ▷ assocApp 𝒯.associator A B C ⊗≫
      (compHom 𝒯.comp (assocApp 𝒯.associator (idObj 𝒯.id a) A B) (𝟙 C) ≫
          assocApp 𝒯.associator (idObj 𝒯.id a) (compObj 𝒯.comp A B) C) ◁
        ((lNat 𝒯.leftUnitor (assocApp 𝒯.associator A B C)).inv ≫
          (compHomIso 𝒯.comp ((𝒯.id a).mapId pt)
            (Iso.refl (assocApp 𝒯.associator A B C))).hom ▷ lApp 𝒯.leftUnitor _) ⊗≫
      𝟙 (compHom 𝒯.comp (assocApp 𝒯.associator (idObj 𝒯.id a) A B) (𝟙 C) ≫
        assocApp 𝒯.associator (idObj 𝒯.id a) (compObj 𝒯.comp A B) C ≫
        compHom 𝒯.comp (𝟙 (idObj 𝒯.id a)) (assocApp 𝒯.associator A B C) ≫
        lApp 𝒯.leftUnitor _) =
    (assocNat 𝒯.associator (lApp 𝒯.leftUnitor A) (𝟙 B) (𝟙 C)).hom ⊗≫
      assocApp 𝒯.associator (compObj 𝒯.comp (idObj 𝒯.id a) A) B C ◁
        ((compHomIso 𝒯.comp (Iso.refl (lApp 𝒯.leftUnitor A)) (compIdIso 𝒯.comp B C)).hom ≫
          (𝒯.leftUnit A (compObj 𝒯.comp B C)).inv) ⊗≫
      (𝒯.pentagonator (idObj 𝒯.id a) A B C).inv ▷ lApp 𝒯.leftUnitor _ ⊗≫ 𝟙 _

/-- The unit equation with the identity in the first place holds in a monoidal bicategory. -/
theorem leftPrism_indiscrete (ι : Type u₀) {M : Type u} [Bicategory.{w, v} M]
    (C : MonoidalBicategory M) : LeftPrism (indiscreteTricategory ι C) := by
  intro a b c d X Y Z
  have h := Checks.MonoidalBicategory.unitPrism₁ C.associahedron C.unitPrism₂ X Y Z
  have e : (lNat (indiscreteTricategory ι C).leftUnitor
        (assocApp (indiscreteTricategory ι C).associator X Y Z)).inv ≫
      (compHomIso (indiscreteTricategory ι C).comp (((indiscreteTricategory ι C).id a).mapId pt)
        (Iso.refl (assocApp (indiscreteTricategory ι C).associator X Y Z))).hom ▷
        lApp (indiscreteTricategory ι C).leftUnitor _ =
      (C.tensorUnit.lNat (C.assocApp X Y Z)).inv := by
    change (C.tensorUnit.lNat (C.assocApp X Y Z)).inv ≫ C.tensor.map₂ (𝟙 _) ▷ _ = _
    rw [PrelaxFunctor.map₂_id, id_whiskerRight]
    exact Category.comp_id _
  rw [e]
  exact h

/-- If the last part of a composite and the composite lie over an object, so does the rest. -/
theorem triangleComm_of_eq_right {B : Type*} [Bicategory B] {a b z : B} {x : a ⟶ z} {y : b ⟶ z}
    {u u' u'' : a ⟶ b} {n : u ≫ y ≅ x} {n' : u' ≫ y ≅ x} {n'' : u'' ≫ y ≅ x} {t : u ⟶ u'}
    {t' : u' ⟶ u''} {r : u ⟶ u''} (e : r = t ≫ t') (h : TriangleComm n' n'' t')
    (h' : TriangleComm n n'' r) : TriangleComm n n' t := by
  unfold TriangleComm at *
  rw [← h, ← h', e, comp_whiskerRight, Category.assoc]

section Units

variable {i : 𝒯.Hom a a} {ι₀ : idObj 𝒯.id a ⟶ i}
  {χ₀₀₁ : compObj 𝒯.comp i f₀₁ ⟶ f₀₁}
  {χ₀₀₂ : compObj 𝒯.comp i f₀₂ ⟶ f₀₂} {χ₀₀₃ : compObj 𝒯.comp i f₀₃ ⟶ f₀₃}

/-- The associativity cell with an identity in front is determined by the left unit cell. -/
theorem exists_leftOver (hι : Bicategory.IsEquivalence ι₀) (χ₀₁₂ : compObj 𝒯.comp f₀₁ f₁₂ ⟶ f₀₂)
    (γ₀₁ : LeftCell ι₀ χ₀₀₁) (γ₀₂ : LeftCell ι₀ χ₀₀₂) :
    ∃ ω₀₀₁₂ : AssocCell χ₀₀₁ χ₀₁₂ χ₀₁₂ χ₀₀₂, LeftOver ω₀₀₁₂ γ₀₁ γ₀₂ := by
  let M := leftTri 𝒯.leftUnitor γ₀₂ (compHom 𝒯.comp (𝟙 f₀₁) (𝟙 f₁₂) ≫ χ₀₁₂)
  obtain ⟨ω, hω⟩ := exists_assocTri_eq (χ₀₁₂ := χ₀₀₁) (χ₀₂₃ := χ₀₁₂) (χ₁₂₃ := χ₀₁₂) (χ₀₁₃ := χ₀₀₂)
    hι (.id f₀₁) (.id f₁₂) ((whiskerLeftIso _ M).symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (𝒯.leftUnit f₀₁ f₁₂) _ ≪≫
        tensorTri χ₀₁₂ (leftTri 𝒯.leftUnitor γ₀₁ (𝟙 f₀₁)) (λ_ (𝟙 f₁₂)))
  refine ⟨ω, LeftAt.over (x' := 𝟙 f₀₁) (y' := 𝟙 f₁₂) ?_ (.id _) (.id _)⟩
  unfold LeftAt TriangleComm
  rw [hω]
  simp [compTri, M]

/-- The pentagonator lies over cells with an identity in front. -/
theorem LeftPrism.pentagonOver (h𝒯 : LeftPrism 𝒯) (hι : Bicategory.IsEquivalence ι₀)
    {γ₀₁ : LeftCell ι₀ χ₀₀₁}
    {γ₀₂ : LeftCell ι₀ χ₀₀₂} {γ₀₃ : LeftCell ι₀ χ₀₀₃}
    {ω₀₀₁₂ : AssocCell χ₀₀₁ χ₀₁₂ χ₀₁₂ χ₀₀₂} {ω₀₀₁₃ : AssocCell χ₀₀₁ χ₀₁₃ χ₀₁₃ χ₀₀₃}
    {ω₀₀₂₃ : AssocCell χ₀₀₂ χ₀₂₃ χ₀₂₃ χ₀₀₃} (ω₀₁₂₃ : AssocCell χ₀₁₂ χ₀₂₃ χ₁₂₃ χ₀₁₃)
    (h₁₂ : LeftOver ω₀₀₁₂ γ₀₁ γ₀₂) (h₁₃ : LeftOver ω₀₀₁₃ γ₀₁ γ₀₃)
    (h₂₃ : LeftOver ω₀₀₂₃ γ₀₂ γ₀₃) : PentagonOver ω₀₀₁₂ ω₀₀₁₃ ω₀₀₂₃ ω₀₁₂₃ ω₀₁₂₃ := by
  have hK := h𝒯 f₀₁ f₁₂ f₂₃
  simp only [bicategoricalComp, ← Category.assoc, Category.comp_id] at hK
  unfold LeftOver LeftAt at h₁₂ h₁₃ h₂₃
  have hu : TriangleComm (unitTri ι₀) (λ_ ι₀) ((𝒯.id a).mapId pt).hom := by
    simp [TriangleComm, unitTri]
  refine PentagonAt.over (x' := ι₀) (y' := 𝟙 f₀₁) (z' := 𝟙 f₁₂) (w' := 𝟙 f₂₃) ?_ hι (.id _) (.id _)
    (.id _)
  refine TriangleComm.inv (t := (𝒯.pentagonator (idObj 𝒯.id a) f₀₁ f₁₂ f₂₃).symm)
    (triangleComm_of_whiskerRight (leftTri 𝒯.leftUnitor γ₀₃ (compHom 𝒯.comp (𝟙 f₀₁)
        (compHom 𝒯.comp (𝟙 f₁₂) (𝟙 f₂₃) ≫ χ₁₂₃) ≫ χ₀₁₃))
      (triangleComm_of_eq rfl (n := compTri (tensorTri χ₀₂₃ (tensorTri χ₀₁₂
          (leftTri 𝒯.leftUnitor γ₀₁ (𝟙 f₀₁)) (λ_ (𝟙 f₁₂))) (λ_ (𝟙 f₂₃)))
          (assocTri 𝒯.associator ω₀₁₂₃ (𝟙 f₀₁) (𝟙 f₁₂) (𝟙 f₂₃)))
        (triangleComm_of_over _ _)
        (triangleComm_of_eq_right hK (n'' := compTri
            (tensorTri χ₀₂₃ (assocTri 𝒯.associator ω₀₀₁₂ ι₀ (𝟙 f₀₁) (𝟙 f₁₂)) (λ_ (𝟙 f₂₃)))
            (compTri (assocTri 𝒯.associator ω₀₀₂₃ ι₀ (compHom 𝒯.comp (𝟙 f₀₁) (𝟙 f₁₂) ≫ χ₀₁₂)
              (𝟙 f₂₃)) (compTri (tensorTri χ₀₀₃ (λ_ ι₀)
                (assocTri 𝒯.associator ω₀₁₂₃ (𝟙 f₀₁) (𝟙 f₁₂) (𝟙 f₂₃)))
              (leftTri 𝒯.leftUnitor γ₀₃ (compHom 𝒯.comp (𝟙 f₀₁)
                (compHom 𝒯.comp (𝟙 f₁₂) (𝟙 f₂₃) ≫ χ₁₂₃) ≫ χ₀₁₃)))))
          (triangleComm_of_over _ _) (triangleComm_of_over _ _))))

end Units

section Monoidal

variable {ι : Type u₀} {M : Type u} [Bicategory.{w, v} M] {K : MonoidalBicategory M}
  {a b c d : (indiscreteTricategory ι K).Obj}
  {f₀₁ : (indiscreteTricategory ι K).Hom a b} {f₁₂ : (indiscreteTricategory ι K).Hom b c}
  {f₂₃ : (indiscreteTricategory ι K).Hom c d} {f₀₂ : (indiscreteTricategory ι K).Hom a c}
  {f₁₃ : (indiscreteTricategory ι K).Hom b d} {f₀₃ : (indiscreteTricategory ι K).Hom a d}
  {χ₀₁₂ : compObj (indiscreteTricategory ι K).comp f₀₁ f₁₂ ⟶ f₀₂}
  {χ₀₁₃ : compObj (indiscreteTricategory ι K).comp f₀₁ f₁₃ ⟶ f₀₃}
  {χ₀₂₃ : compObj (indiscreteTricategory ι K).comp f₀₂ f₂₃ ⟶ f₀₃}
  {χ₁₂₃ : compObj (indiscreteTricategory ι K).comp f₁₂ f₂₃ ⟶ f₁₃}
  {i : (indiscreteTricategory ι K).Hom a a} {ι₀ : idObj (indiscreteTricategory ι K).id a ⟶ i}
  {χ₀₀₁ : compObj (indiscreteTricategory ι K).comp i f₀₁ ⟶ f₀₁}
  {χ₀₀₂ : compObj (indiscreteTricategory ι K).comp i f₀₂ ⟶ f₀₂}
  {χ₀₀₃ : compObj (indiscreteTricategory ι K).comp i f₀₃ ⟶ f₀₃}

/-- In a monoidal bicategory the pentagonator lies over cells with an identity in front. -/
theorem PentagonOver.of_left (hι : Bicategory.IsEquivalence ι₀) {γ₀₁ : LeftCell ι₀ χ₀₀₁}
    {γ₀₂ : LeftCell ι₀ χ₀₀₂} {γ₀₃ : LeftCell ι₀ χ₀₀₃}
    {ω₀₀₁₂ : AssocCell χ₀₀₁ χ₀₁₂ χ₀₁₂ χ₀₀₂} {ω₀₀₁₃ : AssocCell χ₀₀₁ χ₀₁₃ χ₀₁₃ χ₀₀₃}
    {ω₀₀₂₃ : AssocCell χ₀₀₂ χ₀₂₃ χ₀₂₃ χ₀₀₃} (ω₀₁₂₃ : AssocCell χ₀₁₂ χ₀₂₃ χ₁₂₃ χ₀₁₃)
    (h₁₂ : LeftOver ω₀₀₁₂ γ₀₁ γ₀₂) (h₁₃ : LeftOver ω₀₀₁₃ γ₀₁ γ₀₃)
    (h₂₃ : LeftOver ω₀₀₂₃ γ₀₂ γ₀₃) : PentagonOver ω₀₀₁₂ ω₀₀₁₃ ω₀₀₂₃ ω₀₁₂₃ ω₀₁₂₃ :=
  LeftPrism.pentagonOver (leftPrism_indiscrete ι K) hι ω₀₁₂₃ h₁₂ h₁₃ h₂₃

end Monoidal

end RefinedNotions.SegalForm
