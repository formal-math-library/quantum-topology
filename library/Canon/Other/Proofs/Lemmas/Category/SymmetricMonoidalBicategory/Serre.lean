import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory
import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Serre
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Mate
import Canon.Other.Proofs.Lemmas.Category.TensorSquare

/-!
# Functoriality of the Serre square

The square of the Serre automorphism respects identities, composites and 2-cells of lifts.
-/

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData

universe w v u

/-- Mates respect 2-cells between the vertical sides. -/
theorem mateEquiv_whisker {B : Type u} [Bicategory.{w, v} B] {a b c d : B} {l₁ : a ⟶ b}
    {r₁ : b ⟶ a} {l₂ : c ⟶ d} {r₂ : d ⟶ c} (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) {g g' : a ⟶ c}
    {h h' : b ⟶ d} (η : g' ⟶ g) (α : g ≫ l₂ ⟶ l₁ ≫ h) (θ : h ⟶ h') :
    mateEquiv adj₁ adj₂ (η ▷ l₂ ≫ α ≫ l₁ ◁ θ) =
      r₁ ◁ η ≫ mateEquiv adj₁ adj₂ α ≫ θ ▷ r₂ := by
  rw [mateEquiv_apply', mateEquiv_apply']
  calc _ = 𝟙 _ ⊗≫ r₁ ◁ (g' ◁ adj₂.unit ≫ η ▷ (l₂ ≫ r₂)) ⊗≫ r₁ ◁ α ▷ r₂ ⊗≫
        ((r₁ ≫ l₁) ◁ θ ≫ adj₁.counit ▷ h') ▷ r₂ ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [whisker_exchange, whisker_exchange]; bicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {X Y Z : B}

open SymmetricMonoidalBicategory (isTransformation)
open BicatSquare

namespace SerreData.EvalLift

/-- The lift of an identity. -/
def id (d : SerreData X) : EvalLift (𝟙 X) d d where
  dualMap := 𝟙 d.dual
  evSquare := changeSides (tensorId X d.dual).symm (Iso.refl _) (idSides d.ev)
  evRightSquare := changeSides (Iso.refl _) (tensorId X d.dual).symm (idSides d.evRight)
  isMate := by
    have h : mateEquiv d.adj d.adj (idSides d.ev).hom = (idSides d.evRight).inv := by
      rw [mateEquiv_apply']
      calc _ = 𝟙 _ ⊗≫ rightZigzag d.adj.unit d.adj.counit ⊗≫ 𝟙 _ := by dsimp; bicategory
        _ = _ := by rw [d.adj.right_triangle]; dsimp; bicategory
    have h' := mateEquiv_whisker d.adj d.adj (tensorId X d.dual).hom (idSides d.ev).hom (𝟙 _)
    simp only [Bicategory.whiskerLeft_id, id_whiskerRight, Category.comp_id, h] at h'
    simp only [changeSides, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.trans_inv,
      whiskerRightIso_inv, whiskerLeftIso_inv, Iso.symm_symm_eq, Iso.refl_hom, Iso.refl_symm,
      Iso.refl_inv, Iso.symm_inv, Bicategory.whiskerLeft_id, id_whiskerRight, Category.comp_id]
    exact h'.symm

/-- The composite of two lifts. -/
def comp {f : X ⟶ Y} {g : Y ⟶ Z} {d : SerreData X} {d' : SerreData Y} {d'' : SerreData Z}
    (l : EvalLift f d d') (l' : EvalLift g d' d'') : EvalLift (f ≫ g) d d'' where
  dualMap := l.dualMap ≫ l'.dualMap
  evSquare := changeSides (tensorComp f l.dualMap g l'.dualMap) (λ_ (𝟙 unit))
    (l.evSquare.comp l'.evSquare)
  evRightSquare := changeSides (λ_ (𝟙 unit)) (tensorComp f l.dualMap g l'.dualMap)
    (l.evRightSquare.comp l'.evRightSquare)
  isMate := by
    have h : mateEquiv d.adj d''.adj (l.evSquare.comp l'.evSquare).hom =
        (l.evRightSquare.comp l'.evRightSquare).inv := by
      refine Eq.trans ?_ (Eq.trans (mateEquiv_vcomp d.adj d'.adj d''.adj l.evSquare.hom
        l'.evSquare.hom) ?_)
      · rfl
      · rw [← l.isMate, ← l'.isMate]
        dsimp [BicatSquare.comp, rightAdjointSquare.vcomp, whiskerLeftIso, whiskerRightIso]
        simp only [Category.assoc]
    have h' := mateEquiv_whisker d.adj d''.adj (tensorComp f l.dualMap g l'.dualMap).inv
      (l.evSquare.comp l'.evSquare).hom (λ_ (𝟙 unit)).hom
    rw [h] at h'
    simp only [changeSides, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom,
      Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Iso.symm_inv]
    exact (h'.trans (Category.assoc _ _ _).symm).symm

/-- A 2-cell of lifts compatible with the evaluation squares is compatible with the squares on the
right adjoints. -/
theorem evRightSquare_eq_changeSides {f f₁ : X ⟶ Y} {d : SerreData X} {d' : SerreData Y}
    (l : EvalLift f d d') {l₁ : EvalLift f₁ d d'} (η : f ≅ f₁) (θ : l.dualMap ≅ l₁.dualMap)
    (H : l₁.evSquare = changeSides (tensorIso η θ) (Iso.refl _) l.evSquare) :
    l₁.evRightSquare = changeSides (Iso.refl _) (tensorIso η θ) l.evRightSquare := by
  have h := mateEquiv_whisker d.adj d'.adj (tensorIso η θ).inv l.evSquare.hom (𝟙 (𝟙 unit))
  simp only [Bicategory.whiskerLeft_id, id_whiskerRight, Category.comp_id, ← l.isMate] at h
  have K : l₁.evSquare.hom = (tensorIso η θ).inv ▷ d'.ev ≫ l.evSquare.hom := by
    rw [H]; simp
  rw [← K, ← l₁.isMate] at h
  refine Iso.ext ?_
  rw [← cancel_epi l₁.evRightSquare.inv, Iso.inv_hom_id, h]
  simp only [changeSides, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_symm,
    Iso.refl_hom, id_whiskerRight, Category.id_comp, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Bicategory.whiskerLeft_comp, Iso.inv_hom_id, Bicategory.whiskerLeft_id]

end SerreData.EvalLift

/-- The inverse of a Serre square is the pasting it is made from. -/
theorem serreSquare_symm {f : X ⟶ Y} {d : SerreData X} {d' : SerreData Y}
    (l : SerreData.EvalLift f d d') : (serreSquare l).symm = serrePasting l :=
  rfl

namespace BicatSquare

/-- The Serre square of an identity lift has identity sides. -/
theorem serreSquare_id (d : SerreData X) :
    (serreSquare (SerreData.EvalLift.id d)).symm = idSides (serreAutomorphism d) := by
  have hid : ∀ a : B, BicatSquare.id (𝟙 a) =
      changeSides (Iso.refl _) (Iso.refl _) (idSides (𝟙 a)) :=
    fun a => by rw [changeSides_refl, id_id]
  have ha := isTransformation.associatorNat_id' (B := B) X X d.dual
  have h₁ := isTransformation.rightUnitorNat_id' (B := B) X
  simp only [serreSquare_symm]
  dsimp only [serrePasting, SerreData.EvalLift.id, associatorInvNat]
  rw [h₁, ha, isTransformation.braidingNat_id', hid X, hid d.dual]
  simp only [mate_changeSides, mate_idSides, tensor_changeSides, tensor_idSides,
    changeSides_changeSides]
  simp only [tensorIso_refl, Iso.trans_refl, Iso.trans_symm, tensorIso_symm,
    Iso.refl_symm]
  simp only [paste_changeSides, paste_idSides]
  exact changeSides_refl _

/-- The Serre square of a composite lift is the composite of the Serre squares. -/
theorem serreSquare_comp {f : X ⟶ Y} {g : Y ⟶ Z} {d : SerreData X} {d' : SerreData Y}
    {d'' : SerreData Z} (l : SerreData.EvalLift f d d') (l' : SerreData.EvalLift g d' d'') :
    (serreSquare (l.comp l')).symm = BicatSquare.comp (serreSquare l).symm (serreSquare l').symm :=
        by
  have hid : ∀ {a a' a'' : B} (p : a ⟶ a') (q : a' ⟶ a''), BicatSquare.id (p ≫ q) =
      changeSides (Iso.refl _) (Iso.refl _) ((BicatSquare.id p).comp (BicatSquare.id q)) :=
    fun p q => by rw [changeSides_refl, id_comp]
  have ha := isTransformation.associatorNat_comp' (B := B) f g f g l.dualMap l'.dualMap
  simp only [serreSquare_symm]
  dsimp only [serrePasting, SerreData.EvalLift.comp, associatorInvNat]
  rw [isTransformation.rightUnitorNat_comp', ha, isTransformation.braidingNat_comp',
    hid f g, hid l.dualMap l'.dualMap]
  simp only [mate_changeSides, mate_comp, tensor_changeSides, tensor_comp, changeSides_changeSides]
  simp only [paste_changeSides, comp_paste]
  exact changeSides_refl _

/-- Serre squares are natural in 2-cells of the lifts. -/
theorem serreSquare_natural {f f₁ : X ⟶ Y} {d : SerreData X} {d' : SerreData Y}
    {l : SerreData.EvalLift f d d'} {l₁ : SerreData.EvalLift f₁ d d'} (η : f ≅ f₁)
    (θ : l.dualMap ≅ l₁.dualMap)
    (H : l₁.evSquare = changeSides (tensorIso η θ) (Iso.refl _) l.evSquare) :
    (serreSquare l₁).symm = changeSides η η (serreSquare l).symm := by
  have HR := l.evRightSquare_eq_changeSides η θ H
  have hid : ∀ {a a' : B} {p q : a ⟶ a'} (ζ : p ≅ q),
      BicatSquare.id q = changeSides ζ ζ (BicatSquare.id p) := fun ζ =>
    eq_changeSides (by dsimp; bicategory)
  have ha : ∀ {a b c a' b' c' : B} {p p₁ : a ⟶ a'} {q q₁ : b ⟶ b'} {r r₁ : c ⟶ c'}
      (α : p ≅ p₁) (β : q ≅ q₁) (γ : r ≅ r₁), associatorNat p₁ q₁ r₁ =
        changeSides (tensorIso (tensorIso α β) γ) (tensorIso α (tensorIso β γ))
          (associatorNat p q r) :=
    fun α β γ => eq_changeSides ((isTransformation (B := B)).associatorNat_natural _ _ _)
  have hr : rightUnitorNat f₁ =
      changeSides η (tensorIso η (Iso.refl _)) (rightUnitorNat f) :=
    eq_changeSides ((isTransformation (B := B)).rightUnitorNat_natural η.hom)
  have hb : braidingNat f₁ f₁ = changeSides (tensorIso η η) (tensorIso η η) (braidingNat f f) :=
    eq_changeSides ((isTransformation (B := B)).braidingNat_natural η.hom η.hom)
  simp only [serreSquare_symm]
  dsimp only [serrePasting, associatorInvNat]
  rw [hr, hb, ha η η θ, hid η, hid θ, H, HR]
  simp only [mate_changeSides, tensor_changeSides, paste_changeSides]
  rfl

end BicatSquare

end Canon
