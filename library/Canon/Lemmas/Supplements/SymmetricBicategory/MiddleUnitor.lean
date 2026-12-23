/-
The 2-unitors of a monoidal bicategory are determined by the middle one.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Defs.MonoidalBicategory

/-!
# The 2-unitors are determined by the middle one

A monoidal bicategory has three 2-unitors `λ`, `μ` and `ρ`.  The law (SM2.i) gives `I ⊗ λ` in terms
of `μ` and the pentagonator, and the law (SM2.ii) gives `ρ ⊗ I`.  Since the unit `I` can be
cancelled, `λ` and `ρ` are determined by `μ` (`twoUnitors_eq`).

* `Supplements.SymmetricBicategory.whiskerLeft_cancel`,
  `Supplements.SymmetricBicategory.whiskerRight_cancel`: 1-cells that can be cancelled.
* `Supplements.SymmetricBicategory.tensorHomIso_left_cancel`,
  `Supplements.SymmetricBicategory.tensorHomIso_right_cancel`: the unit can be cancelled.
* `Supplements.SymmetricBicategory.twoUnitors_eq`: 2-unitors with the same middle part that
  satisfy the unit laws are equal.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace Supplements.SymmetricBicategory

section Cancel

variable {B : Type*} [Bicategory B] {a b c : B}

/-- A 1-cell with a section up to isomorphism can be cancelled in front of 2-cells. -/
theorem whiskerLeft_cancel {f : a ⟶ b} {g : b ⟶ a} (ε : g ≫ f ≅ 𝟙 b) {x y : b ⟶ c} {θ θ' : x ⟶ y}
    (h : f ◁ θ = f ◁ θ') : θ = θ' :=
  have : (precomp c f).Faithful := Functor.Faithful.of_comp_iso (G := precomp c g) (H := 𝟭 _)
    ((associatorNatIsoRight g f c).symm ≪≫ (precomposing b b c).mapIso ε ≪≫ leftUnitorNatIso b c)
  (precomp c f).map_injective h

/-- A 1-cell with a retraction up to isomorphism can be cancelled behind 2-cells. -/
theorem whiskerRight_cancel {f : b ⟶ c} {g : c ⟶ b} (η : f ≫ g ≅ 𝟙 b) {x y : a ⟶ b} {θ θ' : x ⟶ y}
    (h : θ ▷ f = θ' ▷ f) : θ = θ' :=
  have : (postcomp a f).Faithful := Functor.Faithful.of_comp_iso (G := postcomp a g) (H := 𝟭 _)
    (associatorNatIsoLeft a f g ≪≫ (postcomposing a b b).mapIso η ≪≫ rightUnitorNatIso a b)
  (postcomp a f).map_injective h

/-- An isomorphism of transformations at an object. -/
def isoApp {C : Type*} [Bicategory C] {F G : B ⥤ᵖ C} {η θ : F ⟶ G} (i : η ≅ θ) (a : B) :
    η.app a ≅ θ.app a where
  hom := i.hom.as.app a
  inv := i.inv.as.app a
  hom_inv_id := congrArg (fun m => m.as.app a) i.hom_inv_id
  inv_hom_id := congrArg (fun m => m.as.app a) i.inv_hom_id

end Cancel

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} {U : TensorUnit S}

/-- Tensoring with the unit on the left is injective on invertible 2-cells. -/
theorem tensorHomIso_left_cancel {p : U.unit ⟶ U.unit} (i : p ≅ 𝟙 U.unit) {a b : M} {x y : a ⟶ b}
    {θ θ' : x ≅ y} (h : S.tensorHomIso i θ = S.tensorHomIso i θ') : θ = θ' := by
  have e (ζ : x ≅ y) : S.tensor.map₂ (f := 𝟙 _ ×ₘ x) (g := 𝟙 _ ×ₘ y) (𝟙 (𝟙 U.unit) ×ₘ ζ.hom) =
      S.tensor.map₂ (f := 𝟙 _ ×ₘ x) (g := p ×ₘ x) (i.inv ×ₘ 𝟙 x) ≫ (S.tensorHomIso i ζ).hom :=
    (congrArg _ (Prod.ext i.inv_hom_id.symm (Category.id_comp _).symm)).trans
      (S.tensor.map₂_comp _ _)
  have n (ζ : x ≅ y) := U.leftUnitor.hom.naturality_naturality ζ.hom
  refine Iso.ext (whiskerLeft_cancel (isoApp U.leftUnitor.counit a)
    ((cancel_epi (U.leftUnitor.hom.naturality x).hom).1 ?_))
  refine (n θ).symm.trans (Eq.trans ?_ (n θ'))
  exact congrArg (· ▷ U.leftUnitor.hom.app b ≫ (U.leftUnitor.hom.naturality y).hom)
    ((e θ).trans ((congrArg (fun z => _ ≫ Iso.hom z) h).trans (e θ').symm))

/-- Tensoring with the unit on the right is injective on invertible 2-cells. -/
theorem tensorHomIso_right_cancel {p : U.unit ⟶ U.unit} (i : p ≅ 𝟙 U.unit) {a b : M} {x y : a ⟶ b}
    {θ θ' : x ≅ y} (h : S.tensorHomIso θ i = S.tensorHomIso θ' i) : θ = θ' := by
  have e (ζ : x ≅ y) : S.tensor.map₂ (f := x ×ₘ 𝟙 _) (g := y ×ₘ 𝟙 _) (ζ.hom ×ₘ 𝟙 (𝟙 U.unit)) =
      S.tensor.map₂ (f := x ×ₘ 𝟙 _) (g := x ×ₘ p) (𝟙 x ×ₘ i.inv) ≫ (S.tensorHomIso ζ i).hom :=
    (congrArg _ (Prod.ext (Category.id_comp _).symm i.inv_hom_id.symm)).trans
      (S.tensor.map₂_comp _ _)
  have n (ζ : x ≅ y) := U.rightUnitor.hom.naturality_naturality ζ.hom
  refine Iso.ext (whiskerLeft_cancel (isoApp U.rightUnitor.counit a)
    ((cancel_epi (U.rightUnitor.hom.naturality x).hom).1 ?_))
  refine (n θ).symm.trans (Eq.trans ?_ (n θ'))
  exact congrArg (· ▷ U.rightUnitor.hom.app b ≫ (U.rightUnitor.hom.naturality y).hom)
    ((e θ).trans ((congrArg (fun z => _ ≫ Iso.hom z) h).trans (e θ').symm))

/-- The 2-unitors `λ` and `ρ` of a monoidal bicategory are determined by `μ`: two 2-unitors of the
same unit with the same middle part, which both satisfy the unit laws with the pentagonator `π`, are
equal. -/
theorem twoUnitors_eq {π : Pentagonator S} {ν ν' : TwoUnitors U} (h₂ : ν.UnitPrism₂ π)
    (h₃ : ν.UnitPrism₃ π) (h₂' : ν'.UnitPrism₂ π) (h₃' : ν'.UnitPrism₃ π)
    (h : ν.middleApp = ν'.middleApp) : ν = ν' := by
  have hl (C D : M) : ν.leftApp C D = ν'.leftApp C D := by
    have e := h₂' U.unit C D
    rw [← h, ← h₂ U.unit C D] at e
    simp only [bicategoricalComp, cancel_mono, comp_whiskerLeft, cancel_epi] at e
    have e₁ := whiskerLeft_cancel (isoApp S.associator.counit _) (whiskerLeft_cancel
      (tensorator S.tensor (S.associator.inv.app ((U.unit, U.unit), C)) _ (𝟙 D) (𝟙 D) ≪≫
        S.tensorHomIso (isoApp S.associator.counit _) (λ_ (𝟙 D)) ≪≫ S.tensorIdIso _ D) e)
    exact (tensorHomIso_left_cancel (λ_ _)
      (Iso.symm_bijective.injective (Iso.ext ((cancel_mono _).1 e₁)))).symm
  have hr (A B : M) : ν.rightApp A B = ν'.rightApp A B := by
    have e := h₃' A B U.unit
    rw [← h, h₃ A B U.unit] at e
    simp only [bicategoricalComp, cancel_mono, cancel_epi] at e
    have e₁ := whiskerRight_cancel (isoApp S.associator.unit.symm ((A, B), U.unit)) e
    exact tensorHomIso_right_cancel (λ_ _) (Iso.ext ((cancel_epi _).1 e₁))
  obtain ⟨l, _, m, _, r, _⟩ := ν
  obtain ⟨l', _, m', _, r', _⟩ := ν'
  obtain rfl : l = l' := funext₂ fun A B => congrArg Iso.symm (hl A B)
  obtain rfl : m = m' := funext₂ fun A B => congrArg Iso.symm (congrFun₂ h A B)
  obtain rfl : r = r' := funext₂ fun A B => congrArg Iso.symm (hr A B)
  rfl

end Supplements.SymmetricBicategory
