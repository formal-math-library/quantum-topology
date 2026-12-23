import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Data
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Sliding a 1-morphism along endomorphisms trivialised by 2-cells

For 1-morphisms `u : a ⟶ a` and `v : b ⟶ b` isomorphic to identities, every `f : a ⟶ b` has a
square with sides `u`, `v` and `f`, `f`. These squares compose and paste to such squares.

## Main definitions

* `BicatSquare.slide p q f`: the square.
* `BicatSquare.joinTriv p p'`: the trivialisation of a composite.
-/

universe w v u

namespace Canon.BicatSquare

open CategoryTheory Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b c : B} {u u' : a ⟶ a} {v v' : b ⟶ b} {x : c ⟶ c}

attribute [local simp] whiskerLeftIso whiskerRightIso Iso.trans_hom

/-- The square on `f` with sides trivialised by `p` and `q`. -/
abbrev slide (p : u ≅ 𝟙 a) (q : v ≅ 𝟙 b) (f : a ⟶ b) : BicatSquare u v f f :=
  whiskerLeftIso f q ≪≫ BicatSquare.id f ≪≫ whiskerRightIso p.symm f

/-- The trivialisation of a composite of two trivialised endomorphisms. -/
abbrev joinTriv (p : u ≅ 𝟙 a) (p' : u' ≅ 𝟙 a) : u ≫ u' ≅ 𝟙 a :=
  whiskerRightIso p u' ≪≫ λ_ u' ≪≫ p'

/-- Along identities sliding is the identity square. -/
theorem slide_refl (f : a ⟶ b) :
    slide (Iso.refl (𝟙 a)) (Iso.refl (𝟙 b)) f = BicatSquare.id f := by
  ext; simp

/-- Slides are natural. -/
theorem slide_natural (p : u ≅ 𝟙 a) (q : v ≅ 𝟙 b) {f f' : a ⟶ b} (η : f ⟶ f') :
    η ▷ v ≫ (slide p q f').hom = (slide p q f).hom ≫ u ◁ η := by
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = (η ▷ v ≫ f' ◁ q.hom) ⊗≫ p.inv ▷ f' ⊗≫ 𝟙 _ := by bicategory
    _ = f ◁ q.hom ⊗≫ (𝟙 a ◁ η ≫ p.inv ▷ f') ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- A change of trivialisations changes the slide. -/
theorem slide_isCompatible (p : u ≅ 𝟙 a) (q : v ≅ 𝟙 b) (f : a ⟶ b) (p₁ : u' ≅ u) (q₁ : v' ≅ v) :
    IsCompatible (slide (p₁ ≪≫ p) (q₁ ≪≫ q) f) (slide p q f) p₁ q₁ := by
  dsimp [IsCompatible, whiskerLeftIso, whiskerRightIso]
  simp

/-- Slides compose. -/
theorem comp_slide (p : u ≅ 𝟙 a) (q : v ≅ 𝟙 b) (r : x ≅ 𝟙 c) (f : a ⟶ b) (g : b ⟶ c) :
    comp (slide p q f) (slide q r g) = slide p r (f ≫ g) := by
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = (f ≫ g) ◁ r.hom ⊗≫ f ◁ (q.inv ≫ q.hom) ▷ g ⊗≫ p.inv ▷ (f ≫ g) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- Slides paste. -/
theorem paste_slide (p : u ≅ 𝟙 a) (q : v ≅ 𝟙 b) (p' : u' ≅ 𝟙 a) (q' : v' ≅ 𝟙 b) (f : a ⟶ b) :
    paste (slide p q f) (slide p' q' f) = slide (joinTriv p p') (joinTriv q q') f := by
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = f ◁ q.hom ▷ v' ⊗≫ (p.inv ▷ (f ≫ v') ≫ u ◁ f ◁ q'.hom) ⊗≫ u ◁ p'.inv ▷ f ⊗≫ 𝟙 _ := by
      bicategory
    _ = f ◁ q.hom ▷ v' ⊗≫ f ◁ q'.hom ⊗≫ (p.inv ▷ (𝟙 a ≫ f) ≫ u ◁ p'.inv ▷ f) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = f ◁ q.hom ▷ v' ⊗≫ f ◁ q'.hom ⊗≫ (p.inv ▷ 𝟙 a ≫ u ◁ p'.inv) ▷ f ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

end Canon.BicatSquare
