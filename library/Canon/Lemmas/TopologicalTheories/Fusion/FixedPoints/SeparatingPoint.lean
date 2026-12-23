/-
Points of images that separate the 2-morphisms into their object.
-/
import Canon.Lemmas.Bicategory.SquareCalculus
import Canon.Lemmas.Bicategory.Whitehead
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Separating points

For a pseudofunctor `F` a point `p : F P ⟶ F Q` separates when `φ ↦ F φ ≫ p` is injective on the
2-morphisms into `P`.  Separation passes through whiskerings by 1-morphisms with the adjoints and
through squares whose images carry one point to the other.

## Main results

* `FarTopology.Fusion.Separates`: the property.
* `FarTopology.Fusion.Separates.imageLeft`, `FarTopology.Fusion.Separates.imageRight`.
* `FarTopology.Fusion.eq_of_square`: separation seen through a square.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂} [Bicategory.{w₂, v₂} D] (F : A ⥤ᵖ D)
  {a b c d : A}

/-- A point of images separates the 2-morphisms into its object. -/
def Separates {P Q : a ⟶ b} (p : F.map P ⟶ F.map Q) : Prop :=
  ∀ g, Function.Injective fun φ : g ⟶ P => F.map₂ φ ≫ p

/-- A 2-morphism between images whiskered on the left by an image. -/
def imageLeft (x : c ⟶ a) {P Q : a ⟶ b} (p : F.map P ⟶ F.map Q) :
    F.map (x ≫ P) ⟶ F.map (x ≫ Q) :=
  (F.mapComp x P).hom ≫ F.map x ◁ p ≫ (F.mapComp x Q).inv

/-- A 2-morphism between images whiskered on the right by an image. -/
def imageRight {P Q : a ⟶ b} (p : F.map P ⟶ F.map Q) (x : b ⟶ c) :
    F.map (P ≫ x) ⟶ F.map (Q ≫ x) :=
  (F.mapComp P x).hom ≫ p ▷ F.map x ≫ (F.mapComp Q x).inv

variable {F} {P Q : a ⟶ b} {p : F.map P ⟶ F.map Q}

/-- An image whiskered on the left absorbs an image. -/
theorem map₂_comp_imageLeft (x : c ⟶ a) {g : a ⟶ b} (φ : g ⟶ P) :
    F.map₂ (x ◁ φ) ≫ imageLeft F x p = imageLeft F x (F.map₂ φ ≫ p) := by
  simp [imageLeft, Pseudofunctor.map₂_whisker_left]

/-- An image whiskered on the right absorbs an image. -/
theorem map₂_comp_imageRight (x : b ⟶ c) {g : a ⟶ b} (φ : g ⟶ P) :
    F.map₂ (φ ▷ x) ≫ imageRight F p x = imageRight F (F.map₂ φ ≫ p) x := by
  simp [imageRight, Pseudofunctor.map₂_whisker_right]

/-- A whiskering on the left is natural in the 1-morphism that whiskers. -/
theorem map₂_whiskerRight_imageLeft {x x' : c ⟶ a} (θ : x ⟶ x') :
    F.map₂ (θ ▷ P) ≫ imageLeft F x' p = imageLeft F x p ≫ F.map₂ (θ ▷ Q) := by
  simp [imageLeft, Pseudofunctor.map₂_whisker_right, whisker_exchange_assoc]

/-- A whiskering on the left by a composite is an iterated one. -/
theorem imageLeft_imageLeft (x : d ⟶ c) (y : c ⟶ a) :
    imageLeft F x (imageLeft F y p) =
      F.map₂ (α_ x y P).inv ≫ imageLeft F (x ≫ y) p ≫ F.map₂ (α_ x y Q).hom := by
  simp [imageLeft, Pseudofunctor.map₂_associator, Pseudofunctor.Whitehead.map₂_associator_inv',
    whisker_exchange_assoc]

/-- Separation passes along images of isomorphisms. -/
theorem Separates.of_iso (h : Separates F p) {P' Q' : a ⟶ b} (e : P' ≅ P) (e' : Q ≅ Q')
    {p' : F.map P' ⟶ F.map Q'} (hp : p' = F.map₂ e.hom ≫ p ≫ F.map₂ e'.hom) :
    Separates F p' := by
  subst hp
  intro g φ φ' hφ
  refine (cancel_mono e.hom).1 (h g ((cancel_mono (F.map₂ e'.hom)).1 ?_))
  simpa [PrelaxFunctor.map₂_comp] using hφ

/-- Whiskering on the left by a 1-morphism with a right adjoint keeps separation. -/
theorem Separates.imageLeft (h : Separates F p) {x : c ⟶ a} {y : a ⟶ c}
    (adj : Bicategory.Adjunction x y) : Separates F (imageLeft F x p) := by
  intro g φ φ' hφ
  refine adj.homEquiv₁.injective (h _ ?_)
  have key : ∀ ψ : g ⟶ x ≫ P, F.map₂ (adj.homEquiv₁ ψ) ≫ p =
      Fusion.imageLeft F y (F.map₂ ψ ≫ Fusion.imageLeft F x p) ≫
        F.map₂ ((α_ y x Q).inv ≫ adj.counit ▷ Q ≫ (λ_ Q).hom) := by
    intro ψ
    rw [← map₂_comp_imageLeft, imageLeft_imageLeft, Bicategory.Adjunction.homEquiv₁_apply]
    simp [Fusion.imageLeft, Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_left_unitor,
      Pseudofunctor.map₂_associator, Pseudofunctor.Whitehead.map₂_associator_inv']
    rw [whisker_exchange_assoc, whisker_exchange_assoc]
    simp
  show F.map₂ (adj.homEquiv₁ φ) ≫ p = F.map₂ (adj.homEquiv₁ φ') ≫ p
  rw [key, key]
  exact congrArg (fun t => Fusion.imageLeft F y t ≫ _) hφ

/-- Whiskering on the right by a 1-morphism with a left adjoint keeps separation. -/
theorem Separates.imageRight (h : Separates F p) {x : b ⟶ c} {y : c ⟶ b}
    (adj : Bicategory.Adjunction y x) : Separates F (imageRight F p x) := by
  intro g φ φ' hφ
  refine adj.homEquiv₂.symm.injective (h _ ?_)
  have key : ∀ ψ : g ⟶ P ≫ x, F.map₂ (adj.homEquiv₂.symm ψ) ≫ p =
      Fusion.imageRight F (F.map₂ ψ ≫ Fusion.imageRight F p x) y ≫
        F.map₂ ((α_ Q x y).hom ≫ Q ◁ adj.counit ≫ (ρ_ Q).hom) := by
    intro ψ
    rw [← map₂_comp_imageRight]
    simp [Fusion.imageRight, Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_right_unitor,
      Pseudofunctor.map₂_associator, Bicategory.Adjunction.homEquiv₂_symm_apply]
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
      ← whisker_exchange_assoc]
    simp
  show F.map₂ (adj.homEquiv₂.symm φ) ≫ p = F.map₂ (adj.homEquiv₂.symm φ') ≫ p
  rw [key, key]
  exact congrArg (fun t => Fusion.imageRight F t y ≫ _) hφ

/-- A square whose image carries `p` to `p'` turns one whiskering into the other. -/
theorem imageRight_mapSquare {x : b ⟶ d} {z : a ⟶ c} {P' Q' : c ⟶ d} {p' : F.map P' ⟶ F.map Q'}
    {n : P ≫ x ≅ z ≫ P'} {m : Q ≫ x ≅ z ≫ Q'}
    (hs : LegsComm (F.mapSquare n) (F.mapSquare m) p p') :
    imageRight F p x ≫ F.map₂ m.hom = F.map₂ n.hom ≫ imageLeft F z p' := by
  unfold LegsComm Pseudofunctor.mapSquare at hs
  simp only [Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Category.assoc] at hs
  simp only [imageLeft, imageRight, Category.assoc]
  rw [← cancel_epi (F.mapComp P x).inv, Iso.inv_hom_id_assoc, reassoc_of% (hs.symm)]
  simp

end FarTopology.Fusion

end
