import Canon.Other.Proofs.Lemmas.Category.Frobenius.CrosscapWhisker
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.ClosedPastingWords

/-!
# 2-morphisms of powers that are composites with involutions and crosscaps

Let `C` be an endomorphism of the unit in a presented symmetric monoidal bicategory, with a product,
a coproduct, an endomorphism `φ` and a state `θ`. A 2-morphism between powers of `C` is a crosscap
cell if, read backwards, it is a composite of Frobenius words, `φ` and `θ`. Crosscap cells are
closed under composites and under powers in front and behind, and contain the word cells.

## Main definitions

* `SymmetricMonoidalPresentation.Free.IsCrosscapCell`.

## Main results

* `SymmetricMonoidalPresentation.Free.IsCrosscapCell.comp`, `.whiskerLeft`, `.whiskerRight`.
-/

namespace Canon.SymmetricMonoidalPresentation.Free

open CategoryTheory MonoidalCategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad
  SymmetricMonoidalBicategory
open FrobeniusWord (IsCrosscapHom consState mapHead)

universe u

section Braided

variable {M : Type*} [Category M] [MonoidalCategory M] [BraidedCategory M] {A : M}

/-- A state, read backwards. -/
private theorem state_reverse (x : 𝟙_ M ⟶ A) :
    (Iso.refl (𝟙_ M)).inv ≫ (x ≫ (λ_ A).inv) ≫
        (whiskerRightIso (Iso.refl (𝟙_ M)) A ≪≫ β_ (𝟙_ M) A).hom =
      (λ_ (𝟙_ M)).inv ≫ x ▷ 𝟙_ M := by
  simp [braiding_tensorUnit_left, unitors_inv_equal]

/-- An endomorphism, read backwards. -/
private theorem map_reverse (t : A ⟶ A) :
    (whiskerRightIso (Iso.refl (𝟙_ M)) A ≪≫ β_ (𝟙_ M) A).inv ≫
        ((λ_ A).hom ≫ t ≫ (λ_ A).inv) ≫
          (whiskerRightIso (Iso.refl (𝟙_ M)) A ≪≫ β_ (𝟙_ M) A).hom = t ▷ 𝟙_ M := by
  simp [braiding_tensorUnit_left]

end Braided

variable {P : SymmetricMonoidalPresentation.{u}} {C : (unit : Free P) ⟶ unit} [MonObj C]
  [ComonObj C] {φ : C ⟶ C} {θ : 𝟙_ ((unit : Free P) ⟶ unit) ⟶ C}

/-- A 2-morphism of powers that, read backwards, is a composite of words, `φ` and `θ`. -/
def IsCrosscapCell (φ : C ⟶ C) (θ : 𝟙_ ((unit : Free P) ⟶ unit) ⟶ C) {a b : ℕ}
    (η : endoPow C a ⟶ endoPow C b) : Prop :=
  IsCrosscapHom φ θ ((powReverse C a).inv ≫ η ≫ (powReverse C b).hom)

/-- A word cell is a crosscap cell. -/
theorem IsWordCell.isCrosscapCell {a b : ℕ} {η : endoPow C a ⟶ endoPow C b} (h : IsWordCell η) :
    IsCrosscapCell φ θ η :=
  FrobeniusWord.IsValue.isCrosscapHom φ θ h

/-- A composite of crosscap cells is one. -/
theorem IsCrosscapCell.comp {a b c : ℕ} {η : endoPow C a ⟶ endoPow C b}
    {ζ : endoPow C b ⟶ endoPow C c} (hη : IsCrosscapCell φ θ η) (hζ : IsCrosscapCell φ θ ζ) :
    IsCrosscapCell φ θ (η ≫ ζ) := by
  have h := IsCrosscapHom.comp hη hζ
  simpa [IsCrosscapCell] using h

/-- A crosscap cell with a power in front is one. -/
theorem IsCrosscapCell.whiskerLeft (j : ℕ) {a b : ℕ} {η : endoPow C a ⟶ endoPow C b}
    (hη : IsCrosscapCell φ θ η) :
    IsCrosscapCell φ θ ((endoPowAdd C j a).inv ≫ endoPow C j ◁ η ≫ (endoPowAdd C j b).hom) := by
  have h := IsCrosscapHom.whiskerRight hη j
  rw [IsCrosscapCell]
  exact (conj_reverse_left (powReverse C a) (powReverse C b) (powReverse C j) (endoPowAdd C j a)
    (endoPowAdd C j b) (powReverse C (j + a)) (powReverse C (j + b)) (tensorPowConcatIso C a j)
    (tensorPowConcatIso C b j) η (endoPowAdd_powReverse C j a)
    (endoPowAdd_powReverse C j b)).symm ▸ h

/-- A crosscap cell with a power behind is one. -/
theorem IsCrosscapCell.whiskerRight {a b : ℕ} {η : endoPow C a ⟶ endoPow C b}
    (hη : IsCrosscapCell φ θ η) (j : ℕ) :
    IsCrosscapCell φ θ
      ((endoPowAdd C a j).inv ≫ η ▷ endoPow C j ≫ (endoPowAdd C b j).hom) := by
  have h := IsCrosscapHom.whiskerLeft hη j
  rw [IsCrosscapCell]
  exact (conj_reverse_right (powReverse C a) (powReverse C b) (powReverse C j) (endoPowAdd C a j)
    (endoPowAdd C b j) (powReverse C (a + j)) (powReverse C (b + j)) (tensorPowConcatIso C j a)
    (tensorPowConcatIso C j b) η (endoPowAdd_powReverse C a j)
    (endoPowAdd_powReverse C b j)).symm ▸ h

/-- The state, read on powers. -/
theorem isCrosscapCell_state :
    IsCrosscapCell φ θ (a := 0) (b := 1) (θ ≫ (λ_ C).inv) :=
  Eq.subst (motive := fun x => IsCrosscapHom φ θ x) (state_reverse θ).symm
    (IsCrosscapHom.crosscap 0)

/-- The endomorphism, read on powers. -/
theorem isCrosscapCell_map :
    IsCrosscapCell φ θ (a := 1) (b := 1) ((λ_ C).hom ≫ φ ≫ (λ_ C).inv) :=
  Eq.subst (motive := fun x => IsCrosscapHom φ θ x) (map_reverse φ).symm
    (IsCrosscapHom.involution 0)

end Canon.SymmetricMonoidalPresentation.Free
