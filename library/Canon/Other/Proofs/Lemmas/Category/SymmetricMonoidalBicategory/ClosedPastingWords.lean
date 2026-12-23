import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.ClosedPasting
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EndUnit.PowerWords

/-!
# 2-morphisms generated in closed form are words of Frobenius operations

Let `C` be an endomorphism of the unit with a product and a coproduct in a presented symmetric
monoidal bicategory. Suppose that every endomorphism of the unit is a power of `C` up to a pasted
isomorphism and that the pasted 2-morphisms between powers are values of words. If the given
2-morphisms are values of words in some pasted charts, then so is every 2-morphism generated from
them in closed form, in every pasted chart.

## Main definitions

* `SymmetricMonoidalPresentation.Free.IsWordCell`: a 2-morphism of powers read as the value of a
  word.

## Main results

* `SymmetricMonoidalPresentation.Free.IsClosedPasting.induction_powers`: the induction on
  2-morphisms generated in closed form, read on powers.
* `SymmetricMonoidalPresentation.Free.IsClosedPasting.isWordCell`.
* `SymmetricMonoidalPresentation.Free.chart_mul`, `chart_comul`: a saddle between two legs of
  loops, in the charts of the powers.
-/

universe u

namespace Canon.SymmetricMonoidalPresentation.Free

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad

section Charts

variable {B : Type*} [Bicategory B] {a b : B} (l : a ⟶ b) (r : b ⟶ a)

/-- A 2-cell between two legs, in the charts of the powers, is the product it gives. -/
theorem chart_mul (s : r ≫ l ⟶ 𝟙 b) :
    (whiskerLeftIso l (α_ r l r) ≪≫ (α_ l r (l ≫ r)).symm ≪≫
          whiskerRightIso (λ_ (l ≫ r)).symm (l ≫ r)).inv ≫
        l ◁ (s ▷ r) ≫ (whiskerLeftIso l (λ_ r) ≪≫ (λ_ (l ≫ r)).symm).hom =
      (λ_ (l ≫ r)).hom ▷ (l ≫ r) ≫
        (𝟙 ((l ≫ r) ≫ l ≫ r) ⊗≫ l ◁ s ▷ r ⊗≫ 𝟙 (l ≫ r)) ≫ (λ_ (l ≫ r)).inv := by
  simp only [Iso.trans_inv, Iso.trans_hom, whiskerLeftIso_inv, whiskerLeftIso_hom,
    whiskerRightIso_inv, Iso.symm_inv, Iso.symm_hom]
  bicategory

/-- A 2-cell between two legs, in the charts of the powers, is the coproduct it gives. -/
theorem chart_comul (s : 𝟙 b ⟶ r ≫ l) :
    (whiskerLeftIso l (λ_ r) ≪≫ (λ_ (l ≫ r)).symm).inv ≫ l ◁ (s ▷ r) ≫
        (whiskerLeftIso l (α_ r l r) ≪≫ (α_ l r (l ≫ r)).symm ≪≫
          whiskerRightIso (λ_ (l ≫ r)).symm (l ≫ r)).hom =
      (λ_ (l ≫ r)).hom ≫ (𝟙 (l ≫ r) ⊗≫ l ◁ s ▷ r ⊗≫ 𝟙 ((l ≫ r) ≫ l ≫ r)) ≫
        (λ_ (l ≫ r)).inv ▷ (l ≫ r) := by
  simp only [Iso.trans_inv, Iso.trans_hom, whiskerLeftIso_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_inv, Iso.symm_hom]
  bicategory

end Charts

variable {P : SymmetricMonoidalPresentation.{u}} {p : GeneratorClass P} {x : Free P}
  {c : (unit : Free P) ⟶ x} {e : x ⟶ unit}

/-- The middle of a loop doubled is two loops, by pastings. -/
theorem isPastingIso_doubleChart :
    IsPastingIso p (whiskerLeftIso c (α_ e c e) ≪≫ (α_ c e (c ≫ e)).symm ≪≫
      whiskerRightIso (λ_ (c ≫ e)).symm (c ≫ e)) :=
  ((isPastingIso_cohIso (.compAssoc e c e)).symm.whiskerLeft c).trans
    ((isPastingIso_cohIso (.compAssoc c e (c ≫ e))).trans
      ((isPastingIso_cohIso (.idComp (c ≫ e))).symm.whiskerRight (c ≫ e)))

/-- An identity in the middle of a loop leaves one loop, by pastings. -/
theorem isPastingIso_singleChart :
    IsPastingIso p (whiskerLeftIso c (λ_ e) ≪≫ (λ_ (c ≫ e)).symm) :=
  ((isPastingIso_cohIso (.idComp e)).whiskerLeft c).trans
    (isPastingIso_cohIso (.idComp (c ≫ e))).symm

end Canon.SymmetricMonoidalPresentation.Free

namespace Canon.SymmetricMonoidalPresentation.Free

open CategoryTheory MonoidalCategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad
  SymmetricMonoidalBicategory
open FrobeniusWord (IsValue)

variable {P : SymmetricMonoidalPresentation.{u}} {p : GeneratorClass P}
  {Q : ∀ ⦃f g : (unit : Free P) ⟶ unit⦄, (f ⟶ g) → Prop}
  {C : (unit : Free P) ⟶ unit} [MonObj C] [ComonObj C]

/-- A 2-morphism of powers that, read backwards, is the value of a word. -/
def IsWordCell {a b : ℕ} (η : endoPow C a ⟶ endoPow C b) : Prop :=
  IsValue ((powReverse C a).inv ≫ η ≫ (powReverse C b).hom)

/-- A composite of such 2-morphisms is one. -/
theorem IsWordCell.comp {a b c : ℕ} {η : endoPow C a ⟶ endoPow C b}
    {θ : endoPow C b ⟶ endoPow C c} (hη : IsWordCell η) (hθ : IsWordCell θ) :
    IsWordCell (η ≫ θ) := by
  have h := FrobeniusWord.IsValue.comp hη hθ
  simpa [IsWordCell] using h

/-- Such a 2-morphism with a power in front is one. -/
theorem IsWordCell.whiskerLeft (j : ℕ) {a b : ℕ} {η : endoPow C a ⟶ endoPow C b}
    (hη : IsWordCell η) :
    IsWordCell ((endoPowAdd C j a).inv ≫ endoPow C j ◁ η ≫ (endoPowAdd C j b).hom) := by
  have h := FrobeniusWord.IsValue.whiskerRight hη j
  rw [IsWordCell]
  exact (conj_reverse_left (powReverse C a) (powReverse C b) (powReverse C j) (endoPowAdd C j a)
    (endoPowAdd C j b) (powReverse C (j + a)) (powReverse C (j + b)) (tensorPowConcatIso C a j)
    (tensorPowConcatIso C b j) η (endoPowAdd_powReverse C j a)
    (endoPowAdd_powReverse C j b)).symm ▸ h

/-- Such a 2-morphism with a power behind is one. -/
theorem IsWordCell.whiskerRight {a b : ℕ} {η : endoPow C a ⟶ endoPow C b} (hη : IsWordCell η)
    (j : ℕ) :
    IsWordCell ((endoPowAdd C a j).inv ≫ η ▷ endoPow C j ≫ (endoPowAdd C b j).hom) := by
  have h := FrobeniusWord.IsValue.whiskerLeft hη j
  rw [IsWordCell]
  exact (conj_reverse_right (powReverse C a) (powReverse C b) (powReverse C j) (endoPowAdd C a j)
    (endoPowAdd C b j) (powReverse C (a + j)) (powReverse C (b + j)) (tensorPowConcatIso C j a)
    (tensorPowConcatIso C j b) η (endoPowAdd_powReverse C a j)
    (endoPowAdd_powReverse C b j)).symm ▸ h

omit [MonObj C] [ComonObj C] in
/-- Two powers one after the other are one by pastings. -/
theorem isPastingIso_endoPowAdd (j : ℕ) : ∀ n : ℕ, IsPastingIso p (endoPowAdd C j n)
  | 0 => isPastingIso_cohIso (.compId (endoPow C j))
  | n + 1 => (isPastingIso_cohIso (.compAssoc (endoPow C j) (endoPow C n) C)).trans
      ((isPastingIso_endoPowAdd j n).whiskerRight C)

/-- The unit is the value of a word. -/
theorem isWordCell_one :
    IsWordCell (C := C) (a := 0) (b := 1) (MonObj.one ≫ (λ_ C).inv) :=
  ⟨.unit 0, (one_reverse (A := C)).symm⟩

/-- The counit is the value of a word. -/
theorem isWordCell_counit :
    IsWordCell (C := C) (a := 1) (b := 0) ((λ_ C).hom ≫ ComonObj.counit) :=
  ⟨.counit 0, (counit_reverse (A := C)).symm⟩

/-- A commutative product is the value of a word. -/
theorem isWordCell_mul [IsCommMonObj C] :
    IsWordCell (C := C) (a := 2) (b := 1) ((λ_ C).hom ▷ C ≫ MonObj.mul ≫ (λ_ C).inv) :=
  ⟨.mul 0, (mul_reverse (A := C)).symm⟩

/-- A cocommutative coproduct is the value of a word. -/
theorem isWordCell_comul [IsCommComonObj C] :
    IsWordCell (C := C) (a := 1) (b := 2) ((λ_ C).hom ≫ ComonObj.comul ≫ (λ_ C).inv ▷ C) :=
  ⟨.comul 0, (comul_reverse (A := C)).symm⟩

omit [MonObj C] [ComonObj C] in
/-- A property of 2-morphisms of powers closed under composites and under powers in front and
behind, that holds of the pastings and of the given 2-morphisms in some pasted charts, holds of
every 2-morphism generated in closed form, in every pasted chart. -/
theorem IsClosedPasting.induction_powers
    {W : ∀ {a b : ℕ}, (endoPow C a ⟶ endoPow C b) → Prop}
    (hcomp : ∀ {a b c : ℕ} {η : endoPow C a ⟶ endoPow C b} {θ : endoPow C b ⟶ endoPow C c},
      W η → W θ → W (η ≫ θ))
    (hleft : ∀ (j : ℕ) {a b : ℕ} {η : endoPow C a ⟶ endoPow C b}, W η →
      W ((endoPowAdd C j a).inv ≫ endoPow C j ◁ η ≫ (endoPowAdd C j b).hom))
    (hright : ∀ {a b : ℕ} {η : endoPow C a ⟶ endoPow C b}, W η → ∀ j : ℕ,
      W ((endoPowAdd C a j).inv ≫ η ▷ endoPow C j ≫ (endoPowAdd C b j).hom))
    (hpow : ∀ f : (unit : Free P) ⟶ unit, ∃ (n : ℕ) (φ : f ≅ endoPow C n), IsPastingIso p φ)
    (hcoh : ∀ {a b : ℕ} (θ : endoPow C a ⟶ endoPow C b), IsPastingOf p θ → W θ)
    (hQ : ∀ {f g : (unit : Free P) ⟶ unit} (η : f ⟶ g), Q η →
      ∃ (a b : ℕ) (φ : f ≅ endoPow C a) (ψ : g ≅ endoPow C b),
        IsPastingIso p φ ∧ IsPastingIso p ψ ∧ W (φ.inv ≫ η ≫ ψ.hom))
    {f g : (unit : Free P) ⟶ unit} {η : f ⟶ g} (hη : IsClosedPasting p Q η) {a b : ℕ}
    {φ : f ≅ endoPow C a} {ψ : g ≅ endoPow C b} (hφ : IsPastingIso p φ)
    (hψ : IsPastingIso p ψ) : W (φ.inv ≫ η ≫ ψ.hom) := by
  have change' {f g : (unit : Free P) ⟶ unit} {η : f ⟶ g} {a b a' b' : ℕ}
      {φ : f ≅ endoPow C a} {ψ : g ≅ endoPow C b} {φ' : f ≅ endoPow C a'}
      {ψ' : g ≅ endoPow C b'} (hφ : IsPastingIso p φ) (hψ : IsPastingIso p ψ)
      (hφ' : IsPastingIso p φ') (hψ' : IsPastingIso p ψ')
      (h : W (φ'.inv ≫ η ≫ ψ'.hom)) : W (φ.inv ≫ η ≫ ψ.hom) := by
    have := hcomp (hcoh (φ.inv ≫ φ'.hom) (hφ.inv.comp hφ'.hom))
      (hcomp h (hcoh (ψ'.inv ≫ ψ.hom) (hψ'.inv.comp hψ.hom)))
    simpa using this
  induction hη generalizing a b with
  | of h =>
    obtain ⟨a', b', φ', ψ', hφ', hψ', hw⟩ := hQ _ h
    exact change' hφ hψ hφ' hψ' hw
  | pasting h => exact hcoh _ (hφ.inv.comp (h.comp hψ.hom))
  | @comp f g k η θ _ _ ihη ihθ =>
    obtain ⟨c, χ, hχ⟩ := hpow g
    simpa using hcomp (ihη hφ hχ) (ihθ hχ hψ)
  | @whiskerLeft k f g η _ ih =>
    obtain ⟨j, χ, hχ⟩ := hpow k
    obtain ⟨a', φ₀, hφ₀⟩ := hpow f
    obtain ⟨b', ψ₀, hψ₀⟩ := hpow g
    refine change' hφ hψ
      ((hφ₀.whiskerLeft k).trans ((hχ.whiskerRight _).trans (isPastingIso_endoPowAdd j a')))
      ((hψ₀.whiskerLeft k).trans ((hχ.whiskerRight _).trans (isPastingIso_endoPowAdd j b'))) ?_
    have key {K J X Y X' Y' : (unit : Free P) ⟶ unit} (χ : K ≅ J) (φ₀ : X ≅ X') (ψ₀ : Y ≅ Y')
        {Z Z' : (unit : Free P) ⟶ unit} (a₁ : J ⊗ X' ≅ Z) (b₁ : J ⊗ Y' ≅ Z') (η : X ⟶ Y) :
        (whiskerLeftIso K φ₀ ≪≫ whiskerRightIso χ X' ≪≫ a₁).inv ≫ K ◁ η ≫
            (whiskerLeftIso K ψ₀ ≪≫ whiskerRightIso χ Y' ≪≫ b₁).hom =
          a₁.inv ≫ J ◁ (φ₀.inv ≫ η ≫ ψ₀.hom) ≫ b₁.hom := by
      simp [← Bicategory.whisker_exchange_assoc]
    exact (key χ φ₀ ψ₀ (endoPowAdd C j a') (endoPowAdd C j b') η).symm ▸
      hleft j (ih hφ₀ hψ₀)
  | @whiskerRight f g η _ k ih =>
    obtain ⟨j, χ, hχ⟩ := hpow k
    obtain ⟨a', φ₀, hφ₀⟩ := hpow f
    obtain ⟨b', ψ₀, hψ₀⟩ := hpow g
    refine change' hφ hψ
      ((hφ₀.whiskerRight k).trans ((hχ.whiskerLeft _).trans (isPastingIso_endoPowAdd a' j)))
      ((hψ₀.whiskerRight k).trans ((hχ.whiskerLeft _).trans (isPastingIso_endoPowAdd b' j))) ?_
    have key {K J X Y X' Y' : (unit : Free P) ⟶ unit} (χ : K ≅ J) (φ₀ : X ≅ X') (ψ₀ : Y ≅ Y')
        {Z Z' : (unit : Free P) ⟶ unit} (a₁ : X' ⊗ J ≅ Z) (b₁ : Y' ⊗ J ≅ Z') (η : X ⟶ Y) :
        (whiskerRightIso φ₀ K ≪≫ whiskerLeftIso X' χ ≪≫ a₁).inv ≫ η ▷ K ≫
            (whiskerRightIso ψ₀ K ≪≫ whiskerLeftIso Y' χ ≪≫ b₁).hom =
          a₁.inv ≫ (φ₀.inv ≫ η ≫ ψ₀.hom) ▷ J ≫ b₁.hom := by
      simp [Bicategory.whisker_exchange_assoc]
    exact (key χ φ₀ ψ₀ (endoPowAdd C a' j) (endoPowAdd C b' j) η).symm ▸
      hright (ih hφ₀ hψ₀) j

/-- Every 2-morphism generated in closed form from values of words is one, in every pasted
chart. -/
theorem IsClosedPasting.isWordCell
    (hpow : ∀ f : (unit : Free P) ⟶ unit, ∃ (n : ℕ) (φ : f ≅ endoPow C n), IsPastingIso p φ)
    (hcoh : ∀ {a b : ℕ} (θ : endoPow C a ⟶ endoPow C b), IsPastingOf p θ → IsWordCell θ)
    (hQ : ∀ {f g : (unit : Free P) ⟶ unit} (η : f ⟶ g), Q η →
      ∃ (a b : ℕ) (φ : f ≅ endoPow C a) (ψ : g ≅ endoPow C b),
        IsPastingIso p φ ∧ IsPastingIso p ψ ∧ IsWordCell (φ.inv ≫ η ≫ ψ.hom))
    {f g : (unit : Free P) ⟶ unit} {η : f ⟶ g} (hη : IsClosedPasting p Q η) {a b : ℕ}
    {φ : f ≅ endoPow C a} {ψ : g ≅ endoPow C b} (hφ : IsPastingIso p φ)
    (hψ : IsPastingIso p ψ) : IsWordCell (φ.inv ≫ η ≫ ψ.hom) :=
  hη.induction_powers IsWordCell.comp IsWordCell.whiskerLeft IsWordCell.whiskerRight hpow hcoh hQ
    hφ hψ

end Canon.SymmetricMonoidalPresentation.Free
