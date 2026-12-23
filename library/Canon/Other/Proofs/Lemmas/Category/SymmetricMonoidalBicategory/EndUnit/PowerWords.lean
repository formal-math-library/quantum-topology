import Canon.Other.Proofs.Lemmas.Category.Frobenius.NormalForm.WordValue
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EndUnit.Shuffle

/-!
# Powers of an endomorphism of the unit as tensor powers

In the symmetric monoidal category of endomorphisms of the unit a power, whose factors are added
behind, is carried by braidings to the tensor power, whose factors are added in front. Shuffles of
the factors become values of words of exchanges, and concatenated powers become concatenated
tensor powers in the other order.

## Main definitions

* `SymmetricMonoidalBicategory.powReverse`: a power is the tensor power read backwards.
* `SymmetricMonoidalBicategory.endoPowAdd`: two powers one after the other.

## Main results

* `SymmetricMonoidalBicategory.endoPowAdd_powReverse`.
* `SymmetricMonoidalBicategory.IsShuffle.isValue`.
-/

namespace Canon.SymmetricMonoidalBicategory

open CategoryTheory MonoidalCategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad
open FrobeniusWord (IsValue)
open scoped MonObj ComonObj

universe w v u

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] {A : C}

/-- Concatenating backwards, after one more factor behind. -/
private theorem concat_step {J N S PJ PN PS : C} (a : J ⊗ N ≅ S) (eJ : J ≅ PJ) (eN : N ≅ PN)
    (eS : S ≅ PS) (c : PN ⊗ PJ ≅ PS)
    (e : a.hom ≫ eS.hom = (eJ.hom ⊗ₘ eN.hom) ≫ (β_ PJ PN).hom ≫ c.hom) :
    ((α_ J N A).symm ≪≫ whiskerRightIso a A).hom ≫ (whiskerRightIso eS A ≪≫ β_ PS A).hom =
      (eJ.hom ⊗ₘ (whiskerRightIso eN A ≪≫ β_ PN A).hom) ≫ (β_ PJ (A ⊗ PN)).hom ≫
        (α_ A PN PJ ≪≫ whiskerLeftIso A c).hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  rw [← comp_whiskerRight_assoc, e, comp_whiskerRight_assoc, comp_whiskerRight_assoc,
    BraidedCategory.braiding_naturality_left]
  have hd : (eJ.hom ⊗ₘ eN.hom ▷ A ≫ (β_ PN A).hom) =
      (eJ.hom ⊗ₘ eN.hom ▷ A) ≫ PJ ◁ (β_ PN A).hom := by
    rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp]
  rw [hd, Category.assoc]
  have hn : (α_ J N A).inv ≫ (eJ.hom ⊗ₘ eN.hom) ▷ A =
      (eJ.hom ⊗ₘ eN.hom ▷ A) ≫ (α_ PJ PN A).inv := by
    simp [MonoidalCategory.tensorHom_def]
  rw [reassoc_of% hn]
  congr 1
  simp only [← Category.assoc]
  congr 1
  simp only [Category.assoc]
  rw [BraidedCategory.braiding_naturality_left, BraidedCategory.braiding_tensor_left_hom,
    BraidedCategory.braiding_tensor_right_hom]
  simp

/-- The empty power on the right. -/
private theorem concat_zero {J P : C} (e : J ⟶ P) :
    (ρ_ J).hom ≫ e = (e ⊗ₘ 𝟙 (𝟙_ C)) ≫ (β_ P (𝟙_ C)).hom ≫ (λ_ P).hom := by
  simp

/-- Exchanging the two last factors, read backwards. -/
private theorem crossing_step {Y X : C} (e : Y ≅ X) :
    (α_ Y A A).hom ≫ Y ◁ (β_ A A).hom ≫ (α_ Y A A).inv ≫
        (whiskerRightIso (whiskerRightIso e A ≪≫ β_ X A) A ≪≫ β_ (A ⊗ X) A).hom =
      (whiskerRightIso (whiskerRightIso e A ≪≫ β_ X A) A ≪≫ β_ (A ⊗ X) A).hom ≫
        tensorCrossing A A X := by
  simp only [Iso.trans_hom, whiskerRightIso_hom, comp_whiskerRight, Category.assoc]
  have hl : (α_ Y A A).hom ≫ Y ◁ (β_ A A).hom ≫ (α_ Y A A).inv ≫ e.hom ▷ A ▷ A =
      e.hom ▷ A ▷ A ≫ (α_ X A A).hom ≫ X ◁ (β_ A A).hom ≫ (α_ X A A).inv := by
    rw [← associator_inv_naturality_left, whisker_exchange_assoc,
      associator_naturality_left_assoc]
  rw [reassoc_of% hl]
  congr 1
  rw [BraidedCategory.braiding_tensor_left_hom, tensorCrossing]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc _ _ X, SymmetricCategory.symmetry, id_whiskerRight,
    Category.id_comp]
  have y := BraidedCategory.yang_baxter X A A
  rw [← cancel_epi (α_ X A A).inv]
  simp only [Iso.inv_hom_id_assoc]
  rw [reassoc_of% y.symm]
  simp only [Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc _ _ X, SymmetricCategory.symmetry, id_whiskerRight]
  simp

/-- A morphism with one more factor behind, read backwards. -/
private theorem behind_step {Y P : C} (e : Y ≅ P) (t : Y ⟶ Y) :
    (whiskerRightIso e A ≪≫ β_ P A).inv ≫ t ▷ A ≫ (whiskerRightIso e A ≪≫ β_ P A).hom =
      A ◁ (e.inv ≫ t ≫ e.hom) := by
  rw [Iso.inv_comp_eq]
  simp only [Iso.trans_hom, whiskerRightIso_hom, Category.assoc]
  rw [← BraidedCategory.braiding_naturality_left]
  simp

/-- A conjugate by concatenations, read backwards, of a morphism with a factor in front. -/
theorem conj_reverse_left {X Y Z X' Y' Z' T T' J PJ : C} (ea : X ≅ X') (eb : Y ≅ Y') (ej : J ≅ PJ)
    (a : J ⊗ X ≅ Z) (b : J ⊗ Y ≅ Z') (ta : Z ≅ T) (tb : Z' ≅ T') (ca : X' ⊗ PJ ≅ T)
    (cb : Y' ⊗ PJ ≅ T') (g : X ⟶ Y)
    (ha : a.hom ≫ ta.hom = (ej.hom ⊗ₘ ea.hom) ≫ (β_ PJ X').hom ≫ ca.hom)
    (hb : b.hom ≫ tb.hom = (ej.hom ⊗ₘ eb.hom) ≫ (β_ PJ Y').hom ≫ cb.hom) :
    ta.inv ≫ (a.inv ≫ J ◁ g ≫ b.hom) ≫ tb.hom =
      ca.inv ≫ (ea.inv ≫ g ≫ eb.hom) ▷ PJ ≫ cb.hom := by
  have ha' : ta.inv ≫ a.inv = ca.inv ≫ (β_ PJ X').inv ≫ (ej.inv ⊗ₘ ea.inv) := by
    rw [← cancel_epi (a.hom ≫ ta.hom)]
    conv_rhs => rw [ha]
    simp
  simp only [Category.assoc, hb]
  rw [reassoc_of% ha', ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc, Category.comp_id, ej.inv_hom_id, id_tensorHom, Category.assoc,
    BraidedCategory.braiding_naturality_right_assoc, Iso.inv_hom_id_assoc]

/-- A conjugate by concatenations, read backwards, of a morphism with a factor behind. -/
theorem conj_reverse_right {X Y Z X' Y' Z' T T' J PJ : C} (ea : X ≅ X') (eb : Y ≅ Y')
    (ej : J ≅ PJ) (a : X ⊗ J ≅ Z) (b : Y ⊗ J ≅ Z') (ta : Z ≅ T) (tb : Z' ≅ T')
    (ca : PJ ⊗ X' ≅ T) (cb : PJ ⊗ Y' ≅ T') (g : X ⟶ Y)
    (ha : a.hom ≫ ta.hom = (ea.hom ⊗ₘ ej.hom) ≫ (β_ X' PJ).hom ≫ ca.hom)
    (hb : b.hom ≫ tb.hom = (eb.hom ⊗ₘ ej.hom) ≫ (β_ Y' PJ).hom ≫ cb.hom) :
    ta.inv ≫ (a.inv ≫ g ▷ J ≫ b.hom) ≫ tb.hom =
      ca.inv ≫ PJ ◁ (ea.inv ≫ g ≫ eb.hom) ≫ cb.hom := by
  have ha' : ta.inv ≫ a.inv = ca.inv ≫ (β_ X' PJ).inv ≫ (ea.inv ⊗ₘ ej.inv) := by
    rw [← cancel_epi (a.hom ≫ ta.hom)]
    conv_rhs => rw [ha]
    simp
  simp only [Category.assoc, hb]
  rw [reassoc_of% ha', ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc, Category.comp_id, ej.inv_hom_id, tensorHom_id, Category.assoc,
    BraidedCategory.braiding_naturality_left_assoc, Iso.inv_hom_id_assoc]

/-- The unit, read backwards. -/
theorem one_reverse [MonObj A] [ComonObj A] :
    (Iso.refl (𝟙_ C)).inv ≫ (η[A] ≫ (λ_ A).inv) ≫
        (whiskerRightIso (Iso.refl (𝟙_ C)) A ≪≫ β_ (𝟙_ C) A).hom =
      (λ_ (𝟙_ C)).inv ≫ genusState A 0 ▷ 𝟙_ C := by
  simp [genusState, braiding_tensorUnit_left, unitors_inv_equal]

/-- The counit, read backwards. -/
theorem counit_reverse [ComonObj A] :
    (whiskerRightIso (Iso.refl (𝟙_ C)) A ≪≫ β_ (𝟙_ C) A).inv ≫ ((λ_ A).hom ≫ ε[A]) ≫
        (Iso.refl (𝟙_ C)).hom = ε[A] ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom := by
  simp [braiding_inv_tensorUnit_left, unitors_equal]

/-- The braiding past a factor and the unit. -/
theorem braiding_tensorUnit_factor :
    (β_ (A ⊗ 𝟙_ C) A).hom = (ρ_ A).hom ▷ A ≫ (β_ A A).hom ≫ A ◁ (ρ_ A).inv := by
  rw [← cancel_mono (A ◁ (ρ_ A).hom), Category.assoc, Category.assoc, whiskerLeft_inv_hom,
    Category.comp_id, BraidedCategory.braiding_naturality_left]

/-- A commutative product, read backwards. -/
theorem mul_reverse [MonObj A] [IsCommMonObj A] :
    (whiskerRightIso (whiskerRightIso (Iso.refl (𝟙_ C)) A ≪≫ β_ (𝟙_ C) A) A ≪≫
          β_ (A ⊗ 𝟙_ C) A).inv ≫ ((λ_ A).hom ▷ A ≫ μ[A] ≫ (λ_ A).inv) ≫
        (whiskerRightIso (Iso.refl (𝟙_ C)) A ≪≫ β_ (𝟙_ C) A).hom =
      (α_ A A (𝟙_ C)).inv ≫ μ[A] ▷ 𝟙_ C := by
  rw [Iso.inv_comp_eq]
  simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.refl_hom, id_whiskerRight, Category.id_comp,
    braiding_tensorUnit_left, braiding_tensorUnit_factor, comp_whiskerRight, Category.assoc,
    Iso.inv_hom_id_assoc, inv_hom_whiskerRight_assoc]
  rw [← rightUnitor_tensor_inv_assoc, ← rightUnitor_inv_naturality,
    IsCommMonObj.mul_comm_assoc]

/-- A cocommutative coproduct, read backwards. -/
theorem comul_reverse [ComonObj A] [IsCommComonObj A] :
    (whiskerRightIso (Iso.refl (𝟙_ C)) A ≪≫ β_ (𝟙_ C) A).inv ≫
        ((λ_ A).hom ≫ Δ[A] ≫ (λ_ A).inv ▷ A) ≫
        (whiskerRightIso (whiskerRightIso (Iso.refl (𝟙_ C)) A ≪≫ β_ (𝟙_ C) A) A ≪≫
          β_ (A ⊗ 𝟙_ C) A).hom =
      Δ[A] ▷ 𝟙_ C ≫ (α_ A A (𝟙_ C)).hom := by
  rw [Iso.inv_comp_eq]
  simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.refl_hom, id_whiskerRight, Category.id_comp,
    braiding_tensorUnit_left, braiding_tensorUnit_factor, comp_whiskerRight, Category.assoc,
    inv_hom_whiskerRight_assoc]
  rw [IsCommComonObj.comul_comm_assoc]
  simp

end Braided

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- A power with the factors behind is the tensor power, read backwards. -/
noncomputable def powReverse (f : (unit : B) ⟶ unit) :
    ∀ n : ℕ, endoPow f n ≅ tensorPow f n
  | 0 => Iso.refl _
  | n + 1 => whiskerRightIso (powReverse f n) f ≪≫ β_ (tensorPow f n) f

/-- Two powers one after the other are one power. -/
def endoPowAdd (f : (unit : B) ⟶ unit) (j : ℕ) :
    ∀ n : ℕ, endoPow f j ⊗ endoPow f n ≅ endoPow f (j + n)
  | 0 => ρ_ (endoPow f j)
  | n + 1 => (α_ (endoPow f j) (endoPow f n) f).symm ≪≫ whiskerRightIso (endoPowAdd f j n) f

/-- Concatenated powers are concatenated tensor powers in the other order. -/
theorem endoPowAdd_powReverse (f : (unit : B) ⟶ unit) (j : ℕ) : ∀ n : ℕ,
    (endoPowAdd f j n).hom ≫ (powReverse f (j + n)).hom =
      ((powReverse f j).hom ⊗ₘ (powReverse f n).hom) ≫
        (β_ (tensorPow f j) (tensorPow f n)).hom ≫ (tensorPowConcatIso f n j).hom
  | 0 => concat_zero _
  | n + 1 => concat_step _ _ _ _ _ (endoPowAdd_powReverse f j n)

/-- The braiding of the two last factors is the exchange of the two first, read backwards. -/
theorem powBraiding_powReverse (f : (unit : B) ⟶ unit) (n : ℕ) :
    (powBraiding f n).hom ≫ (powReverse f (n + 2)).hom =
      (powReverse f (n + 2)).hom ≫ FrobeniusWord.swapHead f n := by
  have h := crossing_step (A := f) (powReverse f n)
  exact ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))).trans h

/-- Reading a shuffle backwards gives the value of a word of exchanges. -/
theorem IsShuffle.isValue {f : (unit : B) ⟶ unit} [MonObj f] [ComonObj f] {n : ℕ}
    {θ : endoPow f n ≅ endoPow f n} (h : IsShuffle f θ) :
    IsValue ((powReverse f n).inv ≫ θ.hom ≫ (powReverse f n).hom) ∧
      IsValue ((powReverse f n).inv ≫ θ.inv ≫ (powReverse f n).hom) := by
  induction h with
  | refl n => simp [IsValue.id]
  | braid n =>
    have hb : (powReverse f (n + 2)).inv ≫ (powBraiding f n).hom ≫ (powReverse f (n + 2)).hom =
        FrobeniusWord.swapHead f n := by
      rw [powBraiding_powReverse, Iso.inv_hom_id_assoc]
    have hb' : (powReverse f (n + 2)).inv ≫ (powBraiding f n).inv ≫ (powReverse f (n + 2)).hom =
        FrobeniusWord.swapHead f n := by
      rw [Iso.inv_comp_eq, Iso.inv_comp_eq, reassoc_of% (powBraiding_powReverse f n),
        FrobeniusWord.swapHead_swapHead, Category.comp_id]
    exact ⟨hb ▸ IsValue.swapAt (0 : Fin (n + 1)), hb' ▸ IsValue.swapAt (0 : Fin (n + 1))⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih ih' =>
    constructor
    · simpa using ih.1.comp ih'.1
    · simpa using ih'.2.comp ih.2
  | @succ n θ _ ih =>
    exact ⟨(behind_step (A := f) (powReverse f n) θ.hom).symm ▸ ih.1.lift,
      (behind_step (A := f) (powReverse f n) θ.inv).symm ▸ ih.2.lift⟩

end Canon.SymmetricMonoidalBicategory
