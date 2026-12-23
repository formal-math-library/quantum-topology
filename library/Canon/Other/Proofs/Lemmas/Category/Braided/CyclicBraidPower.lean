import Canon.Other.Proofs.Lemmas.Category.FSRotation
import Canon.Other.Proofs.Lemmas.Category.Ribbon
import Mathlib.CategoryTheory.Monoidal.Free.Coherence

/-!
# The full power of the cyclic braid

The `n`-th power of the cyclic braid on `n` copies of an object is the twist of their product, so
the rotation of morphisms out of the unit has order dividing `n`. Rebracketings are taken in the
free monoidal category on one generator, where any two with the same ends agree.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The right-bracketed formal power of the generator of the free monoidal category. -/
def freePow : ℕ → FreeMonoidalCategory PUnit.{1}
  | 0 => 𝟙_ _
  | n + 1 => FreeMonoidalCategory.of PUnit.unit ⊗ freePow n

theorem nonempty_freePow_append :
    ∀ (j l n : ℕ), j + l = n → Nonempty (freePow j ⊗ freePow l ⟶ freePow n)
  | 0, l, n, h => by
    obtain rfl : l = n := (Nat.zero_add l).symm.trans h
    exact ⟨(λ_ _).hom⟩
  | j + 1, l, n, h => by
    obtain ⟨n, rfl⟩ : ∃ p, n = p + 1 := ⟨j + l, by omega⟩
    obtain ⟨f⟩ := nonempty_freePow_append j l n (by omega)
    exact ⟨(α_ _ _ _).hom ≫ FreeMonoidalCategory.of PUnit.unit ◁ f⟩

/-- Formal expressions in one generator, read with the generator sent to `X`. -/
abbrev evalWord (X : C) : FreeMonoidalCategory PUnit.{1} ⥤ C :=
  FreeMonoidalCategory.project fun _ => X

lemma evalWord_whiskerLeft (X : C) (W : FreeMonoidalCategory PUnit.{1})
    {V V' : FreeMonoidalCategory PUnit.{1}} (f : V ⟶ V') :
    (evalWord X).map (W ◁ f) = (evalWord X).obj W ◁ (evalWord X).map f := by
  induction f using Quotient.inductionOn
  rfl

lemma evalWord_whiskerRight (X : C) {V V' : FreeMonoidalCategory PUnit.{1}} (f : V ⟶ V')
    (W : FreeMonoidalCategory PUnit.{1}) :
    (evalWord X).map (f ▷ W) = (evalWord X).map f ▷ (evalWord X).obj W := by
  induction f using Quotient.inductionOn
  rfl

/-- The formal power read in the category is the tensor power. -/
def evalFreePowIso (X : C) : ∀ n, (evalWord X).obj (freePow n) ≅ tensorPow X n
  | 0 => Iso.refl _
  | n + 1 => whiskerLeftIso X (evalFreePowIso X n)

theorem exists_evalWord_map_eq_succIso (X : C) : ∀ n, ∃ σ : freePow n ⊗ FreeMonoidalCategory.of
    PUnit.unit ⟶ freePow (n + 1),
      (evalWord X).map σ ≫ (evalFreePowIso X (n + 1)).hom =
        (evalFreePowIso X n).hom ▷ X ≫ (tensorPowSuccIso X n).hom
  | 0 => by
    refine ⟨(λ_ _).hom ≫ (ρ_ _).inv, ?_⟩
    change ((λ_ X).hom ≫ (ρ_ X).inv) ≫ X ◁ 𝟙 (𝟙_ C) = 𝟙 (𝟙_ C) ▷ X ≫ (λ_ X).hom ≫ (ρ_ X).inv
    simp
  | n + 1 => by
    obtain ⟨σ, hσ⟩ := exists_evalWord_map_eq_succIso X n
    refine ⟨(α_ _ _ _).hom ≫ FreeMonoidalCategory.of PUnit.unit ◁ σ, ?_⟩
    have step : ∀ {P Q R : C} (s : P ⊗ X ⟶ Q) (e : Q ⟶ R) {T : C} (u : P ⟶ T) (w : T ⊗ X ⟶ R),
        s ≫ e = u ▷ X ≫ w → ((α_ X P X).hom ≫ X ◁ s) ≫ X ◁ e =
          (X ◁ u) ▷ X ≫ (α_ X T X).hom ≫ X ◁ w := fun s e T u w hw => by
      rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hw,
        MonoidalCategory.whiskerLeft_comp, associator_naturality_middle_assoc]
    erw [Functor.map_comp, evalWord_whiskerLeft]
    exact step _ _ _ _ hσ

variable [BraidedCategory C] [RightRigidCategory C] [RibbonCategory C]

open RibbonCategory (twist twist_naturality)

/-- Moving one factor and then a block past a third is moving their product past it. -/
lemma braiding_twist_step (X P B : C) :
    (α_ X P B).hom ≫ (β_ X (P ⊗ B)).hom ≫ (P ⊗ B) ◁ (twist X).hom ≫ (α_ P B X).hom ≫
        (β_ P (B ⊗ X)).hom ≫ (B ⊗ X) ◁ (twist P).hom ≫ (α_ B X P).hom =
      (β_ (X ⊗ P) B).hom ≫ B ◁ (twist (X ⊗ P)).hom := by
  have h : (β_ (X ⊗ P) B).hom ≫ B ◁ (β_ X P).hom = (β_ X P).hom ▷ B ≫ (β_ (P ⊗ X) B).hom :=
    (BraidedCategory.braiding_naturality_left _ _).symm
  rw [RibbonCategory.twist_tensor, tensorHom_def, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, reassoc_of% h]
  simp [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    BraidedCategory.braiding_naturality_right]
  simp

/-- The induction step for the powers of the cyclic braid. -/
lemma braidPow_step {X P B Q T W B' : C} (a : P ⊗ B ⟶ Q) (u : Q ⟶ T) (sc : T ⊗ X ⟶ X ⊗ T)
    (s : Q ⊗ X ⟶ W) (v : W ⟶ X ⊗ T) (t : B ⊗ X ⟶ B') (a₁ : P ⊗ B' ⟶ W) (a₂ : B' ⊗ P ⟶ W)
    (c : X ⊗ T ⟶ X ⊗ T) (hs : s ≫ v = u ▷ X ≫ sc)
    (he : a ▷ X ≫ s = (α_ P B X).hom ≫ P ◁ t ≫ a₁)
    (hc : (a₁ ≫ v) ≫ c = (β_ P B').hom ≫ B' ◁ (twist P).hom ≫ a₂ ≫ v) :
    (((α_ X P B).hom ≫ X ◁ a) ≫ X ◁ u) ≫ ((β_ X T).hom ≫ T ◁ (twist X).hom ≫ sc) ≫ c =
      (β_ (X ⊗ P) B).hom ≫ B ◁ (twist (X ⊗ P)).hom ≫ ((α_ B X P).inv ≫ t ▷ P ≫ a₂) ≫ v := by
  rw [← reassoc_of% braiding_twist_step X P B]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, BraidedCategory.braiding_naturality_right_assoc,
    ← whisker_exchange_assoc]
  rw [← reassoc_of% hs, reassoc_of% he]
  simp only [Category.assoc] at hc
  rw [hc, BraidedCategory.braiding_naturality_right_assoc, ← whisker_exchange_assoc]

/-- A power of the cyclic braid moves a block to the other end and twists it. -/
theorem evalWord_comp_cyclicBraid_pow (X : C) (m : ℕ) :
    ∀ (j l : ℕ), j + l = m + 1 → ∀ (h : freePow j ⊗ freePow l ⟶ freePow (m + 1))
      (h' : freePow l ⊗ freePow j ⟶ freePow (m + 1)),
      ((evalWord X).map h ≫ (evalFreePowIso X (m + 1)).hom) ≫
          (End.of (cyclicBraid X m) ^ j : End (X ⊗ tensorPow X m)) =
        (β_ ((evalWord X).obj (freePow j)) ((evalWord X).obj (freePow l))).hom ≫
          (evalWord X).obj (freePow l) ◁ (twist ((evalWord X).obj (freePow j))).hom ≫
            (evalWord X).map h' ≫ (evalFreePowIso X (m + 1)).hom
  | 0, l, _, h, h' => by
    obtain rfl : h = (λ_ _).hom ≫ (ρ_ _).inv ≫ h' := Subsingleton.elim _ _
    change _ = (β_ (𝟙_ C) _).hom ≫ _ ◁ (twist (𝟙_ C)).hom ≫ _
    rw [pow_zero, End.one_def]
    erw [Category.comp_id]
    rw [braiding_tensorUnit_left, RibbonCategory.twist_tensorUnit]
    erw [Functor.map_comp, Functor.map_comp]
    simp only [Iso.refl_hom, MonoidalCategory.whiskerLeft_id, Category.assoc]
    erw [Category.id_comp]
    rfl
  | j + 1, l, hjl, h, h' => by
    obtain ⟨h1⟩ := nonempty_freePow_append j l m (by omega)
    obtain ⟨σ, hσ⟩ := exists_evalWord_map_eq_succIso X m
    obtain ⟨τ, -⟩ := exists_evalWord_map_eq_succIso X l
    obtain ⟨h3⟩ := nonempty_freePow_append j (l + 1) (m + 1) (by omega)
    obtain ⟨h3'⟩ := nonempty_freePow_append (l + 1) j (m + 1) (by omega)
    have ih := evalWord_comp_cyclicBraid_pow X m j (l + 1) (by omega) h3 h3'
    obtain rfl : h = (α_ _ _ _).hom ≫ FreeMonoidalCategory.of PUnit.unit ◁ h1 :=
      Subsingleton.elim _ _
    obtain rfl : h' = (α_ _ _ _).inv ≫ τ ▷ freePow j ≫ h3' := Subsingleton.elim _ _
    have e : h1 ▷ FreeMonoidalCategory.of PUnit.unit ≫ σ =
        (α_ _ _ _).hom ≫ freePow j ◁ τ ≫ h3 := Subsingleton.elim _ _
    have e' := congrArg (evalWord X).map e
    simp only [Functor.map_comp, evalWord_whiskerLeft, evalWord_whiskerRight] at e'
    erw [Functor.map_comp, evalWord_whiskerLeft, Functor.map_comp, Functor.map_comp,
      evalWord_whiskerRight]
    rw [pow_succ, End.mul_def]
    exact braidPow_step _ _ _ _ _ _ _ _ _ hσ e' ih

/-- The `n`-th power of the cyclic braid on `n` factors is the twist of their product. -/
theorem cyclicBraid_pow_self (X : C) (m : ℕ) :
    (End.of (cyclicBraid X m) ^ (m + 1) : End (X ⊗ tensorPow X m)) =
      (twist (X ⊗ tensorPow X m)).hom := by
  have key : ∀ {Y Z : C} (u : Y ≅ Z) (c : Z ⟶ Z), ((ρ_ Y).hom ≫ u.hom) ≫ c =
      (β_ Y (𝟙_ C)).hom ≫ 𝟙_ C ◁ (twist Y).hom ≫ (λ_ Y).hom ≫ u.hom → c = (twist Z).hom := by
    intro Y Z u c h
    rw [← cancel_epi u.hom, twist_naturality, ← cancel_epi (ρ_ Y).hom, ← Category.assoc, h,
      braiding_tensorUnit_right]
    simp
  exact key _ _ (evalWord_comp_cyclicBraid_pow X m (m + 1) 0 rfl (ρ_ _).hom (λ_ _).hom)

end Canon
