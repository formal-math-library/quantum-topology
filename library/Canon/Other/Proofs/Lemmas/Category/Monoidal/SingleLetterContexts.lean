import Canon.Other.Proofs.Lemmas.Category.Monoidal.PairContexts

/-!
# Matchings of two and of four copies of one letter

In a symmetric monoidal category let elbows on one letter satisfy the zigzag equations and be
unchanged by turning. A matching of two copies is the evaluation times circles, and a matching of
four copies is one of three times circles: separate, crossed, or crossed after turning the last
two.

## Main results

* `MonoidalElbows.IsMatching.eq_two_letter`, `MonoidalElbows.IsMatching.eq_four_letter`.
-/

namespace Canon.MonoidalElbows

open CategoryTheory MonoidalCategory

universe v u o

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

section Objects

variable {A : C} {e : A ⊗ A ⟶ 𝟙_ C} {c : 𝟙_ C ⟶ A ⊗ A} (he : (β_ A A).hom ≫ e = e)

/-- Exchanging the last two of four letters twice does nothing. -/
@[reassoc]
theorem turn_third_twice (X : C) :
    A ◁ A ◁ swap A A X ≫ A ◁ A ◁ swap A A X = 𝟙 _ := by
  simp [← whiskerLeft_comp, swap_swap]

/-- The crossed removal, with the exchanges written on the first letters. -/
@[reassoc]
theorem crossed_eq_first (X : C) :
    swap A A (A ⊗ A ⊗ X) ≫ A ◁ swap A A (A ⊗ X) ≫ evFirst e (A ⊗ A ⊗ X) ≫ evFirst e X =
      A ◁ evFirst e (A ⊗ X) ≫ evFirst e X := by
  rw [whiskerLeft_evFirst e A]
  simp

include he

/-- Exchanging two letters before removing them does nothing. -/
@[reassoc]
theorem swap_evFirst (X : C) : swap A A X ≫ evFirst e X = evFirst e X := by
  simp only [swap, evFirst, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, he]

/-- Exchanging the third and fourth letters before removing both pairs separately does nothing. -/
@[reassoc]
theorem swap_third_separate (X : C) :
    A ◁ A ◁ swap A A X ≫ evFirst e (A ⊗ A ⊗ X) ≫ evFirst e X =
      evFirst e (A ⊗ A ⊗ X) ≫ evFirst e X := by
  rw [evFirst_naturality_assoc, swap_evFirst he]

/-- The crossed removal, with the exchanges written on the last letters. -/
@[reassoc]
theorem crossed_eq_last (X : C) :
    A ◁ A ◁ swap A A X ≫ A ◁ swap A A (A ⊗ X) ≫ evFirst e (A ⊗ A ⊗ X) ≫ evFirst e X =
      A ◁ evFirst e (A ⊗ X) ≫ evFirst e X := by
  have h := crossed_eq (obj := fun _ : Unit => A) (a := ()) (b := ()) (e := e) X
  simp only [whiskerLeft_comp, Category.assoc, swap_evFirst he] at h
  rw [h, ← whiskerLeft_comp_assoc, swap_evFirst he]

/-- The crossed removal is kept by exchanging the middle letters. -/
@[reassoc]
theorem swap_second_crossed (X : C) :
    A ◁ swap A A (A ⊗ X) ≫ A ◁ evFirst e (A ⊗ X) ≫ evFirst e X =
      A ◁ evFirst e (A ⊗ X) ≫ evFirst e X := by
  rw [← whiskerLeft_comp_assoc, swap_evFirst he]

/-- Exchanging the middle letters before removing both pairs separately turns the crossed
removal. -/
@[reassoc]
theorem swap_second_separate (X : C) :
    A ◁ swap A A (A ⊗ X) ≫ evFirst e (A ⊗ A ⊗ X) ≫ evFirst e X =
      A ◁ A ◁ swap A A X ≫ A ◁ evFirst e (A ⊗ X) ≫ evFirst e X := by
  rw [← crossed_eq_last he, turn_third_twice_assoc]

/-- Exchanging the first letters turns the crossed removal. -/
@[reassoc]
theorem swap_first_crossed (X : C) :
    swap A A (A ⊗ A ⊗ X) ≫ A ◁ evFirst e (A ⊗ X) ≫ evFirst e X =
      A ◁ A ◁ swap A A X ≫ A ◁ evFirst e (A ⊗ X) ≫ evFirst e X := by
  rw [← swap_second_separate he, ← crossed_eq_first, swap_swap_assoc]

/-- Exchanging the middle letters of the turned crossed removal separates the pairs. -/
@[reassoc]
theorem swap_second_turned (X : C) :
    A ◁ swap A A (A ⊗ X) ≫ A ◁ A ◁ swap A A X ≫ A ◁ evFirst e (A ⊗ X) ≫ evFirst e X =
      evFirst e (A ⊗ A ⊗ X) ≫ evFirst e X := by
  rw [← swap_second_separate he, ← whiskerLeft_comp_assoc, swap_swap, whiskerLeft_id,
    Category.id_comp]

/-- Exchanging the first letters of the turned crossed removal crosses it back. -/
@[reassoc]
theorem swap_first_turned (X : C) :
    swap A A (A ⊗ A ⊗ X) ≫ A ◁ A ◁ swap A A X ≫ A ◁ evFirst e (A ⊗ X) ≫ evFirst e X =
      A ◁ evFirst e (A ⊗ X) ≫ evFirst e X := by
  rw [← swap_first_crossed he, swap_swap_assoc]

/-- Turning the second pair before the crossed removal is turning the first. -/
theorem turn_crossed :
    (A ⊗ A) ◁ (β_ A A).hom ≫ (α_ (A ⊗ A) A A).inv ≫
        ((α_ A A A).hom ≫ A ◁ e ≫ (ρ_ A).hom) ▷ A ≫ e =
      (β_ A A).hom ▷ (A ⊗ A) ≫ (α_ (A ⊗ A) A A).inv ≫
        ((α_ A A A).hom ≫ A ◁ e ≫ (ρ_ A).hom) ▷ A ≫ e := by
  have h := ((ρ_ _).inv ≫ (α_ (A ⊗ A) (A ⊗ A) (𝟙_ C)).hom ≫
      (A ⊗ A) ◁ (α_ A A (𝟙_ C)).hom ≫ (α_ A A (A ⊗ A ⊗ 𝟙_ C)).hom) ≫=
      (swap_first_crossed he (𝟙_ C)).symm
  refine Eq.trans ?_ (h.trans ?_) <;>
    · simp only [swap, evFirst]
      monoidal

/-- A pair inserted behind a point, turned against it and removed, is the zigzag. -/
theorem insert_turn_fold (c : 𝟙_ C ⟶ A ⊗ A) :
    ((ρ_ A).inv ≫ A ◁ c ≫ (α_ A A A).inv) ≫ (β_ A A).hom ▷ A ≫
        ((α_ A A A).hom ≫ A ◁ e ≫ (ρ_ A).hom) =
      (λ_ A).inv ≫ c ▷ A ≫ (α_ A A A).hom ≫ A ◁ e ≫ (ρ_ A).hom := by
  conv_lhs => rw [← he, whiskerLeft_comp]
  have h : (α_ A A A).inv ≫ (β_ A A).hom ▷ A ≫ (α_ A A A).hom ≫ A ◁ (β_ A A).hom =
      (β_ A (A ⊗ A)).hom ≫ (α_ A A A).hom := by simp
  simp only [Category.assoc]
  rw [reassoc_of% h, BraidedCategory.braiding_naturality_right_assoc, braiding_tensorUnit_right]
  simp

end Objects

/-- A morphism out of the unit into a product with a self-dual object factors through the
coevaluation. -/
theorem IsZigzag.exists_eq_coev {A : C} {e : A ⊗ A ⟶ 𝟙_ C} {c : 𝟙_ C ⟶ A ⊗ A}
    (h : IsZigzag e c) (hc : c ≫ (β_ A A).hom = c) {W : C} (f : 𝟙_ C ⟶ A ⊗ W) :
    ∃ m : A ⟶ W, f = c ≫ A ◁ m := by
  let : ExactPairing A A := h.exactPairing
  let φ := tensorLeftHomEquiv (𝟙_ C) A A W
  refine ⟨(ρ_ A).inv ≫ φ.symm f, ?_⟩
  have hη : η_ A A = c := hc
  conv_lhs => rw [← φ.apply_symm_apply f]
  rw [← hη]
  simp only [φ, tensorLeftHomEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  monoidal

/-- A pair inserted behind a point, turned against it and removed, is the point. -/
theorem IsZigzag.insert_turn_fold {A : C} {e : A ⊗ A ⟶ 𝟙_ C} {c : 𝟙_ C ⟶ A ⊗ A}
    (h : IsZigzag e c) (he : (β_ A A).hom ≫ e = e) (hc : c ≫ (β_ A A).hom = c) :
    ((ρ_ A).inv ≫ A ◁ c ≫ (α_ A A A).inv) ≫ (𝟙 (A ⊗ A) ≫ (β_ A A).hom) ▷ A ≫
        ((α_ A A A).hom ≫ A ◁ e ≫ (ρ_ A).hom) = 𝟙 A := by
  rw [Category.id_comp, MonoidalElbows.insert_turn_fold he]
  simpa [hc] using h.snd

/-- A pair inserted behind a point, with elbows in between, turned and removed, is the point. -/
theorem IsZigzag.insert_elbows_fold {A : C} {e : A ⊗ A ⟶ 𝟙_ C} {c : 𝟙_ C ⟶ A ⊗ A}
    (h : IsZigzag e c) (hc : c ≫ (β_ A A).hom = c) :
    ((ρ_ A).inv ≫ A ◁ c ≫ (α_ A A A).inv) ≫ ((e ≫ c) ≫ (β_ A A).hom) ▷ A ≫
        ((α_ A A A).hom ≫ A ◁ e ≫ (ρ_ A).hom) = 𝟙 A := by
  have h₁ : (ρ_ A).inv ≫ A ◁ c ≫ (α_ A A A).inv ≫ e ▷ A ≫ (λ_ A).hom = 𝟙 A := by
    simpa [hc] using h.fst
  have h₂ : (λ_ A).inv ≫ c ▷ A ≫ (α_ A A A).hom ≫ A ◁ e ≫ (ρ_ A).hom = 𝟙 A := by
    simpa [hc] using h.snd
  calc _ = ((ρ_ A).inv ≫ A ◁ c ≫ (α_ A A A).inv ≫ e ▷ A ≫ (λ_ A).hom) ≫
        (λ_ A).inv ≫ c ▷ A ≫ (α_ A A A).hom ≫ A ◁ e ≫ (ρ_ A).hom := by
        rw [Category.assoc e c, hc]; simp
    _ = 𝟙 A := by rw [h₁, h₂, Category.comp_id]

omit [SymmetricCategory C] in
/-- An inserted pair, rebracketed, is the pair after a right unitor. -/
theorem inserted_associator (A : C) (c : 𝟙_ C ⟶ A ⊗ A) :
    ((ρ_ A).inv ≫ A ◁ c ≫ (α_ A A A).inv) ≫ (α_ A A A).hom = (ρ_ A).inv ≫ A ◁ c := by
  simp

/-- A pair inserted behind two points and folded with the second leaves the two points. -/
theorem IsZigzag.insert_behind_fold {A : C} {e : A ⊗ A ⟶ 𝟙_ C} {c : 𝟙_ C ⟶ A ⊗ A}
    (h : IsZigzag e c) (hc : c ≫ (β_ A A).hom = c) :
    (ρ_ (A ⊗ A)).inv ≫ (A ⊗ A) ◁ c ≫ (α_ (A ⊗ A) A A).inv ≫
        ((α_ A A A).hom ≫ A ◁ e ≫ (ρ_ A).hom) ▷ A = 𝟙 (A ⊗ A) := by
  have h₁ : (ρ_ A).inv ≫ A ◁ c ≫ (α_ A A A).inv ≫ e ▷ A ≫ (λ_ A).hom = 𝟙 A := by
    simpa [hc] using h.fst
  calc _ = A ◁ ((ρ_ A).inv ≫ A ◁ c ≫ (α_ A A A).inv ≫ e ▷ A ≫ (λ_ A).hom) := by monoidal
    _ = _ := by rw [h₁, whiskerLeft_id]

omit [SymmetricCategory C] in
/-- A rebracketing done and undone does nothing. -/
theorem rebracketed_twice {W : C} (X Y Z : C) (f : W ⟶ X ⊗ Y ⊗ Z) :
    f = (f ≫ (α_ X Y Z).inv) ≫ (α_ X Y Z).hom := by
  simp

variable {O : Type o} {obj : O → C} {a : O} {e : obj a ⊗ obj a ⟶ 𝟙_ C}
  {c : 𝟙_ C ⟶ obj a ⊗ obj a}

/-- A matching of two copies of a letter is the evaluation times circles. -/
theorem IsMatching.eq_two_letter (he : (β_ (obj a) (obj a)).hom ≫ e = e)
    {g : nest obj [a, a] ⟶ 𝟙_ C} (h : IsMatching obj e c g) :
    ∃ n : ℕ, g = evFirst e (nest obj []) ≫ (End.of (c ≫ e) ^ n) := by
  obtain ⟨L₀, L', B₁, B₂, g', hg', rfl⟩ := h.exists_pull (by simp)
  cases B₁ with
  | head =>
    cases B₂ with
    | head =>
      obtain ⟨n, rfl⟩ := hg'.exists_eq_pow rfl
      exact ⟨n, by simp [Pull.hom]⟩
    | cons _ B => cases B
  | cons _ B =>
    cases B with
    | head =>
      cases B₂ with
      | head =>
        obtain ⟨n, rfl⟩ := hg'.exists_eq_pow rfl
        exact ⟨n, by simp [Pull.hom, swap_evFirst_assoc he]⟩
      | cons _ B => cases B
    | cons _ B => cases B

/-- A matching of four copies of a letter removes them separately, crossed, or crossed after
turning the last two, times circles. -/
theorem IsMatching.eq_four_letter (he : (β_ (obj a) (obj a)).hom ≫ e = e)
    {g : nest obj [a, a, a, a] ⟶ 𝟙_ C} (h : IsMatching obj e c g) :
    ∃ n : ℕ,
      g = evFirst e (nest obj [a, a]) ≫ evFirst e (nest obj []) ≫ (End.of (c ≫ e) ^ n) ∨
      g = obj a ◁ evFirst e (nest obj [a]) ≫ evFirst e (nest obj []) ≫
        (End.of (c ≫ e) ^ n) ∨
      g = obj a ◁ obj a ◁ swap (obj a) (obj a) (nest obj []) ≫
        obj a ◁ evFirst e (nest obj [a]) ≫ evFirst e (nest obj []) ≫
        (End.of (c ≫ e) ^ n) := by
  obtain ⟨L₀, L', B₁, B₂, g', hg', rfl⟩ := h.exists_pull (by simp)
  rcases B₁ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, B⟩⟩⟩⟩ <;>
    first
      | cases B
      | (rcases B₂ with _ | ⟨_, _ | ⟨_, _ | ⟨_, B⟩⟩⟩ <;>
          first
            | cases B
            | (obtain ⟨n, rfl⟩ := hg'.eq_two_letter he
               refine ⟨n, ?_⟩
               simp only [Pull.hom, whiskerLeft_id, Category.id_comp,
                 whiskerLeft_comp, Category.assoc, nest]
               simp only [swap_evFirst_assoc he, swap_third_separate_assoc he,
                 swap_second_crossed_assoc he, swap_second_separate_assoc he,
                 swap_first_crossed_assoc he, swap_second_turned_assoc he,
                 swap_first_turned_assoc he, turn_third_twice_assoc, true_or, or_true]))

section Charts

variable {A : C} (K : (A ⊗ A) ⊗ (A ⊗ A) ⟶ 𝟙_ C) (e : A ⊗ A ⟶ 𝟙_ C) (u : 𝟙_ C ⟶ 𝟙_ C)

omit [SymmetricCategory C] in
/-- A morphism from two pairs, read on the list of their letters, removes them crossed, without
turning. -/
theorem eq_crossedLetter_of_chart
    (h : (((α_ (A ⊗ A) (A ⊗ A) (𝟙_ C)) ≪≫
          whiskerLeftIso (A ⊗ A) (α_ A A (𝟙_ C) ≪≫ whiskerLeftIso A (Iso.refl _) ≪≫ Iso.refl _) ≪≫
          (α_ A A (A ⊗ A ⊗ 𝟙_ C) ≪≫ whiskerLeftIso A (Iso.refl _) ≪≫ Iso.refl _)).inv ≫
        K ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom) ≫ 𝟙 _ =
      A ◁ evFirst e (A ⊗ 𝟙_ C) ≫ evFirst e (𝟙_ C) ≫ u) :
    K = ((α_ (A ⊗ A) A A).inv ≫
      ((α_ A A A).hom ≫ A ◁ e ≫ (ρ_ A).hom) ▷ A ≫ e) ≫ u := by
  have h' := ((ρ_ _).inv ≫ (α_ (A ⊗ A) (A ⊗ A) (𝟙_ C)).hom ≫
      (A ⊗ A) ◁ (α_ A A (𝟙_ C)).hom ≫ (α_ A A (A ⊗ A ⊗ 𝟙_ C)).hom) ≫= h
  refine Eq.trans ?_ (h'.trans ?_)
  · simp [unitors_equal]
  · simp only [evFirst]
    monoidal

/-- A morphism from two pairs, read on the list of their letters, turns the second and removes
them crossed. -/
theorem eq_turned_of_chart
    (h : (((α_ (A ⊗ A) (A ⊗ A) (𝟙_ C)) ≪≫
          whiskerLeftIso (A ⊗ A) (α_ A A (𝟙_ C) ≪≫ whiskerLeftIso A (Iso.refl _) ≪≫ Iso.refl _) ≪≫
          (α_ A A (A ⊗ A ⊗ 𝟙_ C) ≪≫ whiskerLeftIso A (Iso.refl _) ≪≫ Iso.refl _)).inv ≫
        K ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom) ≫ 𝟙 _ =
      A ◁ A ◁ swap A A (𝟙_ C) ≫ A ◁ evFirst e (A ⊗ 𝟙_ C) ≫ evFirst e (𝟙_ C) ≫ u) :
    K = ((A ⊗ A) ◁ (β_ A A).hom ≫ (α_ (A ⊗ A) A A).inv ≫
      ((α_ A A A).hom ≫ A ◁ e ≫ (ρ_ A).hom) ▷ A ≫ e) ≫ u := by
  have h' := ((ρ_ _).inv ≫ (α_ (A ⊗ A) (A ⊗ A) (𝟙_ C)).hom ≫
      (A ⊗ A) ◁ (α_ A A (𝟙_ C)).hom ≫ (α_ A A (A ⊗ A ⊗ 𝟙_ C)).hom) ≫= h
  refine Eq.trans ?_ (h'.trans ?_)
  · simp [unitors_equal]
  · simp only [evFirst, swap]
    monoidal

end Charts

end Canon.MonoidalElbows
