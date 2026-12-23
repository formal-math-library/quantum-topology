import Canon.Other.Proofs.Lemmas.Category.Monoidal.ClosedComposites
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Morphisms into and out of one pair and two pairs of letters

In a symmetric monoidal category with zigzag elbows on two different letters, a matching of one
pair of letters is the evaluation times circles, a matching of two pairs is one of two times
circles, and a morphism out of the unit into a product with a pair factors through two inserted
pairs.

## Main definitions

* `MonoidalElbows.doubleCoev`, `MonoidalElbows.pairsSeparate`, `MonoidalElbows.pairsCrossed`.

## Main results

* `MonoidalElbows.IsMatching.eq_two`, `MonoidalElbows.IsMatching.eq_four`.
* `MonoidalElbows.IsZigzag.exists_eq_doubleCoev`.
-/

namespace Canon.MonoidalElbows

open CategoryTheory MonoidalCategory

universe v u o

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

section Objects

variable {A B : C} (e : A ⊗ B ⟶ 𝟙_ C) (c : 𝟙_ C ⟶ A ⊗ B)

/-- Two inserted pairs, the second turned and between the legs of the first. -/
def doubleCoev : 𝟙_ C ⟶ (A ⊗ B) ⊗ (A ⊗ B) :=
  c ≫ ((ρ_ A).inv ≫ A ◁ (c ≫ (β_ A B).hom) ≫ (α_ A B A).inv) ▷ B ≫ (α_ (A ⊗ B) A B).hom

/-- Each pair is removed. -/
def pairsSeparate : (A ⊗ B) ⊗ (A ⊗ B) ⟶ 𝟙_ C :=
  (e ⊗ₘ e) ≫ (λ_ (𝟙_ C)).hom

/-- The two inner letters are removed turned, and then the outer ones. -/
def pairsCrossed : (A ⊗ B) ⊗ (A ⊗ B) ⟶ 𝟙_ C :=
  (α_ (A ⊗ B) A B).inv ≫
    ((α_ A B A).hom ≫ A ◁ ((β_ B A).hom ≫ e) ≫ (ρ_ A).hom) ▷ B ≫ e

variable {e c}

omit [SymmetricCategory C] in
/-- Removing both pairs separately is removing the second and then the first. -/
theorem pairsSeparate_eq (e : A ⊗ B ⟶ 𝟙_ C) :
    pairsSeparate e = (A ⊗ B) ◁ e ≫ e ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom := by
  simp [pairsSeparate, tensorHom_def']

omit [SymmetricCategory C] in
/-- Removing a pair before the unit is the evaluation. -/
theorem rightUnitor_inv_evaluation (e : A ⊗ B ⟶ 𝟙_ C) :
    (ρ_ (A ⊗ B)).inv ≫ e ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom = e := by
  simp [unitors_equal]

/-- A coevaluation turned twice is itself. -/
theorem turn_turn (c : 𝟙_ C ⟶ A ⊗ B) : (c ≫ (β_ A B).hom) ≫ (β_ B A).hom = c := by
  simp

/-- An inserted turned pair, rebracketed, is the pair after a right unitor. -/
theorem insertion_associator (X : C) (c : 𝟙_ C ⟶ A ⊗ B) :
    ((ρ_ X).inv ≫ X ◁ (c ≫ (β_ A B).hom) ≫ (α_ X B A).inv) ≫ (α_ X B A).hom =
      (ρ_ X).inv ≫ X ◁ (c ≫ (β_ A B).hom) := by
  simp

/-- The elbows, the coevaluation turned, pair the second object with the first exactly. -/
@[instance_reducible]
def IsZigzag.exactPairing (h : IsZigzag e c) : ExactPairing B A where
  coevaluation' := c ≫ (β_ A B).hom
  evaluation' := e
  coevaluation_evaluation' := by
    have := h.fst
    rw [← cancel_epi (ρ_ A).inv, ← cancel_mono (λ_ A).hom]
    simpa using this
  evaluation_coevaluation' := by
    have := h.snd
    rw [← cancel_epi (λ_ B).inv, ← cancel_mono (ρ_ B).hom]
    simpa using this

/-- A morphism out of the unit into a product with a pair factors through two inserted pairs. -/
theorem IsZigzag.exists_eq_doubleCoev (h : IsZigzag e c) {W : C}
    (f : 𝟙_ C ⟶ (A ⊗ B) ⊗ W) :
    ∃ m : A ⊗ B ⟶ W, f = doubleCoev c ≫ (A ⊗ B) ◁ m := by
  let : ExactPairing B A := h.exactPairing
  let : ExactPairing A B := BraidedCategory.exactPairing_swap B A
  let φ := tensorLeftHomEquiv (𝟙_ C) (A ⊗ B) (A ⊗ B) W
  refine ⟨(ρ_ (A ⊗ B)).inv ≫ φ.symm f, ?_⟩
  have hη : η_ (A ⊗ B) (A ⊗ B) = doubleCoev c := by
    change (η_ A B ⊗≫ (A ◁ η_ B A) ▷ B ⊗≫ 𝟙 _) = _
    have h₁ : η_ A B = c := by
      change (c ≫ (β_ A B).hom) ≫ (β_ A B).inv = c
      simp
    rw [h₁]
    change c ⊗≫ (A ◁ (c ≫ (β_ A B).hom)) ▷ B ⊗≫ 𝟙 _ = _
    simp only [doubleCoev]
    monoidal
  conv_lhs => rw [← φ.apply_symm_apply f]
  rw [← hη]
  simp only [φ, tensorLeftHomEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  monoidal

/-- Removing the second pair of two inserted ones leaves the first. -/
theorem IsZigzag.doubleCoev_evaluation (h : IsZigzag e c) :
    doubleCoev c ≫ (A ⊗ B) ◁ e = c ≫ (ρ_ (A ⊗ B)).inv :=
  calc doubleCoev c ≫ (A ⊗ B) ◁ e
      = c ⊗≫ A ◁ ((λ_ B).inv ≫ (c ≫ (β_ A B).hom) ▷ B ≫ (α_ B A B).hom ≫ B ◁ e ≫
          (ρ_ B).hom) ⊗≫ 𝟙 _ := by
        simp only [doubleCoev]; monoidal
    _ = c ≫ (ρ_ (A ⊗ B)).inv := by rw [h.snd]; monoidal

end Objects

variable {O : Type o} {obj : O → C} {a b : O} {e : obj a ⊗ obj b ⟶ 𝟙_ C}
  {c : 𝟙_ C ⟶ obj a ⊗ obj b}

/-- A matching of at least one letter removes one pair last. -/
theorem IsMatching.exists_pull {L : List O} {g : nest obj L ⟶ 𝟙_ C}
    (h : IsMatching obj e c g) (hL : L ≠ []) :
    ∃ (L₀ L' : List O) (B₁ : Pull a L L₀) (B₂ : Pull b L₀ L') (g' : nest obj L' ⟶ 𝟙_ C),
      IsMatching obj e c g' ∧
        g = B₁.hom obj ≫ obj a ◁ B₂.hom obj ≫ evFirst e (nest obj L') ≫ g' := by
  induction h with
  | nil => exact absurd rfl hL
  | circle _ ih =>
    obtain ⟨L₀, L', B₁, B₂, g', hg', rfl⟩ := ih hL
    exact ⟨L₀, L', B₁, B₂, g' ≫ c ≫ e, hg'.circle, by simp⟩
  | @ev L g hg _ => exact ⟨_, _, .head _, .head _, g, hg, by simp [Pull.hom]⟩
  | @exchange L L₁ p g hp hg ih =>
    have hL₁ : L₁ ≠ [] := fun e₁ => hL (List.length_eq_zero_iff.1 (by
      rw [hp.length_eq, e₁]; rfl))
    obtain ⟨L₀, L', B₁, B₂, g', hg', rfl⟩ := ih hL₁
    obtain ⟨M₀, C₁, π₁, hπ₁, e₁⟩ := (hp.comp B₁.isExchange).factor
    obtain ⟨M₁, C₂, π₂, hπ₂, e₂⟩ := (hπ₁.comp B₂.isExchange).factor
    refine ⟨M₀, M₁, C₁, C₂, π₂ ≫ g', hg'.exchange hπ₂, ?_⟩
    rw [reassoc_of% e₁, ← whiskerLeft_comp_assoc, e₂, whiskerLeft_comp, Category.assoc,
      evFirst_naturality_assoc]

variable (hab : a ≠ b)

include hab in
/-- A matching of one pair is the evaluation times circles. -/
theorem IsMatching.eq_two {g : nest obj [a, b] ⟶ 𝟙_ C} (h : IsMatching obj e c g) :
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
    | head => exact absurd rfl hab
    | cons _ B => cases B

omit hab in
/-- A crossing of two pairs, written with the letters of the third and second places removed
first. -/
@[reassoc]
theorem crossed_eq (X : C) :
    obj a ◁ (obj b ◁ swap (obj a) (obj b) X ≫ swap (obj b) (obj b) (obj a ⊗ X)) ≫
        evFirst e (obj b ⊗ (obj a ⊗ X)) ≫ swap (obj b) (obj a) X ≫ evFirst e X =
      obj a ◁ swap (obj b) (obj a) (obj b ⊗ X) ≫ obj a ◁ evFirst e (obj b ⊗ X) ≫
        evFirst e X := by
  rw [← evFirst_naturality_assoc, ← evFirst_naturality e (evFirst e X)]
  simp only [← whiskerLeft_comp_assoc]
  congr 2
  rw [whiskerLeft_evFirst]
  simp only [Category.assoc]
  rw [reassoc_of% swap_braid (obj b) (obj b) (obj a) X]
  simp only [← whiskerLeft_comp_assoc]
  simp

include hab in
/-- A matching of two pairs removes them separately or crossed, times circles. -/
theorem IsMatching.eq_four {g : nest obj [a, b, a, b] ⟶ 𝟙_ C} (h : IsMatching obj e c g) :
    ∃ n : ℕ,
      g = evFirst e (nest obj [a, b]) ≫ evFirst e (nest obj []) ≫ (End.of (c ≫ e) ^ n) ∨
      g = obj a ◁ swap (obj b) (obj a) (nest obj [b]) ≫ obj a ◁ evFirst e (nest obj [b]) ≫
        evFirst e (nest obj []) ≫ (End.of (c ≫ e) ^ n) := by
  obtain ⟨L₀, L', B₁, B₂, g', hg', rfl⟩ := h.exists_pull (by simp)
  cases B₁ with
  | head =>
    cases B₂ with
    | head =>
      obtain ⟨n, rfl⟩ := hg'.eq_two hab
      exact ⟨n, .inl (by simp [Pull.hom])⟩
    | cons _ B =>
      cases B with
      | head => exact absurd rfl hab
      | cons _ B =>
        cases B with
        | head =>
          have hg'' := hg'.exchange (IsExchange.swap a b [])
          obtain ⟨n, hn⟩ := hg''.eq_two hab
          refine ⟨n, .inr ?_⟩
          have : g' = swap (obj b) (obj a) (nest obj []) ≫ evFirst e (nest obj []) ≫
              (End.of (c ≫ e) ^ n) := by
            rw [← hn, ← Category.assoc, swap_swap, Category.id_comp]
          rw [this]
          simp only [Pull.hom, whiskerLeft_id, Category.id_comp]
          exact (crossed_eq_assoc _ _)
        | cons _ B => cases B
  | cons _ B =>
    cases B with
    | head => exact absurd rfl hab
    | cons _ B =>
      cases B with
      | head =>
        cases B₂ with
        | head _ => exact absurd rfl hab
        | cons _ B =>
          cases B with
          | head =>
            obtain ⟨n, rfl⟩ := hg'.eq_two hab
            refine ⟨n, .inr ?_⟩
            simp only [Pull.hom, whiskerLeft_id, Category.id_comp, Category.assoc]
            rw [whiskerLeft_evFirst e (obj a)]
            simp
          | cons _ B =>
            cases B with
            | head =>
              obtain ⟨n, rfl⟩ := hg'.eq_two hab
              refine ⟨n, .inl ?_⟩
              simp only [Pull.hom, whiskerLeft_id, Category.id_comp, whiskerLeft_comp,
                Category.assoc]
              conv_rhs => rw [← evFirst_naturality_assoc e (evFirst e (nest obj [])),
                whiskerLeft_evFirst e (obj b)]
              simp only [whiskerLeft_comp, Category.assoc]
              conv_rhs => rw [whiskerLeft_evFirst e (obj a)]
              simp only [Category.assoc]
              rw [swap_naturality_assoc]
            | cons _ B => cases B
      | cons _ B =>
        cases B with
        | head => exact absurd rfl hab
        | cons _ B => cases B

omit [SymmetricCategory C] in
/-- A morphism from one pair, read on the list of its letters, is the evaluation and circles. -/
theorem eq_evaluation_of_chart {A B : C} (K : A ⊗ B ⟶ 𝟙_ C) (e : A ⊗ B ⟶ 𝟙_ C)
    (u : 𝟙_ C ⟶ 𝟙_ C)
    (h : (((α_ A B (𝟙_ C)) ≪≫ whiskerLeftIso A (Iso.refl _) ≪≫ Iso.refl _).inv ≫ K ▷ 𝟙_ C ≫
        (λ_ (𝟙_ C)).hom) ≫ 𝟙 _ = evFirst e (𝟙_ C) ≫ u) : K = e ≫ u := by
  simp only [evFirst, Category.comp_id] at h
  rw [← cancel_epi ((ρ_ (A ⊗ B)).hom)]
  simpa [unitors_equal] using (α_ A B (𝟙_ C)).hom ≫= h

omit [SymmetricCategory C] in
/-- A morphism from two pairs, read on the list of their letters, removes them separately. -/
theorem eq_separate_of_chart {A B : C} (K : (A ⊗ B) ⊗ (A ⊗ B) ⟶ 𝟙_ C) (e : A ⊗ B ⟶ 𝟙_ C)
    (u : 𝟙_ C ⟶ 𝟙_ C)
    (h : (((α_ (A ⊗ B) (A ⊗ B) (𝟙_ C)) ≪≫
          whiskerLeftIso (A ⊗ B) (α_ A B (𝟙_ C) ≪≫ whiskerLeftIso A (Iso.refl _) ≪≫ Iso.refl _) ≪≫
          (α_ A B (A ⊗ B ⊗ 𝟙_ C) ≪≫ whiskerLeftIso A (Iso.refl _) ≪≫ Iso.refl _)).inv ≫
        K ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom) ≫ 𝟙 _ =
      evFirst e (A ⊗ B ⊗ 𝟙_ C) ≫ evFirst e (𝟙_ C) ≫ u) : K = pairsSeparate e ≫ u := by
  have h' := ((ρ_ _).inv ≫ (α_ (A ⊗ B) (A ⊗ B) (𝟙_ C)).hom ≫
      (A ⊗ B) ◁ (α_ A B (𝟙_ C)).hom ≫ (α_ A B (A ⊗ B ⊗ 𝟙_ C)).hom) ≫= h
  refine Eq.trans ?_ (h'.trans ?_)
  · simp [unitors_equal]
  · simp only [evFirst, pairsSeparate, tensorHom_def]
    monoidal

/-- A morphism from two pairs, read on the list of their letters, removes them crossed. -/
theorem eq_crossed_of_chart {A B : C} (K : (A ⊗ B) ⊗ (A ⊗ B) ⟶ 𝟙_ C) (e : A ⊗ B ⟶ 𝟙_ C)
    (u : 𝟙_ C ⟶ 𝟙_ C)
    (h : (((α_ (A ⊗ B) (A ⊗ B) (𝟙_ C)) ≪≫
          whiskerLeftIso (A ⊗ B) (α_ A B (𝟙_ C) ≪≫ whiskerLeftIso A (Iso.refl _) ≪≫ Iso.refl _) ≪≫
          (α_ A B (A ⊗ B ⊗ 𝟙_ C) ≪≫ whiskerLeftIso A (Iso.refl _) ≪≫ Iso.refl _)).inv ≫
        K ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom) ≫ 𝟙 _ =
      A ◁ swap B A (B ⊗ 𝟙_ C) ≫ A ◁ evFirst e (B ⊗ 𝟙_ C) ≫ evFirst e (𝟙_ C) ≫ u) :
    K = pairsCrossed e ≫ u := by
  have h' := ((ρ_ _).inv ≫ (α_ (A ⊗ B) (A ⊗ B) (𝟙_ C)).hom ≫
      (A ⊗ B) ◁ (α_ A B (𝟙_ C)).hom ≫ (α_ A B (A ⊗ B ⊗ 𝟙_ C)).hom) ≫= h
  refine Eq.trans ?_ (h'.trans ?_)
  · simp [unitors_equal]
  · simp only [evFirst, swap, pairsCrossed]
    monoidal

end Canon.MonoidalElbows
