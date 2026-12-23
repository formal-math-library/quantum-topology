import Canon.Other.Proofs.Lemmas.Category.Frobenius.NormalForm.State

/-!
# Products on normal forms

Multiplying two outputs of one component adds a handle, and multiplying two components joins them.
On the standard states both are the product of the first two factors.

## Main definitions

* `FrobeniusWord.handles`: handles on the first factor.

## Main results

* `FrobeniusWord.state_addGenus`: handles on the first output.
* `FrobeniusWord.state_mul`: the product of the first two outputs.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj

namespace Canon.FrobeniusWord

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- `n` handles on the first factor. -/
def handles (A : C) [MonObj A] [ComonObj A] (n m : ℕ) :
    tensorPow A (m + 1) ⟶ tensorPow A (m + 1) :=
  cons A n (m + 1) ≫ mulHead A m

variable {A : C} [MonObj A] [ComonObj A] {m : ℕ}

/-- Handles on the first factor pass any morphism behind it. -/
@[reassoc]
theorem handles_lift (n : ℕ) {a b : ℕ} (f : tensorPow A a ⟶ tensorPow A b) :
    handles A n a ≫ lift A f = lift A f ≫ handles A n b := by
  rw [handles, handles, Category.assoc, ← lift_lift_mulHead, cons_lift_assoc]

variable [IsFrobeniusObj A]

/-- Handles pass to a leg of a coproduct. -/
@[reassoc]
theorem handles_comulHead (n m : ℕ) :
    handles A n m ≫ comulHead A m = comulHead A m ≫ handles A n (m + 1) := by
  rw [handles, handles, Category.assoc, ← lift_comulHead_mulHead, cons_lift_assoc]

/-- A new factor in a handle state takes handles by adding them. -/
@[reassoc]
theorem cons_handles (g n m : ℕ) : cons A g m ≫ handles A n m = cons A (n + g) m :=
  cons_cons_mulHead g n m

/-- The coproduct followed by the product is one handle. -/
theorem comulHead_mulHead (m : ℕ) : comulHead A m ≫ mulHead A m = handles A 1 m := by
  have h (P : C) : (Δ[A] ▷ P ≫ (α_ A A P).hom) ≫ (α_ A A P).inv ≫ μ[A] ▷ P =
      ((λ_ (A ⊗ P)).inv ≫ genusState A 1 ▷ (A ⊗ P)) ≫ (α_ A A P).inv ≫ μ[A] ▷ P := by
    calc _ = ((λ_ A).inv ≫ η[A] ▷ A ≫ μ[A] ≫ handle A) ▷ P := by
          simp [handle, ← comp_whiskerRight]
      _ = ((λ_ A).inv ≫ η[A] ▷ A ≫ handle A ▷ A ≫ μ[A]) ▷ P := by rw [handle_mul]
      _ = _ := by rw [genusState, genusState]; monoidal
  exact h _

variable [SymmetricCategory C] [IsCommMonObj A]

omit [IsFrobeniusObj A] in
/-- A new second factor in a handle state, multiplied with the first, is handles on it. -/
@[reassoc]
theorem lift_cons_mulHead (g m : ℕ) : lift A (cons A g m) ≫ mulHead A m = handles A g m := by
  rw [← cons_swapHead, Category.assoc, swapHead_mulHead, handles]

/-- Handles on the component of an output appear on the leg split off it. -/
theorem state_addGenus_split (i : Fin m) (n : ℕ) (U : Invariant m) :
    state A (U.addGenus i n) ≫ split A i = state A U ≫ split A i ≫ handles A n m := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    have h0 : state A (U.addGenus 0 n) ≫ split A (0 : Fin (m + 1)) =
        state A U ≫ split A (0 : Fin (m + 1)) ≫ handles A n (m + 1) := by
      rw [split_zero, ← handles_comulHead]
      by_cases h : ∃ r : Fin m, U.rel 0 r.succ
      · obtain ⟨r, hr⟩ := h
        have ht : (U.addGenus 0 n).tail = U.tail.addGenus r n := by
          rw [U.addGenus_congr n hr]; rfl
        rw [state_succ_of_rel (U.addGenus 0 n) (show (U.addGenus 0 n).rel 0 r.succ from hr),
          state_succ_of_rel U hr, ht, Category.assoc, Category.assoc, reassoc_of% (ih r U.tail)]
      · have hn := not_exists.1 h
        have hg : (U.addGenus 0 n).genus 0 = n + U.genus 0 := by
          classical exact (if_pos (U.rel.refl 0)).trans (Nat.add_comm _ _)
        rw [state_succ_of_not_rel A (U.addGenus 0 n) (show ∀ r : Fin m,
          ¬(U.addGenus 0 n).rel 0 r.succ from hn), state_succ_of_not_rel A U hn,
          U.tail_addGenus_zero n hn, hg, Category.assoc, Category.assoc, cons_handles_assoc]
    induction i using Fin.cases with
    | zero => exact h0
    | succ k =>
      by_cases h0k : U.rel 0 k.succ
      · rw [← U.addGenus_congr n h0k,
          ← split_congr (U.addGenus 0 n) (show (U.addGenus 0 n).rel 0 k.succ from h0k), h0,
          ← reassoc_of% (split_congr U h0k)]
      · have ht : (U.addGenus k.succ n).tail = U.tail.addGenus k n := rfl
        by_cases h : ∃ r : Fin m, U.rel 0 r.succ
        · obtain ⟨r, hr⟩ := h
          rw [state_succ_of_rel (U.addGenus k.succ n)
            (show (U.addGenus k.succ n).rel 0 r.succ from hr), state_succ_of_rel U hr, ht,
            split_succ]
          simp only [Category.assoc]
          rw [split_lift_split, split_lift_split_assoc, reassoc_of% (ih k U.tail), handles_lift]
        · have hn := not_exists.1 h
          have hg : (U.addGenus k.succ n).genus 0 = U.genus 0 := by
            classical exact if_neg fun e => h0k (U.rel.symm e)
          rw [state_succ_of_not_rel A (U.addGenus k.succ n) (show ∀ r : Fin m,
            ¬(U.addGenus k.succ n).rel 0 r.succ from hn), state_succ_of_not_rel A U hn, ht, hg,
            split_succ]
          simp only [Category.assoc]
          rw [cons_lift_assoc, cons_lift_assoc, cons_swapHead, cons_swapHead_assoc,
            reassoc_of% (ih k U.tail), handles_lift]

/-- Handles on the first output act on the first factor. -/
theorem state_addGenus (n : ℕ) (U : Invariant (m + 1)) :
    state A (U.addGenus 0 n) = state A U ≫ handles A n m := by
  have h := congrArg (fun f => f ≫ counitHead A (m + 1)) (state_addGenus_split (A := A) 0 n U)
  rw [split_zero, ← handles_comulHead] at h
  simpa only [Category.assoc, comulHead_counitHead, Category.comp_id] using h

/-- Two components split at one output each and multiplied are one component. -/
theorem state_merge_split (U : Invariant m) {p q : Fin m} (h : ¬U.rel p q) :
    state A U ≫ split A q ≫ lift A (split A p) ≫ mulHead A m =
      state A (U.merge p q) ≫ split A p := by
  induction m with
  | zero => exact p.elim0
  | succ m ih =>
    have hsucc (W : Invariant (m + 1)) (p q : Fin m) (h : ¬W.rel p.succ q.succ) :
        state A W ≫ split A q.succ ≫ lift A (split A p.succ) ≫ mulHead A (m + 1) =
          state A (W.merge p.succ q.succ) ≫ split A p.succ := by
      have ht : (W.merge p.succ q.succ).tail = W.tail.merge p q := rfl
      -- the first output is attached by a morphism that passes both splittings
      have pass (S S' : tensorPow A 0 ⟶ tensorPow A m) (X : tensorPow A m ⟶ tensorPow A (m + 1))
          (hX : ∀ k : Fin m, X ≫ split A k.succ = split A k ≫ lift A X)
          (hS : S ≫ split A q ≫ lift A (split A p) ≫ mulHead A m = S' ≫ split A p) :
          (S ≫ X) ≫ split A q.succ ≫ lift A (split A p.succ) ≫ mulHead A (m + 1) =
            (S' ≫ X) ≫ split A p.succ := by
        rw [Category.assoc, Category.assoc, reassoc_of% (hX q), ← lift_comp_assoc, hX,
          lift_comp_assoc, lift_lift_mulHead, reassoc_of% hS]
      by_cases hr : ∃ r : Fin m, W.rel 0 r.succ
      · obtain ⟨r, hr⟩ := hr
        rw [state_succ_of_rel W hr, state_succ_of_rel (W.merge p.succ q.succ)
          (show (W.merge p.succ q.succ).rel 0 r.succ from Or.inl hr), ht]
        refine pass _ _ _ (fun k => ?_) (ih W.tail h)
        rw [split_succ, split_lift_split]
      · have hn := not_exists.1 hr
        have hne (r : Fin m) : ¬(W.merge p.succ q.succ).rel 0 r.succ := by
          rintro (e | e | e)
          exacts [hn r e, hn p e.1, hn q e.1]
        have hg : (W.merge p.succ q.succ).genus 0 = W.genus 0 := by
          classical
          exact if_neg fun e => e.elim (fun e => hn p (W.rel.symm e))
            (fun e => hn q (W.rel.symm e))
        rw [state_succ_of_not_rel A W hn, state_succ_of_not_rel A (W.merge p.succ q.succ) hne,
          ht, hg]
        refine pass _ _ _ (fun k => ?_) (ih W.tail h)
        rw [split_succ, cons_lift_assoc, cons_swapHead]
    have flip (p q : Fin (m + 1)) :
        split A q ≫ lift A (split A p) ≫ mulHead A (m + 1) =
          split A p ≫ lift A (split A q) ≫ mulHead A (m + 1) := by
      conv_lhs => rw [← swapHead_mulHead]
      rw [split_lift_split_assoc]
    have hzero (q : Fin m) (h : ¬U.rel 0 q.succ) :
        state A U ≫ split A q.succ ≫ lift A (split A (0 : Fin (m + 1))) ≫ mulHead A (m + 1) =
          state A (U.merge 0 q.succ) ≫ split A (0 : Fin (m + 1)) := by
      by_cases hr : ∃ r : Fin m, U.rel 0 r.succ
      · obtain ⟨r, hr⟩ := hr
        have := hsucc U r q fun e => h (U.rel.trans hr e)
        rw [← U.merge_congr hr (U.rel.refl q.succ)] at this
        rw [split_congr (U.merge 0 q.succ) (show (U.merge 0 q.succ).rel 0 r.succ from Or.inl hr),
          ← this, flip 0, flip r.succ, reassoc_of% (split_congr U hr)]
      · have hn := not_exists.1 hr
        have hq : (U.merge 0 q.succ).rel 0 q.succ :=
          Or.inr (Or.inl ⟨U.rel.refl 0, U.rel.refl _⟩)
        rw [state_succ_of_not_rel A U hn, state_succ_of_rel (U.merge 0 q.succ) hq,
          U.tail_merge_zero q hn, state_addGenus_split, split_succ, split_zero]
        simp only [Category.assoc]
        rw [cons_lift_assoc, cons_swapHead_assoc, lift_comulHead_mulHead, lift_cons_mulHead_assoc,
          handles_comulHead]
    induction p using Fin.cases with
    | zero =>
      induction q using Fin.cases with
      | zero => exact absurd (U.rel.refl 0) h
      | succ q => exact hzero q h
    | succ p =>
      induction q using Fin.cases with
      | zero =>
        have hq : (U.merge p.succ 0).rel p.succ 0 :=
          Or.inr (Or.inl ⟨U.rel.refl _, U.rel.refl _⟩)
        rw [split_congr (U.merge p.succ 0) hq, U.merge_comm p.succ 0,
          ← hzero p fun e => h (U.rel.symm e), flip]
      | succ q => exact hsucc U p q h

/-- The product of the first two outputs. -/
theorem state_mul (U : Invariant (m + 1 + 1)) : state A U.mul = state A U ≫ mulHead A m := by
  have alone {U : Invariant (m + 1 + 1)} (h : ∀ i : Fin (m + 1), ¬U.rel 0 i.succ) :
      state A U.mul = state A U ≫ mulHead A m := by
    rw [state_succ_of_not_rel A U h, Invariant.mul,
      show (U.merge 0 1).tail = U.tail.addGenus 0 (U.genus 0) from U.tail_merge_zero 0 h,
      state_addGenus, handles, Category.assoc]
  by_cases h01 : U.rel 0 1
  · rw [U.mul_of_rel h01, state_addGenus,
      state_succ_of_rel U (i := 0) (by exact h01), split_zero, Category.assoc, comulHead_mulHead]
  by_cases h0 : ∃ p : Fin m, U.rel 0 p.succ.succ
  · obtain ⟨p, hp⟩ := h0
    by_cases h1 : ∃ q : Fin m, U.tail.rel 0 q.succ
    · obtain ⟨q, hq⟩ := h1
      have hpq : ¬U.tail.tail.rel p q := fun e =>
        h01 (U.rel.trans (U.rel.trans hp e) (U.rel.symm hq))
      have hm : U.merge 0 1 = U.merge p.succ.succ q.succ.succ := U.merge_congr hp hq
      have ht : U.mul.tail = U.tail.tail.merge p q := by
        rw [Invariant.mul, hm]; rfl
      have hr : U.mul.rel 0 p.succ :=
        Or.inr (Or.inr ⟨U.rel.refl _, hp⟩)
      rw [state_succ_of_rel U hp, state_succ_of_rel U.tail hq, state_succ_of_rel U.mul hr, ht,
        ← state_merge_split U.tail.tail hpq, split_succ]
      simp only [Category.assoc, swapHead_mulHead]
    · rw [← U.mul_comap_swap, alone (U := U.comap (Equiv.swap 0 1)) ?_, state_comap_swap_zero,
        Category.assoc, swapHead_mulHead]
      intro i e
      change U.rel (Equiv.swap 0 1 0) (Equiv.swap 0 1 i.succ) at e
      rw [Equiv.swap_apply_left] at e
      induction i using Fin.cases with
      | zero =>
        rw [Fin.succ_zero_eq_one, Equiv.swap_apply_right] at e
        exact h01 (U.rel.symm e)
      | succ i =>
        rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by simp [Fin.ext_iff])] at e
        exact h1 ⟨i, e⟩
  · refine alone fun i e => ?_
    induction i using Fin.cases with
    | zero => exact h01 e
    | succ i => exact h0 ⟨i, e⟩

end Canon.FrobeniusWord
