/-
Functions of the time that hardly grow while they rest, however long.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Functions that hardly grow

Along trajectories a function grows slowly.  While the equation rests, it has nearly the same values
as one that decreases, so it hardly grows then, however long the rest is.

## Main results

* `FurtherProofs.MonopoleKnot.le_add_of_rest`: rests.
* `FurtherProofs.MonopoleKnot.le_add_of_forall_le`: finitely many rests.
-/

open Set

namespace FurtherProofs.MonopoleKnot

/-- The growth of a function whose derivative is at most `C`. -/
theorem le_add_mul_of_hasDerivAt {f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, ∃ c ≤ C, HasDerivAt f c x) : f b ≤ f a + C * (b - a) := by
  choose! c hc hf using h
  exact sub_le_iff_le_add'.1 <| (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => (hf x (interior_subset hx)).deriv.trans_le (hc x (interior_subset hx)))
    a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩ hab

/-- Let `F` and `G` have nearly the same values, let `G` decrease with the rate `k`, and `F` too, up
to a factor.  Then each of them is hardly larger than the other one was before. -/
theorem le_add_of_hasDerivAt {F G k : ℝ → ℝ} {u ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 1024)
    (hF : ∀ τ ∈ Icc u (u + 1), ∃ c ≤ ε - k τ / 256, HasDerivAt F c τ)
    (hG : ∀ τ ∈ Icc u (u + 1), HasDerivAt G (-k τ) τ) (hk : ∀ τ, 0 ≤ k τ)
    (h : ∀ τ ∈ Icc u (u + 1), |G τ - F τ| ≤ ε * (1 + 4 * k τ)) :
    F (u + 1) ≤ G u + 2 * ε ∧ G (u + 1) ≤ F u + 2 * ε := by
  obtain ⟨τ, hτ, h1⟩ := exists_hasDerivAt_eq_slope G (fun τ => -k τ) (lt_add_one u)
    (fun τ hτ => (hG τ hτ).continuousAt.continuousWithinAt)
    fun τ hτ => hG τ (Ioo_subset_Icc_self hτ)
  rw [add_sub_cancel_left, div_one] at h1
  have h2 {a b : ℝ} (ha : u ≤ a) (hab : a ≤ b) (hb : b ≤ u + 1) :
      F b - G b / 256 ≤ F a - G a / 256 + ε * (b - a) ∧ G b ≤ G a + 0 * (b - a) := by
    have h3 (x : ℝ) (hx : x ∈ Icc a b) : x ∈ Icc u (u + 1) := ⟨ha.trans hx.1, hx.2.trans hb⟩
    refine ⟨le_add_mul_of_hasDerivAt (f := fun x => F x - G x / 256) hab fun x hx => ?_,
      le_add_mul_of_hasDerivAt hab fun x hx => ⟨_, neg_nonpos.2 (hk x), hG x (h3 x hx)⟩⟩
    obtain ⟨c, hc, h5⟩ := hF x (h3 x hx)
    exact ⟨_, by linarith, h5.sub ((hG x (h3 x hx)).div_const 256)⟩
  obtain ⟨h3, h4⟩ := h2 le_rfl hτ.1.le hτ.2.le
  obtain ⟨h5, h6⟩ := h2 hτ.1.le hτ.2.le le_rfl
  have h7 := abs_le.1 (h τ (Ioo_subset_Icc_self hτ))
  have h8 : ε * (4 * k τ) ≤ k τ / 256 := by nlinarith [hk τ]
  have h9 := mul_le_of_le_one_right hε (show τ - u ≤ 1 by linarith [hτ.2])
  have h10 := mul_le_of_le_one_right hε (show u + 1 - τ ≤ 1 by linarith [hτ.1])
  constructor <;> linarith

/-- **Rests.**  Let `F` and `G` be as above during a long time.  Then `F` hardly grows. -/
theorem le_add_of_rest {F G k : ℝ → ℝ} {a b ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 1024) (hab : a ≤ b)
    (hF : ∀ τ ∈ Icc a b, ∃ c ≤ ε - k τ / 256, HasDerivAt F c τ)
    (hG : ∀ τ ∈ Icc a b, HasDerivAt G (-k τ) τ) (hk : ∀ τ, 0 ≤ k τ)
    (h : ∀ τ ∈ Icc a b, |G τ - F τ| ≤ ε * (1 + 4 * k τ)) : F b ≤ F a + 4 * ε := by
  rcases le_or_gt b (a + 2) with hb | hb
  · have h1 := le_add_mul_of_hasDerivAt (C := ε) hab fun τ hτ =>
      (hF τ hτ).imp fun c hc => hc.imp_left fun h => h.trans (by linarith [hk τ])
    nlinarith
  · have h1 {u : ℝ} (ha : a ≤ u) (hb : u + 1 ≤ b) : ∀ τ ∈ Icc u (u + 1), τ ∈ Icc a b :=
      fun τ hτ => ⟨ha.trans hτ.1, hτ.2.trans hb⟩
    have h2 {u : ℝ} (ha : a ≤ u) (hb : u + 1 ≤ b) := le_add_of_hasDerivAt hε hε'
      (fun τ hτ => hF τ (h1 ha hb τ hτ)) (fun τ hτ => hG τ (h1 ha hb τ hτ)) hk
      fun τ hτ => h τ (h1 ha hb τ hτ)
    have h3 := (h2 le_rfl (by linarith)).2
    have h4 := (h2 (u := b - 1) (by linarith) (by linarith)).1
    have h5 := le_add_mul_of_hasDerivAt (f := G) (C := 0) (show a + 1 ≤ b - 1 by linarith)
      fun τ hτ => ⟨_, neg_nonpos.2 (hk τ), hG τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩⟩
    rw [sub_add_cancel] at h4
    linarith

/-- A function which hardly grows during short intervals, and during those which do not meet
finitely many intervals of length one, hardly grows. -/
theorem le_add_of_forall_le {ι : Type*} {c : ι → ℝ} {f : ℝ → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ a b, a ≤ b → b ≤ a + 2 → f b ≤ f a + 2 * ε)
    (h' : ∀ a b, a ≤ b → (∀ i, c i + 1 < a ∨ b < c i) → f b ≤ f a + ε) (s : Finset ι) :
    ∀ a b, a ≤ b → (∀ i ∉ s, c i + 1 < a ∨ b < c i) →
      f b ≤ f a + (3 * 2 ^ s.card - 2) * ε := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro a b hab hc
    have h1 := h' a b hab fun i => hc i (Finset.notMem_empty i)
    rw [Finset.card_empty]
    linarith
  | insert i s hi ih =>
    intro a b hab hc
    rw [Finset.card_insert_of_notMem hi, pow_succ]
    have h0 : (1 : ℝ) ≤ 2 ^ s.card := one_le_pow₀ one_le_two
    have hC : 0 ≤ (3 * 2 ^ s.card - 2) * ε := mul_nonneg (by linarith) hε
    set a' := max a (min b (c i - 1 / 2))
    set b' := max a (min b (c i + 3 / 2))
    have ha' : a' ≤ b := max_le hab (min_le_left _ _)
    have hb' : b' ≤ b := max_le hab (min_le_left _ _)
    have h1 : f a' ≤ f a + (3 * 2 ^ s.card - 2) * ε := by
      rcases le_or_gt (min b (c i - 1 / 2)) a with h1 | h1
      · rw [show a' = a from max_eq_left h1]
        linarith
      · refine ih a a' (le_max_left _ _) fun j hj => ?_
        rcases eq_or_ne j i with rfl | hji
        · refine .inr ?_
          rw [show a' = _ from max_eq_right h1.le]
          linarith [min_le_right b (c j - 1 / 2)]
        · exact (hc j (by simp [hji, hj])).imp_right ha'.trans_lt
    have h2 : f b ≤ f b' + (3 * 2 ^ s.card - 2) * ε := by
      rcases le_or_gt b (c i + 3 / 2) with h1 | h1
      · rw [show b' = b from (congrArg _ (min_eq_left h1)).trans (max_eq_right hab)]
        linarith
      · refine ih b' b hb' fun j hj => ?_
        rcases eq_or_ne j i with rfl | hji
        · refine .inl ?_
          have h2 : c j + 3 / 2 ≤ b' := (min_eq_right h1.le).symm.trans_le (le_max_right _ _)
          linarith
        · exact (hc j (by simp [hji, hj])).imp_left fun h => h.trans_le (le_max_left _ _)
    have h3 : f b' ≤ f a' + 2 * ε := by
      refine h a' b' (max_le_max le_rfl (min_le_min le_rfl (by linarith))) (max_le ?_ ?_)
      · linarith [le_max_left a (min b (c i - 1 / 2))]
      · refine le_trans ?_ (add_le_add_left (le_max_right _ _) _)
        rw [← min_add_add_right]
        exact min_le_min (by linarith) (by linarith)
    linarith

end FurtherProofs.MonopoleKnot
