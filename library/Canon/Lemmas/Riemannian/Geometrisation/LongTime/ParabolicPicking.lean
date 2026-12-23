/-
Point picking for curvature bounds in parabolic balls.
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Point picking in parabolic balls

Only the values of the curvature enter: `V t d` is the set of its values at the points at distance
less than `d` from the centre at the time `t`.

* `Riemannian.LongTime.exists_forall_mul_min_le`: if no value `Q` at `(t, d)` bounds an eighth of
  the values on a region a little wider than `d` on the scale of `Q` and long on the scale of `Q`,
  then `Q min ((ρ - d)², t - a)` is bounded.
* `Riemannian.LongTime.le_add_div_of_mul_min_le`: so `Q ≤ 4 L / ρ² + L / (t - a)` in half the
  balls.

Route: one value that almost maximises `Q min ((ρ - d)², t - a)` replaces the iteration of point
pickings.
-/

open Set

namespace Riemannian.LongTime

/-- **Point picking in parabolic balls.** -/
theorem exists_forall_mul_min_le (A Λ k : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ (V : ℝ → ℝ → Set ℝ) {a b ρ : ℝ}, ρ ≤ 1 →
      (∃ B, ∀ t ∈ Ioc a b, ∀ d ∈ Ico 0 ρ, ∀ v ∈ V t d, v ≤ B) →
      (∀ t d Q, t ∈ Ioc a b → d ∈ Ico 0 ρ → Q ∈ V t d → Λ ≤ Q → 0 < Q →
        a < t - A ^ 2 / Q → d + k / √Q ≤ (ρ + d) / 2 →
        (∀ s ∈ Icc (t - A ^ 2 / Q) t, ∀ v ∈ V s ((ρ + d) / 2), v ≤ 8 * Q) → False) →
      ∀ t ∈ Ioc a b, ∀ d ∈ Ico 0 ρ, ∀ Q ∈ V t d, Q * min ((ρ - d) ^ 2) (t - a) ≤ L := by
  set L := (2 * k) ^ 2 + 2 * A ^ 2 + |Λ| + 1 with hL
  have hL0 : 0 < L := by positivity
  refine ⟨L, hL0, fun V {a b ρ} hρ hB hnone t₀ ht₀ d₀ hd₀ Q₀ hQ₀ => ?_⟩
  by_contra! hbad
  set S : Set ℝ := {v | ∃ t ∈ Ioc a b, ∃ d ∈ Ico 0 ρ, ∃ Q ∈ V t d,
    v = Q * min ((ρ - d) ^ 2) (t - a)} with hS
  have hmem : ∀ {t d Q}, t ∈ Ioc a b → d ∈ Ico 0 ρ → Q ∈ V t d →
      Q * min ((ρ - d) ^ 2) (t - a) ∈ S := fun ht hd hQ => ⟨_, ht, _, hd, _, hQ, rfl⟩
  have hmin : ∀ {t d}, t ∈ Ioc a b → d ∈ Ico 0 ρ →
      0 < min ((ρ - d) ^ 2) (t - a) ∧ min ((ρ - d) ^ 2) (t - a) ≤ 1 := fun {t d} ht hd =>
    ⟨lt_min (pow_pos (sub_pos.2 hd.2) 2) (sub_pos.2 ht.1),
      (min_le_left _ _).trans (pow_le_one₀ (sub_pos.2 hd.2).le (by linarith [hd.1]))⟩
  obtain ⟨B, hB⟩ := hB
  have hbdd : BddAbove S := by
    refine ⟨max B 0, ?_⟩
    rintro v ⟨t, ht, d, hd, Q, hQ, rfl⟩
    obtain ⟨hm0, hm1⟩ := hmin ht hd
    calc Q * min ((ρ - d) ^ 2) (t - a)
        ≤ max B 0 * min ((ρ - d) ^ 2) (t - a) := mul_le_mul_of_nonneg_right
          ((hB t ht d hd Q hQ).trans (le_max_left _ _)) hm0.le
      _ ≤ max B 0 := mul_le_of_le_one_right (le_max_right _ _) hm1
  set M := sSup S
  have hne : S.Nonempty := ⟨_, hmem ht₀ hd₀ hQ₀⟩
  have hLM : L < M := hbad.trans_le (le_csSup hbdd (hmem ht₀ hd₀ hQ₀))
  obtain ⟨v, ⟨t, ht, d, hd, Q, hQV, rfl⟩, hv⟩ :=
    exists_lt_of_lt_csSup hne (show max L (M / 2) < M from max_lt hLM (by linarith))
  set m := min ((ρ - d) ^ 2) (t - a)
  obtain ⟨hm0, hm1⟩ := hmin ht hd
  have hQm : L < Q * m := (le_max_left _ _).trans_lt hv
  have hQ : 0 < Q := pos_of_mul_pos_left (hL0.trans hQm) hm0.le
  have hLQ : L < Q := hQm.trans_le (mul_le_of_le_one_right hQ.le hm1)
  have hM2 : M / 2 < Q * m := (le_max_right _ _).trans_lt hv
  -- the values on the region half as deep
  have h8 : ∀ s ∈ Icc (t - (t - a) / 2) t, ∀ v ∈ V s ((ρ + d) / 2), v ≤ 8 * Q := by
    intro s hs v hv
    have hsI : s ∈ Ioc a b := ⟨by linarith [hs.1, ht.1], hs.2.trans ht.2⟩
    have hdI : (ρ + d) / 2 ∈ Ico 0 ρ := ⟨by linarith [hd.1, hd.2], by linarith [hd.2]⟩
    have hle := le_csSup hbdd (hmem hsI hdI hv)
    have hm' : m / 4 ≤ min ((ρ - (ρ + d) / 2) ^ 2) (s - a) := le_min
      (by rw [show (ρ - (ρ + d) / 2) ^ 2 = (ρ - d) ^ 2 / 4 by ring]
          linarith [min_le_left ((ρ - d) ^ 2) (t - a)])
      (by linarith [min_le_right ((ρ - d) ^ 2) (t - a), hs.1, ht.1])
    rcases le_or_gt v 0 with h0 | h0
    · linarith
    · have h1 := (mul_le_mul_of_nonneg_left hm' h0.le).trans hle
      exact le_of_mul_le_mul_right (by linarith : v * (m / 4) ≤ 8 * Q * (m / 4)) (by positivity)
  -- the neighbourhood lies in that region
  have hsq : 0 < √Q := Real.sqrt_pos.2 hQ
  have htime : A ^ 2 / Q ≤ (t - a) / 2 := by
    rw [div_le_iff₀ hQ]
    nlinarith [mul_le_mul_of_nonneg_left (min_le_right ((ρ - d) ^ 2) (t - a)) hQ.le,
      sq_nonneg (2 * k), abs_nonneg Λ]
  have hmargin : d + k / √Q ≤ (ρ + d) / 2 := by
    have h1 : (2 * k) ^ 2 ≤ ((ρ - d) * √Q) ^ 2 := by
      rw [mul_pow (ρ - d), Real.sq_sqrt hQ.le]
      nlinarith [mul_le_mul_of_nonneg_left (min_le_left ((ρ - d) ^ 2) (t - a)) hQ.le,
        sq_nonneg A, abs_nonneg Λ]
    have h2 := abs_le_of_sq_le_sq h1 (mul_nonneg (sub_pos.2 hd.2).le hsq.le)
    have : k / √Q ≤ (ρ - d) / 2 := by
      rw [div_le_iff₀ hsq]
      linarith [le_abs_self (2 * k)]
    linarith
  exact hnone t d Q ht hd hQV (by linarith [le_abs_self Λ, sq_nonneg (2 * k), sq_nonneg A]) hQ
    (by linarith [ht.1]) hmargin fun s hs => h8 s ⟨by linarith [hs.1], hs.2⟩

/-- A bound of `Q min ((ρ - d)², t - a)` gives one of `Q` in the half balls. -/
theorem le_add_div_of_mul_min_le {V : ℝ → ℝ → Set ℝ} {a b ρ L : ℝ} (hρ : 0 < ρ) (hL : 0 ≤ L)
    (h : ∀ t ∈ Ioc a b, ∀ d ∈ Ico 0 ρ, ∀ Q ∈ V t d, Q * min ((ρ - d) ^ 2) (t - a) ≤ L)
    {t : ℝ} (ht : t ∈ Ioc a b) {Q : ℝ} (hQ : Q ∈ V t (ρ / 2)) :
    Q ≤ 4 * L / ρ ^ 2 + L / (t - a) := by
  have hta : 0 < t - a := sub_pos.2 ht.1
  have h1 := h t ht (ρ / 2) ⟨by linarith, by linarith⟩ Q hQ
  have h2 : 0 ≤ 4 * L / ρ ^ 2 := by positivity
  have h3 : 0 ≤ L / (t - a) := div_nonneg hL hta.le
  rcases min_choice ((ρ - ρ / 2) ^ 2) (t - a) with hm | hm <;> rw [hm] at h1
  · have : Q ≤ 4 * L / ρ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      linarith [show (ρ - ρ / 2) ^ 2 = ρ ^ 2 / 4 by ring,
        show Q * (ρ - ρ / 2) ^ 2 = Q * ρ ^ 2 / 4 by ring]
    linarith
  · have : Q ≤ L / (t - a) := (le_div_iff₀ hta).2 h1
    linarith

end Riemannian.LongTime
