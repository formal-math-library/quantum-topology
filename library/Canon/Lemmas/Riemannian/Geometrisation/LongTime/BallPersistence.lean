/-
Balls persist backwards in time under a curvature bound that blows up like the inverse of time.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.ParabolicPicking

/-!
# Persistence of balls backwards in time

Balls `N t c` about a centre are given, with a predicate `P t c K` saying that the curvature is at
most `K` in them, under which they grow backwards at the rate of distance distortion.  Suppose
that, as long as the final ball of radius `ρ/8` stays inside the ball of radius `3ρ/8` back to a
time `s`, the curvature is at most `K + L / (t - s)` in the half balls after `s`.  A lower bound for the
final volume gives such a bound.  Then on a short interval the final ball stays inside the ball
of radius `ρ/4` at all times.

* `Riemannian.LongTime.exists_ball_subset_of_le_add_div`: the containment.

Route: distances grow backwards at the rate `(K + L / (t - s))^(1/2)`, whose integral is small on a
short interval; the bound is summed over dyadic intervals, and the containment propagates
backwards by continuity.
-/

open Set

namespace Riemannian.LongTime

/-- The increment of a distance under the bound `K + L / t` over an interval within a factor two
of `t`. -/
theorem mul_sub_le_sqrt_sub {C K L p q : ℝ} (hC : 0 ≤ C) (hK : 0 < K) (hL : 0 ≤ L) (hq : 0 ≤ q)
    (hqp : q ≤ p) (hp : 0 < p) (hp1 : p ≤ 1) :
    C * ((K + 2 * L / p) * (√(K + 2 * L / p))⁻¹ + (√(K + 2 * L / p))⁻¹⁻¹) * (p - q) ≤
      4 * C * √(K + 2 * L) * (√p - √q) := by
  set J := K + 2 * L / p with hJ
  have hJ0 : 0 < J := by positivity
  have hsJ : 0 < √J := Real.sqrt_pos.2 hJ0
  have h1 : J * (√J)⁻¹ + (√J)⁻¹⁻¹ = 2 * √J := by
    rw [inv_inv, ← div_eq_mul_inv, Real.div_sqrt]
    ring
  have h2 : √J * √p ≤ √(K + 2 * L) := by
    rw [← Real.sqrt_mul hJ0.le, hJ, add_mul, div_mul_cancel₀ _ hp.ne']
    exact Real.sqrt_le_sqrt (by nlinarith)
  have h3 : p - q = (√p + √q) * (√p - √q) := by
    linear_combination -(Real.mul_self_sqrt hp.le) + Real.mul_self_sqrt hq
  have h4 : √q ≤ √p := Real.sqrt_le_sqrt hqp
  calc C * (J * (√J)⁻¹ + (√J)⁻¹⁻¹) * (p - q)
      = 2 * C * (√J * (√p + √q)) * (√p - √q) := by rw [h1, h3]; ring
    _ ≤ 2 * C * (2 * √(K + 2 * L)) * (√p - √q) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
          (sub_nonneg.2 h4)
        nlinarith [mul_le_mul_of_nonneg_left h4 hsJ.le]
    _ = 4 * C * √(K + 2 * L) * (√p - √q) := by ring

/-- **The final ball persists.** -/
theorem exists_ball_subset_of_le_add_div {C L ρ : ℝ} (K : ℝ) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hρ : 0 < ρ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ {X : Type*} (N : ℝ → ℝ → Set X) (P : ℝ → ℝ → ℝ → Prop) {a b : ℝ},
      b - a ≤ τ →
      (∀ t d d', d ≤ d' → N t d ⊆ N t d') →
      (∀ t d K K', P t d K → K ≤ K' → P t d K') →
      (∀ s t ρ' K r y d, a < s → s ≤ t → t ≤ b → ρ' ≤ ρ → 1 ≤ K → 0 < r →
        (∀ u ∈ Icc s t, P u ρ' K) → y ∈ N t d →
        d + C * (K * r + r⁻¹) * (t - s) + r ≤ ρ' →
        y ∈ N s (d + C * (K * r + r⁻¹) * (t - s))) →
      (∃ B, ∀ t ∈ Ioc a b, P t ρ B) →
      (∀ s, a ≤ s → (∀ u ∈ Ioc s b, N b (ρ / 8) ⊆ N u (3 * ρ / 8)) →
        ∀ u ∈ Ioc s b, P u (ρ / 2) (K + L / (u - s))) →
      ∀ u ∈ Ioc a b, N b (ρ / 8) ⊆ N u (ρ / 4) := by
  -- enlarge the constant so that the length scale is at most `ρ / 8`
  set K₀ := max K (max 1 ((ρ / 8)⁻¹ ^ 2))
  have hK₀ : (1 : ℝ) ≤ K₀ := (le_max_left _ _).trans (le_max_right _ _)
  set c := 4 * C * √(K₀ + 2 * L)
  have hc : 0 ≤ c := by positivity
  refine ⟨min 1 ((ρ / 8 / (c + 1)) ^ 2), lt_min one_pos (by positivity),
    fun {X} N P {a b} hτ hmono hPmono hdist hB hbound => ?_⟩
  have hτ1 : b - a ≤ 1 := hτ.trans (min_le_left _ _)
  set σ := ρ / 8 with hσ
  have hσ0 : 0 < σ := by positivity
  -- one step of the continuation
  have hstep : ∀ s, a ≤ s → (∀ u ∈ Ioc s b, N b σ ⊆ N u (3 * ρ / 8)) →
      ∀ u ∈ Ioc s b, N b σ ⊆ N u (ρ / 4) := by
    intro s has hgood u hu
    have hsb : 0 < b - s := sub_pos.2 (hu.1.trans_le hu.2)
    have htot : c * √(b - s) ≤ σ := by
      have h1 : √(b - s) ≤ σ / (c + 1) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ σ / (c + 1))]
        exact Real.sqrt_le_sqrt ((by linarith : b - s ≤ b - a).trans (hτ.trans (min_le_right _ _)))
      calc c * √(b - s) ≤ (c + 1) * (σ / (c + 1)) :=
            mul_le_mul (by linarith) h1 (Real.sqrt_nonneg _) (by positivity)
        _ = σ := mul_div_cancel₀ _ (by positivity)
    have key : ∀ k : ℕ, ∀ v ∈ Icc (s + (b - s) / 2 ^ k) b,
        N b σ ⊆ N v (σ + c * (√(b - s) - √(v - s))) := by
      intro k
      induction k with
      | zero =>
        intro v hv
        obtain rfl : v = b := le_antisymm hv.2 (by simpa using hv.1)
        simp
      | succ k ih =>
        intro v hv y hy
        set p := (b - s) / 2 ^ k with hp
        have hp0 : 0 < p := by positivity
        rcases le_or_gt (s + p) v with hle | hlt
        · exact ih v ⟨hle, hv.2⟩ hy
        have hpb : p ≤ b - s := div_le_self hsb.le (one_le_pow₀ (by norm_num))
        have hy' := ih (s + p) ⟨le_rfl, by linarith⟩ hy
        rw [add_sub_cancel_left] at hy'
        have hhalf : s + p / 2 ≤ v := by
          refine le_of_eq_of_le ?_ hv.1
          rw [hp, div_div, ← pow_succ]
        set J := K₀ + 2 * L / p
        have hJ : 1 ≤ J := le_add_of_le_of_nonneg hK₀ (by positivity)
        have hr : (√J)⁻¹ ≤ σ := by
          refine inv_le_of_inv_le₀ hσ0 (Real.le_sqrt_of_sq_le ?_)
          exact ((le_max_right _ _).trans (le_max_right _ _)).trans
            (le_add_of_nonneg_right (by positivity))
        have hq : 0 ≤ v - s := by linarith
        have hsq : √(v - s) ≤ √p := Real.sqrt_le_sqrt (by linarith)
        have hinc := mul_sub_le_sqrt_sub (K := K₀) hC (by linarith) hL hq
          (by linarith : v - s ≤ p) hp0 (hpb.trans (by linarith))
        rw [show p - (v - s) = s + p - v by ring] at hinc
        have hnn : 0 ≤ c * √(v - s) := by positivity
        have hmem := hdist v (s + p) (ρ / 2) J (√J)⁻¹ y _ (by linarith) hlt.le (by linarith)
          (by linarith) hJ (inv_pos.2 (Real.sqrt_pos.2 (by linarith))) (fun w hw => ?_) hy'
          (by linarith)
        · exact hmono v _ _ (by linarith) hmem
        · refine hPmono _ _ _ _ (hbound s has hgood w ⟨by linarith [hw.1], by linarith [hw.2]⟩)
            (add_le_add (le_max_left _ _) ?_)
          rw [show 2 * L / p = L / (p / 2) by field_simp]
          exact div_le_div_of_nonneg_left hL (by positivity) (by linarith [hw.1])
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((b - s) / (u - s)) (one_lt_two (α := ℝ))
    have hus : 0 < u - s := sub_pos.2 hu.1
    have hu' : s + (b - s) / 2 ^ k ≤ u := by
      have : (b - s) / 2 ^ k ≤ u - s := by
        rw [div_le_iff₀ (by positivity)]
        rw [div_lt_iff₀ hus] at hk
        linarith
      linarith
    refine (key k u ⟨hu', hu.2⟩).trans (hmono u _ _ ?_)
    linarith [mul_nonneg hc (Real.sqrt_nonneg (u - s))]
  -- continuation
  intro u hu
  refine hstep a le_rfl ?_ u hu
  set G := {s | a ≤ s ∧ s ≤ b ∧ ∀ w ∈ Ioc s b, N b σ ⊆ N w (3 * ρ / 8)}
  have hab : a ≤ b := (hu.1.trans_le hu.2).le
  have hGne : G.Nonempty := ⟨b, hab, le_rfl, fun w hw => absurd hw.1 hw.2.not_gt⟩
  have hGbdd : BddBelow G := ⟨a, fun s hs => hs.1⟩
  set s₀ := sInf G
  have ha₀ : a ≤ s₀ := le_csInf hGne fun s hs => hs.1
  have hb₀ : s₀ ≤ b := (csInf_le hGbdd ⟨hab, le_rfl, fun w hw => absurd hw.1 hw.2.not_gt⟩)
  have hG₀ : ∀ w ∈ Ioc s₀ b, N b σ ⊆ N w (3 * ρ / 8) := fun w hw => by
    obtain ⟨s, hs, hsw⟩ := exists_lt_of_csInf_lt hGne hw.1
    exact hs.2.2 w ⟨hsw, hw.2⟩
  rcases ha₀.eq_or_lt with h0 | h0
  · exact fun w hw => hG₀ w (h0 ▸ hw)
  exfalso
  obtain ⟨B, hB⟩ := hB
  set B' := max B 1
  have hrate : 0 ≤ C * (B' * σ + σ⁻¹) :=
    mul_nonneg hC (add_nonneg (mul_nonneg (zero_le_one.trans (le_max_right _ _)) hσ0.le)
      (inv_nonneg.2 hσ0.le))
  set δ := σ / (C * (B' * σ + σ⁻¹) + 1)
  have hδ : 0 < δ := by positivity
  obtain ⟨v, hv, hsv, hvs, hvsub⟩ : ∃ v ∈ Ioc a b, s₀ ≤ v ∧ v - s₀ ≤ δ / 2 ∧
      N b σ ⊆ N v (ρ / 4) := by
    rcases hb₀.eq_or_lt with h1 | h1
    · exact ⟨b, ⟨hu.1.trans_le hu.2, le_rfl⟩, h1.le, by rw [h1, sub_self]; positivity,
        hmono b _ _ (by linarith)⟩
    · exact ⟨min b (s₀ + δ / 2), ⟨lt_min (h0.trans h1) (by linarith), min_le_left _ _⟩,
        le_min h1.le (by linarith), by linarith [min_le_right b (s₀ + δ / 2)],
        hstep s₀ h0.le hG₀ _ ⟨lt_min h1 (by linarith), min_le_left _ _⟩⟩
  have hnew : max a (s₀ - δ / 2) ∈ G := by
    refine ⟨le_max_left _ _, max_le hab (by linarith), fun w hw => ?_⟩
    rcases lt_or_ge s₀ w with h1 | h1
    · exact hG₀ w ⟨h1, hw.2⟩
    · have hwa : a < w := (le_max_left _ _).trans_lt hw.1
      have hinc : C * (B' * σ + σ⁻¹) * (v - w) ≤ σ := by
        refine (mul_le_mul_of_nonneg_left (a := C * (B' * σ + σ⁻¹)) (show v - w ≤ δ by
          linarith [le_max_right a (s₀ - δ / 2), hw.1]) hrate).trans ?_
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
      intro y hy
      refine hmono w _ _ (by linarith) (hdist w v ρ B' σ y (ρ / 4) hwa (h1.trans hsv) hv.2 le_rfl
        (le_max_right _ _) hσ0 (fun r hr => hPmono _ _ _ _ (hB r ⟨hwa.trans_le hr.1, hr.2.trans hv.2⟩)
          (le_max_left _ _)) (hvsub hy) (by linarith))
  exact absurd (csInf_le hGbdd hnew) (not_le.2 (max_lt h0 (by linarith)))

end Riemannian.LongTime
