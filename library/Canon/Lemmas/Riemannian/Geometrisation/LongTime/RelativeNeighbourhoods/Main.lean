/-
Canonical neighbourhoods near a controlled centre.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LocalControl.YoungPersist
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.ParabolicControl.Continuity
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.RelativeNeighbourhoods.Nearby
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.RelativeNeighbourhoods.Picking
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.Setting

/-!
# Canonical neighbourhoods near a controlled centre

Let the trajectory of a point `o` avoid the caps for a time of order `r₀²`, with `R ≤ r₀⁻²` within
`r₀` of it and balls of radius up to `r₀` that are not collapsed with constant `κ` within
`(A + 1) r₀` of it, and let `r₀` be large against the scale of surgery, whose quality may depend
on a bound of the constant of canonical neighbourhoods.  Then the points within
`A r₀` of it with `R ≥ K(A, κ) r₀⁻²` have canonical neighbourhoods of a constant `C₁(κ)` that does
not come from the parameters of the surgeries.

* `Riemannian.Surgery.exists_blowUpSequence_of_window`: windows about controlled centres that grow
  at the scale of the picked points give a blow-up sequence.
* `Riemannian.Surgery.exists_isCanonicalAt_of_controlledCentre`: at the present.
* `Riemannian.Surgery.exists_forallBack_isCanonicalAt`: along the centre.

Route: by contradiction, a point picked backwards in time and outwards; the limit of the blow-up
sequence is the hypothesis `hcore` (Kleiner–Lott 70, Perelman II.6.3 (b)).
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

set_option maxSynthPendingDepth 3

namespace Riemannian.Surgery

universe u

/-- **From windows to a blow-up sequence.** Let points `x k` at distance less than `d k` from
centres `o k` have scalar curvature `Q k`, and for the time `L k / Q k` let the centres be
controlled at scales `r k` with `r k ^ 2 Q k → ∞` and have canonical neighbourhoods above `3 Q k` in
windows of radius `ρ k` with `ρ k - d k ≥ √(L k / Q k) + L k (D k + 1) h`, where `L k → ∞` and
`Q k` times the time that has passed does so too.  If young caps persist as well, they form a
blow-up sequence. -/
theorem exists_blowUpSequence_of_window {ε C κ : ℝ} (hC : 0 ≤ C) {P : ℕ → SurgeryParams}
    {S : ℕ → Stage.{u}} {H : ∀ k, History (S k)} {o x : ∀ k, (S k).space.carrier}
    {Q r d ρ D : ℕ → ℝ}
    (hQ : ∀ k, Global.scal ((S k).metric (S k).finish) (x k) = Q k)
    (hH : ∀ k, (H k).IsBubblingOff (P k)) (hδ : ∀ k, 0 < (P k).δ)
    (hδ0 : ∀ k, (P k).δ ≤ 1 / ((k : ℝ) + 1)) (hh : ∀ k, 0 < (P k).h)
    (hΘ : ∀ k, Real.exp 4 ≤ (P k).Θ) (hΘD : ∀ k, (P k).Θ ≤ D k / (P k).h ^ 2)
    (hcaps : ∃ θ > (0 : ℝ), ∃ Bd : ℝ, ∀ L : ℝ, ∀ᶠ k in atTop, (H k).CapsPersist (P k) θ Bd L)
    (hr : ∀ k, 0 < r k) (hrQ : ∀ k : ℕ, (k : ℝ) + 1 ≤ r k * √(Q k))
    (hQt : ∀ k : ℕ, (k : ℝ) + 1 ≤ Q k * (S k).finish)
    (hx : ∀ k, x k ∈ Riemannian.ball ((S k).metric (S k).finish) (o k) (d k))
    (hρ : ∀ k : ℕ, d k + √(((k : ℝ) + 1) / Q k) +
      ((k : ℝ) + 1) * (D k + 1) * (P k).h ≤ ρ k)
    (hc : ∀ k : ℕ, (H k).ForallBack (IsControlledCentreAt (P k) κ (r k) (ρ k))
      ((S k).finish - ((k : ℝ) + 1) / Q k) (o k))
    (hwin : ∀ k : ℕ, (H k).ForallBack (fun S' t y => S'.start < t →
        ∀ z ∈ Riemannian.ball (S'.metric t) y (ρ k), 3 * Q k < Global.scal (S'.metric t) z →
          IsCanonicalAt (S'.metric t) ε C z)
      ((S k).finish - ((k : ℝ) + 1) / Q k) (o k)) :
    ∃ B : BlowUpSequence.{u} ε C κ, ∀ k ε' C',
      IsCanonicalAt ((B.S k).metric (B.S k).finish) ε' C' (B.x k) →
        IsCanonicalAt ((S k).metric (S k).finish) ε' C' (x k) := by
  have hk : ∀ k : ℕ, (0 : ℝ) < (k : ℝ) + 1 := fun k => by positivity
  have hQ0 : ∀ k, 0 < Q k := fun k => by
    by_contra hle
    have h := hrQ k
    rw [Real.sqrt_eq_zero'.2 (not_lt.1 hle), mul_zero] at h
    linarith [hk k]
  have hsQ : ∀ k, 0 < √(Q k) := fun k => Real.sqrt_pos.2 (hQ0 k)
  have hlt : ∀ k, (S k).start < (S k).finish := fun k => (S k).start_lt_finish
  have hbig : ∀ a : ℝ, ∀ᶠ k : ℕ in atTop, a ≤ (k : ℝ) + 1 :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).eventually_ge_atTop
  have hs : ∀ k, (S k).finish - ((k : ℝ) + 1) / Q k ≤ (S k).finish := fun k =>
    sub_le_self _ (div_nonneg (hk k).le (hQ0 k).le)
  have hdR : ∀ k, d k + √((k : ℝ) + 1) / √(Q k) ≤ ρ k := fun k => by
    rw [← Real.sqrt_div (hk k).le]
    have hD : 0 ≤ D k := by
      have := (Real.exp_pos 4).le.trans ((hΘ k).trans (hΘD k))
      rw [le_div_iff₀ (pow_pos (hh k) 2), zero_mul] at this
      exact this
    linarith [hρ k, mul_nonneg (mul_nonneg (hk k).le (by linarith : 0 ≤ D k + 1)) (hh k).le]
  -- balls about the point at the last time lie in the window
  have hnow : ∀ (A : ℝ) (k : ℕ), A ^ 2 ≤ (k : ℝ) + 1 → 0 < A →
      ∀ z ∈ Riemannian.ball ((S k).metric (S k).finish) (x k) (A / √(Q k)),
        z ∈ Riemannian.ball ((S k).metric (S k).finish) (o k) (ρ k) := fun A k hA hA0 z hz => by
    refine Riemannian.ball_subset_ball _ _ ?_
      (mem_ball_of_mem_ball_of_mem_ball _ (hx k) ((mem_ball_comm _).1 hz))
    refine le_trans (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (hsQ k).le)) (hdR k)
    exact Real.le_sqrt_of_sq_le hA
  obtain ⟨δ₁, hδ₁, hnear⟩ := History.exists_forallBack_nearby.{u}
  -- along the trajectory of a nearby point of bounded curvature
  have hpast : ∀ A : ℝ, 0 < A → ∀ B : ℝ, 0 < B → ∀ᶠ k : ℕ in atTop,
      r k * √(Q k) ≥ A ∧ ∀ w ∈ Riemannian.ball ((S k).metric (S k).finish) (x k) (A / √(Q k)),
      ∀ s, (S k).finish - A / Q k ≤ s → s ≤ (S k).finish →
        (H k).ScalLEBack s (fun _ => B * Q k) w →
      ∀ q : ∀ S' : Stage.{u}, ℝ → S'.space.carrier → Prop,
        (H k).ForallBack (fun S' t y => ∀ z ∈ Riemannian.ball (S'.metric t) y (ρ k), q S' t z)
          ((S k).finish - ((k : ℝ) + 1) / Q k) (o k) →
        (H k).ForallBack
          (fun S' t y => ∀ z ∈ Riemannian.ball (S'.metric t) y (A / √(Q k)), q S' t z) s w := by
    intro A hA B hB
    obtain ⟨N, hN, hnear⟩ := hnear C hC A hA B hB
    filter_upwards [hbig A, hbig (A + 1), hbig (N ^ 2), hbig N, hbig (1 / δ₁)]
      with k hkA hkA1 hkN2 hkN hkδ
    refine ⟨hkA.trans (hrQ k), fun w hw s hsA hsS hback q hq => ?_⟩
    have hQk := hQ0 k
    have hsL : (S k).finish - ((k : ℝ) + 1) / Q k ≤ s :=
      le_trans (sub_le_sub_left (div_le_div_of_nonneg_right hkA hQk.le) _) hsA
    have hQs : 1 ≤ Q k * s := by
      have h := mul_le_mul_of_nonneg_left hsA hQk.le
      rw [mul_sub, mul_div_cancel₀ _ hQk.ne'] at h
      linarith [hQt k]
    have hs0 : 0 ≤ s := le_of_lt (pos_of_mul_pos_right (zero_lt_one.trans_le hQs) hQk.le)
    refine hnear (Q₀ := (r k ^ 2)⁻¹) (d := d k) (ρ := ρ k) (o := o k) (x := x k) (hδ k)
      ((hδ0 k).trans ((one_div_le (hk k) hδ₁).2 hkδ)) (hh k) (hΘ k) (hΘD k) (hH k)
      (by positivity [hr k]) ?_ hs0 (by linarith) hsS hsA (hx k) hw hback ?_ ?_ q
      (hq.mono_time hsL)
    · rw [inv_le_iff_one_le_mul₀ (pow_pos (hr k) 2), ← Real.sq_sqrt hQk.le, ← mul_pow]
      nlinarith [hrQ k, hk k]
    · refine le_trans ?_ (hρ k)
      have hD : 0 ≤ D k + 1 := by
        have := (Real.exp_pos 4).le.trans ((hΘ k).trans (hΘD k))
        rw [le_div_iff₀ (pow_pos (hh k) 2), zero_mul] at this
        linarith
      rw [Real.sqrt_div (hk k).le]
      gcongr
      · exact Real.le_sqrt_of_sq_le hkN2
      · exact (hh k).le
    · refine (((hc k).mono_time hsL).and ((hwin k).mono_time hsL)).imp_valid (hH k)
        fun S' t y _ _ _ h => ⟨fun z hz => h.1.scal_le z ?_, h.1.avoids, fun hlt z hz hzR =>
          (h.2 hlt z hz (by linarith)).2.1⟩
      rwa [Real.sqrt_inv, Real.sqrt_sq (hr k).le, one_div, inv_inv] at hz
  refine ⟨{
    P := P, S := S, H := H, x := x, bubbling := hH, δ_pos := hδ, h_pos := hh
    δ_tendsto := squeeze_zero (fun k => (hδ k).le) hδ0 tendsto_one_div_add_atTop_nhds_zero_nat
    scal_mul_finish_tendsto := by
      refine tendsto_atTop_mono (fun k => ?_)
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      rw [hQ]
      exact hQt k
    young_caps := hcaps
    canonical₀ := fun A hA => ?_
    canonical := fun A hA B hB => ?_
    noncollapsed₀ := fun A hA => ?_
    noncollapsed := fun A hA B hB => ?_ }, fun _ _ _ h => h⟩
  · filter_upwards [hbig (A ^ 2)] with k hk2 z hz hzR
    rw [hQ] at hz hzR
    exact ((hwin k).last (hs k) (right_mem_Icc.2 (hlt k).le) (hlt k)) z (hnow A k hk2 hA z hz)
      (by linarith [hQ0 k])
  · filter_upwards [hpast A hA B hB] with k hk w hw s hsA hsS hback
    simp only [hQ] at hw hsA hback ⊢
    refine (hk.2 w hw s hsA hsS hback
      (fun S' t z => S'.start < t → 4 * Q k ≤ Global.scal (S'.metric t) z →
        IsCanonicalAt (S'.metric t) ε C z) ?_).imp_valid (hH k)
      fun S' t y _ _ _ h hlt z hz hzR => h z hz hlt hzR
    exact (hwin k).imp_valid (hH k) fun S' t y _ _ _ h z hz hlt hzR =>
      h hlt z hz (by linarith [hQ0 k])
  · filter_upwards [hbig (A ^ 2), hbig A] with k hk2 hkA z hz s hs0 hsA
    rw [hQ] at hz hsA
    exact ((hc k).last (hs k) (right_mem_Icc.2 (hlt k).le)).noncollapsed z (hnow A k hk2 hA z hz)
      s hs0 (le_of_mul_le_mul_right (hsA.trans (hkA.trans (hrQ k))) (hsQ k))
  · filter_upwards [hpast A hA B hB] with k hk w hw s hsA hsS hback
    simp only [hQ] at hw hsA hback ⊢
    refine hk.2 w hw s hsA hsS hback
      (fun S' t z => ∀ s', 0 < s' → s' * √(Q k) ≤ A → S'.IsNoncollapsedAt κ t z s') ?_
    exact (hc k).imp_valid (hH k) fun S' t y _ _ _ h z hz s' hs' hsA' =>
      h.noncollapsed z hz s' hs' (le_of_mul_le_mul_right (hsA'.trans hk.1) (hsQ k))

/-- The logarithmic loss of picking is small against the scale of the centre. -/
private theorem mul_logb_add_two_le {n x D Y : ℝ} (hn : 1 ≤ n) (hx : 0 < x) (hD : 0 ≤ D)
    (hY : 1 ≤ Y) (hYD : Y * x ^ 2 ≤ D) (hsmall : √x ≤ 1 / (20 * n * (D + 1) ^ 2)) :
    n * x * (D + 1) * (Real.logb 3 Y + 2) ≤ 1 / 2 := by
  have hx1 : √x ≤ 1 := hsmall.trans (by
    rw [div_le_one (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hn (sq_nonneg (D + 1))])
  have hlog : Real.logb 3 Y ≤ 4 * √(√Y) := by
    have h3 : (1 : ℝ) ≤ Real.log 3 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      linarith [Real.exp_one_lt_d9]
    refine (div_le_self (Real.log_nonneg hY) h3).trans ?_
    have hs : 0 < √(√Y) := by positivity
    have hlog4 : Real.log Y = 4 * Real.log √(√Y) := by
      rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt (by linarith)]
      ring
    rw [hlog4]
    linarith [Real.log_le_sub_one_of_pos hs]
  -- `x Y^{1/4} ≤ D^{1/4} √x`
  have hxY : x * √(√Y) ≤ (D + 1) * √x := by
    have h1 : √(√Y) * √x ≤ D + 1 := by
      have h2 : √(√(Y * x ^ 2)) ≤ √(√D) := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hYD)
      rw [Real.sqrt_mul (by linarith), Real.sqrt_sq hx.le,
        Real.sqrt_mul (Real.sqrt_nonneg _)] at h2
      have h3 : √(√D) ≤ D + 1 := by
        have h4 : √D ≤ D + 1 := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
        exact Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
      linarith
    calc x * √(√Y) = √(√Y) * √x * √x := by
          rw [mul_assoc, Real.mul_self_sqrt hx.le, mul_comm]
      _ ≤ (D + 1) * √x := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
  have hxx : x ≤ √x := by nlinarith [Real.mul_self_sqrt hx.le, Real.sqrt_nonneg x]
  calc n * x * (D + 1) * (Real.logb 3 Y + 2) ≤ n * (D + 1) * (4 * (x * √(√Y)) + 2 * x) := by
        rw [show n * x * (D + 1) * (Real.logb 3 Y + 2) =
          n * (D + 1) * (x * Real.logb 3 Y + 2 * x) by ring]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith [mul_le_mul_of_nonneg_left hlog hx.le]
    _ ≤ n * (D + 1) * (6 * ((D + 1) * √x)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith [Real.sqrt_nonneg x]
    _ = 6 * n * (D + 1) ^ 2 * √x := by ring
    _ ≤ 6 * n * (D + 1) ^ 2 * (1 / (20 * n * (D + 1) ^ 2)) :=
        mul_le_mul_of_nonneg_left hsmall (by positivity)
    _ = 3 / 10 := by field_simp; ring
    _ ≤ 1 / 2 := by norm_num

/-- **The picked point of a bad one.** A point near a controlled centre with
`R ≥ 400 L³ r₀⁻²` but no canonical neighbourhood gives one far out at the scale of its own
curvature, with a window of canonical neighbourhoods above `3 R` about a controlled centre. -/
theorem exists_pickedData {ε C₁ κ A L D r₀ s₀ : ℝ} (hL1 : 1 ≤ L) {P : SurgeryParams}
    {p : ∀ S : Stage.{u}, History S → Prop} (hp : History.IsTruncationStable p) {S : Stage.{u}}
    {H : History S} (hH : H.IsBubblingOff P) (hpH : p S H) (hh : 0 < P.h) (hD0 : 0 ≤ D)
    (hΘD₀ : P.Θ ≤ D / P.h ^ 2) (hr : 0 < r₀)
    (hhr : P.h ≤ (1 / (20 * (2 * L) * (D + 1) ^ 2)) ^ 2 * r₀) (hs₀ : 0 ≤ s₀)
    (hsf : s₀ + r₀ ^ 2 / 4 ≤ S.finish) {o z : S.space.carrier}
    (hc : H.ForallBack (IsControlledCentreAt P κ r₀ ((A + 1) * r₀)) s₀ o)
    (hz : z ∈ Riemannian.ball (S.metric S.finish) o (A * r₀))
    (hzR : 400 * L ^ 3 / r₀ ^ 2 ≤ Global.scal (S.metric S.finish) z)
    (hbad : ¬ IsCanonicalAt (S.metric S.finish) ε C₁ z) :
    ∃ (S' : Stage.{u}) (H' : History S') (o' x : S'.space.carrier) (d ρ : ℝ),
      H'.IsBubblingOff P ∧ p S' H' ∧
      L ≤ r₀ * √(Global.scal (S'.metric S'.finish) x) ∧
      L ≤ Global.scal (S'.metric S'.finish) x * S'.finish ∧
      ¬ IsCanonicalAt (S'.metric S'.finish) ε C₁ x ∧
      x ∈ Riemannian.ball (S'.metric S'.finish) o' d ∧
      d + √(L / Global.scal (S'.metric S'.finish) x) + L * (D + 1) * P.h ≤ ρ ∧
      H'.ForallBack (IsControlledCentreAt P κ r₀ ρ)
        (S'.finish - L / Global.scal (S'.metric S'.finish) x) o' ∧
      H'.ForallBack (fun A' t y => A'.start < t → ∀ z ∈ Riemannian.ball (A'.metric t) y ρ,
          3 * Global.scal (S'.metric S'.finish) x < Global.scal (A'.metric t) z →
            IsCanonicalAt (A'.metric t) ε C₁ z)
        (S'.finish - L / Global.scal (S'.metric S'.finish) x) o' := by
  have hL0 : 0 < L := by linarith
  set K := 400 * L ^ 3 with hK
  set q₀ := K / r₀ ^ 2 with hq₀
  have hq : 0 < q₀ := by positivity
  have hLq : L / q₀ = r₀ ^ 2 / (400 * L ^ 2) := by
    rw [hq₀, hK]
    field_simp
  have hLq' : L / q₀ ≤ r₀ ^ 2 / 400 := by
    rw [hLq]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by nlinarith)
  set E := 2 * L * P.h * (D + 1) with hE
  obtain ⟨S', H', o', x, hH', hp', hc', htime, hQq, hbad', d, hd, hxd, hdle, hwin⟩ :=
    History.exists_pickedPoint (L := L) (E := E) hL0.le (by positivity) hq hp hH hpH
      hc (by linarith [sq_nonneg r₀]) hz hzR hbad
  set Q := Global.scal (S'.metric S'.finish) x
  have hQ : 0 < Q := hq.trans_le hQq
  have hLQ : L / Q ≤ L / q₀ := div_le_div_of_nonneg_left hL0.le hq hQq
  have hsqrt : √(L / q₀) ≤ r₀ / 20 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, hLq'.trans_eq (by ring)⟩
  have hΘq : q₀ ≤ P.Θ := hQq.trans (hH'.isValid.scal_le _
    (right_mem_Icc.2 S'.start_lt_finish.le) x)
  have hloss : E * (Real.logb 3 (P.Θ / q₀) + 2) ≤ r₀ / 2 := by
    have h := mul_logb_add_two_le (n := 2 * L) (x := P.h / r₀) (D := D) (Y := P.Θ / q₀)
      (by linarith) (by positivity) hD0 ((one_le_div hq).2 hΘq) ?_ ?_
    · rw [hE, show 2 * L * P.h * (D + 1) = 2 * L * (P.h / r₀) * (D + 1) * r₀ by field_simp]
      calc _ = 2 * L * (P.h / r₀) * (D + 1) * (Real.logb 3 (P.Θ / q₀) + 2) * r₀ := by ring
        _ ≤ 1 / 2 * r₀ := mul_le_mul_of_nonneg_right h hr.le
        _ = r₀ / 2 := by ring
    · rw [hq₀, div_pow, div_mul_div_comm, div_le_iff₀ (by positivity)]
      rw [le_div_iff₀ (pow_pos hh 2)] at hΘD₀
      have h1 : K / r₀ ^ 2 * r₀ ^ 2 = K := div_mul_cancel₀ _ (by positivity)
      have hK1 : 1 ≤ K := by rw [hK]; nlinarith [pow_le_pow_left₀ zero_le_one hL1 3]
      rw [h1]
      nlinarith [mul_le_mul_of_nonneg_left hK1 hD0]
    · rw [Real.sqrt_le_iff]
      exact ⟨by positivity, (div_le_iff₀ hr).2 hhr⟩
  have hroot : √(L / Q) ≤ r₀ / 20 := (Real.sqrt_le_sqrt hLQ).trans hsqrt
  have hρ : d + √(L / Q) + E / 2 ≤ (A + 1) * r₀ := by
    have hE0 : 0 ≤ E := by positivity
    linarith
  have hs' : s₀ ≤ S'.finish - L / Q := by linarith [sq_nonneg r₀]
  refine ⟨S', H', o', x, d, d + √(L / Q) + E / 2, hH', hp', ?_, ?_, hbad', hxd,
    by rw [hE]; linarith, ?_, hwin⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hQq) hr.le)
    rw [hq₀, Real.sqrt_div' _ (sq_nonneg r₀), Real.sqrt_sq hr.le, mul_div_cancel₀ _ hr.ne']
    refine Real.le_sqrt_of_sq_le ?_
    rw [hK]
    nlinarith [pow_le_pow_right₀ hL1 (show 2 ≤ 3 by norm_num)]
  · refine le_trans ?_ (mul_le_mul hQq (show r₀ ^ 2 / 8 ≤ S'.finish by linarith [sq_nonneg r₀])
      (by positivity) hQ.le)
    rw [hq₀, hK]
    rw [show 400 * L ^ 3 / r₀ ^ 2 * (r₀ ^ 2 / 8) = 50 * L ^ 3 by field_simp; ring]
    nlinarith [pow_le_pow_right₀ hL1 (show 1 ≤ 3 by norm_num)]
  · exact (hc'.mono_time hs').imp_valid hH' fun _ t y _ _ _ h =>
      ⟨h.avoids, h.scal_le, fun p hp => h.noncollapsed p (ball_subset_ball hρ hp)⟩

/-- **Relative canonical neighbourhoods.** If the points of blow-up sequences have canonical
neighbourhoods, then near a controlled centre at a time `≥ r₀² / 4` the points with
`R ≥ K r₀⁻²` have them, with a constant that only depends on the non-collapsing. -/
theorem exists_isCanonicalAt_of_controlledCentre
    (hcore : ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ κ > (0 : ℝ), ∃ C' > (0 : ℝ), ∀ C > C',
      ∀ B : BlowUpSequence.{u} ε C κ, ∀ᶠ k in atTop,
        IsCanonicalAt ((B.S k).metric (B.S k).finish) (ε / 2) C' (B.x k))
    {ι ι' : Type*} {Good : ι → ι' → SurgeryParams → ∀ S : Stage.{u}, History S → Prop}
    (hGood : ∀ i j P, History.IsTruncationStable (Good i j P))
    (hcanonical : ∀ i, ∃ C r, 0 < r ∧ ∀ j P (S : Stage.{u}) (H : History S), Good i j P S H →
      0 ≤ P.C ∧ P.C ≤ C ∧ r ≤ P.r ∧ H.CanonicalBefore P S.finish)
    (hthreshold : ∀ i j, ∃ D, ∀ P (S : Stage.{u}) (H : History S), Good i j P S H →
      Real.exp 4 ≤ P.Θ ∧ P.Θ ≤ D / P.h ^ 2) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ κ > (0 : ℝ), ∃ C₁ > (0 : ℝ), ∀ A > (0 : ℝ),
      ∃ K > (0 : ℝ), ∀ i, ∃ δ₀ > (0 : ℝ), ∀ j, ∃ θ > (0 : ℝ), ∃ h₀ > (0 : ℝ),
      ∀ (P : SurgeryParams) (S : Stage.{u}) (H : History S), 0 < P.δ → P.δ ≤ δ₀ → 0 < P.h →
        P.h ≤ h₀ → H.IsBubblingOff P → Good i j P S H →
          ∀ {r₀ s₀ : ℝ} {o : S.space.carrier}, 0 < r₀ →
        P.h ≤ θ * r₀ → 0 ≤ s₀ → s₀ + r₀ ^ 2 / 4 ≤ S.finish →
        H.ForallBack (IsControlledCentreAt P κ r₀ ((A + 1) * r₀)) s₀ o →
        ∀ z ∈ Riemannian.ball (S.metric S.finish) o (A * r₀),
          K / r₀ ^ 2 ≤ Global.scal (S.metric S.finish) z →
            IsCanonicalAt (S.metric S.finish) ε C₁ z := by
  obtain ⟨ε₀, hε₀, hcore⟩ := hcore
  refine ⟨ε₀, hε₀, fun ε hε κ hκ => ?_⟩
  obtain ⟨C', hC', hcore⟩ := hcore ε hε κ hκ
  refine ⟨C' + 1, by linarith, fun A hA => ?_⟩
  set C₁ := C' + 1
  choose D hD using hthreshold
  choose Cb rb hrb hcb using hcanonical
  obtain ⟨θY, hθY, Bd, hyoung⟩ := History.exists_capsPersist_young.{u}
  by_contra hfail
  push Not at hfail
  have key : ∀ k : ℕ, ∃ (P : SurgeryParams) (S : Stage.{u}) (H : History S)
      (o x : S.space.carrier) (r₀ d ρ D : ℝ),
      H.IsBubblingOff P ∧ H.CapsPersist P θY Bd ((k : ℝ) + 1) ∧ 0 < P.δ ∧
      P.δ ≤ 1 / ((k : ℝ) + 1) ∧ 0 < P.h ∧
      Real.exp 4 ≤ P.Θ ∧ P.Θ ≤ D / P.h ^ 2 ∧ 0 < r₀ ∧
      (k : ℝ) + 1 ≤ r₀ * √(Global.scal (S.metric S.finish) x) ∧
      (k : ℝ) + 1 ≤ Global.scal (S.metric S.finish) x * S.finish ∧
      ¬ IsCanonicalAt (S.metric S.finish) ε C₁ x ∧
      x ∈ Riemannian.ball (S.metric S.finish) o d ∧
      d + √(((k : ℝ) + 1) / Global.scal (S.metric S.finish) x) +
        ((k : ℝ) + 1) * (D + 1) * P.h ≤ ρ ∧
      H.ForallBack (IsControlledCentreAt P κ r₀ ρ)
        (S.finish - ((k : ℝ) + 1) / Global.scal (S.metric S.finish) x) o ∧
      H.ForallBack (fun S' t y => S'.start < t → ∀ z ∈ Riemannian.ball (S'.metric t) y ρ,
          3 * Global.scal (S.metric S.finish) x < Global.scal (S'.metric t) z →
            IsCanonicalAt (S'.metric t) ε C₁ z)
        (S.finish - ((k : ℝ) + 1) / Global.scal (S.metric S.finish) x) o := by
    intro k
    obtain ⟨i, hfail⟩ := hfail (400 * ((k : ℝ) + 1) ^ 3) (by positivity)
    obtain ⟨δY, hδY, hY, hhY, hpersist⟩ := hyoung ((k : ℝ) + 1) (max (Cb i) 1)
      (lt_max_of_lt_right one_pos) (rb i) (hrb i)
    obtain ⟨j, hfail⟩ := hfail (min (1 / ((k : ℝ) + 1)) δY) (lt_min (by positivity) hδY)
    obtain ⟨P, S, H, hδ, hδle, hh, hhle, hH, hgood, r₀, s₀, o, hr, hhr, hs₀, hsf, hc, z, hz, hzR,
      hbad⟩ := hfail ((1 / (20 * (2 * ((k : ℝ) + 1)) * (|D i j| + 1) ^ 2)) ^ 2) (by positivity)
        hY hhY
    obtain ⟨hΘ, hΘD⟩ := hD i j P S H hgood
    have hΘD' : P.Θ ≤ |D i j| / P.h ^ 2 :=
      hΘD.trans (div_le_div_of_nonneg_right (le_abs_self _) (sq_nonneg _))
    obtain ⟨S', H', o', x, d, ρ, h1, hgood', h2, h3, h4, h5, h6, h7, h8⟩ :=
      exists_pickedData (le_add_of_nonneg_left k.cast_nonneg) (hGood i j P) hH hgood hh
        (abs_nonneg _)
        hΘD' hr hhr hs₀ hsf hc hz hzR hbad
    obtain ⟨hC0, hPC, hPr, hcn⟩ := hcb i j P S' H' hgood'
    exact ⟨P, S', H', o', x, r₀, d, ρ, |D i j|, h1,
      hpersist hδ (hδle.trans (min_le_right _ _)) hh hhle hC0
        (hPC.trans (le_max_left _ _)) hPr h1 hcn, hδ,
      hδle.trans (min_le_left _ _), hh, hΘ, hΘD', hr, h2, h3, h4, h5, h6,
      h7, h8⟩
  choose P S H o x r₀ d ρ D' hH hcaps hδ hδ0 hh hΘ hΘD hr hrQ hQt hbad hx hρ hc hwin using key
  have hcaps' : ∀ L : ℝ, ∀ᶠ k : ℕ in atTop, (H k).CapsPersist (P k) θY Bd L := fun L => by
    filter_upwards [(tendsto_atTop_add_const_right _ (1 : ℝ)
      tendsto_natCast_atTop_atTop).eventually_ge_atTop L] with k hkL using (hcaps k).mono hkL
  obtain ⟨B, hB⟩ := exists_blowUpSequence_of_window (ε := ε) (C := C₁) (κ := κ) (by linarith)
    (fun k => rfl) hH hδ hδ0 hh hΘ hΘD ⟨θY, hθY.1, Bd, hcaps'⟩ hr hrQ hQt hx hρ hc hwin
  obtain ⟨k, hk⟩ := (hcore C₁ (by linarith) B).exists
  have hQ : 0 < Global.scal ((S k).metric (S k).finish) (x k) := by
    by_contra hle
    have h := hrQ k
    rw [Real.sqrt_eq_zero'.2 (not_lt.1 hle), mul_zero] at h
    linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  exact hbad k ((hB k _ _ hk).mono hQ (by linarith [hε.1]) (by linarith))

/-- **Relative canonical neighbourhoods along the centre.** A centre controlled for the time `r₀²`
has canonical neighbourhoods of the points within `A r₀` with `R ≥ K r₀⁻²` for the time
`r₀² / 2`. -/
theorem exists_forallBack_isCanonicalAt
    (hcore : ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ κ > (0 : ℝ), ∃ C' > (0 : ℝ), ∀ C > C',
      ∀ B : BlowUpSequence.{u} ε C κ, ∀ᶠ k in atTop,
        IsCanonicalAt ((B.S k).metric (B.S k).finish) (ε / 2) C' (B.x k))
    {ι ι' : Type*} {Good : ι → ι' → SurgeryParams → ∀ S : Stage.{u}, History S → Prop}
    (hGood : ∀ i j P, History.IsTruncationStable (Good i j P))
    (hcanonical : ∀ i, ∃ C r, 0 < r ∧ ∀ j P (S : Stage.{u}) (H : History S), Good i j P S H →
      0 ≤ P.C ∧ P.C ≤ C ∧ r ≤ P.r ∧ H.CanonicalBefore P S.finish)
    (hthreshold : ∀ i j, ∃ D, ∀ P (S : Stage.{u}) (H : History S), Good i j P S H →
      Real.exp 4 ≤ P.Θ ∧ P.Θ ≤ D / P.h ^ 2) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ κ > (0 : ℝ), ∃ C₁ > (0 : ℝ), ∀ A > (0 : ℝ),
      ∃ K > (0 : ℝ), ∀ i, ∃ δ₀ > (0 : ℝ), ∀ j, ∃ θ > (0 : ℝ), ∃ h₀ > (0 : ℝ),
      ∀ (P : SurgeryParams) (S : Stage.{u}) (H : History S), 0 < P.δ → P.δ ≤ δ₀ → 0 < P.h →
        P.h ≤ h₀ → H.IsBubblingOff P → Good i j P S H → ∀ {r₀ : ℝ} {o : S.space.carrier}, 0 < r₀ →
        P.h ≤ θ * r₀ → r₀ ^ 2 ≤ S.finish →
        H.ForallBack (IsControlledCentreAt P κ r₀ ((A + 1) * r₀)) (S.finish - r₀ ^ 2) o →
        H.ForallBack (fun S' t y => S'.start < t → ∀ z ∈ Riemannian.ball (S'.metric t) y (A * r₀),
          K / r₀ ^ 2 ≤ Global.scal (S'.metric t) z → IsCanonicalAt (S'.metric t) ε C₁ z)
          (S.finish - r₀ ^ 2 / 2) o := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_isCanonicalAt_of_controlledCentre hcore hGood hcanonical hthreshold
  refine ⟨ε₀, hε₀, fun ε hε κ hκ => ?_⟩
  obtain ⟨C₁, hC₁, h⟩ := h ε hε κ hκ
  refine ⟨C₁, hC₁, fun A hA => ?_⟩
  obtain ⟨K, hK, h⟩ := h A hA
  refine ⟨K, hK, fun i => ?_⟩
  obtain ⟨δ₀, hδ₀, h⟩ := h i
  refine ⟨δ₀, hδ₀, fun j => ?_⟩
  obtain ⟨θ, hθ, h₀, hh₀, h⟩ := h j
  refine ⟨θ, hθ, h₀, hh₀, fun P S H hδ hδle hh hhle hH hgood {r₀ o} hr hhr hrS hc => ?_⟩
  exact History.forallBack_of_truncations (hGood i j P) (s₁ := S.finish - r₀ ^ 2 / 2)
    (fun _ _ _ _ hy => hy) (by linarith [sq_nonneg r₀])
    (fun S' H' y hH' hgood' hc' hfin => h P S' H' hδ hδle hh hhle hH' hgood' hr hhr (by linarith)
      (by linarith [sq_nonneg r₀]) hc') o hH hgood hc

end Riemannian.Surgery

end
