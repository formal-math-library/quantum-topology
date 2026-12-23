/-
The zeros of solutions and their phases in the tube of an orbit, near a surface.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.SteadySurface
import Canon.Lemmas.SeibergWitten.VortexEnd.SheetBound
import Canon.Lemmas.SeibergWitten.VortexPosition.MovingTubePhase
import Canon.Lemmas.SeibergWitten.VortexPosition.MovingTubeRoots
import Canon.Lemmas.SeibergWitten.VortexPosition.PhaseCover
import Canon.Lemmas.SeibergWitten.VortexPosition.TubeDistance
import Canon.Lemmas.SeibergWitten.VortexPosition.TubePoints

/-!
# Solutions near a surface in the tube of an orbit

Let the zeros of solutions in the tube of an orbit converge to a surface. Far from the orbit let
them be near the surface, up to a small distance. Then this holds near the orbit, too, and two such
solutions differ by a phase.

## Main results

* `SeibergWitten.VortexPosition.exists_isNearOver_tube`: the zeros.
* `SeibergWitten.VortexPosition.exists_hasPhaseNear_tube`: the phases.
-/

open Complex EmbeddedContact Filter Manifold MeasureTheory Metric Set Topology
open FurtherProofs.MonopoleKnot SeibergWitten.MovingPath
open SeibergWitten.LargeField SeibergWitten.VortexEnd SeibergWitten.VortexLine
open SeibergWitten.VortexSurface (localScale localScale_pos localScale_pow_four)
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexPosition

/-- The sheets of a curve are Lipschitz. -/
private theorem exists_norm_sheet_sub_le {τ φ S : ℝ} {m : ℕ} {a : Fin m → ℂ → ℂ}
    (ha : IsSheets τ φ S a) (hτ : 0 < τ) {d : ℝ} (hd : 0 < d) : ∃ L : ℝ, 0 ≤ L ∧
      ∀ i b b', S + d ≤ b.re → S + d ≤ b'.re → ‖a i b' - a i b‖ ≤ L * ‖b' - b‖ := by
  obtain ⟨L, hL, h⟩ := ha.exists_norm_le_of_le hτ hd
  refine ⟨L, hL, fun i b b' hb hb' => ?_⟩
  exact (convex_halfSpace_re_ge (S + d)).norm_image_sub_le_of_norm_deriv_le (f := a i)
    (fun c hc => (ha.differentiableOn i).differentiableAt
      ((isOpen_lt continuous_const continuous_re).mem_nhds (by
        change S + d ≤ c.re at hc
        change S < c.re
        linarith))) (fun c hc => (h i c hc).2) hb hb'

/-- Points near a point of a sheet. -/
private theorem norm_sub_sheet_le {m : ℕ} {a : Fin m → ℂ → ℂ} {s L ε : ℝ} (hL : 0 ≤ L)
    (ha : ∀ i b b', s ≤ b.re → s ≤ b'.re → ‖a i b' - a i b‖ ≤ L * ‖b' - b‖) {i : Fin m} {b b' x : ℂ}
    (hb : s + ε ≤ b.re) (hb' : ‖b' - b‖ ≤ ε) (hx : ‖a i b' - x‖ ≤ ε) :
    ‖x - a i b‖ ≤ (1 + L) * ε := by
  have h1 := (abs_le.1 ((abs_re_le_norm _).trans hb')).1
  rw [sub_re] at h1
  have h2 := ha i b b' (by linarith [(norm_nonneg _).trans hb']) (by linarith)
  rw [norm_sub_rev] at hx
  calc ‖x - a i b‖ ≤ ‖x - a i b'‖ + ‖a i b' - a i b‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε + L * ε := add_le_add hx (h2.trans (by gcongr))
    _ = _ := by ring

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {T : LinearTube e}

/-- Points of the tube in flat coordinates. -/
private theorem exists_flatBox_eq [IsManifold (𝓡 3) ∞ Y] (T : LinearTube e) (ν t : ℝ) (p : ℝ × ℂ) :
    ∃ c x : ℂ, ‖x‖ = ‖p.2‖ ∧ T.flatBox ν (c, x) = (t, T p) := by
  have h1 : exp (ν * p.1 * I) * (exp (-(ν * p.1 * I)) * p.2) = p.2 := by
    rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  refine ⟨⟨t, p.1⟩, exp (-(ν * p.1 * I)) * p.2, ?_,
    Prod.ext rfl (congrArg (fun w => T (p.1, w)) h1)⟩
  exact (LinearTube.norm_exp_mul_snd ν (⟨t, p.1⟩, _)).symm.trans (congrArg norm h1)

/-- Compact sets that do not meet the orbit keep a distance from it. -/
private theorem exists_le_norm_of_mem [T2Space Y] {A : Set Y} (hA : IsCompact A)
    (h0 : ∀ t, T (t, 0) ∉ A) {d : ℝ} (hd : d < T.radius) :
    ∃ ρ > 0, ∀ p : ℝ × ℂ, ‖p.2‖ ≤ d → T p ∈ A → ρ ≤ ‖p.2‖ := by
  have h1 : IsCompact (Icc 0 T.period ×ˢ closedBall (0 : ℂ) d) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have h2 : ContinuousOn T (Icc 0 T.period ×ˢ closedBall (0 : ℂ) d) :=
    T.contMDiffOn.continuousOn.mono fun p hp => (mem_closedBall_zero_iff.1 hp.2).trans_lt hd
  have h3 := h1.of_isClosed_subset (h2.preimage_isClosed_of_isClosed h1.isClosed hA.isClosed)
    inter_subset_left
  obtain ⟨ρ, hρ, h4⟩ := h3.exists_forall_le' (f := fun p => ‖p.2‖) (by fun_prop) (a := 0)
    fun p hp => norm_pos_iff.2 fun h => h0 p.1 (h ▸ hp.2)
  refine ⟨ρ, hρ, fun p hp hpA => ?_⟩
  obtain ⟨s, hs, h5⟩ := T.exists_mem_Icc_forall_apply_eq p.1
  exact h4 (s, p.2) ⟨⟨hs, mem_closedBall_zero_iff.2 hp⟩, by
    change T (s, p.2) ∈ A
    rwa [h5 _ (hp.trans_lt hd)]⟩

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] in
/-- The local scale, where the perturbation has the length `r`. -/
private theorem sqrt_le_localScale {W : ℝ → Y → Fin 3 → ℝ} {r t : ℝ} {y : Y} (hr : 1 ≤ r)
    (hW : W t y = r • ![1, 0, 0]) :
    √r ≤ localScale W r t y ∧ localScale W r t y ≤ 2 * √r := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have h1 : localScale W r t y ^ 4 = r ^ 2 + r ^ (4 / 3 : ℝ) := by
    rw [localScale_pow_four hr0, hW]
    simp [sq]
  have h2 : √r ^ 4 = r ^ 2 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hr0]
  have h3 : r ^ (4 / 3 : ℝ) ≤ r ^ 2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
  have h4 := Real.rpow_nonneg hr0 (4 / 3)
  have h5 := (localScale_pos (w := W) (t := t) (y := y) (one_pos.trans_le hr)).le
  refine ⟨(pow_le_pow_iff_left₀ (by positivity) h5 four_ne_zero).1 (by linarith),
    (pow_le_pow_iff_left₀ h5 (by positivity) four_ne_zero).1 ?_⟩
  rw [mul_pow, h2]
  linarith [sq_nonneg r]

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {ν : ℝ}

/-- The zeros of a solution in flat coordinates. -/
private theorem flatBox_mem_zeroSet_iff (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hT : T.IsAdapted he u (fun _ => ![1, 0, 0]) 0) {R r : ℝ} (hR : R ≤ T.radius) (hr : 0 < r)
    {W : ℝ → Y → Fin 3 → ℝ} (hW : ∀ t, ∀ p : ℝ × ℂ, ‖p.2‖ < R → W t (T p) = r • ![1, 0, 0])
    (z : ℝ → MonopoleFloer.Field Y) {p : ℂ × ℂ} (hp : ‖p.2‖ < R) :
    T.flatBox ν p ∈ zeroSet he u W z ↔
      tubeSection he u T ν (fun t => ((z t).1, (√r)⁻¹ • (z t).2)) p = 0 := by
  have h1 := (LinearTube.norm_exp_mul_snd ν p).trans_lt hp
  have h2 : fieldDirection W (T.flatBox ν p).1 (T.flatBox ν p).2 = ![1, 0, 0] := by
    have h3 : W (T.flatBox ν p).1 (T.flatBox ν p).2 = r • ![1, 0, 0] := hW _ _ h1
    have h4 : (r • ![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ (r • ![1, 0, 0]) = r ^ 2 := by
      simp [sq]
    rw [fieldDirection, h3, h4, Real.sqrt_sq hr.le, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have h3 := norm_alphaPath_flatBox hn hT z (Real.sqrt_pos.2 hr) (hp.trans_le hR) (ν := ν)
  rw [← norm_eq_zero (a := tubeSection he u T ν _ p),
    ← mul_eq_zero_iff_left (Real.sqrt_pos.2 hr).ne', ← h3, norm_eq_zero]
  change alphaPart (fieldDirection W (T.flatBox ν p).1 (T.flatBox ν p).2) _ _ = 0 ↔ _
  rw [h2]
  rfl

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {T : LinearTube e} {ν : ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hT : T.IsAdapted he u (fun _ => ![1, 0, 0]) 0) (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0)
  {E R S : ℝ} {k q q' : ℕ} {a : Fin q → ℂ → ℂ} {a' : Fin q' → ℂ → ℂ} {r : ℕ → ℝ}
  (hs : IsStableTube T.period (ν * T.period) S k a a') (hR : R ∈ Ioc 0 T.radius)
  (haR : ∀ c : ℂ, S < c.re → (∀ i, ‖a i c‖ ≤ R / 2) ∧ ∀ i, ‖a' i c‖ ≤ R / 2)
  {W : ℕ → ℝ → Y → Fin 3 → ℝ}
  (hW : ∀ n t, ∀ p : ℝ × ℂ, ‖p.2‖ < R → W n t (T p) = r n • ![1, 0, 0])
  {N : ℕ} {κ : Y → EuclideanSpace ℝ (Fin N)}
  (hκ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ κ ∧ Function.Injective κ ∧
    ∀ y, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) κ y))
  {Z : Set (ℝ × Y)} (hZ : ∀ c x : ℂ, S < c.re → ‖x‖ < R →
    (T.flatBox ν (c, x) ∈ Z ↔ ∃ i, x = a i c) ∧ (T.flatBox ν (-c, x) ∈ Z ↔ ∃ i, x = a' i c))

include hdir hn hT hν hs hR haR hW hκ hZ

/-- If the zeros are near the surface far from the orbit, then they are near the sheets. -/
private theorem exists_hasRootsNear_of_isNearOver {z : ℕ → ℝ → MonopoleFloer.Field Y}
    (h : HasTubeLimit he u T ν E R S k a a' r fun n t => ((z n t).1, (√(r n))⁻¹ • (z n t).2)) :
    ∃ S' d d₀ C H₀ : ℝ, S < S' ∧ 0 < d₀ ∧ d₀ < d ∧ d < R / 2 ∧ 0 < H₀ ∧ ∀ᶠ n in atTop,
      ∀ H, 0 ≤ H → H ≤ H₀ → IsNearOver κ (T '' {p | d₀ ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ d}) H
        (zeroSet he u (W n) (z n)) Z →
      let w (c x : ℂ) := tubeSection he u T ν (fun t => ((z n t).1, (√(r n))⁻¹ • (z n t).2)) (c, x)
      (∀ c : ℂ, S' < c.re →
        HasRootsNear (w c) d (C * H + 1 / r n) (Fin.append (0 : Fin k → ℂ) (a · c)) ∧
        HasRootsNear (w (-c)) d (C * H + 1 / r n) (Fin.append (0 : Fin k → ℂ) (a' · c))) ∧
      ∀ c : ℂ, |c.re| < S' + 1 → HasRootsNear (w c) d₀ (1 / r n) (0 : Fin k → ℂ) := by
  obtain ⟨S', d, d₀, C, hS, hd₀, hd, hdR, h1⟩ := h.exists_hasRootsNear hdir hn hT hν hs hR haR
  obtain ⟨M, hM, h2⟩ := LinearTube.exists_flatBox_eq hκ he T ν (d := d)
    (by linarith [hR.1, hR.2])
  obtain ⟨L, hL, h3⟩ := exists_norm_sheet_sub_le hs.isSheets hs.pos (half_pos (sub_pos.2 hS))
  obtain ⟨L', hL', h4⟩ := exists_norm_sheet_sub_le hs.isSheets_neg hs.pos (half_pos (sub_pos.2 hS))
  refine ⟨S', d, d₀, C * ((1 + L + L') * M), min (1 / M) (min ((S' - S) / 2 / M) (R / 2 / M)), hS,
    hd₀, hd, hdR, lt_min (by positivity) (lt_min (div_pos (half_pos (sub_pos.2 hS)) hM)
      (div_pos (half_pos hR.1) hM)), ?_⟩
  filter_upwards [h1, h.tendsto_atTop.eventually_gt_atTop 0] with n h1 hr0 H hH0 hH hnear
  rw [le_min_iff, le_min_iff] at hH
  have hHS := (le_div_iff₀' hM).1 hH.2.1
  have hHR := (le_div_iff₀' hM).1 hH.2.2
  -- a near point of the surface
  have h5 (b x : ℂ) (hx : ‖x‖ < d) (hx' : d₀ < ‖x‖) (h0 : tubeSection he u T ν
      (fun t => ((z n t).1, (√(r n))⁻¹ • (z n t).2)) (b, x) = 0) : ∃ b' x' : ℂ, ‖x'‖ < R ∧
        T.flatBox ν (b', x') ∈ Z ∧ ‖b' - b‖ ≤ M * H ∧ ‖x' - x‖ ≤ M * H := by
    have h6 := LinearTube.norm_exp_mul_snd ν (b, x)
    obtain ⟨q, hqZ, hq⟩ := hnear (T.flatBox ν (b, x))
      ((flatBox_mem_zeroSet_iff hn hT hR.2 hr0 (hW n) (z n) (by linarith [hR.1])).2 h0)
      ⟨(b.im, exp (ν * b.im * I) * x), ⟨hx'.le.trans_eq h6.symm, h6.trans_le hx.le⟩, rfl⟩
    obtain ⟨b', x', rfl, h7, h8⟩ := h2 b x q hx.le (hq.trans hH.1)
    have h8' : ‖x' - x‖ ≤ M * H := h8.trans (by gcongr)
    exact ⟨b', x', by linarith [norm_le_norm_add_norm_sub' x' x], hqZ, h7.trans (by gcongr), h8'⟩
  have hMH : 0 ≤ M * H := by positivity
  rw [mul_assoc C, mul_assoc _ M]
  refine h1 _ (by positivity) fun c x hc _ hx => ⟨fun h0 => ?_, fun h0 => ?_⟩
  · rcases le_or_gt ‖x‖ d₀ with h6 | h6
    · exact .inl h6
    obtain ⟨b', x', hx', hZ', h7, h8⟩ := h5 c x hx h6 h0
    have h9 := (abs_le.1 ((abs_re_le_norm _).trans h7)).1
    rw [sub_re] at h9
    obtain ⟨i, rfl⟩ := (hZ b' x' (by linarith) hx').1.1 hZ'
    exact .inr ⟨i, (norm_sub_sheet_le hL h3 (by linarith) h7 h8).trans
      (mul_le_mul_of_nonneg_right (by linarith) hMH)⟩
  · rcases le_or_gt ‖x‖ d₀ with h6 | h6
    · exact .inl h6
    obtain ⟨b', x', hx', hZ', h7, h8⟩ := h5 (-c) x hx h6 h0
    rw [← norm_neg, neg_sub, ← neg_sub_neg, neg_neg] at h7
    have h9 := (abs_le.1 ((abs_re_le_norm _).trans h7)).1
    rw [sub_re] at h9
    obtain ⟨i, rfl⟩ := (hZ (-b') x' (by linarith) hx').2.1 (by rwa [neg_neg])
    exact .inr ⟨i, (norm_sub_sheet_le hL' h4 (by linarith) h7 h8).trans
      (mul_le_mul_of_nonneg_right (by linarith) hMH)⟩

/-- **Positions in the tube**: the zeros of solutions are as near to the surface as far from the
orbit, up to a factor. -/
theorem exists_isNearOver_tube {z : ℕ → ℝ → MonopoleFloer.Field Y}
    (h : HasTubeLimit he u T ν E R S k a a' r fun n t => ((z n t).1, (√(r n))⁻¹ • (z n t).2)) :
    ∃ d d₀ C : ℝ, 0 < d₀ ∧ d₀ < d ∧ d < R ∧ ∀ A, IsCompact A → (∀ t, T (t, 0) ∉ A) → ∀ η > 0,
      ∃ H₀ > 0, ∀ᶠ n in atTop, ∀ H, 0 ≤ H → H ≤ H₀ →
        IsNearOver κ (T '' {p | d₀ ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ d}) H (zeroSet he u (W n) (z n)) Z →
        IsNearOver κ (A ∩ T '' {p | ‖p.2‖ ≤ d}) (C * H + η / √(r n)) (zeroSet he u (W n) (z n))
          Z := by
  obtain ⟨S', d, d₀, C, H₀, hS, hd₀, hd, hdR, hH₀, h1⟩ :=
    exists_hasRootsNear_of_isNearOver hdir hn hT hν hs hR haR hW hκ hZ h
  obtain ⟨L, h2⟩ := T.exists_forall_dist_flatBox_le hκ.1 ν (d := R / 2) (by linarith [hR.1, hR.2])
  refine ⟨d, d₀, 1 + |L| * |C|, hd₀, hd, by linarith [hR.1], fun A hA h0 η hη => ?_⟩
  obtain ⟨ρ, hρ, h3⟩ := exists_le_norm_of_mem hA h0 (d := d) (by linarith [hR.1, hR.2])
  refine ⟨min H₀ (ρ / 2 / (|C| + 1)), lt_min hH₀ (by positivity), ?_⟩
  have h4 : Tendsto (fun n => 1 / r n) atTop (𝓝 0) := h.tendsto_atTop.const_div_atTop 1
  have h5 : Tendsto (fun n => |L| / √(r n)) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp h.tendsto_atTop).const_div_atTop _
  filter_upwards [h1, h.tendsto_atTop.eventually_gt_atTop 0,
    h4.eventually_lt_const (half_pos hρ), h5.eventually_le_const hη]
    with n h1 hr0 h4 h5 H hH0 hH hnear
  obtain ⟨h6, h7⟩ := h1 H hH0 (hH.trans (min_le_left _ _)) hnear
  have hr1 : 0 < √(r n) := Real.sqrt_pos.2 hr0
  have h8 : C * H + 1 / r n < ρ := by
    have h9 := hH.trans (min_le_right _ _)
    rw [le_div_iff₀' (by positivity)] at h9
    have h10 : C * H ≤ (|C| + 1) * H :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) hH0
    linarith
  have h9 : |L| * (C * H + 1 / r n) ≤ (1 + |L| * |C|) * H + η / √(r n) := by
    have h9 := div_le_div_of_nonneg_right h5 hr1.le
    rw [div_div, Real.mul_self_sqrt hr0.le, ← mul_one_div] at h9
    have h10 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self C) hH0)
      (abs_nonneg L)
    linarith
  rintro ⟨t, _⟩ hp ⟨hpA, p, hpd, rfl⟩
  obtain ⟨c, x, hx, hcx⟩ := exists_flatBox_eq T ν t p
  have hxd : ‖x‖ ≤ d := hx.trans_le hpd
  have hxρ : ρ ≤ ‖x‖ := hx.symm ▸ h3 p hpd hpA
  rcases le_or_gt d₀ ‖x‖ with h10 | h10
  · obtain ⟨q, hq, hq'⟩ := hnear (t, T p) hp ⟨p, ⟨h10.trans_eq hx, hpd⟩, rfl⟩
    refine ⟨q, hq, hq'.trans ?_⟩
    have h11 : 0 ≤ |L| * |C| * H + η / √(r n) := by positivity
    linarith
  rw [← hcx, flatBox_mem_zeroSet_iff hn hT hR.2 hr0 (hW n) (z n) (by linarith [hR.1])] at hp
  obtain ⟨b, hbZ, hb, hxb⟩ : ∃ b : ℂ, T.flatBox ν (c, b) ∈ Z ∧ ‖b‖ ≤ R / 2 ∧
      ‖x - b‖ ≤ C * H + 1 / r n := by
    rcases lt_or_ge S' c.re with h11 | h11
    · obtain ⟨i, hi⟩ := (h6 c h11).1.1 x (mem_ball_zero_iff.2 (h10.trans hd)) hp
      induction i using Fin.addCases with
      | left i =>
        rw [Fin.append_left, Pi.zero_apply, sub_zero] at hi
        linarith
      | right i =>
        rw [Fin.append_right] at hi
        have h12 := (haR c (by linarith)).1 i
        exact ⟨_, (hZ c _ (by linarith) (by linarith [hR.1])).1.2 ⟨i, rfl⟩, h12, hi⟩
    rcases lt_or_ge S' (-c).re with h12 | h12
    · obtain ⟨i, hi⟩ := (h6 (-c) h12).2.1 x (mem_ball_zero_iff.2 (h10.trans hd)) (by rwa [neg_neg])
      induction i using Fin.addCases with
      | left i =>
        rw [Fin.append_left, Pi.zero_apply, sub_zero] at hi
        linarith
      | right i =>
        rw [Fin.append_right] at hi
        have h13 := (haR (-c) (by linarith)).2 i
        have h14 := (hZ (-c) _ (by linarith) (by linarith [hR.1])).2.2 ⟨i, rfl⟩
        rw [neg_neg] at h14
        exact ⟨_, h14, h13, hi⟩
    · rw [neg_re] at h12
      obtain ⟨i, hi⟩ := (h7 c (abs_lt.2 ⟨by linarith, by linarith⟩)).1 x
        (mem_ball_zero_iff.2 h10) hp
      rw [Pi.zero_apply, sub_zero] at hi
      linarith
  refine ⟨_, hbZ, ?_⟩
  have h11 := h2 c x b (by linarith) hb
  rw [hcx] at h11
  exact h11.trans ((mul_le_mul (le_abs_self L) hxb (norm_nonneg _) (abs_nonneg L)).trans h9)

/-- **Phases in the tube**, for two solutions whose zeros are near the surface far from the
orbit. -/
theorem exists_hasPhaseNear_tube {z : Fin 2 → ℕ → ℝ → MonopoleFloer.Field Y}
    (h : ∀ j, HasTubeLimit he u T ν E R S k a a' r
      fun n t => ((z j n t).1, (√(r n))⁻¹ • (z j n t).2)) :
    ∃ d d₀ : ℝ, 0 < d₀ ∧ d₀ < d ∧ d < R ∧
      ((∀ j, ∀ η > 0, ∀ᶠ n in atTop, IsNearOver κ (T '' {p | d₀ ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ d}) (η / √(r n))
        (zeroSet he u (W n) (z j n)) Z) →
      (∀ A, IsCompact A → (∀ t, T (t, 0) ∉ A) → A ⊆ T '' {p | ‖p.2‖ ≤ d} → ∃ K, ∀ δ X : ℝ, 0 < δ →
        0 < X → ∀ᶠ n in atTop, ∀ t, ∀ y ∈ A,
          HasPhaseNear he u K X δ (localScale (W n) (r n) t y) (z 0 n) (z 1 n) (t, y)) →
      ∃ K, ∀ δ X : ℝ, 0 < δ → 0 < X → ∀ᶠ n in atTop, ∀ t, ∀ y ∈ T '' {p | ‖p.2‖ ≤ d},
        HasPhaseNear he u K X δ (localScale (W n) (r n) t y) (z 0 n) (z 1 n) (t, y)) := by
  choose S' d d₀ C H₀ hS hd₀ hd hdR hH₀ h1 using fun j =>
    exists_hasRootsNear_of_isNearOver hdir hn hT hν hs hR haR hW hκ hZ (h j)
  have hr := (h 0).tendsto_atTop
  refine ⟨max (d 0) (d 1), min (d₀ 0) (d₀ 1), lt_min (hd₀ 0) (hd₀ 1),
    (min_le_left _ _).trans_lt ((hd 0).trans_le (le_max_left _ _)),
    max_lt (by linarith [hdR 0, hR.1]) (by linarith [hdR 1, hR.1]), fun hnear hA => ?_⟩
  have a1 : ∀ j, min (d 0) (d 1) ≤ d j := Fin.forall_fin_two.2 ⟨min_le_left _ _, min_le_right _ _⟩
  have a2 : ∀ j, d j ≤ max (d 0) (d 1) := Fin.forall_fin_two.2 ⟨le_max_left _ _, le_max_right _ _⟩
  have a3 : ∀ j, min (d₀ 0) (d₀ 1) ≤ d₀ j :=
    Fin.forall_fin_two.2 ⟨min_le_left _ _, min_le_right _ _⟩
  have hw (j : Fin 2) : ∃ S' d₀ : ℝ, S ≤ S' ∧ 0 < d₀ ∧ ∀ η > 0, ∀ᶠ n in atTop,
      let w (c x : ℂ) :=
        tubeSection he u T ν (fun t => ((z j n t).1, (√(r n))⁻¹ • (z j n t).2)) (c, x)
      (∀ c : ℂ, S' < c.re → HasRootsNear (w c) (min (d 0) (d 1)) (η / √(r n))
          (Fin.append (0 : Fin k → ℂ) (a · c)) ∧
        HasRootsNear (w (-c)) (min (d 0) (d 1)) (η / √(r n))
          (Fin.append (0 : Fin k → ℂ) (a' · c))) ∧
      ∀ c : ℂ, |c.re| < S' + 1 → HasRootsNear (w c) d₀ (η / √(r n)) (0 : Fin k → ℂ) := by
    refine ⟨S' j, d₀ j, (hS j).le, hd₀ j, fun η hη => ?_⟩
    obtain ⟨η', hη'⟩ : ∃ η', η' = η / (2 * (|C j| + 1)) := ⟨_, rfl⟩
    have hη'0 : 0 < η' := hη' ▸ by positivity
    have a4 : C j * η' ≤ η / 2 := by
      rw [hη', mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [le_abs_self (C j)]
    have a5 : Tendsto (fun n => η' / √(r n)) atTop (𝓝 0) :=
      (Real.tendsto_sqrt_atTop.comp hr).const_div_atTop _
    filter_upwards [h1 j, hnear j η' hη'0, a5.eventually_le_const (hH₀ j),
      hr.eventually_gt_atTop 0, (Real.tendsto_sqrt_atTop.comp hr).eventually_ge_atTop (2 / η)]
      with n b1 b2 b3 b4 b5
    have b6 : 0 < √(r n) := Real.sqrt_pos.2 b4
    have hsub : T '' {p | d₀ j ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ d j} ⊆
        T '' {p | min (d₀ 0) (d₀ 1) ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ max (d 0) (d 1)} :=
      image_mono fun p hp => ⟨(a3 j).trans hp.1, hp.2.trans (a2 j)⟩
    obtain ⟨b7, b8⟩ := b1 (η' / √(r n)) (by positivity) b3 fun p hp hpA => b2 p hp (hsub hpA)
    have b9 : 1 / r n ≤ η / 2 / √(r n) := by
      rw [le_div_iff₀ b6, one_div_mul_eq_div, Real.sqrt_div_self, inv_le_comm₀ b6 (half_pos hη),
        inv_div]
      exact b5
    have b10 := div_le_div_of_nonneg_right a4 b6.le
    rw [mul_div_assoc] at b10
    have b11 : η / √(r n) = η / 2 / √(r n) + η / 2 / √(r n) := by ring
    have b12 : 0 ≤ η / 2 / √(r n) := by positivity
    exact ⟨fun c hc => ⟨(b7 c hc).1.mono (a1 j) (by linarith), (b7 c hc).2.mono (a1 j)
      (by linarith)⟩, fun c hc => (b8 c hc).mono le_rfl (by linarith)⟩
  have hd1 : max (d 0) (d 1) < R / 2 := max_lt (hdR 0) (hdR 1)
  obtain ⟨K₁, -, hphase⟩ := exists_hasPhaseNear_of_hasRootsNear hdir hn hT hν hs hR.2 hr
    (fun j => (h j).eventually_isBoundedOnTube) (d := min (d 0) (d 1))
    ⟨lt_min ((hd₀ 0).trans (hd 0)) ((hd₀ 1).trans (hd 1)), by linarith [a1 0, a2 0, hR.1]⟩ hw
  obtain ⟨t₀, ht0, ht⟩ := exists_between (lt_min one_pos (lt_min (half_pos T.period_pos)
    (by linarith [hR.1] : 0 < R / 4)))
  simp only [lt_min_iff] at ht
  obtain ⟨K₂, -, hself⟩ := exists_hasPhaseNear_flatBox (he := he) (u := u) hdir hn hν E
    ⟨ht0, ht.1.le⟩ ht.2.1.le hR.2
  obtain ⟨C₂, -, hself⟩ := hself (ε := 1) (X := 0) one_pos
  refine ⟨max K₁ K₂ * 2, fun δ X hδ hX => ?_⟩
  obtain ⟨M, ρ, hρ, hcore⟩ := hphase (ε := δ / 2) (X := X * 2) (half_pos hδ)
  -- the points that are not near the orbit
  have hdT : max (d 0) (d 1) < T.radius := by linarith [hR.1, hR.2]
  set B : Set (ℝ × Y) := {p | ∃ b x : ℂ, b.re ∈ Icc 0 0 ∧ ‖x‖ ∈ Icc ρ (max (d 0) (d 1)) ∧
    T.flatBox ν (b, x) = p}
  have hB : IsCompact (Prod.snd '' B) :=
    (T.isCompact_setOf_flatBox ν 0 0 ρ hdT).image continuous_snd
  have hB0 (t : ℝ) : T (t, 0) ∉ Prod.snd '' B := by
    rintro ⟨_, ⟨b, x, -, hx, rfl⟩, h2⟩
    have h3 := LinearTube.norm_exp_mul_snd ν (b, x)
    have h4 := ((T.eq_iff (b.im, exp (ν * b.im * I) * x) (t, 0) (h3.trans_lt (hx.2.trans_lt hdT))
      (by simpa using T.radius_pos)).1 h2).1
    have h5 : ‖x‖ = 0 := h3.symm.trans (norm_eq_zero.2 h4)
    linarith [hx.1]
  have hBd : Prod.snd '' B ⊆ T '' {p | ‖p.2‖ ≤ max (d 0) (d 1)} := by
    rintro _ ⟨_, ⟨b, x, -, hx, rfl⟩, rfl⟩
    exact ⟨_, (LinearTube.norm_exp_mul_snd ν (b, x)).trans_le hx.2, rfl⟩
  obtain ⟨K₃, hring⟩ := hA _ hB hB0 hBd
  filter_upwards [hcore, hring δ X hδ hX, hr.eventually_ge_atTop 1, hr.eventually_ge_atTop C₂,
    (h 0).eventually_isBoundedOnTube] with n b1 b2 b3 b4 b5 t y hy
  obtain ⟨p, hp, rfl⟩ := hy
  obtain ⟨c, x, hx, hcx⟩ := exists_flatBox_eq T ν t p
  obtain ⟨b6, b7⟩ := sqrt_le_localScale b3 (hW n t p (by linarith [hR.1, hp.out]))
  have b8 : 0 < √(r n) := Real.sqrt_pos.2 (one_pos.trans_le b3)
  have b9 := b8.trans_le b6
  rcases le_or_gt ‖x‖ ρ with h2 | h2
  · have h3 := b1 c x (.inr h2)
    rw [hcx] at h3
    have h4 := h3.change_scale (L := 2) b8 b9 (by linarith) b7 (by positivity) (by positivity)
    rw [mul_div_cancel_right₀ _ two_ne_zero, div_mul_cancel₀ _ two_ne_zero] at h4
    exact h4.mono b9.le (by gcongr; exact le_max_left _ _) le_rfl
  · have h3 := hself (r n) b4 (fun _ => z 0 n) (fun _ => b5) c x
      (by linarith [hx.trans_le hp]) fun p _ => by simp
    rw [hcx] at h3
    have h4 := h3.change_scale (L := 2) b8 b9 (by linarith) b7 le_rfl zero_le_one
    have h5 := h4.mono b9.le (K' := max K₁ K₂ * 2) (by gcongr; exact le_max_right _ _) le_rfl
    obtain ⟨c', x', hx', hcx'⟩ := exists_flatBox_eq T ν 0 p
    have h6 : c'.re = 0 := congrArg Prod.fst hcx'
    exact ⟨(b2 t (T p) ⟨_, ⟨c', x', by simp [h6], ⟨by linarith, hx'.trans_le hp⟩, rfl⟩,
      congrArg Prod.snd hcx'⟩).exists_phase, h5.exists_le_norm, h5.norm_le⟩

end SeibergWitten.VortexPosition
