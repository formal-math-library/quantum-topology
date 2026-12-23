/-
Solutions for large perturbations: the expected size off the zeros of the limit field.
-/
import Canon.Lemmas.SeibergWitten.LargeField.BoundedPath
import Canon.Lemmas.SeibergWitten.LargeField.FieldVacuumExists
import Canon.Lemmas.SeibergWitten.LargeField.Zeros
import Canon.Lemmas.SeibergWitten.MovingPath.EnergyMass
import Canon.Lemmas.SeibergWitten.MovingPath.FieldChart
import Canon.Lemmas.SeibergWitten.MovingPath.FieldLength
import Canon.Lemmas.SeibergWitten.MovingPath.FlowEnergy
import Canon.Lemmas.SeibergWitten.MovingPath.PathCurrent
import Canon.Lemmas.SeibergWitten.MovingPath.StaticField
import Canon.Lemmas.SeibergWitten.MovingPath.Vacuum

/-!
# Sequences of solutions for large perturbations

Let `z n` be solutions with the perturbations `r n • F n`, where `r n` tends to infinity and `F n`
to a field `F₀`, and let their energy on intervals of time of length one be at most a multiple of
`r n`. The fields converge uniformly on compact sets. On a compact set without zeros of `F₀` the
solutions, divided by `√(r n)`, have a bounded mass and the expected size.

## Main results

* `SeibergWitten.MovingPath.IsLargeSequence.eventually_norm_sub_le`
* `SeibergWitten.MovingPath.IsLargeSequence.exists_isBoundedAt`
* `SeibergWitten.MovingPath.IsZeroForm.scaledPath`: the two-form of the zeros after the division.
-/

open EmbeddedContact Filter Manifold MeasureTheory Metric MonopoleFloer Set
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexPosition
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.MovingPath

/-- Statements about all unit intervals of time hold on compact sets. -/
private theorem eventually_forall_of_isCompact {ι : Type*} {l : Filter ι} {P : ι → ℝ → Prop}
    (h : ∀ s, ∀ᶠ n in l, ∀ t ∈ Icc s (s + 1), P n t) {K : Set ℝ} (hK : IsCompact K) :
    ∀ᶠ n in l, ∀ t ∈ K, P n t :=
  hK.induction_on (p := fun K => ∀ᶠ n in l, ∀ t ∈ K, P n t) (.of_forall fun _ _ h => h.elim)
    (fun _ _ hst ht => ht.mono fun _ h x hx => h x (hst hx))
    (fun _ _ hs ht => (hs.and ht).mono fun _ h x hx => hx.elim (h.1 x) (h.2 x)) fun t _ =>
      ⟨Icc (t - 1 / 2) (t - 1 / 2 + 1), mem_nhdsWithin_of_mem_nhds
        (Icc_mem_nhds (by linarith) (by linarith)), h _⟩

/-- The lengths of near vectors. -/
private theorem sub_le_dotProduct_self {a b : Fin 3 → ℝ} {M ε : ℝ} (hb : ‖b‖ ≤ M)
    (h : ‖a - b‖ ≤ ε) :
    b ⬝ᵥ b - 6 * M * ε ≤ a ⬝ᵥ a := by
  have h1 (k : Fin 3) : b k * b k - 2 * M * ε ≤ a k * a k := by
    have h2 := (norm_le_pi_norm b k).trans hb
    have h3 := (norm_le_pi_norm (a - b) k).trans h
    rw [Pi.sub_apply] at h3
    have h4 := mul_le_mul h2 h3 (norm_nonneg _) ((norm_nonneg _).trans hb)
    rw [← norm_mul, Real.norm_eq_abs, abs_le] at h4
    nlinarith [sq_nonneg (a k - b k)]
  simp only [dotProduct, Fin.sum_univ_three]
  linarith [h1 0, h1 1, h1 2]

/-- The vector of a spinor is at least as far from a vector as their lengths. -/
private theorem sq_norm_sq_sub_le {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (φ : ℍ[ℝ]) (w : Fin 3 → ℝ) :
    (‖φ‖ ^ 2 - √(w ⬝ᵥ w)) ^ 2 ≤ ∑ k, (spinorVector n φ k - w k) ^ 2 := by
  have h1 := abs_norm_sub_norm_le (imQ (spinorVector n φ)) (imQ w)
  have h2 : imQ (spinorVector n φ) - imQ w = imQ (spinorVector n φ - w) :=
    (map_sub imQCLM _ _).symm
  rw [h2, norm_imQ_spinorVector hn, norm_imQ_eq w] at h1
  refine (sq_le_sq.2 (h1.trans (le_abs_self _))).trans_eq ?_
  rw [norm_imQ_sq, dotProduct]
  exact Finset.sum_congr rfl fun k _ => (sq _).symm

section Scale

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

/-- The energy is not negative. -/
theorem energyDensity_nonneg (w : ℝ → Y → Fin 3 → ℝ) (z : ℝ → MonopoleFloer.Field Y) (t : ℝ)
    (y : Y) : 0 ≤ energyDensity he u w z t y := by
  unfold energyDensity
  positivity

/-- The energy contains that of the velocity of the connection. -/
theorem sum_deriv_sq_le_energyDensity (w : ℝ → Y → Fin 3 → ℝ) (z : ℝ → MonopoleFloer.Field Y)
    (t : ℝ) (y : Y) :
    ∑ k, deriv (fun s => (z s).1 y k) t ^ 2 ≤ energyDensity he u w z t y := by
  refine le_trans (Finset.sum_le_sum fun k _ => ?_) (le_add_of_nonneg_left (sq_nonneg _))
  have h1 := sq_nonneg (MonopoleFloer.starCurvature he u (z t).1 y k)
  have h2 := sq_nonneg (spinorVector (direction he u y) ((z t).2 y) k - w t y k)
  linarith

/-- The solution `z` for the perturbation `r F`, divided by `√r`. -/
abbrev scaledPath (r : ℝ) (z : ℝ → MonopoleFloer.Field Y) (t : ℝ) : MonopoleFloer.Field Y :=
  ((z t).1, (√r)⁻¹ • (z t).2)

include hn in
/-- The energy bounds the covariant derivative and the defect. -/
theorem gradientNorm_scaledPath_sq_add_le {F : ℝ → Y → Fin 3 → ℝ} {l : ℝ → Y → ℝ} {r : ℝ}
    (hr : 0 < r) {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) {t : ℝ} {y : Y}
    (hl : l t y = √(F t y ⬝ᵥ F t y)) :
    gradientNorm he u (fun t => (scaledPath r z t).1) (fun t => (scaledPath r z t).2) t y ^ 2 +
      r * defect l (scaledPath r z) t y ^ 2 ≤
        energyDensity he u (fun t => r • F t) z t y / r := by
  have hs : √r ^ 2 = r := Real.sq_sqrt hr.le
  have hs0 : 0 < √r := Real.sqrt_pos.2 hr
  have h1 := gradientNorm_const_smul (he := he) (u := u) (a := fun t => (z t).1)
    (f := fun t => (z t).2) hz.2 (√r)⁻¹ t y
  have h2 := sq_norm_sq_sub_le (hn y) ((z t).2 y) (r • F t y)
  have h3 : √(r • F t y ⬝ᵥ r • F t y) = r * l t y := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
      Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le, hl]
  have h4 : defect l (scaledPath r z) t y = (r * l t y - ‖(z t).2 y‖ ^ 2) / r := by
    change l t y - ‖(√r)⁻¹ • (z t).2 y‖ ^ 2 = _
    rw [norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg hs0.le, inv_pow, hs]
    field_simp
  have h5 : gradientNorm he u (fun t => (scaledPath r z t).1)
      (fun t => (scaledPath r z t).2) t y ^ 2 =
        gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y ^ 2 / r := by
    refine (congrArg (· ^ 2) h1).trans ?_
    rw [mul_pow, sq_abs, inv_pow, hs, inv_mul_eq_div]
  rw [h5, h4, div_pow, le_div_iff₀ hr]
  rw [h3] at h2
  have h6 : (gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y ^ 2 / r +
      r * ((r * l t y - ‖(z t).2 y‖ ^ 2) ^ 2 / r ^ 2)) * r =
        gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y ^ 2 +
          (‖(z t).2 y‖ ^ 2 - r * l t y) ^ 2 := by
    field_simp
    ring
  rw [h6, energyDensity, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h7 : 0 ≤ ∑ k, deriv (fun s => (z s).1 y k) t ^ 2 := by positivity
  have h8 : 0 ≤ ∑ k, starCurvature he u (z t).1 y k ^ 2 := by positivity
  change _ ≤ _ + (_ + _ + ∑ k, (spinorVector (direction he u y) ((z t).2 y) k - (r • F t y) k) ^ 2)
  linarith

/-- **The two-form of the zeros** does not see the scale. -/
theorem IsZeroForm.scaledPath {F : ℝ → Y → Fin 3 → ℝ} {r : ℝ} (hr : 0 < r)
    {z : ℝ → MonopoleFloer.Field Y}
    {τ : ℝ × Y → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ}
    (h : IsZeroForm he u (fun t => r • F t) z τ) :
    IsZeroForm he u F (MovingPath.scaledPath r z) τ := by
  intro Φ q W hW hΦ hq hF p hp
  have h1 (t : ℝ) (y : Y) : √((r • F t) y ⬝ᵥ (r • F t) y) = r * √(F t y ⬝ᵥ F t y) := by
    rw [Pi.smul_apply, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← sq, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  have h2 := h Φ q W hW hΦ hq (fun p hp => ⟨smul_ne_zero hr.ne' (hF p hp).1, (hF p hp).2.1, by
    rw [h1, mul_smul, ← (hF p hp).2.2, ← smul_mul_assoc]
    exact congrArg (· * q p) (map_smul imQCLM r _)⟩) p hp
  refine h2.trans (congrArg (fun w => windingForm w _ p) (funext fun p => ?_))
  rw [fieldCoordinate, fieldCoordinate, h1, Real.sqrt_mul hr.le]
  change _ = spinorInner _ ((√r)⁻¹ • _) _ / _
  rw [spinorInner_smul_left]
  push_cast
  rw [div_mul_eq_div_div, inv_mul_eq_div]

end Scale

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {F : ℕ → ℝ → Y → Fin 3 → ℝ} {F₀ : ℝ → Y → Fin 3 → ℝ} {r : ℕ → ℝ}
  {z : ℕ → ℝ → MonopoleFloer.Field Y} (h : IsLargeSequence he u F F₀ r z)

include h in
/-- The fields converge locally uniformly. -/
theorem IsLargeSequence.tendstoLocallyUniformly :
    TendstoLocallyUniformly (fun n (p : ℝ × Y) => F n p.1 p.2) (fun p => F₀ p.1 p.2) atTop := by
  refine Metric.tendstoLocallyUniformly_iff.2 fun ε hε x => ?_
  have hv (t : ℝ) (y : Y) : (Pi.single 0 1 : Fin 3 → ℝ) ⬝ᵥ Pi.single 0 1 = 1 := by simp
  obtain ⟨D, hD⟩ := exists_isFieldAt_const he (l := fun _ => 1) (v := fun _ => Pi.single 0 1)
    contMDiff_const contMDiff_const (fun _ => one_pos) (hv 0)
  obtain ⟨K, hK⟩ := exists_isFieldChart he D one_pos
  obtain ⟨Φ, J, rfl, hΦ, -⟩ := hK _ _ x fun q _ => hD q.1 q.2
  obtain ⟨C, hC, h1⟩ := exists_norm_iteratedFDeriv_chart_le (he := he) (Fin 3 → ℝ) K 1 (by norm_num)
  obtain ⟨M, -, h2⟩ := h.exists_derivSize_le
  have hΦ0 : ContinuousAt Φ 0 :=
    (hΦ.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds (mem_ball_self two_pos))).continuousAt
  have h3 : ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), p ∈ ball (0 : ℂ × ℂ) 2 ∧
      (Φ p).1 ∈ Icc ((Φ 0).1 - 1 / 2) ((Φ 0).1 - 1 / 2 + 1) ∧
      dist (F₀ (Φ p).1 (Φ p).2) (F₀ (Φ 0).1 (Φ 0).2) < ε / 3 :=
    (isOpen_ball.eventually_mem (mem_ball_self two_pos)).and
      ((hΦ0.fst.eventually (Icc_mem_nhds (by linarith) (by linarith))).and
        ((h.smooth_limit.continuous.continuousAt.comp hΦ0).eventually
          (ball_mem_nhds _ (by linarith))))
  obtain ⟨s, hs, h4⟩ := Metric.eventually_nhds_iff_ball.1 h3
  obtain ⟨s', hs', hss', h5⟩ : ∃ s' > 0, s' ≤ s ∧ C * |M| * s' < ε / 3 := by
    refine ⟨min s (ε / (6 * (C * |M| + 1))), by positivity, min_le_left _ _, ?_⟩
    have h6 : min s (ε / (6 * (C * |M| + 1))) ≤ ε / (6 * (C * |M| + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h6
    nlinarith [mul_nonneg hC (abs_nonneg M)]
  refine ⟨Φ '' ball 0 s', (hΦ.isBox.isOpen_image isOpen_ball isOpen_ball
    ((ball_subset_ball hss').trans fun p hp => (h4 p hp).1)).mem_nhds
      ⟨0, mem_ball_self hs', rfl⟩, ?_⟩
  filter_upwards [h2 ((Φ 0).1 - 1 / 2),
    (h.tendsto_field (Φ 0).1 (Φ 0).2).eventually (ball_mem_nhds _ (by linarith : 0 < ε / 3))]
    with n hn1 hn2
  rintro _ ⟨p, hp, rfl⟩
  have h6 : ‖F n (Φ p).1 (Φ p).2 - F n (Φ 0).1 (Φ 0).2‖ ≤ C * |M| * ‖p - 0‖ := by
    refine (convex_ball (0 : ℂ × ℂ) s').norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := (fun p => F n (Φ p).1 (Φ p).2 : ℂ × ℂ → Fin 3 → ℝ)) (fun q hq => ?_) (fun q hq => ?_)
      (mem_ball_self hs') hp
    · have hq2 := (h4 q (ball_subset_ball hss' hq)).1
      exact ((contDiffOn_family (f := F n) (h.smooth n) hΦ.contMDiffOn).contDiffAt
        (isOpen_ball.mem_nhds hq2)).differentiableAt (by simp)
    · obtain ⟨hq2, hq3, -⟩ := h4 q (ball_subset_ball hss' hq)
      have h7 := h1 _ _ _ _ isOpen_ball hΦ (F n) (h.smooth n) q hq2 1 le_rfl
      rw [norm_iteratedFDeriv_one] at h7
      refine h7.trans (mul_le_mul_of_nonneg_left ?_ hC)
      exact (derivSize_mono (by norm_num) _ _ _).trans ((hn1 _ hq3 _).trans (le_abs_self M))
  rw [sub_zero] at h6
  have h7 := mem_ball_zero_iff.1 hp
  have h8 : C * |M| * ‖p‖ ≤ C * |M| * s' := by gcongr
  have h9 := (h4 p (ball_subset_ball hss' hp)).2.2
  rw [← dist_eq_norm] at h6
  calc dist (F₀ (Φ p).1 (Φ p).2) (F n (Φ p).1 (Φ p).2) ≤
        dist (F₀ (Φ p).1 (Φ p).2) (F₀ (Φ 0).1 (Φ 0).2) +
          dist (F₀ (Φ 0).1 (Φ 0).2) (F n (Φ 0).1 (Φ 0).2) +
            dist (F n (Φ 0).1 (Φ 0).2) (F n (Φ p).1 (Φ p).2) := dist_triangle4 _ _ _ _
    _ < ε := by
      have h10 := dist_comm (F₀ (Φ 0).1 (Φ 0).2) (F₀ (Φ p).1 (Φ p).2)
      have h11 := dist_comm (F₀ (Φ 0).1 (Φ 0).2) (F n (Φ 0).1 (Φ 0).2)
      have h12 := dist_comm (F n (Φ 0).1 (Φ 0).2) (F n (Φ p).1 (Φ p).2)
      have h13 := mem_ball.1 hn2
      linarith

include h in
/-- The fields converge uniformly on compact sets. -/
theorem IsLargeSequence.eventually_norm_sub_le {B : Set (ℝ × Y)} (hB : IsCompact B) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ p ∈ B, ‖F n p.1 p.2 - F₀ p.1 p.2‖ ≤ ε := by
  have h1 := Metric.tendstoUniformlyOn_iff.1
    ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hB).1
      h.tendstoLocallyUniformly.tendstoLocallyUniformlyOn) ε hε
  filter_upwards [h1] with n hn1 p hp
  rw [← dist_eq_norm, dist_comm]
  exact (hn1 p hp).le

include hdir h in
/-- The energy is bounded on compact sets. -/
theorem IsLargeSequence.exists_setIntegral_energyDensity_le {B : Set (ℝ × Y)} (hB : IsCompact B) :
    ∃ E, 0 ≤ E ∧ ∀ᶠ n in atTop, ∫ p in B, energyDensity he u (fun t => r n • F n t) (z n) p.1 p.2
      ∂(volume.prod (frameVolume e)) ≤ E * r n := by
  have := isLocallyFiniteMeasure_frameVolume he
  obtain ⟨E, hE⟩ := h.exists_integral_le
  obtain ⟨R, hR⟩ := hB.exists_bound_of_continuousOn continuous_fst.continuousOn
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * R)
  have hc (n : ℕ) : Continuous fun p : ℝ × Y =>
      energyDensity he u (fun t => r n • F n t) (z n) p.1 p.2 :=
    continuous_energyDensity hdir ((h.smooth n).const_smul (r n)) (h.isFlowOn n).1
  have hi (n : ℕ) (a b : ℝ) : IntegrableOn (fun p : ℝ × Y =>
      energyDensity he u (fun t => r n • F n t) (z n) p.1 p.2) (Icc a b ×ˢ univ)
        (volume.prod (frameVolume e)) :=
    (hc n).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)
  have hs (a b : ℝ) : Ico a b ×ˢ (univ : Set Y) ⊆ Icc a b ×ˢ univ :=
    prod_mono Ico_subset_Icc_self subset_rfl
  have h1 (N : ℕ) : ∀ᶠ n in atTop, ∫ p in Ico (-R) (-R + N) ×ˢ univ,
      energyDensity he u (fun t => r n • F n t) (z n) p.1 p.2 ∂(volume.prod (frameVolume e)) ≤
        N * (E * r n) := by
    induction N with
    | zero => simp
    | succ N ih =>
      filter_upwards [ih, hE (-R + N)] with n h2 h3
      have h4 : Ico (-R) (-R + (N + 1 : ℕ)) ×ˢ (univ : Set Y) =
          Ico (-R) (-R + N) ×ˢ univ ∪ Ico (-R + N) (-R + N + 1) ×ˢ univ := by
        rw [← union_prod, Ico_union_Ico_eq_Ico (by simp) (by simp)]
        push_cast
        ring_nf
      rw [h4, setIntegral_union (Disjoint.set_prod_left (Ico_disjoint_Ico_same) _ _)
        (measurableSet_Ico.prod .univ) ((hi n _ _).mono_set (hs _ _))
          ((hi n _ _).mono_set (hs _ _))]
      have h5 := setIntegral_mono_set (hi n (-R + N) (-R + N + 1))
        (.of_forall fun p => energyDensity_nonneg _ _ _ _) (hs (-R + N) (-R + N + 1)).eventuallyLE
      push_cast
      linarith
  refine ⟨|N * E|, abs_nonneg _, ?_⟩
  filter_upwards [h1 N, h.tendsto_strength.eventually_ge_atTop 0] with n h2 h3
  refine (setIntegral_mono_set ((hi n (-R) (-R + N)).mono_set (hs _ _))
    (.of_forall fun p => energyDensity_nonneg _ _ _ _)
      (LE.le.eventuallyLE fun p hp => ?_)).trans (h2.trans ?_)
  · have h4 := abs_le.1 (hR p hp)
    exact ⟨⟨h4.1, by linarith [h4.2]⟩, trivial⟩
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) h3

include hdir hn h in
/-- **The expected size**: off the zeros of the limit field the solutions are bounded. -/
theorem IsLargeSequence.exists_isBoundedAt {A : Set (ℝ × Y)} (hA : IsCompact A)
    (h0 : ∀ p ∈ A, F₀ p.1 p.2 ≠ 0) : ∃ D κ, 1 ≤ κ ∧ ∀ᶠ n in atTop, ∃ l v,
      (∀ t y, 0 < l t y ∧ l t y • v t y = F n t y) ∧
      (∀ p ∈ A, l p.1 p.2 = √(F n p.1 p.2 ⬝ᵥ F n p.1 p.2) ∧ IsFieldAt e D l v p.1 p.2 ∧
        IsBoundedAt he u l v κ (r n) (scaledPath (r n) (z n)) p.1 p.2) ∧
      ∫ p in A, r n * |defect l (scaledPath (r n) (z n)) p.1 p.2|
        ∂(volume.prod (frameVolume e)) ≤ κ := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : LocallyCompactSpace Y := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) Y
  have hO : IsOpen {p : ℝ × Y | F₀ p.1 p.2 ≠ 0} :=
    isOpen_ne_fun h.smooth_limit.continuous continuous_const
  obtain ⟨B, hB, hAB, hB0⟩ := exists_compact_between hA hO h0
  obtain ⟨B₁, hB₁, hAB₁, hBB₁⟩ := exists_compact_between hA isOpen_interior hAB
  -- the field
  have hd : Continuous fun p : ℝ × Y => F₀ p.1 p.2 ⬝ᵥ F₀ p.1 p.2 :=
    h.smooth_limit.continuous.dotProduct h.smooth_limit.continuous
  obtain ⟨c, hc, hcB⟩ := hB.exists_forall_le' hd.continuousOn (a := 0) fun p hp =>
    (Finset.sum_nonneg fun i _ => mul_self_nonneg _).lt_of_ne fun h1 =>
      hB0 hp (dotProduct_self_eq_zero.1 h1.symm)
  obtain ⟨M, hM⟩ := hB.exists_bound_of_continuousOn h.smooth_limit.continuous.continuousOn
  obtain ⟨M₁, -, hM₁⟩ := h.exists_derivSize_le
  obtain ⟨D, hD⟩ := exists_isFieldAt he (c := √(c / 2)) (by positivity) M₁
  -- the energy
  obtain ⟨E, hE, hE1⟩ := h.exists_setIntegral_energyDensity_le hdir hB
  obtain ⟨C₁, hC₁, h1⟩ := exists_mass_le_of_energy (he := he) hdir hn D E hB hB₁ hBB₁
  obtain ⟨κ₀, hκ₀, h2⟩ := exists_sizes_inside (he := he) hdir hn D hB hB₁ hBB₁
  obtain ⟨κ₁, hκ₁, h3⟩ := exists_isBoundedAt_inside (he := he) hdir hn (1 + |D| + κ₀) (C₁ + E)
    hB₁ hA hAB₁
  have hDa := abs_nonneg D
  refine ⟨1 + |D| + κ₀, κ₁ + C₁, by linarith, ?_⟩
  filter_upwards [h.eventually_norm_sub_le hB (ε := c / (12 * (|M| + 1))) (by positivity),
    eventually_forall_of_isCompact (P := fun n t => ∀ y, derivSize e 3 (F n) t y ≤ M₁) hM₁
      (hB.image continuous_fst), hE1, h.tendsto_strength.eventually_ge_atTop (C₁ + κ₀ + κ₁)]
    with n hn1 hn2 hn3 hn4
  have hr1 : 1 ≤ r n := by linarith
  have hr0 : 0 < r n := by linarith
  obtain ⟨l, v, hlv, hlv1⟩ := hD (F n) (h.smooth n)
  have h4 (p) (hp : p ∈ B) : l p.1 p.2 = √(F n p.1 p.2 ⬝ᵥ F n p.1 p.2) ∧
      IsFieldAt e D l v p.1 p.2 := by
    have h5 := sub_le_dotProduct_self ((hM p hp).trans (le_abs_self M)) (hn1 p hp)
    have h6 : 6 * |M| * (c / (12 * (|M| + 1))) ≤ c / 2 := by
      have : 0 ≤ |M| := abs_nonneg M
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    obtain ⟨h7, h8⟩ := hlv1 p.1 p.2 (Real.sqrt_le_sqrt (by linarith [hcB p hp]))
    exact ⟨h7, h8 (hn2 _ (mem_image_of_mem _ hp) _)⟩
  have h5 (p : ℝ × Y) : IsPathAt he u l v (r n) (scaledPath (r n) (z n)) p.1 p.2 :=
    isPathAt_of_timeDeriv_eq (w := fun t => r n • F n t) hr0 (h.isFlowOn n).1
      (fun t => (h.isFlowOn n).2 t trivial) (.of_forall fun q => by
        rw [mul_smul, (hlv q.1 q.2).2]; rfl)
  have h6 : ∫ p in B, (gradientNorm he u (fun t => (scaledPath (r n) (z n) t).1)
      (fun t => (scaledPath (r n) (z n) t).2) p.1 p.2 ^ 2 +
        r n * defect l (scaledPath (r n) (z n)) p.1 p.2 ^ 2)
          ∂(volume.prod (frameVolume e)) ≤ E := by
    refine (integral_mono_of_nonneg (.of_forall fun p => by positivity)
      (((continuous_energyDensity hdir ((h.smooth n).const_smul (r n))
        (h.isFlowOn n).1).continuousOn.integrableOn_compact hB).div_const (r n))
          (ae_restrict_of_forall_mem hB.measurableSet fun p hp =>
            gradientNorm_scaledPath_sq_add_le hn hr0 (h.isFlowOn n).1 (h4 p hp).1)).trans ?_
    rwa [integral_div, div_le_iff₀ hr0]
  have h7 := h1 l v (r n) _ (by linarith) (fun p hp => ⟨(h4 p hp).2, h5 p⟩) h6
  have h8 := h2 l v (r n) _ (by linarith) (fun p hp => ⟨(h4 p hp).2, h5 p⟩)
  have h9 : ∫ p in B₁, ∑ k, deriv (fun s => (scaledPath (r n) (z n) s).1 p.2 k) p.1 ^ 2
      ∂(volume.prod (frameVolume e)) ≤ (C₁ + E) * r n ^ 2 := by
    refine (integral_mono_of_nonneg (.of_forall fun p => by positivity)
      ((continuous_energyDensity hdir ((h.smooth n).const_smul (r n))
        (h.isFlowOn n).1).continuousOn.integrableOn_compact hB₁)
          (.of_forall fun p => sum_deriv_sq_le_energyDensity _ _ _ _)).trans ?_
    refine (setIntegral_mono_set ((continuous_energyDensity hdir ((h.smooth n).const_smul (r n))
      (h.isFlowOn n).1).continuousOn.integrableOn_compact hB)
        (.of_forall fun p => energyDensity_nonneg _ _ _ _)
          (hBB₁.trans interior_subset).eventuallyLE).trans (hn3.trans ?_)
    nlinarith [mul_nonneg hE hr0.le]
  have h10 := h3 l v (r n) _ (by linarith) (fun p hp => ⟨(h4 p (interior_subset (hBB₁ hp))).2.mono
    (by linarith [le_abs_self D]), h5 p, ?_⟩) h9 (h7.trans (by linarith))
  · have hAB' : A ⊆ B := hAB.trans interior_subset
    refine ⟨l, v, hlv, fun p hp => ⟨(h4 p (hAB' hp)).1, (h4 p (hAB' hp)).2.mono
      (by linarith [le_abs_self D]), (h10 p hp).mono (by linarith) hr0⟩, ?_⟩
    refine (setIntegral_mono_set ?_ (.of_forall fun p => by positivity)
      (hAB₁.trans interior_subset).eventuallyLE).trans (h7.trans (by linarith))
    rcases B₁.eq_empty_or_nonempty with rfl | ⟨p₁, hp₁⟩
    · simp
    · have h12 := (h4 p₁ (interior_subset (hBB₁ hp₁))).2.smooth_length
      exact ((isSmoothFunctionFamily_defect h12 (h5 p₁).smooth).continuous.abs.const_mul
        (r n)).continuousOn.integrableOn_compact hB₁
  · have h11 := (h8 p hp).1
    have h12 := (h4 p (interior_subset (hBB₁ hp))).2.length_bounds.2.2
    have h13 : κ₀ / r n ≤ κ₀ := div_le_self (by linarith) hr1
    rw [defect] at h11
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith [le_abs_self D]

end SeibergWitten.MovingPath
