/-
The fluxes of the curvatures of two solutions at all times.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.CurrentCurvature
import Canon.Lemmas.SeibergWitten.MovingPath.CurvatureMass
import Canon.Lemmas.SeibergWitten.MovingPath.LargeSequence

/-!
# The fluxes of two solutions at all times

Let two sequences of solutions for large perturbations have limit currents. We compare the fluxes of
their curvatures through one-forms that decay exponentially in the time. At bounded times these are
given by the currents, and for large times they are small, because the mass of the solutions in a
unit interval of time is bounded.

## Main results

* `SeibergWitten.MovingPath.eventually_abs_integral_dotProduct_le`: integrals over all times.
* `SeibergWitten.MovingPath.IsLargeSequence.exists_setLIntegral_enorm_starCurvature_le`
* `SeibergWitten.MovingPath.IsLargeSequence.eventually_abs_integral_le`: the fluxes at all times.
-/

open Filter Manifold MeasureTheory FurtherProofs.MonopoleKnot Set SeibergWitten.LargeField
open scoped ContDiff ENNReal Manifold Matrix Quaternion Real Topology

noncomputable section

namespace SeibergWitten.MovingPath

/-- Functions whose integrals over intervals of time of length one decay have small tails. -/
private theorem lintegral_tail_le {α : Type*} [MeasurableSpace α] {μ : Measure (ℝ × α)}
    {f : ℝ × α → ℝ≥0∞} {C κ R : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C)
    (h : ∀ s, ∫⁻ p in Icc s (s + 1) ×ˢ univ, f p ∂μ ≤ .ofReal (C * Real.exp (-κ * |s|)))
    (hR : 0 ≤ R) : ∫⁻ p in {p | R ≤ |p.1|}, f p ∂μ ≤
      .ofReal (2 * C * Real.exp (-κ * R) * (1 - Real.exp (-κ))⁻¹) := by
  have h1 : {p : ℝ × α | R ≤ |p.1|} ⊆ ⋃ k : ℕ, (Icc (R + k) (R + k + 1) ×ˢ univ ∪
      Icc (-(R + k + 1)) (-(R + k + 1) + 1) ×ˢ univ) := by
    intro p hp
    have h2 := Nat.floor_le (sub_nonneg.2 (show R ≤ |p.1| from hp))
    have h3 := Nat.lt_floor_add_one (|p.1| - R)
    refine mem_iUnion.2 ⟨⌊|p.1| - R⌋₊, ?_⟩
    rcases abs_cases p.1 with ⟨h4, -⟩ | ⟨h4, -⟩
    · exact .inl ⟨⟨by linarith, by linarith⟩, trivial⟩
    · exact .inr ⟨⟨by linarith, by linarith⟩, trivial⟩
  have h2 : Real.exp (-κ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h3 (k : ℕ) : ∫⁻ p in Icc (R + k) (R + k + 1) ×ˢ univ ∪
      Icc (-(R + k + 1)) (-(R + k + 1) + 1) ×ˢ univ, f p ∂μ ≤
        .ofReal (2 * C * Real.exp (-κ * R) * Real.exp (-κ) ^ k) := by
    refine (lintegral_union_le _ _ _).trans ((add_le_add (h _) (h _)).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← Real.exp_nat_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 : Real.exp (-κ * |R + k|) = Real.exp (-κ * R) * Real.exp (k * -κ) := by
      rw [abs_of_nonneg (by positivity), ← Real.exp_add]
      ring_nf
    have h5 : Real.exp (-κ * |-(R + k + 1)|) ≤ Real.exp (-κ * |R + k|) := by
      rw [abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      exact Real.exp_le_exp.2 (by nlinarith)
    have h6 := mul_le_mul_of_nonneg_left h5 hC
    rw [h4] at h6 ⊢
    linarith
  refine (lintegral_mono_set h1).trans ((lintegral_iUnion_le _ _).trans
    ((ENNReal.tsum_le_tsum h3).trans_eq ?_))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
    ((summable_geometric_of_lt_one (Real.exp_pos _).le h2).mul_left _), tsum_mul_left,
    tsum_geometric_of_lt_one (Real.exp_pos _).le h2]

/-- **Integrals over all times** against vectors that decay exponentially: it is enough to look at
bounded times, if the integrals over unit intervals of time are bounded. -/
theorem eventually_abs_integral_dotProduct_le {α ι : Type*} [MeasurableSpace α] {ν : Measure α}
    [SFinite ν] {l : Filter ι} {K : Set α} {W V : ι → ℝ × α → Fin 3 → ℝ} {C D κ δ δ' : ℝ}
    (hκ : 0 < κ) (hC : 0 ≤ C) (hK : MeasurableSet K) (hWK : ∀ n t, ∀ y ∉ K, W n (t, y) = 0)
    (hWD : ∀ n p, ‖W n p‖ ≤ D * Real.exp (-κ * |p.1|))
    (hWV : ∀ n, AEStronglyMeasurable (fun p => W n p ⬝ᵥ V n p) (volume.prod ν))
    (hV : ∀ᶠ n in l, ∀ s, ∫⁻ p in Icc s (s + 1) ×ˢ K, ‖V n p‖ₑ ∂(volume.prod ν) ≤ .ofReal C)
    (hb : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → (∀ t, χ t ∈ Icc 0 1) → ∀ ε > 0,
      ∀ᶠ n in l, |∫ p, (χ p.1 • W n p) ⬝ᵥ V n p ∂(volume.prod ν)| ≤ δ + ε) (hδ' : δ < δ') :
    ∀ᶠ n in l, |∫ t, ∫ y, W n (t, y) ⬝ᵥ V n (t, y) ∂ν| ≤ δ' := by
  set M := 3 * |D| * Real.exp κ * C
  have hM0 : 0 ≤ M := by positivity
  -- the tails
  have htail : ∀ᶠ n in l, ∀ R, 0 ≤ R → ∫⁻ p in {p | R ≤ |p.1|}, ‖W n p ⬝ᵥ V n p‖ₑ
      ∂(volume.prod ν) ≤ .ofReal (2 * M * Real.exp (-κ * R) * (1 - Real.exp (-κ))⁻¹) := by
    filter_upwards [hV] with n h1 R hR
    refine lintegral_tail_le hκ hM0 (fun s => ?_) hR
    have h2 : ∫⁻ p in Icc s (s + 1) ×ˢ univ, ‖W n p ⬝ᵥ V n p‖ₑ ∂(volume.prod ν) ≤
        ∫⁻ p in Icc s (s + 1) ×ˢ K, ‖W n p ⬝ᵥ V n p‖ₑ ∂(volume.prod ν) := by
      rw [← lintegral_indicator (measurableSet_Icc.prod .univ),
        ← lintegral_indicator (measurableSet_Icc.prod hK)]
      refine lintegral_mono fun p => ?_
      by_cases hp : p.2 ∈ K
      · simp [indicator, hp]
      · simp [indicator, hp, hWK n p.1 p.2 hp]
    refine h2.trans ((setLIntegral_mono' (measurableSet_Icc.prod hK)
      (g := fun p => .ofReal (3 * |D| * Real.exp κ * Real.exp (-κ * |s|)) * ‖V n p‖ₑ)
        fun p hp => ?_).trans ?_)
    · have h3 : Real.exp (-κ * |p.1|) ≤ Real.exp κ * Real.exp (-κ * |s|) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h4 := abs_sub_abs_le_abs_sub s p.1
        have h5 : |s - p.1| ≤ 1 := abs_le.2 ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩
        nlinarith
      have h4 : ‖W n p‖ ≤ |D| * (Real.exp κ * Real.exp (-κ * |s|)) :=
        (hWD n p).trans (mul_le_mul (le_abs_self D) h3 (Real.exp_pos _).le (abs_nonneg D))
      rw [← ofReal_norm (V n p), ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ((abs_dotProduct_le _ _).trans ?_)
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 (norm_nonneg _))
        (by norm_num)).trans_eq (by ring)
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul_right (h1 s) _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
  -- the time after which the integrals are small
  have hlim : Tendsto (fun R => 2 * M * Real.exp (-κ * R) * (1 - Real.exp (-κ))⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R => Real.exp (-κ * R)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
    simpa using (h1.const_mul (2 * M)).mul_const (1 - Real.exp (-κ))⁻¹
  obtain ⟨R, hR1, hR0⟩ := ((hlim.eventually_lt_const (half_pos (sub_pos.2 hδ'))).and
    (eventually_gt_atTop 0)).exists
  let b : ContDiffBump (0 : ℝ) := ⟨R, R + 1, hR0, by linarith⟩
  filter_upwards [htail, hb b b.contDiff b.hasCompactSupport (fun t => ⟨b.nonneg, b.le_one⟩) _
    (half_pos (sub_pos.2 hδ'))] with n h1 h2
  have hi : Integrable (fun p => W n p ⬝ᵥ V n p) (volume.prod ν) := by
    refine ⟨hWV n, ?_⟩
    have h4 := h1 0 le_rfl
    simp only [abs_nonneg, ofPred_true, Measure.restrict_univ] at h4
    exact h4.trans_lt ENNReal.ofReal_lt_top
  have hb1 (t : ℝ) (ht : |t| ≤ R) : b t = 1 := b.one_of_mem_closedBall (by simpa [b] using ht)
  have hbi : Integrable (fun p => (b p.1 • W n p) ⬝ᵥ V n p) (volume.prod ν) := by
    simp only [smul_dotProduct, smul_eq_mul]
    exact hi.bdd_mul (b.continuous.measurable.comp measurable_fst).aestronglyMeasurable
      (.of_forall fun p => (abs_of_nonneg b.nonneg).trans_le b.le_one)
  have h5 : |∫ p, (W n p ⬝ᵥ V n p - (b p.1 • W n p) ⬝ᵥ V n p) ∂(volume.prod ν)| ≤
      2 * M * Real.exp (-κ * R) * (1 - Real.exp (-κ))⁻¹ := by
    have h5 : 0 ≤ 1 - Real.exp (-κ) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ← Real.norm_eq_abs, ofReal_norm]
    refine (enorm_integral_le_lintegral_enorm _).trans (le_trans ?_ (h1 R hR0.le))
    rw [← lintegral_indicator (measurableSet_le measurable_const measurable_fst.abs)]
    refine lintegral_mono fun p => ?_
    rcases le_or_gt R |p.1| with hp | hp
    · rw [indicator_of_mem (show p ∈ {p : ℝ × α | R ≤ |p.1|} from hp), enorm_le_iff_norm_le,
        smul_dotProduct, smul_eq_mul, ← one_sub_mul, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.2 ⟨by linarith [b.le_one (x := p.1)],
        by linarith [b.nonneg (x := p.1)]⟩)
    · simp [hb1 p.1 hp.le]
  have h6 : ∫ t, ∫ y, W n (t, y) ⬝ᵥ V n (t, y) ∂ν = ∫ p, W n p ⬝ᵥ V n p ∂(volume.prod ν) :=
    (integral_prod _ hi).symm
  have h7 : ∫ p, W n p ⬝ᵥ V n p ∂(volume.prod ν) =
      ∫ p, (b p.1 • W n p) ⬝ᵥ V n p ∂(volume.prod ν) +
        ∫ p, (W n p ⬝ᵥ V n p - (b p.1 • W n p) ⬝ᵥ V n p) ∂(volume.prod ν) := by
    rw [integral_sub hi hbi]
    ring
  rw [h6, h7]
  refine (abs_add_le _ _).trans ?_
  linarith

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  {F : ℕ → ℝ → Y → Fin 3 → ℝ} {F₀ : ℝ → Y → Fin 3 → ℝ} {r : ℕ → ℝ}
  {z z' : ℕ → ℝ → MonopoleFloer.Field Y} (h : IsLargeSequence he u F F₀ r z) {K K' : Set Y}
  {D E κ c : ℝ}

include hdir hn h

/-- **The curvature at all times**: where the field is not small, its integrals over unit intervals
of time are bounded. -/
theorem IsLargeSequence.exists_setLIntegral_enorm_starCurvature_le {L : Filter ℕ} (hL : L ≤ atTop)
    (hK : IsCompact K) (hK' : IsCompact K') (hKK' : K ⊆ interior K') (hc : 0 < c)
    (hF : ∀ n t y, derivSize e 3 (F n) t y ≤ D ∧ (y ∈ K' → c ≤ F n t y ⬝ᵥ F n t y))
    (hE : ∀ᶠ n in L, ∀ s, ∫ p in Icc (s - 1) (s + 2) ×ˢ K',
      |r n * √(F n p.1 p.2 ⬝ᵥ F n p.1 p.2) - ‖(z n p.1).2 p.2‖ ^ 2|
        ∂(volume.prod (frameVolume e)) ≤ E)
    (hV : ∀ᶠ n in L, ∀ R, ∫ p in Icc (-R) R ×ˢ univ,
      (∑ k, deriv (fun s => (z n s).1 p.2 k) p.1 ^ 2 + ‖deriv (fun s => (z n s).2 p.2) p.1‖ ^ 2)
        ∂(volume.prod (frameVolume e)) ≤ E * r n) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ n in L, ∀ s, ∫⁻ p in Icc s (s + 1) ×ˢ K,
      ‖MonopoleFloer.starCurvature he u (z n p.1).1 p.2‖ₑ ∂(volume.prod (frameVolume e)) ≤
        .ofReal C := by
  have := isFiniteMeasure_frameVolume he
  obtain ⟨D', hD'⟩ := exists_isFieldAt he (Real.sqrt_pos.2 hc) D
  obtain ⟨C, hC, h1⟩ := MovingPath.exists_setIntegral_norm_starCurvature_le (he := he) (u := u) hdir
    hn D' |E| hK hK' hKK'
  refine ⟨C, by linarith, ?_⟩
  filter_upwards [hE, hV, (h.tendsto_strength.mono_left hL).eventually_ge_atTop C] with n h2 h3 h4 s
  have hr1 : 1 ≤ r n := hC.trans h4
  have hr0 : 0 < r n := by linarith
  obtain ⟨l, v, hlv, h5⟩ := hD' (F n) (h.smooth n)
  have h6 (t : ℝ) (y : Y) (hy : y ∈ K') := h5 t y (Real.sqrt_le_sqrt ((hF n t y).2 hy))
  have h7 (t : ℝ) (y : Y) : IsPathAt he u l v (r n) (scaledPath (r n) (z n)) t y :=
    isPathAt_of_timeDeriv_eq (w := fun t => r n • F n t) hr0 (h.isFlowOn n).1
      (fun t => (h.isFlowOn n).2 t trivial) (.of_forall fun q => by
        rw [mul_smul, (hlv q.1 q.2).2]; rfl)
  have hB : Continuous fun p : ℝ × Y => MonopoleFloer.starCurvature he u (z n p.1).1 p.2 :=
    continuous_pi fun k => (isSmoothFunctionFamily_starCurvature (he := he)
      (a := fun t => (z n t).1) hdir (h.isFlowOn n).1.1 k).continuous
  rw [← ofReal_integral_norm_eq_lintegral_enorm
    (hB.continuousOn.integrableOn_compact (isCompact_Icc.prod hK))]
  refine ENNReal.ofReal_le_ofReal (h1 l v (r n) _ h4
    (fun t y hy => ⟨(h6 t y hy).2 (hF n t y).1, h7 t y⟩) s ?_ ?_)
  · have ha : IsSmoothFunctionFamily fun t => (z n t).1 := (h.isFlowOn n).1.1
    have hφ : IsSmoothFunctionFamily fun t => (z n t).2 := (h.isFlowOn n).1.2
    have h8 : Continuous fun p : ℝ × Y => ∑ k, deriv (fun s => (z n s).1 p.2 k) p.1 ^ 2 :=
      continuous_finsetSum _ fun k _ => (isSmoothFunctionFamily_apply ha k).deriv.continuous.pow 2
    have h9 := h8.add (hφ.deriv.continuous.norm.pow 2)
    have hI (R : ℝ) : IsCompact (Icc (-R) R ×ˢ (univ : Set Y)) := isCompact_Icc.prod isCompact_univ
    have h10 : Icc (s - 1) (s + 2) ×ˢ K' ⊆ Icc (-(|s| + 2)) (|s| + 2) ×ˢ univ :=
      prod_mono (Icc_subset_Icc (by linarith [neg_abs_le s]) (by linarith [le_abs_self s]))
        (subset_univ _)
    refine (setIntegral_mono_set (h8.continuousOn.integrableOn_compact (hI (|s| + 2)))
      (.of_forall fun p => Finset.sum_nonneg fun k _ => sq_nonneg _) h10.eventuallyLE).trans
        ((setIntegral_mono (h8.continuousOn.integrableOn_compact (hI _))
          (h9.continuousOn.integrableOn_compact (hI _)) fun p =>
            le_add_of_nonneg_right (sq_nonneg _)).trans ((h3 _).trans ?_))
    exact (mul_le_mul_of_nonneg_right (le_abs_self E) hr0.le).trans
      (mul_le_mul_of_nonneg_left (le_self_pow₀ hr1 two_ne_zero) (abs_nonneg E))
  · refine (setIntegral_congr_fun (measurableSet_Icc.prod hK'.measurableSet)
      fun p hp => ?_).trans_le ((h2 s).trans (le_abs_self E))
    have h8 : ‖(√(r n))⁻¹ • (z n p.1).2 p.2‖ ^ 2 = ‖(z n p.1).2 p.2‖ ^ 2 / r n := by
      rw [norm_smul, mul_pow, norm_inv, inv_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt hr0.le, inv_mul_eq_div]
    change r n * |l p.1 p.2 - ‖(√(r n))⁻¹ • (z n p.1).2 p.2‖ ^ 2| = _
    rw [h8, (h6 p.1 p.2 hp.2).1, ← abs_of_pos hr0, ← abs_mul, abs_of_pos hr0, mul_sub,
      mul_div_cancel₀ _ hr0.ne']

variable {τ τ' : ℕ → ℝ × Y → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ}
  (hτ : ∀ n, IsZeroForm he u (fun t => r n • F n t) (z n) (τ n)) {U : Ultrafilter ℕ}
  (hU : (U : Filter ℕ) ≤ atTop) {T T' : PathForm Y →ₗ[ℝ] ℝ} (hT : TendsToCurrent e F₀ U τ T)
  (h' : IsLargeSequence he u F F₀ r z')
  (hτ' : ∀ n, IsZeroForm he u (fun t => r n • F n t) (z' n) (τ' n))
  (hT' : TendsToCurrent e F₀ U τ' T') {X : ℝ → Y → Fin 3 → ℝ}

include hτ hU hT h' hτ' hT'

/-- **The fluxes of two solutions** at all times. -/
theorem IsLargeSequence.eventually_abs_integral_le (hK : IsCompact K) (hK' : IsCompact K')
    (hKK' : K ⊆ interior K') (hκ : 0 < κ) (hc : 0 < c)
    (hF : ∀ n t y, derivSize e 3 (F n) t y ≤ D ∧ (y ∈ K' → c ≤ F n t y ⬝ᵥ F n t y))
    (hE : ∀ᶠ n in U, ∀ s, ∀ x ∈ ({z n, z' n} : Set (ℝ → MonopoleFloer.Field Y)),
      ∫ p in Icc (s - 1) (s + 2) ×ˢ K', |r n * √(F n p.1 p.2 ⬝ᵥ F n p.1 p.2) - ‖(x p.1).2 p.2‖ ^ 2|
        ∂(volume.prod (frameVolume e)) ≤ E)
    (hV : ∀ᶠ n in U, ∀ R, ∀ x ∈ ({z n, z' n} : Set (ℝ → MonopoleFloer.Field Y)),
      ∫ p in Icc (-R) R ×ˢ univ, (∑ k, deriv (fun s => (x s).1 p.2 k) p.1 ^ 2 +
        ‖deriv (fun s => (x s).2 p.2) p.1‖ ^ 2) ∂(volume.prod (frameVolume e)) ≤ E * r n)
    {W : ℕ → ℝ → Y → Fin 3 → ℝ} (hW : ∀ n, IsSmoothFunctionFamily (W n))
    (hX : IsSmoothFunctionFamily X) (hWX : ∀ R, ∀ᶠ n in U, ∀ t ∈ Icc (-R) R, W n t = X t)
    (hWK : ∀ n t, ∀ y ∉ K, W n t y = 0) (hWD : ∀ n t y, ‖W n t y‖ ≤ D * Real.exp (-κ * |t|))
    {δ : ℝ} (hδ : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → (∀ t, χ t ∈ Icc 0 1) →
      |T (fun t y => χ t • X t y, 0) - T' (fun t y => χ t • X t y, 0)| ≤ δ) {δ' : ℝ}
    (hδ' : 4 * π * δ < δ') :
    ∀ᶠ n in U, |∫ t, ∫ y, W n t y ⬝ᵥ (MonopoleFloer.starCurvature he u (z n t).1 y -
      MonopoleFloer.starCurvature he u (z' n t).1 y) ∂frameVolume e| ≤ δ' := by
  have := isFiniteMeasure_frameVolume he
  obtain ⟨C, hC, hz⟩ := h.exists_setLIntegral_enorm_starCurvature_le hdir hn hU hK hK' hKK' hc hF
    (hE.mono fun n hn s => hn s _ (.inl rfl)) (hV.mono fun n hn R => hn R _ (.inl rfl))
  obtain ⟨C', hC', hz'⟩ := h'.exists_setLIntegral_enorm_starCurvature_le hdir hn hU hK hK' hKK' hc
    hF (hE.mono fun n hn s => hn s _ (.inr rfl)) (hV.mono fun n hn R => hn R _ (.inr rfl))
  have hB {x : ℝ → MonopoleFloer.Field Y} (hx : MonopoleFloer.IsSmoothFamily x) :
      Continuous fun p : ℝ × Y => MonopoleFloer.starCurvature he u (x p.1).1 p.2 :=
    continuous_pi fun k => (isSmoothFunctionFamily_starCurvature (he := he)
      (a := fun t => (x t).1) hdir hx.1 k).continuous
  have hX0 (t : ℝ) (y : Y) (hy : y ∉ K) : X t y = 0 := by
    obtain ⟨n, hn⟩ := (hWX |t|).exists
    rw [← hn t (abs_le.1 le_rfl), hWK n t y hy]
  have hF0 (t : ℝ) (y : Y) (hy : y ∈ K) : c ≤ F₀ t y ⬝ᵥ F₀ t y :=
    ge_of_tendsto' (((by fun_prop : Continuous fun x : Fin 3 → ℝ => x ⬝ᵥ x).tendsto _).comp
      (h.tendsto_field t y)) fun n => (hF n t y).2 (interior_subset (hKK' hy))
  refine eventually_abs_integral_dotProduct_le (W := fun n p => W n p.1 p.2)
    (V := fun n p => MonopoleFloer.starCurvature he u (z n p.1).1 p.2 -
      MonopoleFloer.starCurvature he u (z' n p.1).1 p.2) hκ (add_nonneg hC hC') hK.measurableSet hWK
    (fun n p => hWD n p.1 p.2) (fun n => ((hW n).continuous.dotProduct
      ((hB (h.isFlowOn n).1).sub (hB (h'.isFlowOn n).1))).aestronglyMeasurable) ?_
    (fun χ hχ hχc hχ1 ε hε => ?_) hδ'
  · filter_upwards [hz, hz'] with n h1 h2 s
    rw [ENNReal.ofReal_add hC hC']
    refine (lintegral_mono fun p => enorm_sub_le).trans ?_
    rw [lintegral_add_left (hB (h.isFlowOn n).1).measurable.enorm]
    exact add_le_add (h1 s) (h2 s)
  · obtain ⟨R, hR⟩ := hχc.isCompact.isBounded.exists_norm_le
    have hχ0 (t : ℝ) (ht : R < |t|) : χ t = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => (hR t h).not_gt ht
    have hlim' := h.tendsto_integral_curvature_sub hdir hn hτ hU hT h' hτ' hT'
      (X := fun t y => χ t • X t y) ?_ ?_
    · have hb := mul_le_mul_of_nonneg_left (hδ χ hχ hχc hχ1) (by positivity : 0 ≤ 4 * π)
      filter_upwards [hlim'.eventually_lt_const (lt_of_le_of_lt hb (lt_add_of_pos_right _ hε)),
        hWX R] with n h2 h3
      refine le_trans (le_of_eq (congrArg abs (integral_congr_ae (.of_forall fun p => ?_)))) h2.le
      rcases le_or_gt |p.1| R with hp | hp
      · simp only [h3 p.1 (abs_le.1 hp)]
      · simp only [hχ0 p.1 hp, zero_smul]
    · refine ⟨(hχ.contMDiff.comp contMDiff_fst).smul hX, contMDiff_const, R + 1, fun t ht =>
        ⟨funext fun y => ?_, rfl⟩⟩
      simp [hχ0 t (by linarith)]
    · refine ⟨c, hc, fun t y hy => ?_⟩
      have : y ∉ K := fun h => hy.not_ge (hF0 t y h)
      simp [hX0 t y this]

end SeibergWitten.MovingPath
