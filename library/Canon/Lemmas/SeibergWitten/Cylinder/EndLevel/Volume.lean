/-
The volume of a cylindrical end.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndEstimate
import Canon.Lemmas.SeibergWitten.Cylinder.NeckRemainder
import Canon.Lemmas.SeibergWitten.Cylinder.RotatedFlat.StructureFunction
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The volume of a cylindrical end

On a volume end the coordinate field along the end has no divergence, so by Stokes' formula the
integral of a function of the exhaustion does not change under translations.  Hence the shells
of length one have bounded volume, square integrable functions have small integrals over far
shells and there are cut-offs with bounded derivatives supported before one shell.  Flat ends and
ends flat up to rotation are volume ends.

## Main definitions and results

* `SeibergWitten.Cylinder.IsVolumeEnd`: a volume end.
* `SeibergWitten.Cylinder.IsTurningRegion.isVolumeEnd`: turning ends.
* `SeibergWitten.Cylinder.IsVolumeEnd.exists_measureReal_shell_le`: the bound of the shells.
* `SeibergWitten.Cylinder.IsVolumeEnd.tendsto_setIntegral_shell`: far shells are negligible.
* `SeibergWitten.Cylinder.IsVolumeEnd.exists_shellCutoff`: the cut-offs.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace SeibergWitten.Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {τ : M → ℝ}

/-- An exhaustion `τ` over whose positive part the last field runs along `τ` and preserves the
volume of the frame. -/
structure IsVolumeEnd (he : IsLocalFrameOn I E ∞ e univ) (τ : M → ℝ) : Prop where
  contMDiff : ContMDiff I 𝓘(ℝ) ∞ τ
  isCompact_le : ∀ R, IsCompact {x | τ x ≤ R}
  abs_frameDeriv_eq : ∀ x, 0 < τ x → ∀ i, |frameDeriv e i τ x| = if i = 2 then 1 else 0
  frameDivergence_eq : ∀ x, 0 < τ x → frameDivergence he 2 x = 0

/-- An end flat up to rotation is a volume end. -/
theorem IsTurningRegion.isVolumeEnd (hU : IsTurningRegion he u {x | 0 < τ x})
    (hτ : ContMDiff I 𝓘(ℝ) ∞ τ) (hc : ∀ R, IsCompact {x | τ x ≤ R})
    (hd : ∀ x, 0 < τ x → ∀ i, |frameDeriv e i τ x| = if i = 2 then 1 else 0) :
    IsVolumeEnd he τ := by
  refine ⟨hτ, hc, hd, fun x hx => ?_⟩
  have h0 := hU.structureFunction_zero_two x hx 0
  have h1 := hU.structureFunction_one_two x hx 1
  have h2 := structureFunction_swap he 2 2 2 x
  simp only [frameDivergence, Fin.sum_univ_three]
  linarith

/-- A cylindrical end is a volume end. -/
theorem IsCylindricalEnd.isVolumeEnd [FiniteDimensional ℝ E] (h : IsCylindricalEnd he u τ) :
    IsVolumeEnd he τ :=
  ⟨h.contMDiff, h.isCompact_le, h.abs_frameDeriv_eq,
    fun _ hx => h.isRotatedFlatRegion.frameDivergence_two_eq hx⟩

/-- The derivative along the frame of a function of the exhaustion. -/
theorem IsVolumeEnd.frameDeriv_comp_exhaustion (h : IsVolumeEnd he τ) {g : ℝ → ℝ}
    {x : M} (hg : DifferentiableAt ℝ g (τ x)) (i : Fin 3) :
    frameDeriv e i (fun y => g (τ y)) x = deriv g (τ x) * frameDeriv e i τ x := by
  have h1 := ((hasMFDerivAt_iff_hasFDerivAt.mpr hg.hasFDerivAt).comp x
    (h.contMDiff.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt).mfderiv
  have h2 : frameDeriv e i (fun y => g (τ y)) x = fderiv ℝ g (τ x) (frameDeriv e i τ x) :=
    congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e i x)) h1
  rw [h2, fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]

/-- The shells are compact. -/
theorem IsVolumeEnd.isCompact_shell (h : IsVolumeEnd he τ) (a b : ℝ) :
    IsCompact {x | τ x ∈ Icc a b} :=
  (h.isCompact_le b).of_isClosed_subset (isClosed_Icc.preimage h.contMDiff.continuous)
    fun _ hx => hx.2

/-- Cut-offs with bounded derivatives which are one before a shell and zero beyond it. -/
theorem IsVolumeEnd.exists_shellCutoff [T2Space M] (h : IsVolumeEnd he τ) :
    ∃ (C : ℝ) (χ : ℕ → M → ℝ), 0 ≤ C ∧ ∀ n, ContMDiff I 𝓘(ℝ) ∞ (χ n) ∧
      HasCompactSupport (χ n) ∧ (∀ x, 0 ≤ χ n x ∧ χ n x ≤ 1) ∧
      (∀ x, τ x ≤ n → χ n x = 1) ∧
      ∀ i x, |frameDeriv e i (χ n) x| ≤ C ∧
        (τ x ∉ Icc (n : ℝ) (n + 1) → frameDeriv e i (χ n) x = 0) := by
  set ψ : ℝ → ℝ := fun t => Real.smoothTransition (1 - t)
  have hψ : ContDiff ℝ ∞ ψ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have hψ0 : ∀ t, 1 ≤ t → ψ t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hψ1 : ∀ t, t ≤ 0 → ψ t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hd0 : ∀ t ∉ Icc (0 : ℝ) 1, deriv ψ t = 0 := fun t ht => by
    rcases lt_or_ge t 0 with h1 | h1
    · exact (show ψ =ᶠ[𝓝 t] fun _ => (1 : ℝ) by
        filter_upwards [Iio_mem_nhds h1] with s hs using hψ1 s hs.le).deriv_eq.trans
          (deriv_const _ _)
    · have h2 : 1 < t := not_le.1 fun h2 => ht ⟨h1, h2⟩
      exact (show ψ =ᶠ[𝓝 t] fun _ => (0 : ℝ) by
        filter_upwards [Ioi_mem_nhds h2] with s hs using hψ0 s hs.le).deriv_eq.trans
          (deriv_const _ _)
  obtain ⟨D, hD⟩ := (hψ.continuous_deriv (by simp)).bounded_above_of_compact_support
    (HasCompactSupport.intro isCompact_Icc hd0)
  obtain ⟨B₀, hB₀⟩ := ((h.isCompact_le 0).image (continuous_finsetSum Finset.univ fun i _ =>
    (continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous h.contMDiff
      (by simp)).abs)).bddAbove
  set B := max B₀ 1
  have hB : ∀ x i, |frameDeriv e i τ x| ≤ B := fun x i => by
    by_cases hx : τ x ≤ 0
    · exact ((Finset.single_le_sum (f := fun i => |frameDeriv e i τ x|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)).trans (hB₀ (mem_image_of_mem _ hx))).trans (le_max_left _ _)
    · rw [h.abs_frameDeriv_eq x (not_le.1 hx)]
      split_ifs <;> simp [B]
  refine ⟨max (D * B) 0, fun n x => ψ (τ x - n), le_max_right _ _, fun n => ⟨?_, ?_,
    fun x => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun x hx => hψ1 _ (by linarith), fun i x => ?_⟩⟩
  · exact (hψ.comp (contDiff_id.sub contDiff_const)).comp_contMDiff h.contMDiff
  · exact HasCompactSupport.intro (h.isCompact_le (n + 1)) fun x hx => hψ0 _ (by
      simp only [mem_ofPred_eq, not_le] at hx
      linarith)
  · have hd : frameDeriv e i (fun y => ψ (τ y - n)) x =
        deriv ψ (τ x - n) * frameDeriv e i τ x := by
      rw [h.frameDeriv_comp_exhaustion (g := fun t => ψ (t - n))
        (((hψ.differentiable (by simp)) _).comp _ (differentiableAt_id.sub_const _)),
        deriv_comp_sub_const]
    refine ⟨?_, fun hx => ?_⟩
    · rw [hd, abs_mul]
      exact (mul_le_mul ((Real.norm_eq_abs _).symm.trans_le (hD _)) (hB x i) (abs_nonneg _)
        ((norm_nonneg _).trans (hD 0))).trans (le_max_left _ _)
    · rw [hd, hd0, zero_mul]
      exact fun hx' => hx ⟨by linarith [hx'.1], by linarith [hx'.2]⟩

/-- The sign of the coordinate field along the end is locally constant. -/
theorem IsVolumeEnd.frameDeriv_eventuallyEq (h : IsVolumeEnd he τ) {x : M}
    (hx : 0 < τ x) : frameDeriv e 2 τ =ᶠ[𝓝 x] fun _ => frameDeriv e 2 τ x := by
  have hs : Continuous (frameDeriv e 2 τ) := continuous_frameDeriv
    (contMDiff_totalSpace_of_isLocalFrameOn he 2).continuous h.contMDiff (by simp)
  filter_upwards [(isOpen_Ioi.preimage h.contMDiff.continuous).mem_nhds hx,
    hs.continuousAt.eventually (Metric.ball_mem_nhds _ one_pos)] with y hy hy'
  rw [Real.dist_eq, abs_lt] at hy'
  rcases eq_or_eq_neg_of_abs_eq ((h.abs_frameDeriv_eq y hy 2).trans (if_pos rfl)) with h1 | h1 <;>
    rcases eq_or_eq_neg_of_abs_eq ((h.abs_frameDeriv_eq x hx 2).trans (if_pos rfl)) with h2 | h2 <;>
    linarith [hy'.1, hy'.2]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

/-- **Translations along the end.** The integral of a continuous function of the exhaustion with
support in an interval which stays in the end does not change when it is translated. -/
theorem IsVolumeEnd.integral_comp_sub_eq (h : IsVolumeEnd he τ) {f : ℝ → ℝ}
    (hf : Continuous f) {p q : ℝ} (hf0 : ∀ t ∉ Icc p q, f t = 0) {a b : ℝ} (ha : 0 < p + a)
    (hb : 0 < p + b) :
    ∫ x, f (τ x - a) ∂frameVolume e = ∫ x, f (τ x - b) ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  set P : ℝ → ℝ := fun t => ∫ s in p..t, f s with hP
  have hPd : ∀ t, HasDerivAt P (f t) t := fun t => hf.integral_hasStrictDerivAt p t |>.hasDerivAt
  have hPlo : ∀ t ≤ p, P t = 0 := fun t ht => by
    refine intervalIntegral.integral_zero_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton p)] with s hs hs'
    rw [uIoc_of_ge ht] at hs'
    exact hf0 s fun h' => hs (le_antisymm hs'.2 h'.1)
  have hPhi : ∀ t, q ≤ t → P t = P q := fun t ht => by
    have h1 : ∫ s in q..t, f s = 0 := by
      refine intervalIntegral.integral_zero_ae (ae_of_all _ fun s hs' => ?_)
      rw [uIoc_of_le ht] at hs'
      exact hf0 s fun h' => hs'.1.not_ge h'.2
    simp only [hP]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _) (b := q), h1, add_zero]
  set G : ℝ → ℝ := fun t => P (t - a) - P (t - b)
  have hGd : ∀ t, HasDerivAt G (f (t - a) - f (t - b)) t := fun t =>
    ((hPd _).comp_sub_const t a).sub ((hPd _).comp_sub_const t b)
  have hG : ContDiff ℝ 1 G := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t => (hGd t).differentiableAt, ?_⟩
    rw [show deriv G = fun t => f (t - a) - f (t - b) from funext fun t => (hGd t).deriv]
    exact (hf.comp (continuous_id.sub continuous_const)).sub
      (hf.comp (continuous_id.sub continuous_const))
  have hG0 : ∀ t, t ≤ p + min a b ∨ q + max a b ≤ t → G t = 0 := by
    rintro t (ht | ht) <;> simp only [G]
    · rw [hPlo (t - a) (by linarith [min_le_left a b]),
        hPlo (t - b) (by linarith [min_le_right a b]), sub_zero]
    · rw [hPhi (t - a) (by linarith [le_max_left a b]),
        hPhi (t - b) (by linarith [le_max_right a b]), sub_self]
  have hp : 0 < p + min a b := by
    rcases min_choice a b with hm | hm <;> rw [hm] <;> assumption
  have hc : HasCompactSupport fun x => frameDeriv e 2 τ x * G (τ x) :=
    HasCompactSupport.intro (h.isCompact_le (q + max a b)) fun x hx => by
      rw [hG0 _ (Or.inr (by
        simp only [mem_ofPred_eq, not_le] at hx
        exact hx.le)), mul_zero]
  have hm : ContMDiff I 𝓘(ℝ) 1 fun x => frameDeriv e 2 τ x * G (τ x) :=
    ((contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he 2) h.contMDiff).of_le
      (by simp)).mul (hG.comp_contMDiff (h.contMDiff.of_le (by simp)))
  have hs := integral_frameDeriv_add_frameDivergence_smul he 2 hm hc
  have hpt : ∀ x, frameDeriv e 2 (fun x => frameDeriv e 2 τ x * G (τ x)) x
      + frameDivergence he 2 x • (frameDeriv e 2 τ x * G (τ x)) =
      f (τ x - a) - f (τ x - b) := fun x => by
    by_cases hx : 0 < τ x
    · have hev : (fun y => frameDeriv e 2 τ y * G (τ y)) =ᶠ[𝓝 x]
          fun y => (fun t => frameDeriv e 2 τ x * G t) (τ y) := by
        filter_upwards [h.frameDeriv_eventuallyEq hx] with y hy
        rw [hy]
      have hsq : frameDeriv e 2 τ x * frameDeriv e 2 τ x = 1 := by
        rw [← abs_mul_abs_self, h.abs_frameDeriv_eq x hx, if_pos rfl, one_mul]
      have hd : frameDeriv e 2 (fun y => frameDeriv e 2 τ y * G (τ y)) x =
          frameDeriv e 2 (fun y => (fun t => frameDeriv e 2 τ x * G t) (τ y)) x :=
        congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e 2 x)) hev.mfderiv_eq
      rw [hd, h.frameDeriv_comp_exhaustion (g := fun t => frameDeriv e 2 τ x * G t)
          ((hGd _).differentiableAt.const_mul _), ((hGd _).const_mul _).deriv,
        h.frameDivergence_eq x hx, zero_smul, add_zero]
      linear_combination (f (τ x - a) - f (τ x - b)) * hsq
    · have h0 : (fun y => frameDeriv e 2 τ y * G (τ y)) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_Iio.preimage h.contMDiff.continuous).mem_nhds
          (show τ x < p + min a b from (not_lt.1 hx).trans_lt hp)] with y hy
        rw [hG0 _ (Or.inl (le_of_lt hy)), mul_zero]
      have hd : frameDeriv e 2 (fun y => frameDeriv e 2 τ y * G (τ y)) x = 0 :=
        congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e 2 x))
          (h0.mfderiv_eq.trans mfderiv_const)
      rw [hd, hG0 _ (Or.inl (by linarith)), mul_zero, smul_zero, add_zero,
        hf0 _ (fun h' => hx (by linarith [h'.1])), hf0 _ (fun h' => hx (by linarith [h'.1])),
        sub_zero]
  simp only [hpt] at hs
  have hi : ∀ c, Integrable (fun x => f (τ x - c)) (frameVolume e) := fun c =>
    (hf.comp (h.contMDiff.continuous.sub continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (h.isCompact_le (q + c)) fun x hx => hf0 _ fun h' => by
        simp only [mem_ofPred_eq, not_le] at hx
        linarith [show τ x - c ≤ q from h'.2])
  rw [integral_sub (hi a) (hi b), sub_eq_zero] at hs
  exact hs

/-- **The shells have bounded volume.** -/
theorem IsVolumeEnd.exists_measureReal_shell_le (h : IsVolumeEnd he τ) :
    ∃ V : ℝ, ∀ a, 1 ≤ a → (frameVolume e).real {x | τ x ∈ Icc a (a + 1)} ≤ V := by
  have := isLocallyFiniteMeasure_frameVolume he
  set f : ℝ → ℝ := fun t => max 0 (min 1 (min (2 * t + 1) (3 - 2 * t))) with hf
  have hfc : Continuous f := by fun_prop
  have hf0 : ∀ t ∉ Icc (-(1 / 2) : ℝ) (3 / 2), f t = 0 := fun t ht => by
    refine max_eq_left ?_
    rw [mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with ht | ht
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith))
  have hf1 : ∀ t ∈ Icc (0 : ℝ) 1, 1 ≤ f t := fun t ht =>
    le_max_of_le_right (le_min le_rfl (le_min (by linarith [ht.1]) (by linarith [ht.2])))
  refine ⟨∫ x, f (τ x - 1) ∂frameVolume e, fun a ha => ?_⟩
  rw [h.integral_comp_sub_eq hfc hf0 (a := 1) (b := a) (by norm_num) (by linarith)]
  have hfi : Integrable (fun x => f (τ x - a)) (frameVolume e) :=
    (hfc.comp (h.contMDiff.continuous.sub continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (h.isCompact_le (3 / 2 + a)) fun x hx => hf0 _ fun h' => by
        simp only [mem_ofPred_eq, not_le] at hx
        linarith [show τ x - a ≤ 3 / 2 from h'.2])
  have hm : MeasurableSet {x | τ x ∈ Icc a (a + 1)} :=
    (h.isCompact_shell a (a + 1)).isClosed.measurableSet
  rw [← integral_indicator_one hm]
  refine integral_mono ((integrableOn_const
    (h.isCompact_shell a (a + 1)).measure_lt_top.ne).integrable_indicator hm) hfi fun x => ?_
  by_cases hx : τ x ∈ Icc a (a + 1)
  · rw [indicator_of_mem (show x ∈ {x | τ x ∈ Icc a (a + 1)} from hx)]
    exact hf1 _ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · rw [indicator_of_notMem (show x ∉ {x | τ x ∈ Icc a (a + 1)} from hx)]
    exact le_max_left _ _

/-- **Square integrable functions have small integrals over far shells.** -/
theorem IsVolumeEnd.tendsto_setIntegral_shell (h : IsVolumeEnd he τ) {W : Type*}
    [NormedAddCommGroup W] {f : M → W} (hf : MemLp f 2 (frameVolume e)) :
    Tendsto (fun n : ℕ => ∫ x in {x | τ x ∈ Icc (n : ℝ) (n + 1)}, ‖f x‖ ∂frameVolume e)
      atTop (𝓝 0) := by
  have := isLocallyFiniteMeasure_frameVolume he
  obtain ⟨V, hV⟩ := h.exists_measureReal_shell_le
  have hV0 : 0 ≤ V := measureReal_nonneg.trans (hV 1 le_rfl)
  set S : ℕ → Set M := fun n => {x | τ x ∈ Icc (n : ℝ) (n + 1)}
  have hS : ∀ n, MeasurableSet (S n) := fun n => (h.isCompact_shell _ _).isClosed.measurableSet
  have hsq : Integrable (fun x => ‖f x‖ ^ 2) (frameVolume e) := hf.norm.integrable_sq
  have hlim : Tendsto (fun n => ∫ x in S n, ‖f x‖ ^ 2 ∂frameVolume e) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ∫ x, (S n).indicator (fun x => ‖f x‖ ^ 2) x ∂frameVolume e)
        atTop (𝓝 (∫ _, (0 : ℝ) ∂frameVolume e)) := by
      refine tendsto_integral_of_dominated_convergence _
        (fun n => (hsq.indicator (hS n)).aestronglyMeasurable) hsq
        (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
      · by_cases hx : x ∈ S n <;> simp [hx]
      · refine tendsto_const_nhds.congr' ?_
        obtain ⟨N, hN⟩ := exists_nat_gt (τ x)
        filter_upwards [eventually_ge_atTop N] with n hn
        rw [indicator_of_notMem]
        exact fun hx => (hx.1.trans_lt hN).not_ge (by exact_mod_cast hn)
    rw [integral_zero] at h1
    exact h1.congr fun n => integral_indicator (hS n)
  refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun x => norm_nonneg _) ?_
    (g := fun n => √(∫ x in S n, ‖f x‖ ^ 2 ∂frameVolume e) * √V)
    (by simpa using hlim.sqrt.mul_const _)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hfin : frameVolume e (S n) < ⊤ := (h.isCompact_shell _ _).measure_lt_top
  have : Fact (frameVolume e (S n) < ⊤) := ⟨hfin⟩
  have hh := integral_mul_norm_le_Lp_mul_Lq (μ := (frameVolume e).restrict (S n))
    (Real.HolderConjugate.two_two) (f := fun x => ‖f x‖) (g := fun _ => (1 : ℝ))
    (by simpa using (hf.restrict _).norm) (memLp_const 1)
  simp only [norm_norm, norm_one, integral_const, measureReal_restrict_apply_univ,
    smul_eq_mul, Real.rpow_two, one_pow, mul_one] at hh
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  exact hh.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow measureReal_nonneg
    (hV n (by exact_mod_cast hn)) (by norm_num)) (Real.rpow_nonneg (integral_nonneg fun x => by
      positivity) _))

end SeibergWitten.Cylinder

end
