/-
The level on a manifold with a cylindrical end.
-/
import Canon.Lemmas.Manifold.FrameStokes
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Canon.Lemmas.SeibergWitten.AreaPrimitive
import Canon.Lemmas.SeibergWitten.Cylinder.EndLevel.Volume

/-!
# The level on a manifold with a cylindrical end

Let `θ` be a closed one-form which is bounded on a volume end.  By Stokes' formula on an
exhaustion the exterior derivative of a square integrable one-form pairs to zero with `θ`: the
boundary terms live on shells of bounded volume, where a square integrable function has small
integral.  So the level, the pairing of the area form of the direction with `θ`, does not change
when the area form changes by an exact form.  For a direction which agrees outside a compact set
with one that sweeps no area on the end it is an integral over a compact set.

## Main results

* `SeibergWitten.Cylinder.IsVolumeEnd.tendsto_integral_cutoff_curl_mul`: Stokes' formula.
* `SeibergWitten.Cylinder.IsVolumeEnd.hasCompactSupport_areaComponent_mul`: the support.
* `SeibergWitten.Cylinder.IsVolumeEnd.integral_sum_areaComponent_mul_eq`: invariance.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Manifold MeasureTheory Filter

noncomputable section

namespace SeibergWitten.Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {τ : M → ℝ} {θ : M → Fin 3 → ℝ} {T : ℝ} {U : Set M}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M] in
/-- On an end flat up to rotation the direction sweeps no area. -/
theorem IsTurningRegion.areaComponent_direction_eq_zero (hU : IsTurningRegion he u U)
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (i j : Fin 3) {x : M} (hx : x ∈ U) :
    areaComponent e (direction he u) i j x = 0 := by
  have hd : ∀ l, frameDeriv e l (direction he u) x 2 = 0 := fun l =>
    (frameDeriv_clm_apply e l (ContinuousLinearMap.proj (φ := fun _ : Fin 3 => ℝ) 2)
      (hdir.mdifferentiableAt (by simp))).symm.trans
      (frameDeriv_eq_zero_of_eqOn hU.isOpen hU.direction_two hx l)
  simp [areaComponent, cross_apply, dotProduct, Fin.sum_univ_three, hd, hU.direction_two x hx]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M] in
/-- The level is the integral of a function with compact support. -/
theorem IsVolumeEnd.hasCompactSupport_areaComponent_mul [T2Space M] (h : IsVolumeEnd he τ)
    {N N₀ : M → Fin 3 → ℝ} {K : Set M} (hK : IsCompact K) (hN : ∀ x ∉ K, N x = N₀ x)
    (hN₀ : ∀ x, 0 < τ x → ∀ i j, areaComponent e N₀ i j x = 0) (θ : M → Fin 3 → ℝ) :
    HasCompactSupport fun x => ∑ k : Fin 3, areaComponent e N (k + 1) (k + 2) x * θ x k :=
  HasCompactSupport.intro (hK.union (h.isCompact_le 0)) fun x hx => Finset.sum_eq_zero fun k _ => by
    simp only [mem_union, not_or, mem_ofPred_eq, not_le] at hx
    have hev : N =ᶠ[𝓝 x] N₀ := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx.1] with y hy using hN y hy
    rw [(areaComponent_congr hev (k + 1) (k + 2)).self_of_nhds, hN₀ x hx.2, zero_mul]

variable [T2Space M] [SigmaCompactSpace M]

/-- **Stokes' formula on an exhaustion**: the exterior derivative of a square integrable one-form
pairs to zero with a closed one-form which is constant on the end. -/
theorem IsVolumeEnd.tendsto_integral_cutoff_curl_mul (h : IsVolumeEnd he τ)
    (hθ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ θ)
    (hθc : ∀ k x, frameCurl he (fun i y => θ y i) k x = 0) (hθb : ∀ x, 0 < τ x → ∀ k, |θ x k| ≤ T)
    {a : M → Fin 3 → ℝ} {da : Fin 3 → M → Fin 3 → ℝ} (ha : MemLp a 2 (frameVolume e))
    (hda : ∀ i, IsWeakFrameDeriv he i a (da i)) {χ : ℕ → M → ℝ} {C : ℝ}
    (hχs : ∀ n, ContMDiff I 𝓘(ℝ) ∞ (χ n)) (hχc : ∀ n, HasCompactSupport (χ n))
    (hχd : ∀ n i x, |frameDeriv e i (χ n) x| ≤ C ∧
      (τ x ∉ Icc (n : ℝ) (n + 1) → frameDeriv e i (χ n) x = 0)) :
    (∀ n, Integrable (fun x => χ n x * ∑ k : Fin 3, (da (k + 1) x (k + 2) - da (k + 2) x (k + 1)
        - ∑ l, structureFunction he (k + 1) (k + 2) l x * a x l) * θ x k) (frameVolume e)) ∧
      Tendsto (fun n => ∫ x, χ n x * ∑ k : Fin 3, (da (k + 1) x (k + 2) - da (k + 2) x (k + 1)
        - ∑ l, structureFunction he (k + 1) (k + 2) l x * a x l) * θ x k ∂frameVolume e)
        atTop (𝓝 0) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hθk : ∀ k, ContMDiff I 𝓘(ℝ) ∞ fun x => θ x k := fun k =>
    (contMDiff_pi_space.1 hθ) k
  set w : ℕ → Fin 3 → M → ℝ := fun n k x => χ n x * θ x k
  have hw : ∀ n k, ContMDiff I 𝓘(ℝ) ∞ (w n k) := fun n k => (hχs n).mul (hθk k)
  have hwc : ∀ n k, HasCompactSupport (w n k) := fun n k => (hχc n).mul_right
  -- integration by parts in each component
  have hP : ∀ n k i m, Integrable (fun x => w n k x * da i x m) (frameVolume e) ∧
      Integrable (fun x => (frameDeriv e i (w n k) x + frameDivergence he i x * w n k x) * a x m)
        (frameVolume e) ∧
      ∫ x, w n k x * da i x m ∂frameVolume e =
        -∫ x, (frameDeriv e i (w n k) x + frameDivergence he i x * w n k x) * a x m
          ∂frameVolume e := fun n k i m => by
    obtain ⟨h1, h2, h3⟩ := hda i (w n k) (hw n k) (hwc n k)
    set π : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj m
    refine ⟨π.integrable_comp h1, π.integrable_comp h2, ?_⟩
    have h4 := congrArg π h3
    rw [map_neg, ← π.integral_comp_comm h1, ← π.integral_comp_comm h2] at h4
    exact h4
  have hZ : ∀ n k l, Integrable (fun x => w n k x *
      (structureFunction he (k + 1) (k + 2) l x * a x l)) (frameVolume e) := fun n k l => by
    have hc : Continuous fun x => w n k x * structureFunction he (k + 1) (k + 2) l x :=
      (hw n k).continuous.mul (contMDiff_structureFunction he _ _ _).continuous
    exact ((ha.eval l).integrable_mul
      (hc.memLp_of_hasCompactSupport (p := 2) (hwc n k).mul_right)).congr
      (ae_of_all _ fun x => by simp only [Pi.mul_apply]; ring)
  -- the pointwise form before and after
  set L : ℕ → M → ℝ := fun n x => ∑ k : Fin 3, ((w n k x * da (k + 1) x (k + 2) -
    w n k x * da (k + 2) x (k + 1)) -
      ∑ l, w n k x * (structureFunction he (k + 1) (k + 2) l x * a x l)) with hL
  have hpre : ∀ n, (fun x => χ n x * ∑ k : Fin 3, (da (k + 1) x (k + 2) - da (k + 2) x (k + 1)
      - ∑ l, structureFunction he (k + 1) (k + 2) l x * a x l) * θ x k) = L n := fun n => by
    funext x
    simp only [hL, w, Fin.sum_univ_three]
    ring
  have iL : ∀ n, Integrable (L n) (frameVolume e) := fun n => integrable_finsetSum _ fun k _ =>
    ((hP n k _ _).1.sub (hP n k _ _).1).sub (integrable_finsetSum _ fun l _ => hZ n k l)
  have hval : ∀ n, ∫ x, L n x ∂frameVolume e =
      ∫ x, ∑ l, frameCurl he (w n) l x * a x l ∂frameVolume e := fun n => by
    set P : Fin 3 → Fin 3 → Fin 3 → M → ℝ := fun k i m x =>
      (frameDeriv e i (w n k) x + frameDivergence he i x * w n k x) * a x m
    have h1 : ∫ x, L n x ∂frameVolume e = ∫ x, ∑ k : Fin 3, ((-P k (k + 1) (k + 2) x +
        P k (k + 2) (k + 1) x) -
          ∑ l, w n k x * (structureFunction he (k + 1) (k + 2) l x * a x l)) ∂frameVolume e := by
      have hA : ∀ k, Integrable (fun x => w n k x * da (k + 1) x (k + 2) -
          w n k x * da (k + 2) x (k + 1)) (frameVolume e) := fun k =>
        (hP n k _ _).1.sub (hP n k _ _).1
      have hB : ∀ k, Integrable (fun x => -P k (k + 1) (k + 2) x + P k (k + 2) (k + 1) x)
          (frameVolume e) := fun k => (hP n k _ _).2.1.neg.add (hP n k _ _).2.1
      have hC : ∀ k : Fin 3, Integrable (fun x => ∑ l, w n k x *
          (structureFunction he (k + 1) (k + 2) l x * a x l)) (frameVolume e) := fun k =>
        integrable_finsetSum _ fun l _ => hZ n k l
      have hAC : ∀ k, Integrable (fun x => (w n k x * da (k + 1) x (k + 2) -
          w n k x * da (k + 2) x (k + 1)) - ∑ l, w n k x *
          (structureFunction he (k + 1) (k + 2) l x * a x l)) (frameVolume e) := fun k =>
        (hA k).sub (hC k)
      have hBC : ∀ k, Integrable (fun x => (-P k (k + 1) (k + 2) x + P k (k + 2) (k + 1) x) -
          ∑ l, w n k x * (structureFunction he (k + 1) (k + 2) l x * a x l)) (frameVolume e) :=
        fun k => (hB k).sub (hC k)
      simp only [hL]
      rw [integral_finsetSum _ fun k _ => hAC k, integral_finsetSum _ fun k _ => hBC k]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_sub (hA k) (hC k), integral_sub (hB k) (hC k),
        integral_sub (hP n k _ _).1 (hP n k _ _).1, (hP n k _ _).2.2, (hP n k _ _).2.2]
      have h2 : ∫ x, (-P k (k + 1) (k + 2) x + P k (k + 2) (k + 1) x) ∂frameVolume e =
          -(∫ x, P k (k + 1) (k + 2) x ∂frameVolume e) +
            ∫ x, P k (k + 2) (k + 1) x ∂frameVolume e := by
        rw [← integral_neg]
        exact integral_add (hP n k _ _).2.1.neg (hP n k _ _).2.1
      rw [h2]
      simp only [P]
      ring
    rw [h1]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have e01 : (0 : Fin 3) + 1 = 1 := rfl
    have e02 : (0 : Fin 3) + 2 = 2 := rfl
    have e11 : (1 : Fin 3) + 1 = 2 := rfl
    have e12 : (1 : Fin 3) + 2 = 0 := rfl
    have e21 : (2 : Fin 3) + 1 = 0 := rfl
    have e22 : (2 : Fin 3) + 2 = 1 := rfl
    have hs : ∀ i k, structureFunction he i i k x = 0 := fun i k => by
      have := structureFunction_swap he i i k x
      linarith
    have a10 := fun k => structureFunction_swap he 1 0 k x
    have a20 := fun k => structureFunction_swap he 2 0 k x
    have a21 := fun k => structureFunction_swap he 2 1 k x
    simp only [P, frameCurl, frameDivergence, Fin.sum_univ_three, e01, e02, e11, e12, e21, e22,
      hs, a10, a20, a21]
    ring
  -- only the derivative of the cut-off is left, on a far shell
  refine ⟨fun n => hpre n ▸ iL n, ?_⟩
  simp only [hpre, hval]
  refine squeeze_zero_norm' ?_ ((mul_zero (6 * C * T)) ▸
    (h.tendsto_setIntegral_shell ha).const_mul (6 * C * T))
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hS : MeasurableSet {x | τ x ∈ Icc (n : ℝ) (n + 1)} :=
    (h.isCompact_shell _ _).isClosed.measurableSet
  have : Fact (frameVolume e {x | τ x ∈ Icc (n : ℝ) (n + 1)} < ⊤) :=
    ⟨(h.isCompact_shell _ _).measure_lt_top⟩
  have hI : Integrable (fun x => ‖a x‖)
      ((frameVolume e).restrict {x | τ x ∈ Icc (n : ℝ) (n + 1)}) :=
    (memLp_one_iff_integrable.1 ((ha.restrict _).mono_exponent (by norm_num))).norm
  rw [← integral_indicator hS, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((IntegrableOn.integrable_indicator hI hS).const_mul _)
    (ae_of_all _ fun x => ?_)
  have hcurl : ∀ l, frameCurl he (w n) l x = frameDeriv e (l + 1) (χ n) x * θ x (l + 2) -
      frameDeriv e (l + 2) (χ n) x * θ x (l + 1) := fun l => by
    have hd : ∀ i k, frameDeriv e i (w n k) x =
        χ n x * frameDeriv e i (fun y => θ y k) x + frameDeriv e i (χ n) x * θ x k :=
      fun i k => frameDeriv_mul_of_contMDiff (hχs n) (hθk k) i x
    have h0 := hθc l x
    simp only [frameCurl, hd] at h0 ⊢
    simp only [w]
    linear_combination (norm := (simp only [Fin.sum_univ_three]; ring)) χ n x * h0
  by_cases hx : τ x ∈ Icc (n : ℝ) (n + 1)
  · rw [indicator_of_mem (show x ∈ {x | τ x ∈ Icc (n : ℝ) (n + 1)} from hx), Real.norm_eq_abs]
    have hθx : ∀ k, |θ x k| ≤ T := hθb x (hn0.trans_le hx.1)
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (g := fun _ => 2 * C * T * ‖a x‖) fun l _ => ?_).trans_eq ?_)
    · rw [hcurl, abs_mul]
      refine mul_le_mul ?_ (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm _ l) (abs_nonneg _)
        (mul_nonneg (mul_nonneg zero_le_two ((abs_nonneg _).trans (hχd n 0 x).1))
          ((abs_nonneg _).trans (hθx 0)))
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
      have hC := (abs_nonneg _).trans (hχd n 0 x).1
      nlinarith [mul_le_mul (hχd n (l + 1) x).1 (hθx (l + 2)) (abs_nonneg _) hC,
        mul_le_mul (hχd n (l + 2) x).1 (hθx (l + 1)) (abs_nonneg _) hC]
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
  · rw [indicator_of_notMem (show x ∉ {x | τ x ∈ Icc (n : ℝ) (n + 1)} from hx), mul_zero]
    simp [hcurl, (hχd n _ x).2 hx]

/-- **Invariance of the level**: it does not change when the area form changes by the exterior
derivative of a smooth one-form with compact support. -/
theorem IsVolumeEnd.integral_sum_areaComponent_mul_eq (h : IsVolumeEnd he τ)
    (hθ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ θ)
    (hθc : ∀ k x, frameCurl he (fun i y => θ y i) k x = 0)
    (hθb : ∀ x, 0 < τ x → ∀ k, |θ x k| ≤ T)
    {N N' : M → Fin 3 → ℝ} (hN : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ N)
    (hN' : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ N')
    (hNc : HasCompactSupport fun x => ∑ k : Fin 3, areaComponent e N (k + 1) (k + 2) x * θ x k)
    (hN'c : HasCompactSupport fun x => ∑ k : Fin 3, areaComponent e N' (k + 1) (k + 2) x * θ x k)
    {μ : M → Fin 3 → ℝ} (hμ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ μ) (hμc : HasCompactSupport μ)
    (hNμ : ∀ k x, areaComponent e N (k + 1) (k + 2) x - areaComponent e N' (k + 1) (k + 2) x =
      frameCurl he (fun i y => μ y i) k x) :
    ∫ x, ∑ k : Fin 3, areaComponent e N (k + 1) (k + 2) x * θ x k ∂frameVolume e =
      ∫ x, ∑ k : Fin 3, areaComponent e N' (k + 1) (k + 2) x * θ x k ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  obtain ⟨C, χ, -, hχ⟩ := h.exists_shellCutoff
  choose hχs hχc hχb hχ1 hχd using hχ
  obtain ⟨-, hlim⟩ := h.tendsto_integral_cutoff_curl_mul hθ hθc hθb
    (hμ.continuous.memLp_of_hasCompactSupport hμc)
    (fun i => isWeakFrameDeriv_frameDeriv he i (hμ.of_le (by simp))) hχs hχc hχd
  have hi : ∀ {N : M → Fin 3 → ℝ}, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ N →
      HasCompactSupport (fun x => ∑ k : Fin 3, areaComponent e N (k + 1) (k + 2) x * θ x k) →
      Integrable (fun x => ∑ k : Fin 3, areaComponent e N (k + 1) (k + 2) x * θ x k)
        (frameVolume e) := fun hN hNc =>
    (continuous_finsetSum _ fun k _ => (contMDiff_areaComponent he hN _ _).continuous.mul
      ((continuous_apply k).comp hθ.continuous)).integrable_of_hasCompactSupport hNc
  obtain ⟨R, hR⟩ := ((hNc.union hN'c).image h.contMDiff.continuous).bddAbove
  obtain ⟨m, hm⟩ := exists_nat_ge R
  rw [← sub_eq_zero, ← integral_sub (hi hN hNc) (hi hN' hN'c)]
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
  filter_upwards [eventually_ge_atTop m] with n hn
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hd : ∀ i l, frameDeriv e i μ x l = frameDeriv e i (fun y => μ y l) x := fun i l =>
    (frameDeriv_clm_apply e i (ContinuousLinearMap.proj (φ := fun _ : Fin 3 => ℝ) l)
      ((hμ x).mdifferentiableAt (by simp))).symm
  have hk : ∀ k : Fin 3, frameDeriv e (k + 1) μ x (k + 2) - frameDeriv e (k + 2) μ x (k + 1) -
      ∑ l, structureFunction he (k + 1) (k + 2) l x * μ x l =
        areaComponent e N (k + 1) (k + 2) x - areaComponent e N' (k + 1) (k + 2) x := fun k => by
    rw [hNμ, frameCurl, hd, hd]
  simp only [hk, sub_mul, Finset.sum_sub_distrib]
  by_cases hx : τ x ≤ n
  · rw [hχ1 n x hx, one_mul]
  · have hx' : x ∉ tsupport (fun x => ∑ k : Fin 3, areaComponent e N (k + 1) (k + 2) x * θ x k) ∪
        tsupport (fun x => ∑ k : Fin 3, areaComponent e N' (k + 1) (k + 2) x * θ x k) := fun hx' =>
      hx ((hR (mem_image_of_mem _ hx')).trans (hm.trans (by exact_mod_cast hn)))
    rw [mem_union, not_or] at hx'
    rw [image_eq_zero_of_notMem_tsupport hx'.1, image_eq_zero_of_notMem_tsupport hx'.2, sub_zero,
      mul_zero]

end SeibergWitten.Cylinder

end
