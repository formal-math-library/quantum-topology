/-
A field with non-zero flux across a collar has no monopoles on long necks.
-/
import Canon.Lemmas.SeibergWitten.AreaFrameChange
import Canon.Lemmas.SeibergWitten.Compactness.BaseRemainder
import Canon.Lemmas.SeibergWitten.Cylinder.CutOff.EndPiece
import Canon.Lemmas.SeibergWitten.Cylinder.NeckCurvature
import Canon.Lemmas.SeibergWitten.Cylinder.Stretch.Energy
import Canon.Lemmas.SeibergWitten.Cylinder.Stretch.Volume

/-!
# The flux across a collar

The flux of a field across a collar is the area swept by its direction on the sections, read
against a bump of the coordinate across; another bump gives it in proportion to its integral, and
so does every stretched frame.  On a stretched manifold the curvature of every configuration pairs
with the bump of the coordinate, as a one-form in the arclength, to minus the flux times the
length, while the square of the curvature of a monopole over the collar is bounded independently
of the length.  So a field with non-zero flux has no monopoles once the neck is long.

## Main results

* `SeibergWitten.Cylinder.IsCollar.integral_areaComponent_mul_indicator`: the flux does not
  depend on the bump.
* `SeibergWitten.Cylinder.IsCollar.integral_areaComponent_mul_bump_stretchFrame`: nor on the
  stretching.
* `SeibergWitten.Cylinder.IsCollar.exists_forall_not_isMonopole_of_flux`: the vanishing.
* `SeibergWitten.Cylinder.IsCollar.eventually_not_isMonopole_of_flux`: for the standard necks.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace Matrix
open Set Filter Manifold MeasureTheory Module Quaternion

noncomputable section

namespace SeibergWitten.Cylinder

/-- The bump of the collars vanishes outside `[-1/2, 1/2]`. -/
theorem neckBump_eq_zero {t : ℝ} (ht : t ∉ Icc (-(1 / 2) : ℝ) (1 / 2)) : neckBump t = 0 := by
  refine neckBump.zero_of_le_dist ?_
  simp only [neckBump, Real.dist_eq, sub_zero]
  by_contra h
  exact ht (abs_le.1 (not_le.1 h).le)

/-- The bump has positive integral. -/
theorem integral_neckBump_pos : 0 < ∫ t in (-(1 / 2) : ℝ)..(1 / 2), neckBump t := by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (neckBump.continuous.intervalIntegrable _ _) (fun t ht => ?_) (by norm_num)
  refine neckBump.pos_of_mem_ball ?_
  simp only [Metric.mem_ball, neckBump, Real.dist_eq, sub_zero]
  exact abs_lt.2 ht

/-- The weighted lengths of the standard necks tend to infinity. -/
theorem tendsto_integral_cappedProfile_mul_neckBump :
    Tendsto (fun n => ∫ t in (-(1 / 2) : ℝ)..(1 / 2), cappedProfile n t * neckBump t)
      atTop atTop := by
  refine tendsto_atTop_mono' _ ?_
    (Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const (show (0 : ℝ) < 4 by norm_num)))
  filter_upwards [eventually_gt_atTop (4 : ℝ)] with n hn
  have hn0 : 0 < n := by linarith
  have h14 : 1 / n ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hn.le
  have hpos : 0 < 1 / n := by positivity
  have hc : Continuous fun t => cappedProfile n t * neckBump t :=
    (contDiff_cappedProfile n).continuous.mul neckBump.continuous
  calc Real.log (id n / 4) = ∫ t in (1 / n)..(1 / 4), 1 / t := by
        rw [integral_one_div_of_pos hpos (by norm_num), id_eq]
        congr 1
        field_simp
    _ ≤ ∫ t in (1 / n)..(1 / 4), cappedProfile n t * neckBump t := by
        refine intervalIntegral.integral_mono_on h14
          ((continuousOn_const.div continuousOn_id fun t ht => ?_).intervalIntegrable)
          (hc.intervalIntegrable _ _) fun t ht => ?_
        · rw [uIcc_of_le h14] at ht
          exact (hpos.trans_le ht.1).ne'
        · have h0 := hpos.trans_le ht.1
          have ha : |t| ≤ 1 / 4 := by rw [abs_of_pos h0]; exact ht.2
          rw [cappedProfile_eq hn0 (by rw [abs_of_pos h0]; exact ht.1),
            endProfile_of_le_quarter ha, abs_of_pos h0,
            neckBump.one_of_mem_closedBall (by simpa [Real.dist_eq, neckBump] using ha), mul_one]
          linarith
    _ ≤ _ := intervalIntegral.integral_mono_interval (by linarith) h14 (by norm_num)
        (ae_of_all _ fun t => mul_nonneg (zero_le_one.trans (one_le_cappedProfile n t))
          neckBump.nonneg) (hc.intervalIntegrable _ _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u v : (x : M) → TangentSpace I x} {U W : Set M} {τ : M → ℝ} {θ : M → Fin 3 → ℝ}
  {ρ : ℝ → ℝ}

omit [IsManifold I ∞ M] in
/-- The area swept in the stretched frame. -/
theorem areaComponent_stretchFrame (N : M → Fin 3 → ℝ) (i j : Fin 3) (x : M) :
    areaComponent (stretchFrame U τ ρ e) N i j x =
      stretchFactor U τ ρ i x * stretchFactor U τ ρ j x * areaComponent e N i j x := by
  simp only [areaComponent, frameDeriv_stretchFrame, map_smul, LinearMap.smul_apply,
    dotProduct_smul, smul_eq_mul]
  ring

namespace IsCollar

variable (hU : IsCollar he u U τ)
include hU

/-- A function of the coordinate across as the last component of a one-form is closed. -/
theorem frameCurl_indicator {W : Set M} (hW : IsCollar he u W τ) (hWU : W ⊆ U)
    (hρ : IsNeckProfile ρ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hg0 : ∀ t, t ∉ Icc (-(1 / 2) : ℝ) (1 / 2) → g t = 0)
    [FiniteDimensional ℝ E] (k : Fin 3) (x : M) :
    frameCurl (hU.isLocalFrameOn_stretchFrame hρ)
        (fun i y => (Pi.single 2 (W.indicator (fun z => g (τ z)) y) : Fin 3 → ℝ) i) k x = 0 ∧
      frameCurl he
        (fun i y => (Pi.single 2 (W.indicator (fun z => g (τ z)) y) : Fin 3 → ℝ) i) k x = 0 := by
  have hd : ∀ p, p ≠ 2 → frameDeriv e p (W.indicator fun z => g (τ z)) x = 0 := fun p hp => by
    rw [hW.frameDeriv_indicator (hg.differentiable (by simp)) hg0, Pi.single_eq_of_ne hp,
      zero_mul]
  have h0 : ∀ p, frameDeriv e p (fun _ : M => (0 : ℝ)) x = 0 := fun p =>
    frameDeriv_fun_const e p 0 x
  have hs : ∀ a b, structureFunction he a b 2 x * W.indicator (fun z => g (τ z)) x = 0 := by
    intro a b
    by_cases hx : x ∈ W
    · rw [hU.structureFunction_eq_zero (hWU hx) (Or.inr (Or.inr rfl)), zero_mul]
    · rw [indicator_of_notMem hx, mul_zero]
  constructor <;>
  · fin_cases k <;>
      simp [frameCurl, frameDeriv_stretchFrame, hU.structureFunction_stretchFrame hρ,
        Fin.sum_univ_three, hd, h0, hs]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]

/-- Functions of the coordinate of integral zero pair to zero with the area swept by a map to
the sphere. -/
theorem integral_areaComponent_mul_indicator_eq_zero {N : M → Fin 3 → ℝ}
    (hN : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ N) (hN1 : ∀ x, N x ⬝ᵥ N x = 1) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hg0 : ∀ t, t ∉ Icc (-(1 / 2) : ℝ) (1 / 2) → g t = 0)
    (hzero : ∫ t in (-(1 / 2) : ℝ)..(1 / 2), g t = 0) :
    ∫ x, areaComponent e N 0 1 x * U.indicator (fun y => g (τ y)) x ∂frameVolume e = 0 := by
  have := isLocallyFiniteMeasure_frameVolume he
  obtain ⟨G, hG, hG0, hGd⟩ := exists_hasDerivAt_vanishing hg hg0 hzero
  set A : Fin 3 → M → ℝ := fun k => areaComponent e N (k + 1) (k + 2)
  set P := U.indicator fun y => G (τ y)
  have hA : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (A k) := fun k => contMDiff_areaComponent he hN _ _
  have hP : ContMDiff I 𝓘(ℝ) ∞ P := hU.contMDiff_indicator hG hG0
  have hX : ∀ k, ContMDiff I 𝓘(ℝ) 1 fun y => P y * A k y := fun k =>
    (hP.mul (hA k)).of_le (by simp)
  have hi : ∀ k, Integrable (fun x => frameDeriv e k (fun y => P y * A k y) x +
      frameDivergence he k x • (P x * A k x)) (frameVolume e) := fun k =>
    ((continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he k).continuous (hX k)
      le_rfl).add ((continuous_frameDivergence he k).smul (hX k).continuous)
        ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have key : ∫ x, ∑ k, (frameDeriv e k (fun y => P y * A k y) x +
      frameDivergence he k x • (P x * A k x)) ∂frameVolume e = 0 := by
    rw [integral_finsetSum _ fun k _ => hi k]
    exact Finset.sum_eq_zero fun k _ => integral_frameDeriv_add_frameDivergence_smul he k
      (hX k) (HasCompactSupport.of_compactSpace _)
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) key
  have hc := sum_frameDeriv_areaComponent he hN (x := x) (Eventually.of_forall hN1)
  simp only [Fin.sum_univ_three] at hc ⊢
  simp only [frameDeriv_fun_mul e _ (hP.mdifferentiableAt (by simp))
      ((hA _).mdifferentiableAt (by simp)),
    hU.frameDeriv_indicator (fun t => (hGd t).differentiableAt) hG0, P, smul_eq_mul,
    show deriv G = g from funext fun t => (hGd t).deriv]
  simp [A] at hc ⊢
  linear_combination (-U.indicator (fun y => G (τ y)) x) * hc

/-- **The flux does not depend on the bump.** -/
theorem integral_areaComponent_mul_indicator {N : M → Fin 3 → ℝ}
    (hN : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ N) (hN1 : ∀ x, N x ⬝ᵥ N x = 1) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hg0 : ∀ t, t ∉ Icc (-(1 / 2) : ℝ) (1 / 2) → g t = 0) :
    ∫ x, areaComponent e N 0 1 x * U.indicator (fun y => g (τ y)) x ∂frameVolume e =
      (∫ t in (-(1 / 2) : ℝ)..(1 / 2), g t) / (∫ t in (-(1 / 2) : ℝ)..(1 / 2), neckBump t) *
        ∫ x, areaComponent e N 0 1 x * U.indicator (fun y => neckBump (τ y)) x ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  set c := (∫ t in (-(1 / 2) : ℝ)..(1 / 2), g t) / ∫ t in (-(1 / 2) : ℝ)..(1 / 2), neckBump t
    with hc
  have hh0 : ∀ t, t ∉ Icc (-(1 / 2) : ℝ) (1 / 2) → g t - c * neckBump t = 0 := fun t ht => by
    simp [hg0 t ht, neckBump_eq_zero ht]
  have hz : ∫ t in (-(1 / 2) : ℝ)..(1 / 2), (g t - c * neckBump t) = 0 := by
    have hcb : Continuous fun t => c * neckBump t := continuous_const.mul neckBump.continuous
    rw [intervalIntegral.integral_sub (hg.continuous.intervalIntegrable _ _)
      (hcb.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, hc, div_mul_cancel₀ _ integral_neckBump_pos.ne',
      sub_self]
  have h := hU.integral_areaComponent_mul_indicator_eq_zero hN hN1
    (hg.sub (contDiff_const.mul neckBump.contDiff)) hh0 hz
  have hi : ∀ {p : ℝ → ℝ}, ContDiff ℝ ∞ p → (∀ t, t ∉ Icc (-(1 / 2) : ℝ) (1 / 2) → p t = 0) →
      Integrable (fun x => areaComponent e N 0 1 x * U.indicator (fun y => p (τ y)) x)
        (frameVolume e) := fun hp hp0 =>
    ((contMDiff_areaComponent he hN _ _).continuous.mul (hU.contMDiff_indicator hp hp0).continuous)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine sub_eq_zero.1 (Eq.trans ?_ h)
  rw [← integral_const_mul, ← integral_sub (hi hg hg0)
    ((hi neckBump.contDiff fun _ ht => neckBump_eq_zero ht).const_mul c)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ U
  · simp [indicator_of_mem hx]
    ring
  · simp [indicator_of_notMem hx]

/-- The area swept by the direction in a stretched frame pairs with a closed form as in the
frame. -/
theorem integral_sum_mul_areaComponent_direction_stretchFrame (hρ : IsNeckProfile ρ)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, v x⟩ : TangentBundle I M)))
    (hv0 : ∀ x, v x ≠ 0) {ζ : Fin 3 → M → ℝ} (hζ : ∀ l, ContMDiff I 𝓘(ℝ) ∞ (ζ l))
    (hζc : ∀ k x, frameCurl he ζ k x = 0) :
    ∫ x, ∑ k : Fin 3, areaComponent e (direction (hU.isLocalFrameOn_stretchFrame hρ) v)
        (k + 1) (k + 2) x * ζ k x ∂frameVolume e =
      ∫ x, ∑ k : Fin 3, areaComponent e (direction he v) (k + 1) (k + 2) x * ζ k x
        ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  set he' := hU.isLocalFrameOn_stretchFrame hρ
  have hn := contMDiff_direction he' v hv hv0
  have hn' := contMDiff_direction he v hv hv0
  have hs : ∀ i, ContMDiff I 𝓘(ℝ) ∞ fun x => (stretchFactor U τ ρ i x)⁻¹ := fun i =>
    (hU.contMDiff_stretchFactor hρ i).inv₀ fun x => stretchFactor_ne_zero hρ i x
  have hpos : ∀ i x, 0 < (stretchFactor U τ ρ i x)⁻¹ := fun i x => by
    refine inv_pos.2 ?_
    unfold stretchFactor
    split_ifs
    · exact inv_pos.2 (zero_lt_one.trans_le (one_le_neckScale hρ x))
    · exact zero_lt_one
  have hsum : ∀ x, 0 < √(∑ j, he.coeff j x (v x) ^ 2) ∧ 0 < √(∑ j, he'.coeff j x (v x) ^ 2) :=
    fun x => ⟨Real.sqrt_pos.2 ((Finset.sum_nonneg fun j _ => sq_nonneg _).lt_of_ne'
      (sum_sq_coeff_ne_zero he (hv0 x))), Real.sqrt_pos.2 ((Finset.sum_nonneg fun j _ =>
        sq_nonneg _).lt_of_ne' (sum_sq_coeff_ne_zero he' (hv0 x)))⟩
  have h := integral_sum_mul_areaComponent_sub_eq_zero_of_smul he hζ hζc hn hn'
    (fun x => dotProduct_direction_self he' v (hv0 x))
    (fun x => dotProduct_direction_self he v (hv0 x))
    (a := fun i x => Pi.single i ((stretchFactor U τ ρ i x)⁻¹))
    (fun i => contMDiff_pi_space.2 fun j => by
      by_cases hij : j = i
      · subst hij
        simpa using hs j
      · simpa [Pi.single_eq_of_ne hij] using contMDiff_const)
    (fun x => by
      simp [cross_apply, dotProduct, Fin.sum_univ_three]
      have := hpos 0 x
      have := hpos 1 x
      have := hpos 2 x
      positivity)
    fun x => by
      refine ⟨(√(∑ j, he'.coeff j x (v x) ^ 2))⁻¹ * √(∑ j, he.coeff j x (v x) ^ 2),
        mul_pos (inv_pos.2 (hsum x).2) (hsum x).1, ?_⟩
      ext i
      simp only [direction, hU.coeff_stretchFrame hρ, Pi.smul_apply, smul_eq_mul,
        Finset.sum_apply, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        if_true]
      have := (hsum x).1.ne'
      field_simp
  have hi : ∀ {n : M → Fin 3 → ℝ}, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n →
      Integrable (fun x => ∑ k : Fin 3, areaComponent e n (k + 1) (k + 2) x * ζ k x)
        (frameVolume e) := fun hn => (continuous_finsetSum _ fun k _ =>
      (contMDiff_areaComponent he hn _ _).continuous.mul (hζ k).continuous)
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine sub_eq_zero.1 (Eq.trans ?_ h)
  rw [← integral_sub (hi hn) (hi hn')]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- A closed form without last component on the collar has the same level in every stretched
frame. -/
theorem integral_areaComponent_direction_mul_stretchFrame (hρ : IsNeckProfile ρ)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, v x⟩ : TangentBundle I M)))
    (hv0 : ∀ x, v x ≠ 0) (hθ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ θ)
    (hθc : ∀ k x, frameCurl he (fun i y => θ y i) k x = 0) (hθ2 : ∀ x ∈ U, θ x 2 = 0) :
    ∫ x, ∑ k : Fin 3, areaComponent (stretchFrame U τ ρ e)
        (direction (hU.isLocalFrameOn_stretchFrame hρ) v) (k + 1) (k + 2) x * θ x k
        ∂frameVolume (stretchFrame U τ ρ e) =
      ∫ x, ∑ k : Fin 3, areaComponent e (direction he v) (k + 1) (k + 2) x * θ x k
        ∂frameVolume e := by
  rw [integral_frameVolume_eq_integral_frameRatio_smul he (hU.isLocalFrameOn_stretchFrame hρ),
    ← hU.integral_sum_mul_areaComponent_direction_stretchFrame hρ hv hv0 (ζ := fun i y => θ y i)
      (fun l => contMDiff_pi_space.1 hθ l) hθc]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [frameRatio_stretchFrame (he := he) (U := U) (τ := τ) hρ, areaComponent_stretchFrame,
    smul_eq_mul]
  by_cases hx : x ∈ U
  · have : ρ (τ x) ≠ 0 := by linarith [hρ.one_le (τ x)]
    simp [Fin.sum_univ_three, hθ2 x hx, stretchFactor, neckScale_of_mem hx]
    field_simp
  · simp [stretchFactor, neckScale, indicator_of_notMem hx]

/-- **The flux in a stretched frame**, read against the bump as a form in the arclength, is the
flux times the length. -/
theorem integral_areaComponent_mul_bump_stretchFrame (hW : IsCollar he u W τ) (hWU : W ⊆ U)
    (hρ : IsNeckProfile ρ)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, v x⟩ : TangentBundle I M)))
    (hv0 : ∀ x, v x ≠ 0) :
    ∫ x, areaComponent (stretchFrame U τ ρ e) (direction (hU.isLocalFrameOn_stretchFrame hρ) v)
        0 1 x * W.indicator (fun y => neckBump (τ y)) x ∂frameVolume (stretchFrame U τ ρ e) =
      (∫ t in (-(1 / 2) : ℝ)..(1 / 2), ρ t * neckBump t) /
          (∫ t in (-(1 / 2) : ℝ)..(1 / 2), neckBump t) *
        ∫ x, areaComponent e (direction he v) 0 1 x * W.indicator (fun y => neckBump (τ y)) x
          ∂frameVolume e := by
  set g : ℝ → ℝ := fun t => ρ t * neckBump t
  have hg : ContDiff ℝ ∞ g := hρ.contDiff.mul neckBump.contDiff
  have hg0 : ∀ t, t ∉ Icc (-(1 / 2) : ℝ) (1 / 2) → g t = 0 := fun t ht => by
    simp [g, neckBump_eq_zero ht]
  rw [← hW.integral_areaComponent_mul_indicator (contMDiff_direction he v hv hv0)
    (fun x => dotProduct_direction_self he v (hv0 x)) hg hg0,
    integral_frameVolume_eq_integral_frameRatio_smul he (hU.isLocalFrameOn_stretchFrame hρ)]
  have h := hU.integral_sum_mul_areaComponent_direction_stretchFrame hρ hv hv0
    (ζ := fun i y => (Pi.single 2 (W.indicator (fun z => g (τ z)) y) : Fin 3 → ℝ) i)
    (fun l => by
      by_cases hl : l = 2
      · subst hl
        simpa using hW.contMDiff_indicator hg hg0
      · simpa [Pi.single_eq_of_ne hl] using contMDiff_const)
    fun k x => (hU.frameCurl_indicator hW hWU hρ hg hg0 k x).2
  simp [Fin.sum_univ_three] at h
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [frameRatio_stretchFrame (he := he) (U := U) (τ := τ) hρ, areaComponent_stretchFrame,
    smul_eq_mul]
  by_cases hx : x ∈ W
  · simp [g, indicator_of_mem hx, stretchFactor, neckScale_of_mem (hWU hx)]
    ring
  · simp [indicator_of_notMem hx]

omit hU in
/-- The Cauchy-Schwarz bound of the pairing of a product, with a parameter. -/
private theorem abs_integral_mul_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {F b : X → ℝ}
    (hF : MemLp F 2 μ) (hb : MemLp b 2 μ) {S : Set X} (hS : MeasurableSet S)
    (hb0 : ∀ x ∉ S, b x = 0) {t : ℝ} (ht : 0 < t) :
    |∫ x, F x * b x ∂μ| ≤ (∫ x in S, F x ^ 2 ∂μ) / (2 * t) + t / 2 * ∫ x, b x ^ 2 ∂μ := by
  have hi : Integrable (S.indicator fun y => F y ^ 2) μ := hF.integrable_sq.indicator hS
  rw [← integral_indicator hS, ← integral_div, ← integral_const_mul,
    ← integral_add (hi.div_const _) (hb.integrable_sq.const_mul _)]
  refine abs_integral_le_integral_abs.trans (integral_mono (hF.integrable_mul hb).abs
    ((hi.div_const _).add (hb.integrable_sq.const_mul _)) fun x => ?_)
  by_cases hx : x ∈ S
  · simp only [indicator_of_mem hx, abs_mul, ← sq_abs (F x), ← sq_abs (b x)]
    rw [div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (|F x| - t * |b x|)]
  · simp [hb0 x hx, indicator_of_notMem hx]

/-- The curvature pairs with the bump to minus the flux times the length. -/
theorem integral_curvature_mul_bump_stretchFrame (hW : IsCollar he u W τ) (hWU : W ⊆ U)
    (hE : finrank ℝ E = 3) (hρ : IsNeckProfile ρ)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, v x⟩ : TangentBundle I M)))
    (hv0 : ∀ x, v x ≠ 0) (c : Configuration (hU.isLocalFrameOn_stretchFrame hρ)) :
    ∫ x, curvature (hU.isLocalFrameOn_stretchFrame hρ) v x (c.1 x).1.2
        (fun m => ((c.1 x).2 m).2) 0 1 * W.indicator (fun y => neckBump (τ y)) x
        ∂frameVolume (stretchFrame U τ ρ e) =
      -((∫ t in (-(1 / 2) : ℝ)..(1 / 2), ρ t * neckBump t) /
          (∫ t in (-(1 / 2) : ℝ)..(1 / 2), neckBump t) *
        ∫ x, areaComponent e (direction he v) 0 1 x * W.indicator (fun y => neckBump (τ y)) x
          ∂frameVolume e) := by
  have hb0 := fun t (ht : t ∉ Icc (-(1 / 2) : ℝ) (1 / 2)) => neckBump_eq_zero ht
  set θ' : M → Fin 3 → ℝ := fun x => Pi.single 2 (W.indicator (fun y => neckBump (τ y)) x)
    with hθ'
  have hθs : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ θ' := contMDiff_pi_space.2 fun l => by
    by_cases hl : l = 2
    · subst hl
      simpa [hθ'] using hW.contMDiff_indicator neckBump.contDiff hb0
    · simpa [hθ', Pi.single_eq_of_ne hl] using contMDiff_const
  have hsum : ∀ (f : Fin 3 → ℝ) x, ∑ k, f k * θ' x k =
      f 2 * W.indicator (fun y => neckBump (τ y)) x := fun f x => by
    simp [hθ', Fin.sum_univ_three]
  have h := (integral_sum_curvature_mul hE (contMDiff_direction _ v hv hv0) c hθs
    fun k x => (hU.frameCurl_indicator hW hWU hρ neckBump.contDiff hb0 k x).1).2
  simp only [hsum] at h
  rw [← hU.integral_areaComponent_mul_bump_stretchFrame hW hWU hρ hv hv0]
  exact h

/-- **The curvature over the collar bounds the flux times the length.** -/
private theorem exists_abs_flux_le (hW : IsCollar he u W τ) (hWU : W ⊆ U) (hE : finrank ℝ E = 3)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, v x⟩ : TangentBundle I M)))
    (hv0 : ∀ x, v x ≠ 0) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {ρ : ℝ → ℝ} (hρ : IsNeckProfile ρ)
      (c : Configuration (hU.isLocalFrameOn_stretchFrame hρ)) (t : ℝ), 0 < t →
      |(∫ s in (-(1 / 2) : ℝ)..(1 / 2), ρ s * neckBump s) /
            (∫ s in (-(1 / 2) : ℝ)..(1 / 2), neckBump s) *
          ∫ x, areaComponent e (direction he v) 0 1 x * W.indicator (fun y => neckBump (τ y)) x
            ∂frameVolume e| ≤
        (∫ x in U, ∑ k : Fin 3, curvature (hU.isLocalFrameOn_stretchFrame hρ) v x (c.1 x).1.2
            (fun m => ((c.1 x).2 m).2) (k + 1) (k + 2) ^ 2
          ∂frameVolume (stretchFrame U τ ρ e)) / (2 * t) +
          t / 2 * (A * ∫ s in (-(1 / 2) : ℝ)..(1 / 2), ρ s * neckBump s) := by
  obtain ⟨A, hA0, hA⟩ := hW.exists_integral_indicator
  refine ⟨A, hA0, fun {ρ} hρ => ?_⟩
  set he' := hU.isLocalFrameOn_stretchFrame hρ
  intro c t ht
  have hsd : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he' v) := contMDiff_direction he' v hv hv0
  set b : M → ℝ := W.indicator fun y => neckBump (τ y)
  have hb : ContMDiff I 𝓘(ℝ) ∞ b :=
    hW.contMDiff_indicator neckBump.contDiff fun _ ht => neckBump_eq_zero ht
  set ν := frameVolume (stretchFrame U τ ρ e)
  set F : M → ℝ := fun x => curvature he' v x (c.1 x).1.2 (fun m => ((c.1 x).2 m).2) 0 1
  have hpair := hU.integral_curvature_mul_bump_stretchFrame hW hWU hE hρ hv hv0 c
  obtain ⟨-, -, hF2, -⟩ := memLp_configuration_fields hE hsd c
  have := isFiniteMeasure_frameVolume he'
  have hF : MemLp F 2 ν := hF2 0 1
  have hb2 : MemLp b 2 ν :=
    hb.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 := abs_integral_mul_le hF hb2 hU.isOpen.measurableSet
    (fun x hx => indicator_of_notMem (fun h => hx (hWU h)) _) ht
  simp only [F, b, ν] at h1
  rw [hpair, abs_neg] at h1
  refine h1.trans (add_le_add (div_le_div_of_nonneg_right ?_ (by positivity))
    (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  · set G : Fin 3 → M → ℝ := fun k x =>
      curvature he' v x (c.1 x).1.2 (fun m => ((c.1 x).2 m).2) (k + 1) (k + 2) ^ 2 with hG
    have hGi : ∀ k, Integrable (G k) ν := fun k => (hF2 (k + 1) (k + 2)).integrable_sq
    have h20 : (2 : Fin 3) + 1 = 0 := rfl
    have h21 : (2 : Fin 3) + 2 = 1 := rfl
    have hle : ∀ x, G 2 x ≤ ∑ k, G k x := fun x =>
      Finset.single_le_sum (f := fun k => G k x) (fun k _ => by simp only [hG]; exact sq_nonneg _)
        (Finset.mem_univ 2)
    have h := setIntegral_mono (s := U) (μ := ν) (hGi 2).integrableOn
      (integrable_finsetSum Finset.univ fun k _ => hGi k).integrableOn hle
    simpa only [hG, h20, h21] using h
  · have hc0 : ContDiff ℝ ∞ fun t => ρ t * neckBump t ^ 2 :=
      hρ.contDiff.mul (neckBump.contDiff.pow 2)
    rw [integral_frameVolume_eq_integral_frameRatio_smul he he',
      show (∫ x, frameRatio he (stretchFrame U τ ρ e) x • b x ^ 2 ∂frameVolume e) =
        ∫ x, W.indicator (fun y => ρ (τ y) * neckBump (τ y) ^ 2) x ∂frameVolume e from
        integral_congr_ae (ae_of_all _ fun x => by
          simp only [frameRatio_stretchFrame (he := he) (U := U) (τ := τ) hρ, smul_eq_mul, b]
          by_cases hx : x ∈ W
          · simp [indicator_of_mem hx, neckScale_of_mem (hWU hx)]
          · simp [indicator_of_notMem hx]),
      hA (fun t => ρ t * neckBump t ^ 2) hc0 fun t ht => by simp [neckBump_eq_zero ht]]
    refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (by norm_num)
      (hc0.continuous.intervalIntegrable _ _)
      ((hρ.contDiff.continuous.mul neckBump.continuous).intervalIntegrable _ _) fun t _ => ?_) hA0
    refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (hρ.one_le t))
    exact pow_le_of_le_one neckBump.nonneg neckBump.le_one two_ne_zero

omit hU in
/-- The arithmetic of the bound on the length. -/
private theorem le_of_pair_bound {A B L q S : ℝ} (hA : 0 ≤ A) (hL : 0 < L) (hq : 0 < q)
    (h : L * q ≤ S / (2 * (q / (A + 1))) + q / (A + 1) / 2 * (A * L)) (hS : S ≤ B) :
    L * q ^ 2 ≤ B * (A + 1) := by
  have hA1 : 0 < A + 1 := by linarith
  rw [show S / (2 * (q / (A + 1))) + q / (A + 1) / 2 * (A * L) =
    (S * (A + 1) ^ 2 + q ^ 2 * A * L) / (2 * q * (A + 1)) by field_simp,
    le_div_iff₀ (by positivity)] at h
  nlinarith [mul_pos (mul_pos hq hq) hL, mul_le_mul_of_nonneg_right hS hA1.le]

omit hU in
/-- **No monopoles on long necks**: if the flux of `v` across the collar `W` in `U` is not zero
and the perturbation is `r ⋆ n` on `U`, with `n` the direction of the collar, and bounded
elsewhere, there are no monopoles of `v` once the weighted length of the neck is large. -/
theorem exists_forall_not_isMonopole_of_flux (hU : IsCollar he u U τ) (hW : IsCollar he u W τ)
    (hWU : W ⊆ U) (hE : finrank ℝ E = 3)
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1)
    (hθ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ θ)
    (hθc : ∀ k x, frameCurl he (fun i y => θ y i) k x = 0)
    (hθU : ∀ x ∈ U, θ x = direction he u x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, v x⟩ : TangentBundle I M)))
    (hv0 : ∀ x, v x ≠ 0)
    (hflux : ∫ x, areaComponent e (direction he v) 0 1 x * W.indicator (fun y => neckBump (τ y)) x
      ∂frameVolume e ≠ 0) (r N : ℝ) :
    ∃ L : ℝ, ∀ (ρ : ℝ → ℝ) (hρ : IsNeckProfile ρ),
      L < (∫ t in (-(1 / 2) : ℝ)..(1 / 2), ρ t * neckBump t) →
      ∀ (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
        (c : Configuration (hU.isLocalFrameOn_stretchFrame hρ)),
      (∀ x ∈ U, ∀ k : Fin 3,
        η x ![stretchFrame U τ ρ e (k + 1) x, stretchFrame U τ ρ e (k + 2) x] =
          r * direction he u x k) →
      (∀ k : Fin 3, MemLp (fun x => η x ![stretchFrame U τ ρ e (k + 1) x,
        stretchFrame U τ ρ e (k + 2) x]) 2 (frameVolume (stretchFrame U τ ρ e))) →
      (∫ x in Uᶜ, ∑ k, η x ![e (k + 1) x, e (k + 2) x] ^ 2 ∂frameVolume e) ≤ N →
      ¬ IsMonopole (hU.isLocalFrameOn_stretchFrame hρ) v η c := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_spinorRemainder hdir
  obtain ⟨T, hT⟩ := (isCompact_range (continuous_finsetSum (Finset.univ : Finset (Fin 3))
    fun k _ => ((continuous_apply k).comp hθ.continuous).abs)).bddAbove
  obtain ⟨A, hA0, hA_pair⟩ := exists_abs_flux_le hU hW hWU hE hv hv0
  set β := ∫ t in (-(1 / 2) : ℝ)..(1 / 2), neckBump t
  have hβ : 0 < β := integral_neckBump_pos
  set Φ₀ := ∫ x, areaComponent e (direction he v) 0 1 x *
    W.indicator (fun y => neckBump (τ y)) x ∂frameVolume e
  set q := |Φ₀| / β
  have hq : 0 < q := div_pos (abs_pos.2 hflux) hβ
  set B := 2 * r * (∫ x, ∑ k : Fin 3, areaComponent e (direction he v) (k + 1) (k + 2) x * θ x k
      ∂frameVolume e)
    + (8 * (3 * K + 14 * K ^ 2) ^ 2 + 9 * r ^ 2 * T ^ 2) * (frameVolume e).real Uᶜ + 3 * N
  refine ⟨max (B * (A + 1) / q ^ 2) 0, fun ρ hρ hL η => ?_⟩
  set he' := hU.isLocalFrameOn_stretchFrame hρ
  intro c hηU hη hN hc
  have hR := hU.toIsRotatedFlatRegion
  have hsd : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he' v) := contMDiff_direction he' v hv hv0
  have hsn : ∀ x, direction he' v x 0 ^ 2 + direction he' v x 1 ^ 2 + direction he' v x 2 ^ 2 = 1 :=
    fun x => by
      rw [← Fin.sum_univ_three fun i => direction he' v x i ^ 2]
      exact sum_sq_direction he' v (hv0 x)
  have hdu : direction he' u = direction he u := hU.direction_stretchFrame hρ
  have hrem : ∀ k, spinorRemainder he' v k = spinorRemainder he u k := fun k => by
    rw [spinorRemainder_eq_of_unit hsd hsn (by rwa [hdu]) (by rwa [hdu]) k]
    exact congrFun (hU.spinorRemainder_stretchFrame hdir hρ) k
  have hθ2 : ∀ x ∈ U, θ x 2 = 0 := fun x hx => by rw [hθU x hx, hU.direction_two x hx]
  -- the curvature over the collar
  have hcurv := hc.setIntegral_curvature_sq_le hE hsd hsn hU.isOpen.measurableSet
    (fun x hx f V => by
      simp only [hrem]
      exact (hR.isTurningRegion hdir).sum_inner_spinorRemainder hdir hn hx f V)
    hθ (hU.frameCurl_stretchFrame_eq_zero hρ hθ hθc hθU)
    (fun x hx k => by rw [hθU x hx]; exact hηU x hx k) hη hK0
    (fun x _ k => by rw [hrem]; exact hK k x) (Θ := T) fun x _ k =>
      (Finset.single_le_sum (f := fun l => |θ x l|) (fun l _ => abs_nonneg _)
        (Finset.mem_univ k)).trans (hT ⟨x, rfl⟩)
  have hvol : (frameVolume (stretchFrame U τ ρ e)).real Uᶜ = (frameVolume e).real Uᶜ := by
    have h := hU.setIntegral_compl_stretchFrame hρ (fun _ => (1 : ℝ))
    simpa only [setIntegral_const, smul_eq_mul, mul_one] using h
  have hηc : ∫ x in Uᶜ, ∑ k, η x ![stretchFrame U τ ρ e (k + 1) x,
      stretchFrame U τ ρ e (k + 2) x] ^ 2 ∂frameVolume (stretchFrame U τ ρ e) ≤ N := by
    rw [hU.setIntegral_compl_stretchFrame hρ]
    refine le_of_eq_of_le (setIntegral_congr_fun hU.isOpen.measurableSet.compl fun x hx => ?_) hN
    simp only [hU.stretchFrame_eq_of_notMem hρ hx]
  rw [hvol, hU.integral_areaComponent_direction_mul_stretchFrame hρ hv hv0 hθ hθc hθ2] at hcurv
  -- the pairing with the bump
  have hLb : 0 < ∫ t in (-(1 / 2) : ℝ)..(1 / 2), ρ t * neckBump t :=
    lt_of_le_of_lt (le_max_right _ _) hL
  have h3 := lt_of_le_of_lt (le_max_left _ _) hL
  rw [div_lt_iff₀ (by positivity)] at h3
  have h2 := hA_pair hρ c (q / (A + 1)) (div_pos hq (by linarith))
  rw [abs_mul, abs_div, abs_of_pos hLb, abs_of_pos hβ] at h2
  set S := ∫ x in U, ∑ k : Fin 3, curvature he' v x (c.1 x).1.2 (fun m => ((c.1 x).2 m).2)
    (k + 1) (k + 2) ^ 2 ∂frameVolume (stretchFrame U τ ρ e) with hS
  have hS0 : 0 ≤ S := integral_nonneg fun x => Finset.sum_nonneg fun k _ => sq_nonneg _
  exact not_lt.2 (le_of_pair_bound hA0 hLb hq (by simpa only [q, mul_div_assoc', div_mul_eq_mul_div]
    using h2) (by simp only [B]; linarith)) h3

omit hU in
/-- **For the standard necks**: eventually there are no monopoles of a field with non-zero
flux. -/
theorem eventually_not_isMonopole_of_flux (hU : IsCollar he u U τ) (hW : IsCollar he u W τ)
    (hWU : W ⊆ U) (hE : finrank ℝ E = 3)
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1)
    (hθ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ θ)
    (hθc : ∀ k x, frameCurl he (fun i y => θ y i) k x = 0)
    (hθU : ∀ x ∈ U, θ x = direction he u x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, v x⟩ : TangentBundle I M)))
    (hv0 : ∀ x, v x ≠ 0)
    (hflux : ∫ x, areaComponent e (direction he v) 0 1 x * W.indicator (fun y => neckBump (τ y)) x
      ∂frameVolume e ≠ 0) (r N : ℝ) :
    ∀ᶠ n : ℝ in atTop, ∀ (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
        (c : Configuration (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile n))),
      (∀ x ∈ U, ∀ k : Fin 3, η x ![stretchFrame U τ (cappedProfile n) e (k + 1) x,
          stretchFrame U τ (cappedProfile n) e (k + 2) x] = r * direction he u x k) →
      (∀ k : Fin 3, MemLp (fun x => η x ![stretchFrame U τ (cappedProfile n) e (k + 1) x,
        stretchFrame U τ (cappedProfile n) e (k + 2) x]) 2
          (frameVolume (stretchFrame U τ (cappedProfile n) e))) →
      (∫ x in Uᶜ, ∑ k, η x ![e (k + 1) x, e (k + 2) x] ^ 2 ∂frameVolume e) ≤ N →
      ¬ IsMonopole (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile n)) v η c := by
  obtain ⟨L, hL⟩ := exists_forall_not_isMonopole_of_flux hU hW hWU hE hdir hn hθ hθc hθU hv hv0
    hflux r N
  filter_upwards [tendsto_integral_cappedProfile_mul_neckBump.eventually_gt_atTop L] with n hn'
  exact hL _ (isNeckProfile_cappedProfile n) hn'

end IsCollar

end SeibergWitten.Cylinder

end
