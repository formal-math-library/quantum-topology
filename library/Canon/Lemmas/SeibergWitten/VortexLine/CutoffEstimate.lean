/-
The linear estimate near a closed orbit for fields that are cut off.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.TubeEstimate
import Canon.Lemmas.SeibergWitten.VortexLine.TubeOuter
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The linear estimate for fields cut off near a closed orbit

A field that is orthogonal to the zero modes of a vortex along a closed orbit is cut off near the
orbit. The product is nearly orthogonal to the zero modes, so the linear estimate holds for it.

## Main result

* `SeibergWitten.VortexLine.LinearTube.IsAdapted.exists_le_bump`: the estimate.
-/

open Complex Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.PlaneVortex SeibergWitten.LargeField
open FarTopology.InstantonClosed
open scoped ComplexConjugate ContDiff Manifold Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ} {κ : ℝ} {q α : ℂ → ℂ}

section

variable [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The first derivatives of a product with a function. -/
theorem jetNorm_smul_le {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {A : Y → ℝ} {V : Y → W}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (hA : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ A) (hV : ContMDiff (𝓡 3) 𝓘(ℝ, W) ∞ V) {c : ℝ}
    (hc : 0 ≤ c) (h1 : ∀ y, |A y| ≤ 1) (h2 : ∀ k y, ‖frameDeriv e k A y‖ ≤ c) :
    jetNorm e 1 (fun y => A y • V y) ≤ jetNorm e 1 V + 3 * c * meanNorm e V := by
  have h3 : ∀ {f : Y → W}, Continuous f → meanNorm e (fun y => A y • f y) ≤ meanNorm e f :=
    fun {f} hf => (meanNorm_le_mul he hf zero_le_one fun y => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (h1 y) (norm_nonneg _)).trans_eq (one_mul _)
  have h4 : ∀ k, jetNorm e 0 (frameDeriv e k fun y => A y • V y) ≤
      jetNorm e 0 (frameDeriv e k V) + c * meanNorm e V := fun k => by
    have hD := contMDiff_frameDeriv' he k hV
    have h5 : (frameDeriv e k fun y => A y • V y) =
        (fun y => A y • frameDeriv e k V y) + fun y => frameDeriv e k A y • V y := funext fun y =>
      frameDeriv_fun_smul e k (hA.mdifferentiableAt (by simp)) (hV.mdifferentiableAt (by simp))
    rw [h5]
    refine (meanNorm_add_le he (hA.continuous.smul hD.continuous)
      ((contMDiff_frameDeriv' he k hA).continuous.smul hV.continuous)).trans
        (add_le_add (h3 hD.continuous) (meanNorm_le_mul he hV.continuous hc fun y => ?_))
    rw [Pi.smul_apply', norm_smul]
    exact mul_le_mul_of_nonneg_right (h2 k y) (norm_nonneg _)
  refine (add_le_add (h3 hV.continuous) (Finset.sum_le_sum fun k _ => h4 k)).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    jetNorm]
  push_cast
  ring

end

variable [T2Space Y]

section

variable (he) {T : LinearTube e} {ρ : ℝ} {V : Y → SpinorPair}
  (hV : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ V)
include he hV

theorem LinearTube.integrable_inner_bump {m : ℂ → EuclideanSpace ℂ (Fin 2)} (hm : Continuous m)
    {r : ℝ} (hr : 0 < r) (hr' : 2 * r < T.radius) (t : ℝ) : Integrable fun z =>
      inner ℂ (m (ρ * z)) (firstPart (T.pull (fun y => T.bump r y • V y) (t, z))) := by
  have h2 : ∀ y ∉ T.image (2 * r), T.bump r y • V y = 0 := fun y hy => by
    rw [T.bump_eq_zero hr hy, zero_smul]
  have h3 := contDiff_firstPart.comp
    (T.contDiff_pull ((T.contMDiff_bump he hr hr').smul hV) hr' h2)
  refine Continuous.integrable_of_hasCompactSupport
    ((hm.comp (continuous_const.mul continuous_id)).inner
      (h3.continuous.comp (by fun_prop : Continuous fun z : ℂ => (t, z))))
    (.intro (isCompact_closedBall 0 (2 * r)) fun z hz => ?_)
  have h4 := T.pull_eq_zero (p := (t, z)) hr'.le h2
    (not_le.1 fun h => hz (mem_closedBall_zero_iff.2 h)).le
  rw [h4, firstPart_zero, inner_zero_right]

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] he hV in
theorem LinearTube.firstPart_pull_bump (t : ℝ) {z : ℂ} (hz : ‖z‖ < T.radius) :
    firstPart (T.pull (fun y => T.bump (T.radius / 3) y • V y) (t, z)) =
      T.cutoff z • firstPart (V (T (t, z))) := by
  have h4 : T.radius / (3 * (T.radius / 3)) = 1 := by field_simp [T.radius_pos.ne']
  rw [T.pull_apply (p := (t, z)) hz, T.bump_apply (p := (t, z)) hz, h4, ofReal_one, one_mul]
  exact congrArg Prod.fst (map_smul pairEquiv.symm _ _)

/-- A field that is orthogonal to a basis of the zero modes is orthogonal to all zero modes. -/
theorem LinearTube.setIntegral_inner_eq_zero {n : ℕ} (m : Module.Basis (Fin n) ℂ (zeroModes κ q α))
    {t : ℝ} (h0 : ∀ j, ∫ z in Metric.ball 0 T.radius,
      inner ℂ ((m j : ℂ → EuclideanSpace ℂ (Fin 2)) (ρ * z))
        (T.cutoff z • firstPart (V (T (t, z)))) = 0)
    {a : ℂ → EuclideanSpace ℂ (Fin 2)} (ha : a ∈ zeroModes κ q α) :
    ∫ z in Metric.ball 0 T.radius,
      inner ℂ (a (ρ * z)) (T.cutoff z • firstPart (V (T (t, z)))) = 0 := by
  have hT : 2 * (T.radius / 3) < T.radius := by linarith [T.radius_pos]
  have h1 : a = ∑ j, m.equivFun ⟨a, ha⟩ j • (m j : ℂ → EuclideanSpace ℂ (Fin 2)) := by
    refine (congrArg Subtype.val (m.sum_equivFun ⟨a, ha⟩)).symm.trans ?_
    simp only [Submodule.coe_sum, Submodule.coe_smul]
  have h2 : ∀ j, IntegrableOn (fun z => inner ℂ ((m j : ℂ → EuclideanSpace ℂ (Fin 2)) (ρ * z))
      (T.cutoff z • firstPart (V (T (t, z))))) (Metric.ball 0 T.radius) := fun j =>
    (LinearTube.integrable_inner_bump he hV (m j).2.1.continuous (div_pos T.radius_pos three_pos)
      hT t).integrableOn.congr_fun (fun z hz => by
        beta_reduce
        rw [LinearTube.firstPart_pull_bump t (mem_ball_zero_iff.1 hz)]) measurableSet_ball
  rw [h1]
  simp only [Finset.sum_apply, Pi.smul_apply, sum_inner, inner_smul_left]
  rw [integral_finsetSum _ fun j _ => (h2 j).const_mul _]
  simp only [integral_const_mul, h0, mul_zero, Finset.sum_const_zero]

/-- A field that is orthogonal to a zero mode has the same part along it near the orbit as away from
it, up to the sign. -/
theorem LinearTube.integral_inner_bump_eq {m : ℂ → EuclideanSpace ℂ (Fin 2)} (hm : Continuous m)
    {r : ℝ} (hr : 0 < r) (hr' : 2 * r < T.radius) (h0 : ∀ t, ∫ z in Metric.ball 0 T.radius,
      inner ℂ (m (ρ * z)) (T.cutoff z • firstPart (V (T (t, z)))) = 0) (t : ℝ) :
    ∫ z, inner ℂ (m (ρ * z)) (firstPart (T.pull (fun y => T.bump r y • V y) (t, z))) =
      ∫ z, inner ℂ (m (ρ * z)) (firstPart (T.pull
        (fun y => (T.bump r y - T.bump (T.radius / 3) y) • V y) (t, z))) := by
  have hT := T.radius_pos
  have h3 : ∫ z, inner ℂ (m (ρ * z)) (firstPart (T.pull
      (fun y => T.bump (T.radius / 3) y • V y) (t, z))) = 0 := by
    rw [← h0 t, ← integral_indicator measurableSet_ball]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    beta_reduce
    by_cases hz : ‖z‖ < T.radius
    · rw [Set.indicator_of_mem (by simpa using hz), LinearTube.firstPart_pull_bump t hz]
    · rw [Set.indicator_of_notMem (by simpa using hz), T.pull_of_not_lt (p := (t, z)) hz,
        firstPart_zero, inner_zero_right]
  rw [← sub_zero (∫ z, _), ← h3, ← integral_sub
    (LinearTube.integrable_inner_bump he hV hm hr hr' t)
    (LinearTube.integrable_inner_bump he hV hm (div_pos hT three_pos) (by linarith) t)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [← inner_sub_right]
  refine congrArg _ ((congrArg Prod.fst (map_sub pairEquiv.symm _ _)).symm.trans
    (congrArg firstPart ?_))
  by_cases hz : ‖z‖ < T.radius
  · simp only [T.pull_apply (p := (t, z)) hz, sub_smul]
  · simp only [T.pull_of_not_lt (p := (t, z)) hz, sub_zero]

end

variable [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **The linear estimate near a closed orbit** for fields that are cut off there. -/
theorem LinearTube.IsAdapted.exists_le_bump {T : LinearTube e} (hT : T.IsAdapted he u v b)
    (h : IsVortex κ q α) (hκ : 0 < κ) (hq : ∃ C, ∀ z, ‖q z‖ ≤ C)
    (hO : Filter.Tendsto (outerPart κ q α) Filter.atTop (𝓝 0))
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) :
    ∃ ε c C : ℝ, 0 < ε ∧ 0 < c ∧ 0 ≤ C ∧ ∀ R, 1 ≤ R → ∀ᶠ ρ in Filter.atTop,
      ∀ (w : MonopoleFloer.Field Y) (hw : IsSmoothField w) (U V : FrameFields he SpinorPair)
        (f : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)),
      (∀ p : ℝ × ℂ, ‖p.2‖ < 2 * R / ρ → ‖extendedSection (0, w) (T p) -
        vortexSection κ q α ρ (T.rotation p.1) (T.shear p.1) p.2‖ ≤ ε * ρ) →
      (∀ y, U y = T.bump (R / ρ) y • V y) → IsModePath κ q α f → (∀ t, f (t + T.period) = f t) →
      (∀ m ∈ zeroModes κ q α, ∀ t, ∫ z in Metric.ball 0 T.radius,
        inner ℂ (m (ρ * z)) (T.cutoff z • firstPart (V (T (t, z)))) = 0) →
      c * (ρ ^ 2 * ‖U‖ ^ 2 + jetNorm e 1 U ^ 2 + ∫ t in 0..T.period, ∫ z, ‖f t z‖ ^ 2) ≤
        meanNorm e (fun y => sliceOperator hn isSmoothMap_zero hw U y +
          T.extend (T.firstField ρ f) y) ^ 2 +
        C * outerPart κ q α R * (ρ ^ 2 * ‖V‖ ^ 2 + jetNorm e 1 V ^ 2) := by
  obtain ⟨ε, c, hε, hc, hL⟩ := hT.exists_le_sliceOperator h hκ hq hO hn
  have hr := T.radius_pos
  obtain ⟨C₁, hC₁, hC₁'⟩ := T.exists_part_le he κ q α
  obtain ⟨C₂, hC₂, hC₂'⟩ := T.exists_norm_frameDeriv_bump_le he
  set C₃ := C₂ * (1 + 3 / T.radius) with hC₃
  refine ⟨ε, c, 1 + 18 * C₁ * C₃ ^ 2 + 2 * C₁, hε, hc, by positivity, fun R hR => ?_⟩
  have h1 : Filter.Tendsto (fun ρ : ℝ => R / ρ) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  filter_upwards [hL (2 * R), Filter.eventually_ge_atTop 1,
    h1.eventually (gt_mem_nhds (div_pos hr three_pos))]
    with ρ h2 hρ1 hRρ w hw U V f hwv hU hf hfl h0
  have hρ : 0 < ρ := one_pos.trans_le hρ1
  have hR0 : 0 < R / ρ := by positivity
  have hR2 : 2 * (R / ρ) < T.radius := by linarith
  have hT3 : 2 * (T.radius / 3) < T.radius := by linarith
  have hU' : ⇑U = fun y => T.bump (R / ρ) y • V y := funext hU
  have hU0 : ∀ y ∉ T.image (2 * (R / ρ)), U y = 0 := fun y hy => by
    rw [hU, T.bump_eq_zero hR0 hy, zero_smul]
  set A : Y → ℝ := fun y => T.bump (R / ρ) y - T.bump (T.radius / 3) y with hA
  set W : Y → SpinorPair := fun y => A y • V y with hW
  have hAs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ A :=
    (T.contMDiff_bump he hR0 hR2).sub (T.contMDiff_bump he (by positivity) hT3)
  have hWs : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ W := hAs.smul V.contMDiff
  have hW0 : ∀ y ∉ T.image (2 * (T.radius / 3)), W y = 0 := fun y hy => by
    rw [hW, hA]
    beta_reduce
    rw [T.bump_eq_zero (by positivity) hy, T.bump_eq_zero hR0 fun ⟨p, hp, h⟩ =>
      hy ⟨p, lt_trans (b := 2 * (R / ρ)) hp (mul_lt_mul_of_pos_left hRρ zero_lt_two), h⟩, sub_zero,
          zero_smul]
  have hW1 : ∀ y ∈ T.image (R / ρ), W y = 0 := fun y hy => by
    obtain ⟨p, hp, h⟩ := id hy
    rw [hW, hA]
    beta_reduce
    rw [T.bump_eq_one hR0 (by linarith) hy, T.bump_eq_one (by positivity) (by linarith)
      ⟨p, lt_trans (b := R / ρ) hp hRρ, h⟩, sub_self, zero_smul]
  obtain ⟨P, hP, hP0, hP1, hP2⟩ := hC₁' hWs hρ hT3 hW0 hW1
  have h3 : ∀ m ∈ zeroModes κ q α, ∀ t, ∫ z, inner ℂ (m (ρ * z)) (firstPart (T.pull U (t, z))) =
      ∫ z, inner ℂ (m (ρ * z)) (firstPart (T.pull W (t, z))) := fun m hm => by
    rw [hU']
    exact LinearTube.integral_inner_bump_eq he V.contMDiff hm.1.continuous hR0 hR2 (h0 m hm)
  have h4 : ∀ m ∈ zeroModes κ q α, ∀ t, ∫ z, inner ℂ (m (ρ * z))
      (deriv (fun s => firstPart (T.pull U (s, z))) t) = ∫ z, inner ℂ (m (ρ * z))
        (deriv (fun s => firstPart (T.pull W (s, z))) t) := fun m hm t => by
    have h5 := T.hasDerivAt_integral_inner (ρ := ρ) hm.1 U.contMDiff hR2 hU0 t
    simp only [h3 m hm] at h5
    exact h5.unique (T.hasDerivAt_integral_inner hm.1 hWs hT3 hW0 t)
  refine (h2 w hw U f P hwv (by rwa [mul_div_assoc]) hf hfl hP hP0 fun t m hm => ?_).trans
    (add_le_add le_rfl (hP2.trans ?_))
  · rw [h3 m hm, h4 m hm]
    exact hP1 t m hm
  have hA1 : ∀ y, |A y| ≤ 1 := fun y => by
    have h5 := T.bump_mem_Icc (r := R / ρ) y
    have h6 := T.bump_mem_Icc (r := T.radius / 3) y
    exact abs_le.2
        ⟨neg_le_iff_add_nonneg.2 (sub_le_iff_le_add.1 (sub_le_sub h5.1 h6.2)), sub_le_iff_le_add.2
        (le_add_of_le_of_nonneg h5.2 h6.1)⟩
  have h5 : meanNorm e W ≤ ‖V‖ := (meanNorm_le_mul he V.contMDiff.continuous zero_le_one fun y => by
    rw [hW, norm_smul]
    exact mul_le_mul_of_nonneg_right (hA1 y) (norm_nonneg _)).trans_eq
      ((one_mul _).trans V.norm_eq.symm)
  have h6 : jetNorm e 1 W ≤ jetNorm e 1 V + 3 * (C₃ * ρ) * ‖V‖ := by
    rw [V.norm_eq]
    refine jetNorm_smul_le (c := C₃ * ρ) he hAs V.contMDiff (by positivity) hA1 fun k y => ?_
    have h7 : frameDeriv e k A y =
        frameDeriv e k (T.bump (R / ρ)) y - frameDeriv e k (T.bump (T.radius / 3)) y :=
      congrArg (fun L : TangentSpace (𝓡 3) y →L[ℝ] ℝ => L (e k y))
        (mvfderiv_fun_sub ((T.contMDiff_bump he hR0 hR2).mdifferentiableAt (by simp))
          ((T.contMDiff_bump he (by positivity) hT3).mdifferentiableAt (by simp)))
    rw [h7]
    refine (norm_sub_le _ _).trans ((add_le_add (hC₂' _ hR0 hR2 k y)
      (hC₂' _ (by positivity) hT3 k y)).trans ?_)
    have h8 : C₂ / (R / ρ) ≤ C₂ * ρ := by
      rw [div_div_eq_mul_div]
      exact div_le_self (by positivity) hR
    have h9 : C₂ / (T.radius / 3) ≤ C₂ * (3 / T.radius) * ρ := by
      rw [div_div_eq_mul_div, ← mul_div_assoc]
      exact le_mul_of_one_le_right (by positivity) hρ1
    linarith
  rw [mul_right_comm, mul_comm _ (outerPart κ q α R)]
  refine mul_le_mul_of_nonneg_left ?_ (outerPart_nonneg R)
  have h7 : jetNorm e 1 W ^ 2 ≤ 2 * jetNorm e 1 V ^ 2 + 18 * C₃ ^ 2 * (ρ ^ 2 * ‖V‖ ^ 2) := by
    refine (pow_le_pow_left₀ (jetNorm_nonneg _ _) h6 2).trans ((add_sq_le).trans_eq (by ring))
  have h8 : meanNorm e W ^ 2 ≤ ‖V‖ ^ 2 := pow_le_pow_left₀ ENNReal.toReal_nonneg h5 2
  have h9 : 0 ≤ C₁ * (ρ ^ 2 * ‖V‖ ^ 2) := by positivity
  have h10 : 0 ≤ C₁ * C₃ ^ 2 * jetNorm e 1 V ^ 2 := by positivity
  linarith [mul_le_mul_of_nonneg_left h7 hC₁, mul_le_mul_of_nonneg_left h8 (sq_nonneg ρ),
    sq_nonneg (jetNorm e 1 V)]

end SeibergWitten.VortexLine
