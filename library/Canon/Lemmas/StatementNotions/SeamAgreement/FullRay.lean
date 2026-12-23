/-
The Thom form integrated along whole rays.
-/
import Canon.Lemmas.Manifold.AngularForm.AngularLocal
import Canon.Lemmas.StatementNotions.SeamAgreement.NormalIntegral

/-!
# The Thom form along whole rays

For a radial bump and no translation, the integral of the value of the Thom form along the whole ray
through `u` is the integral over the normal vectors `c` of the solid angle form at `u + c`.

## Main results

* `StatementNotions.radialValue_zero_apply`: the equality.
-/

open MeasureTheory Module Set Function Filter
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions

open AngularForm

variable {n N : ℕ} {g : EuclideanSpace ℝ (Fin N) → ℝ} {ε : ℝ} {δ : Jet (n + 1) N}

/-- The normal vectors. -/
abbrev NormalSpace (δ : Jet (n + 1) N) : Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
  (LinearMap.range δ.1.toLinearMap)ᗮ

/-- The tangential volume of the ray through `u` and of motions seen from the normal vector `c`. -/
def rayVolume (δ : Jet (n + 1) N) (u : EuclideanSpace ℝ (Fin N))
    (ξ : Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N)) (ρ : ℝ)
    (c : EuclideanSpace ℝ (Fin N)) : ℝ :=
  detForm (stdBasis (n + 1))
    (Fin.cons (leftInv δ.1 u) fun i => leftInv δ.1 (ρ • (ξ i).2 - δ.2.1 (ξ i).1 c))

/-- The kernels along the rays vary smoothly with the data. -/
theorem contDiffOn_radialKernel_thomValue (hg : ContDiff ℝ ∞ g) (hε : ∀ x, g x ≠ 0 → ‖x‖ ≤ ε) :
    ContDiffOn ℝ ∞ (fun c : ℝ × (Jet (n + 1) N × EuclideanSpace ℝ (Fin N)) =>
      radialKernel (thomValue g c.2.1) c.2.2 c.1) (univ ×ˢ thomDomain (n + 1) N) :=
  contDiffOn_radialKernel (Y := Jet (n + 1) N) (E := EuclideanSpace ℝ (Fin (n + 1)))
    (V := EuclideanSpace ℝ (Fin N)) (Φ := fun p => thomValue g p.1 p.2)
    (contDiffOn_thomValue hg hε) fun _ hp _ => hp

theorem continuous_radialKernel (hg : ContDiff ℝ ∞ g) (hε : ∀ x, g x ≠ 0 → ‖x‖ ≤ ε)
    (hδ : δ.1 ∈ immersive) (u : EuclideanSpace ℝ (Fin N)) :
    Continuous (radialKernel (thomValue g δ) u) :=
  (contDiffOn_radialKernel_thomValue hg hε).continuousOn.comp_continuous
    (f := fun ρ : ℝ => (ρ, (δ, u))) (Continuous.prodMk_left (δ, u)) fun _ => ⟨mem_univ _, hδ⟩

/-- It vanishes on the rays that are normal. -/
theorem rayVolume_eq_zero {u : EuclideanSpace ℝ (Fin N)} (hu : leftInv δ.1 u = 0)
    (ξ : Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N)) (ρ : ℝ)
    (c : EuclideanSpace ℝ (Fin N)) : rayVolume δ u ξ ρ c = 0 :=
  (detForm (stdBasis (n + 1))).map_coord_zero 0 hu

/-- The kernels by normal vectors. -/
theorem radialKernel_thomValue_apply (hg : ContDiff ℝ ∞ g) (hε : ∀ x, g x ≠ 0 → ‖x‖ ≤ ε)
    (hδ : δ.1 ∈ immersive) (hs : δ.2.2 = 0) (u : EuclideanSpace ℝ (Fin N))
    (ξ : Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N)) (ρ : ℝ) :
    radialKernel (thomValue g δ) u ρ ξ =
      √(LinearMap.det (δ.1.adjoint ∘L δ.1).toLinearMap) *
        ∫ c : NormalSpace δ, g (ρ • u + c) * rayVolume δ u ξ ρ c := by
  rw [radialKernel_apply, thomValue, apply_integral (integrable_integrand hg hε hδ _)]
  have h := integral_tangential_mul_normal hδ (fibreBump (n + 1))
    fun c => g (ρ • u + c) * rayVolume δ u ξ ρ c
  rw [integral_fibreBump, mul_one] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [integrand, ContinuousAlternatingMap.smul_apply, smul_eq_mul, weight, normalPart,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, rayVolume, hs, Prod.fst_zero, sub_zero,
    mul_assoc]
  refine congrArg (_ * ·) (congrArg (_ * ·) (congrArg _ (funext fun i => ?_)))
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [slot, hs, normalPart]
  · simp [slot, hs, normalPart]

/-- **The integral along a whole ray** is that of the solid angle form over the normal vectors. -/
theorem radialValue_zero_apply (hg : ContDiff ℝ ∞ g) (hε : ∀ x, g x ≠ 0 → ‖x‖ ≤ ε)
    (hr : ∀ x y, ‖x‖ = ‖y‖ → g x = g y) (hi : ∫ x, g x = 1) (hδ : δ.1 ∈ immersive)
    (hs : δ.2.2 = 0) {u : EuclideanSpace ℝ (Fin N)} (hu : rangeProj δ.1 u ≠ 0)
    (ξ : Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N)) :
    Integrable (fun c : NormalSpace δ =>
        (N * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))⁻¹ * (‖u + c‖ ^ N)⁻¹ *
          rayVolume δ u ξ 1 c) ∧
      radialValue (thomValue g δ) 0 u ξ =
        √(LinearMap.det (δ.1.adjoint ∘L δ.1).toLinearMap) * ∫ c : NormalSpace δ,
          (N * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))⁻¹ * (‖u + c‖ ^ N)⁻¹ *
            rayVolume δ u ξ 1 c := by
  set K := NormalSpace δ
  set H : ℝ × K → ℝ := fun p => g (p.1 • u + p.2) * rayVolume δ u ξ p.1 p.2 with hH
  set J : ℝ × K → ℝ := fun p => p.1 ^ (N - 1) * g (p.1 • (u + p.2)) * rayVolume δ u ξ 1 p.2 with hJ
  have hPc : ∀ c : K, rangeProj δ.1 (c : EuclideanSpace ℝ (Fin N)) = 0 := fun c => by
    rw [rangeProj_apply, leftInv_eq_zero c.2, map_zero]
  have hK : finrank ℝ K + n = N - 1 := by
    have h := (LinearMap.range δ.1.toLinearMap).finrank_add_finrank_orthogonal
    rw [LinearMap.finrank_range_of_inj (injective_of_mem_immersive hδ), finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin] at h
    change n + 1 + finrank ℝ K = N at h
    omega
  have hscale : ∀ ρ : ℝ, ∀ c : K, ρ ^ finrank ℝ K * H (ρ, ρ • c) = J (ρ, c) := fun ρ c => by
    have h : rayVolume δ u ξ ρ (ρ • (c : EuclideanSpace ℝ (Fin N))) =
        ρ ^ n * rayVolume δ u ξ 1 c := by
      simp only [rayVolume, map_smul, one_smul, ← smul_sub]
      exact (((detForm (stdBasis (n + 1))).curryLeft
        (leftInv δ.1 u)).toContinuousMultilinearMap.toMultilinearMap.map_smul_univ
          (fun _ => ρ) _).trans (by simp)
    simp only [hH, hJ, Submodule.coe_smul, h, ← smul_add, ← hK, pow_add]
    ring
  have hvol : Continuous fun p : ℝ × K => rayVolume δ u ξ p.1 p.2 := by
    refine (detForm (stdBasis (n + 1))).cont.comp (continuous_pi fun i => ?_)
    refine Fin.cases continuous_const (fun i => ?_) i
    simp only [Fin.cons_succ]
    fun_prop
  have hval : Continuous fun p : ℝ × K => (p.2 : EuclideanSpace ℝ (Fin N)) :=
    continuous_subtype_val.comp continuous_snd
  have hHc : Continuous H :=
    (hg.continuous.comp ((continuous_fst.smul continuous_const).add hval)).mul hvol
  have hJc : Continuous J := by
    have h1 : Continuous fun p : ℝ × K => rayVolume δ u ξ 1 p.2 :=
      Continuous.comp (g := fun p : ℝ × K => rayVolume δ u ξ p.1 p.2)
        (f := fun p : ℝ × K => ((1 : ℝ), p.2)) hvol (continuous_const.prodMk continuous_snd)
    exact ((continuous_fst.pow _).mul (hg.continuous.comp (continuous_fst.smul
      (continuous_const.add hval)))).mul h1
  have hHs : HasCompactSupport H := by
    set B := ε / ‖rangeProj δ.1 u‖
    refine HasCompactSupport.intro ((isCompact_closedBall (0 : ℝ) B).prod
      (isCompact_closedBall (0 : K) (ε + B * ‖u‖))) fun p hp => by_contra fun h => hp ?_
    have h1 := hε _ (left_ne_zero_of_mul h)
    have h2 : |p.1| ≤ B := by
      rw [le_div_iff₀ (norm_pos_iff.2 hu), ← Real.norm_eq_abs, ← norm_smul, ← map_smul]
      refine le_trans (le_of_eq ?_) ((norm_rangeProj_le hδ _).trans h1)
      rw [map_add, hPc, add_zero]
    refine ⟨by simpa using h2, ?_⟩
    rw [mem_closedBall_zero_iff]
    calc ‖p.2‖ = ‖(p.1 • u + p.2) - p.1 • u‖ := by rw [add_sub_cancel_left]; rfl
      _ ≤ ‖p.1 • u + p.2‖ + ‖p.1 • u‖ := norm_sub_le _ _
      _ ≤ ε + B * ‖u‖ := add_le_add h1 (by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right h2 (norm_nonneg u))
  have hHi : Integrable H (volume.prod volume) := hHc.integrable_of_hasCompactSupport hHs
  have hsub : ∀ f : K → ℝ, ∀ ρ ∈ Ioi (0 : ℝ), ∫ c, f c = ρ ^ finrank ℝ K * ∫ c, f (ρ • c) :=
    fun f ρ hρ => by
      rw [Measure.integral_comp_smul, smul_eq_mul, ← mul_assoc, abs_inv,
        abs_of_pos (pow_pos hρ _), mul_inv_cancel₀ (pow_pos hρ _).ne', one_mul]
  have hJi : Integrable J ((volume.restrict (Ioi 0)).prod volume) := by
    rw [integrable_prod_iff hJc.aestronglyMeasurable]
    constructor
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with ρ hρ
      have h : Integrable fun c : K => H (ρ, c) :=
        (hHc.comp (Continuous.prodMk_right ρ)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (hHs.isCompact.image continuous_snd)
            fun c hc => ⟨(ρ, c), subset_tsupport _ hc, rfl⟩)
      simpa only [hscale] using (h.comp_smul (ne_of_gt hρ)).const_mul (ρ ^ finrank ℝ K)
    · refine (hHi.integral_norm_prod_left.restrict (s := Ioi 0)).congr ?_
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with ρ hρ
      rw [hsub (fun c => ‖H (ρ, c)‖) ρ hρ, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun c => ?_)
      simp only [← hscale, norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos (show 0 < ρ from hρ)]
  have h1 : radialValue (thomValue g δ) 0 u ξ =
      ∫ ρ in Ioi (0 : ℝ), radialKernel (thomValue g δ) u ρ ξ :=
    ((ContinuousAlternatingMap.apply ℝ _ ℝ ξ).integral_comp_comm (integrable_radialKernel
      (continuous_radialKernel hg hε hδ u) fun ρ hρ =>
        thomValue_smul_eq_zero hε ⟨hδ, hu⟩ hρ).integrableOn).symm
  have h2 : ∀ c : K, ∫ ρ in Ioi (0 : ℝ), J (ρ, c) =
      (N * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))⁻¹ * (‖u + c‖ ^ N)⁻¹ *
        rayVolume δ u ξ 1 c := fun c => by
    simp only [hJ, integral_mul_const]
    rw [integral_ray_of_radial hr hi]
    intro h0
    refine hu ?_
    have h2 := congrArg (rangeProj δ.1) h0
    rwa [map_add, hPc, add_zero, map_zero] at h2
  refine ⟨hJi.integral_prod_right.congr (Eventually.of_forall h2), ?_⟩
  rw [h1]
  simp only [radialKernel_thomValue_apply hg hε hδ hs, integral_const_mul]
  refine congrArg (HMul.hMul _) ?_
  calc ∫ ρ in Ioi (0 : ℝ), ∫ c : K, H (ρ, c) = ∫ ρ in Ioi (0 : ℝ), ∫ c : K, J (ρ, c) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
        simp only [hsub (fun c => H (ρ, c)) ρ hρ, ← integral_const_mul, hscale]
    _ = ∫ c : K, ∫ ρ in Ioi (0 : ℝ), J (ρ, c) := integral_integral_swap hJi
    _ = _ := integral_congr_ae (Eventually.of_forall h2)

/-- The integral along a whole ray is the sum of those before and after the time one. -/
theorem radialValue_zero_eq_add (hg : ContDiff ℝ ∞ g) (hε : ∀ x, g x ≠ 0 → ‖x‖ ≤ ε)
    (hδ : δ.1 ∈ immersive) {u : EuclideanSpace ℝ (Fin N)} (hu : rangeProj δ.1 u ≠ 0) :
    radialValue (thomValue g δ) 0 u =
      radialValue (thomValue g δ) 1 u + ∫ ρ in (0 : ℝ)..1, radialKernel (thomValue g δ) u ρ := by
  have h := integrable_radialKernel (continuous_radialKernel hg hε hδ u)
    fun ρ hρ => thomValue_smul_eq_zero hε ⟨hδ, hu⟩ hρ
  exact (intervalIntegral.integral_interval_add_Ioi h.integrableOn h.integrableOn).symm.trans
    (add_comm _ _)

end StatementNotions
