/-
A vector field whose class is the core of a tube.
-/
import Canon.Lemmas.FloerAnalysis.SpinPairing.BoxIntegral
import Canon.Lemmas.Gauge.KirkKlassen.TubeIntegral
import Canon.Lemmas.Manifold.AngularFormFrame
import Canon.Lemmas.Manifold.CirclePeriod
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.SeibergWitten.AreaPrimitive
import Canon.Lemmas.SeibergWitten.ChernFormApply
import Canon.Lemmas.SeibergWitten.Direction
import Canon.Lemmas.SeibergWitten.FrameTransport.Path
import Canon.Lemmas.SeibergWitten.HalfChernIndependence
import Canon.Lemmas.SeibergWitten.MengTaubes.TubeProfile
import Canon.SeibergWitten.TuraevClass

/-!
# A vector field whose class is the core of a tube

Let `τ : ℝ × ℂ → M` be a tube in a closed framed three-manifold which reverses orientation: a
local diffeomorphism, `2π`-periodic in the first variable and injective modulo that period.  The
field which in the frame is `SeibergWitten.tubeSphereMap w` at `τ (t, w)` and the third field of
the frame off the tube has as class the core of the tube: on each slice of the tube the degree of
its direction is minus one.

## Main results

* `SeibergWitten.exists_isTuraevClass_of_tube`.
-/

universe u

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold Module MeasureTheory AlgebraicTopology

noncomputable section

namespace SeibergWitten

open IsHalfChernClass (halfChernForm)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The map of the tube to the sphere, continued by the north pole, is smooth. -/
theorem exists_contMDiff_tubeSphereMap [T2Space M] [BoundarylessManifold I M] {τ : ℝ × ℂ → M}
    (hτ : ContMDiff 𝓘(ℝ, ℝ × ℂ) I ∞ τ) (hper : ∀ t w, τ (t + 2 * Real.pi, w) = τ (t, w))
    (hd : ∀ p, Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) I τ p))
    (hinj : ∀ p q, τ p = τ q → p.2 = q.2 ∧ ∃ k : ℤ, p.1 - q.1 = k * (2 * Real.pi)) :
    ∃ n : M → Fin 3 → ℝ, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n ∧ (∀ x, ∑ j, n x j ^ 2 = 1) ∧
      (∀ p, n (τ p) = tubeSphereMap p.2) ∧
      ∀ x ∉ range τ, n =ᶠ[𝓝 x] fun _ => ![0, 0, 1] := by
  classical
  let n : M → Fin 3 → ℝ := fun x =>
    if h : ∃ p, τ p = x then tubeSphereMap h.choose.2 else ![0, 0, 1]
  have hn : ∀ p, n (τ p) = tubeSphereMap p.2 := fun p => by
    have h : ∃ q, τ q = τ p := ⟨p, rfl⟩
    simp only [n, dif_pos h, (hinj _ _ h.choose_spec).1]
  set K := τ '' (Icc 0 (2 * Real.pi) ×ˢ Metric.closedBall 0 1)
  have hK : IsClosed K :=
    ((isCompact_Icc.prod (isCompact_closedBall _ _)).image hτ.continuous).isClosed
  have hout : ∀ x ∉ K, n x = ![0, 0, 1] := fun x hx => by
    by_cases h : ∃ p, τ p = x
    · obtain ⟨⟨t, w⟩, rfl⟩ := h
      rw [hn]
      refine tubeSphereMap_of_one_le (le_of_lt (not_le.1 fun hw => hx ?_))
      refine ⟨(toIcoMod Real.two_pi_pos 0 t, w), ⟨Ico_subset_Icc_self
        (by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 t), by simpa using hw⟩, ?_⟩
      rw [← self_sub_toIcoDiv_zsmul Real.two_pi_pos]
      exact (show Periodic (fun s => τ (s, w)) (2 * Real.pi) from fun s => hper s w).sub_zsmul_eq _
    · simp only [n, dif_neg h]
  have hev : ∀ x ∉ K, n =ᶠ[𝓝 x] fun _ => ![0, 0, 1] := fun x hx =>
    eventually_of_mem (hK.isOpen_compl.mem_nhds hx) hout
  refine ⟨n, fun x => ?_, fun x => ?_, hn, fun x hx => hev x fun h => hx (image_subset_range _ _ h)⟩
  · by_cases hx : x ∈ K
    · obtain ⟨p, -, rfl⟩ := hx
      have hl := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
        BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hτ y) (hd p)
      have hsrc : hl.localInverse.source ∈ 𝓝 (τ p) :=
        hl.localInverse_open_source.mem_nhds hl.localInverse_mem_source
      refine ContMDiffAt.congr_of_eventuallyEq ?_ (eventually_of_mem hsrc fun y hy => ?_)
        (f := fun y => tubeSphereMap (hl.localInverse y).2)
      · exact (contDiff_tubeSphereMap.comp contDiff_snd).comp_contMDiffAt
          (hl.contmdiffOn_localInverse.contMDiffAt hsrc)
      · conv_lhs => rw [← hl.localInverse_right_inv hy]
        exact hn _
    · exact contMDiffAt_const.congr_of_eventuallyEq (hev x hx)
  · by_cases hx : x ∈ K
    · obtain ⟨p, -, rfl⟩ := hx
      rw [hn]
      exact sum_sq_tubeSphereMap _
    · simp [hout x hx, Fin.sum_univ_three]

omit [IsManifold I ∞ M] in
/-- The winding of a smooth circle-valued map along the loop `t ↦ τ (t, w)` is the same for all
`w`, and is the value of its class on the core. -/
theorem integral_tube_winding {τ : ℝ × ℂ → M} (hτ : ContMDiff 𝓘(ℝ, ℝ × ℂ) I ∞ τ)
    (hper : ∀ t w, τ (t + 2 * Real.pi, w) = τ (t, w))
    {γ : C(stdSimplex ℝ (Fin 2), M)} (hγ : ∀ s, γ s = τ (2 * Real.pi * s.1 1, 0))
    {θ : M → ℂ} (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ)
    {α : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →+ ℤ} (hα : IsWindingHom θ α) (w : ℂ) :
    (2 * Real.pi)⁻¹ * (∫ t in (0 : ℝ)..2 * Real.pi,
      (starRingEnd ℂ (θ (τ (t, w))) * fderiv ℝ (θ ∘ τ) (t, w) (1, 0)).im) =
      α (cycleClass ℤ (singularChainComplexB ℤ M) 1
        (singularChainComplexB.ofSimplex ℤ 1 γ)) := by
  have hc : ContDiff ℝ ∞ (θ ∘ τ) := contMDiff_iff_contDiff.1 (hθ.comp hτ)
  let W : ℂ → ℝ := fun z => (2 * Real.pi)⁻¹ * (∫ t in (0 : ℝ)..2 * Real.pi,
    (starRingEnd ℂ (θ (τ (t, z))) * fderiv ℝ (θ ∘ τ) (t, z) (1, 0)).im)
  have hWc : Continuous W := by
    refine continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _)
    exact Complex.continuous_im.comp ((Complex.continuous_conj.comp
      (hc.continuous.comp (continuous_snd.prodMk continuous_fst))).mul
      (((hc.continuous_fderiv (by simp)).clm_apply continuous_const).comp
        (continuous_snd.prodMk continuous_fst)))
  have key : ∀ (z : ℂ) (σ : C(stdSimplex ℝ (Fin 2), M)),
      (∀ s, σ s = τ (2 * Real.pi * s.1 1, z)) →
      W z = α (cycleClass ℤ (singularChainComplexB ℤ M) 1
        (singularChainComplexB.ofSimplex ℤ 1 σ)) := by
    intro z σ hσ
    have hg : ContDiff ℝ 1 fun t => θ (τ (t, z)) :=
      (hc.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
    obtain ⟨Θ, hΘc, hΘ, hΘi⟩ := Manifold.exists_angle_of_norm_eq_one hg fun t => hα.2.1 _
    have h6 : (stdSimplex.vertex (S := ℝ) (1 : Fin 2) : stdSimplex ℝ (Fin 2)).1 1 = 1 := by simp
    have h7 : (stdSimplex.vertex (S := ℝ) (0 : Fin 2) : stdSimplex ℝ (Fin 2)).1 1 = 0 := by simp
    have hder : ∀ t, deriv (fun t => θ (τ (t, z))) t = fderiv ℝ (θ ∘ τ) (t, z) (1, 0) := fun t =>
      (((hc.differentiable (by simp)) (t, z)).hasFDerivAt.comp_hasDerivAt (f := fun s => (s, z)) t
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const t z))).deriv
    refine Eq.symm ((hα.2.2 σ ⟨fun s => Θ (2 * Real.pi * s.1 1), hΘc.comp (continuous_const.mul
      ((continuous_apply 1).comp continuous_subtype_val))⟩ ?_ fun s => ?_).trans ?_)
    · rw [hσ, hσ, h6, h7, mul_zero, mul_one]
      simpa using (hper 0 z).symm
    · rw [hσ]
      exact hΘ _
    · show Θ _ - Θ _ = W z
      rw [h6, h7, mul_zero, mul_one, hΘi]
      simp only [hder]
      rfl
  have hint : ∀ z, ∃ k : ℤ, W z = k := fun z => ⟨_, key z ⟨fun s => τ (2 * Real.pi * s.1 1, z),
    hτ.continuous.comp ((continuous_const.mul
      ((continuous_apply 1).comp continuous_subtype_val)).prodMk continuous_const)⟩ fun _ => rfl⟩
  choose k hk using hint
  have hkc : Continuous k := by
    rw [Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff]
    exact hWc.congr hk
  show W w = _
  rw [hk w, PreconnectedSpace.constant inferInstance hkc (x := w) (y := 0), ← hk 0]
  exact key 0 γ hγ

variable [T2Space M] [BoundarylessManifold I M]

omit [BoundarylessManifold I M] in
/-- **The degree of a map to `S¹ × S²` carried by a tube.** -/
theorem degree_eq_of_tube [SigmaCompactSpace M] (o : Manifold.Orientation I M)
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {τ : ℝ × ℂ → M} (hτ : ContMDiff 𝓘(ℝ, ℝ × ℂ) I ∞ τ)
    (hper : ∀ t w, τ (t + 2 * Real.pi, w) = τ (t, w))
    (hinj : ∀ p q, τ p = τ q → p.2 = q.2 ∧ ∃ k : ℤ, p.1 - q.1 = k * (2 * Real.pi))
    (hdet : ∀ p, (he.toBasisAt (mem_univ (τ p))).det
      (fun i => mfderiv 𝓘(ℝ, ℝ × ℂ) I τ p (Manifold3.realComplexBasis i)) < 0)
    {γ : C(stdSimplex ℝ (Fin 2), M)} (hγ : ∀ s, γ s = τ (2 * Real.pi * s.1 1, 0))
    {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M))) (hu0 : ∀ x, u x ≠ 0)
    (hn : ∀ p, direction he u (τ p) = tubeSphereMap p.2)
    (hout : ∀ x ∉ range τ, direction he u =ᶠ[𝓝 x] fun _ => ![0, 0, 1])
    {θ : M → ℂ} (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ)
    {α : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →+ ℤ} (hα : IsWindingHom θ α) :
    IsTuraevClass.degree o he θ u = α (cycleClass ℤ (singularChainComplexB ℤ M) 1
      (singularChainComplexB.ofSimplex ℤ 1 γ)) := by
  have hnd : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u) := contMDiff_direction he u hu hu0
  have hmd : ∀ x, MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) (direction he u) x :=
    fun x => (hnd x).mdifferentiableAt (by simp)
  have hτd : ∀ p, MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) I τ p := fun p =>
    (hτ p).mdifferentiableAt (by simp)
  set ξ := wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (angularForm I θ) (halfChernForm he u)
    with hξ
  -- the form is continuous in charts
  have hcont : ContinuousInCharts I ξ := by
    refine continuousInCharts_of_frame I (fun x => he.toBasisAt (mem_univ x)) (fun i => ?_) ?_
    · simp only [IsLocalFrameOn.toBasisAt_coe]
      exact (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous
    · have h2 : (fun x => ξ x (he.toBasisAt (mem_univ x))) = fun x =>
          angularForm I θ x (fun _ => e 0 x) *
              ((4 * Real.pi)⁻¹ * areaComponent e (direction he u) 1 2 x) -
            angularForm I θ x (fun _ => e 1 x) *
              ((4 * Real.pi)⁻¹ * areaComponent e (direction he u) 0 2 x) +
            angularForm I θ x (fun _ => e 2 x) *
              ((4 * Real.pi)⁻¹ * areaComponent e (direction he u) 0 1 x) := by
        funext x
        have hv : ⇑(he.toBasisAt (mem_univ x)) = ![e 0 x, e 1 x, e 2 x] := by
          funext i
          rw [IsLocalFrameOn.toBasisAt_coe]
          fin_cases i <;> rfl
        have h1 : ∀ v : TangentSpace I x, (![v] : Fin 1 → TangentSpace I x) = fun _ => v :=
          fun v => by
            funext i
            fin_cases i
            rfl
        rw [hv, hξ, wedgeOne_apply_two, halfChernForm_apply_frame_eq he u x (hmd x) e,
          halfChernForm_apply_frame_eq he u x (hmd x) e,
          halfChernForm_apply_frame_eq he u x (hmd x) e, h1, h1, h1]
        simp only [ContinuousLinearMap.mul_apply']
      rw [h2]
      exact (((contMDiff_angularForm_frame he hθ 0).continuous.mul
        (continuous_const.mul (contMDiff_areaComponent he hnd 1 2).continuous)).sub
        ((contMDiff_angularForm_frame he hθ 1).continuous.mul
        (continuous_const.mul (contMDiff_areaComponent he hnd 0 2).continuous))).add
        ((contMDiff_angularForm_frame he hθ 2).continuous.mul
        (continuous_const.mul (contMDiff_areaComponent he hnd 0 1).continuous))
  -- the form vanishes off the tube
  set K := τ '' (Icc 0 (2 * Real.pi) ×ˢ Metric.closedBall (0 : ℂ) 1)
  have hKc : IsCompact K :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).image hτ.continuous
  have hzero : ∀ x ∉ K, ξ x = 0 := fun x hx => by
    have h0 : mfderiv I 𝓘(ℝ, Fin 3 → ℝ) (direction he u) x = 0 := by
      by_cases hr : x ∈ range τ
      · obtain ⟨⟨t, w⟩, rfl⟩ := hr
        have hw : 1 < ‖w‖ := not_le.1 fun hw => hx ⟨(toIcoMod Real.two_pi_pos 0 t, w),
          ⟨Ico_subset_Icc_self (by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 t),
            by simpa using hw⟩, by
            rw [← self_sub_toIcoDiv_zsmul Real.two_pi_pos]
            exact (show Periodic (fun r => τ (r, w)) (2 * Real.pi) from
              fun r => hper r w).sub_zsmul_eq _⟩
        have hev : direction he u ∘ τ =ᶠ[𝓝 (t, w)] fun _ => ![0, 0, 1] := by
          filter_upwards [((continuous_norm.comp continuous_snd).continuousAt).eventually
            (lt_mem_nhds hw)] with q hq
          rw [comp_apply, hn, tubeSphereMap_of_one_le hq.le]
        have h1 := mfderiv_comp (t, w) (hmd _) (hτd (t, w))
        rw [hev.mfderiv_eq, mfderiv_const] at h1
        obtain ⟨-, hsp⟩ := ((he.toBasisAt (mem_univ (τ (t, w)))).is_basis_iff_det).2
          (isUnit_iff_ne_zero.2 (hdet (t, w)).ne)
        refine ContinuousLinearMap.coe_injective (LinearMap.ext_on_range hsp fun i => ?_)
        exact (congrArg (fun L => L (Manifold3.realComplexBasis i)) h1).symm
      · rw [(hout x hr).mfderiv_eq]
        exact mfderiv_const
    have hβ : ∀ v w : TangentSpace I x, halfChernForm he u x ![v, w] = 0 := fun v w => by
      rw [halfChernForm_apply he u (hmd x), h0]
      exact mul_eq_zero_of_right _ ((congrArg _ (LinearMap.map_zero₂ crossProduct
        (0 : Fin 3 → ℝ))).trans (dotProduct_zero _))
    refine ContinuousAlternatingMap.ext fun v => ?_
    have hv : v = ![v 0, v 1, v 2] := by
      funext i
      fin_cases i <;> rfl
    rw [hv, hξ, wedgeOne_apply_two, hβ, hβ, hβ]
    simp
  set S : Set (ℝ × ℂ) := Ico 0 (2 * Real.pi) ×ˢ univ with hSdef
  have hS : MeasurableSet S := measurableSet_Ico.prod MeasurableSet.univ
  have hd : ∀ z, HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I (τ ∘ Gauge.tubeCoord) z
      ((mfderiv 𝓘(ℝ, ℝ × ℂ) I τ (Gauge.tubeCoord z)).comp
        (Gauge.tubeCoord : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ)) := fun z =>
    (hτd _).hasMFDerivAt.comp z Gauge.tubeCoord.hasFDerivAt.hasMFDerivAt
  have hinjS : InjOn (τ ∘ Gauge.tubeCoord) (Gauge.tubeCoord ⁻¹' S) := by
    intro z hz y hy h
    obtain ⟨hw, k, hk⟩ := hinj _ _ h
    have hk0 : k = 0 := by
      have h1 : (-1 : ℝ) < k := by nlinarith [Real.pi_pos, hz.1.1, hy.1.2]
      have h2 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos, hz.1.2, hy.1.1]
      have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
      have h2' : k < 1 := by exact_mod_cast h2
      omega
    rw [hk0, Int.cast_zero, zero_mul, sub_eq_zero] at hk
    exact Gauge.tubeCoord.injective (Prod.ext hk hw)
  have h3 : (3 : ℕ) = finrank ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm
  show Manifold.integral I o ξ = _
  rw [integral_eq_setIntegral_of_null_of_isCompact I o hcont
    (hKc.of_isClosed_subset isClosed_closure (closure_minimal
      (fun x hx => not_not.1 fun h => hx (hzero x h)) hKc.isClosed)) h3
    Gauge.collarBasis
    (hS.preimage Gauge.tubeCoord.continuous.measurable) (fun z _ => (hd z).mdifferentiableAt)
    hinjS fun x => ?_]
  swap
  · refine measure_mono_null (fun y hy => ?_) measure_empty
    obtain ⟨-, hne, hmiss⟩ := hy
    obtain ⟨⟨s, w⟩, -, hp⟩ := not_not.1 (mt (hzero _) hne)
    refine (hmiss ⟨Gauge.tubeCoord.symm (toIcoMod Real.two_pi_pos 0 s, w), ?_, ?_⟩).elim
    · rw [mem_preimage, ContinuousLinearEquiv.apply_symm_apply]
      exact ⟨by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 s, trivial⟩
    · rw [comp_apply, ContinuousLinearEquiv.apply_symm_apply, ← hp,
        ← self_sub_toIcoDiv_zsmul Real.two_pi_pos]
      exact (show Periodic (fun t => τ (t, w)) (2 * Real.pi) from fun t => hper t w).sub_zsmul_eq _
  have hc : ContDiff ℝ ∞ (θ ∘ τ) := contMDiff_iff_contDiff.1 (hθ.comp hτ)
  let A : ℝ × ℂ → ℝ := fun p => (starRingEnd ℂ (θ (τ p)) * fderiv ℝ (θ ∘ τ) p (1, 0)).im
  let D : ℂ → ℝ := fun w => -2 * deriv tubeHeight (Complex.normSq w)
  -- the integrand in the coordinates of the tube
  have hval : ∀ z, frameSign (o.toFun ((τ ∘ Gauge.tubeCoord) z))
      (fun i => mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I (τ ∘ Gauge.tubeCoord) z
        (Gauge.collarBasis i)) • ξ ((τ ∘ Gauge.tubeCoord) z)
      (fun i => mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I (τ ∘ Gauge.tubeCoord) z
        (Gauge.collarBasis (Fin.cast h3 i))) =
      -((2 * Real.pi)⁻¹ * (4 * Real.pi)⁻¹) *
        (A (Gauge.tubeCoord z) * D (Gauge.tubeCoord z).2) := by
    intro z
    set p := Gauge.tubeCoord z
    set v : Fin 3 → TangentSpace I (τ p) := fun i =>
      mfderiv 𝓘(ℝ, ℝ × ℂ) I τ p (Manifold3.realComplexBasis i) with hv
    have hg : ∀ i, mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I (τ ∘ Gauge.tubeCoord) z
        (Gauge.collarBasis i) = v (Fin.cast h3.symm i) := fun i => by
      rw [(hd z).mfderiv]
      exact congrArg (mfderiv 𝓘(ℝ, ℝ × ℂ) I τ p) (Gauge.tubeCoord_collarBasis i)
    have hdne := (hdet p).ne
    have hsign : frameSign (o.toFun (τ p)) (v ∘ Fin.cast h3.symm) = -1 := by
      have hdet' : ((he.toBasisAt (mem_univ (τ p))).reindex
          (finCongr finrank_euclideanSpace_fin.symm)).det (v ∘ Fin.cast h3.symm) =
          (he.toBasisAt (mem_univ (τ p))).det v := by
        rw [Basis.det_reindex]
        congr 1
      rw [HeegaardFloer.frameSign_eq_sign_det _ (ho _) (hdet'.symm ▸ hdne), hdet',
        sign_neg (hdet p)]
      simp
    simp only [hg, Function.comp_apply]
    rw [show (fun i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) => v (Fin.cast h3.symm i)) =
      v ∘ Fin.cast h3.symm from rfl]
    refine (congrArg (fun r : ℝ => r • _) hsign).trans ?_
    have hv3 : (fun i : Fin 3 => v (Fin.cast h3.symm (Fin.cast h3 i))) = ![v 0, v 1, v 2] := by
      funext i
      fin_cases i <;> rfl
    rw [hv3]
    have hα0 : angularForm I θ (τ p) ![v 0] = (2 * Real.pi)⁻¹ * A p := by
      have h1 := mfderiv_comp p ((hθ (τ p)).mdifferentiableAt (by simp)) (hτd p)
      rw [mfderiv_eq_fderiv] at h1
      show (2 * Real.pi)⁻¹ * (starRingEnd ℂ (θ (τ p)) *
        (show ℂ from mfderiv I 𝓘(ℝ, ℂ) θ (τ p) (v 0))).im = _
      simp only [A]
      rw [h1, hv]
      simp only [Manifold3.realComplexBasis_zero]
      rfl
    have hdn : ∀ i, (mfderiv I 𝓘(ℝ, Fin 3 → ℝ) (direction he u) (τ p) (v i) : Fin 3 → ℝ) =
        fderiv ℝ tubeSphereMap p.2 (Manifold3.realComplexBasis i).2 := by
      intro i
      have h1 := mfderiv_comp p (hmd (τ p)) (hτd p)
      rw [show direction he u ∘ τ = tubeSphereMap ∘ Prod.snd from funext hn, mfderiv_eq_fderiv,
        fderiv_comp p ((contDiff_tubeSphereMap.differentiable (by simp)) _) differentiableAt_snd,
        fderiv_snd] at h1
      exact (DFunLike.congr_fun h1 (Manifold3.realComplexBasis i)).symm
    have h0 : (mfderiv I 𝓘(ℝ, Fin 3 → ℝ) (direction he u) (τ p) (v 0) : Fin 3 → ℝ) = 0 := by
      rw [hdn, Manifold3.realComplexBasis_zero]
      exact map_zero _
    have hβ : halfChernForm he u (τ p) ![v 1, v 2] = (4 * Real.pi)⁻¹ * D p.2 := by
      rw [halfChernForm_apply he u (hmd _), hdn, hdn, hn, Manifold3.realComplexBasis_one,
        Manifold3.realComplexBasis_two, area_tubeSphereMap]
    have hβ0 : ∀ i, halfChernForm he u (τ p) ![v 0, v i] = 0 := fun i => by
      rw [halfChernForm_apply he u (hmd _), h0]
      exact mul_eq_zero_of_right _ ((congrArg _ (LinearMap.map_zero₂ crossProduct
        (mfderiv I 𝓘(ℝ, Fin 3 → ℝ) (direction he u) (τ p) (v i) : Fin 3 → ℝ))).trans
          (dotProduct_zero _))
    rw [hξ, wedgeOne_apply_two, hα0, hβ, hβ0, hβ0]
    simp only [ContinuousLinearMap.mul_apply', smul_eq_mul]
    ring
  rw [setIntegral_congr_fun (hS.preimage Gauge.tubeCoord.continuous.measurable) fun z _ => hval z,
    Gauge.collarBasis_addHaar, integral_const_mul,
    Gauge.measurePreserving_tubeCoord.setIntegral_preimage_emb
      Gauge.tubeCoord.toHomeomorph.measurableEmbedding (fun p => A p * D p.2)]
  have hAc : Continuous A := Complex.continuous_im.comp
    ((Complex.continuous_conj.comp hc.continuous).mul
      ((hc.continuous_fderiv (by simp)).clm_apply continuous_const))
  have hDc : Continuous D := continuous_const.mul
    ((contDiff_tubeHeight.continuous_deriv (by simp)).comp Complex.continuous_normSq)
  have hint : IntegrableOn (fun p => A p * D p.2) S (volume.prod volume) := by
    refine IntegrableOn.of_forall_sdiff_eq_zero
      (((hAc.mul (hDc.comp continuous_snd)).continuousOn.integrableOn_compact
        ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).prod
          (isCompact_closedBall (0 : ℂ) 1)))) hS fun p hp => ?_
    have h1 : 1 < ‖p.2‖ := not_le.1 fun h => hp.2 ⟨Ico_subset_Icc_self hp.1.1, by simpa using h⟩
    simp only [D]
    rw [deriv_tubeHeight_of_one_le (by rw [Complex.normSq_eq_norm_sq]; nlinarith)]
    simp
  have hfub : ∫ p in S, A p * D p.2 = ∫ w : ℂ, ∫ t in Ico 0 (2 * Real.pi), A (t, w) * D w := by
    rw [hSdef, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
      integral_prod_symm]
    rw [IntegrableOn, hSdef, ← Measure.prod_restrict, Measure.restrict_univ] at hint
    exact hint
  rw [hfub]
  have hw : ∀ w, ∫ t in Ico 0 (2 * Real.pi), A (t, w) * D w =
      2 * Real.pi * α (cycleClass ℤ (singularChainComplexB ℤ M) 1
        (singularChainComplexB.ofSimplex ℤ 1 γ)) * D w := fun w => by
    rw [integral_mul_const, ← integral_tube_winding hτ hper hγ hθ hα w,
      intervalIntegral.integral_of_le (by positivity), integral_Ico_eq_integral_Ioc]
    simp only [A]
    field_simp
  simp only [hw, D]
  rw [integral_const_mul, integral_area_tubeSphereMap]
  field_simp

/-- **A field whose class is the core of a tube.** -/
theorem exists_isTuraevClass_of_tube [CompactSpace M] (o : Manifold.Orientation I M)
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {τ : ℝ × ℂ → M} (hτ : ContMDiff 𝓘(ℝ, ℝ × ℂ) I ∞ τ)
    (hper : ∀ t w, τ (t + 2 * Real.pi, w) = τ (t, w))
    (hd : ∀ p, Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) I τ p))
    (hinj : ∀ p q, τ p = τ q → p.2 = q.2 ∧ ∃ k : ℤ, p.1 - q.1 = k * (2 * Real.pi))
    (hdet : ∀ p, (he.toBasisAt (mem_univ (τ p))).det
      (fun i => mfderiv 𝓘(ℝ, ℝ × ℂ) I τ p (Manifold3.realComplexBasis i)) < 0)
    {γ : C(stdSimplex ℝ (Fin 2), M)} (hγ : ∀ s, γ s = τ (2 * Real.pi * s.1 1, 0)) :
    ∃ u : (x : M) → TangentSpace I x, IsTuraevClass o he u
      (cycleClass ℤ (singularChainComplexB ℤ M) 1 (singularChainComplexB.ofSimplex ℤ 1 γ)) := by
  obtain ⟨n, hns, hn1, hnτ, hout⟩ := exists_contMDiff_tubeSphereMap hτ hper hd hinj
  set u : (x : M) → TangentSpace I x := fun x => ∑ i, n x i • e i x with hudef
  have hdir : ∀ x, direction he u x = n x := fun x => direction_sum_smul he (hn1 x)
  have hu : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M)) := by
    refine ContMDiff.sum_section fun i _ => ?_
    exact ((contMDiff_pi_space.1 hns) i).smul_section (contMDiff_totalSpace_of_isLocalFrameOn he i)
  have hu0 : ∀ x, u x ≠ 0 := fun x h => by
    have h1 := hdir x
    simp only [direction, h, map_zero] at h1
    have h2 := hn1 x
    rw [← h1] at h2
    simp at h2
  refine ⟨u, inferInstance, inferInstance, ho, hu, hu0, fun θ α hθ hα => ?_⟩
  exact degree_eq_of_tube o he ho hτ hper hinj hdet hγ hu hu0 (fun p => (hdir _).trans (hnτ p))
    (fun x hx => by rw [funext hdir]; exact hout x hx) hθ hα

end SeibergWitten
