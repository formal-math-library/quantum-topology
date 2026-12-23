/-
The Thom form and the angular form on pairs of nearby points of a closed manifold.
-/
import Canon.Lemmas.Manifold.AngularForm.Normalisation
import Canon.Lemmas.Manifold.Integral.Frame
import Canon.Lemmas.Manifold.Integral.Positive
import Canon.Lemmas.Manifold.Propagator.FormsOn

/-!
# Angular forms on pairs of nearby points

An immersed manifold without boundary pulls the forms on `M × ℝᴷ` back to pairs of points along
`(y, z) ↦ (y, e z - e y)`.  For nearby distinct points the difference is not normal at the first
point, and the two tangent spaces, projected onto each other, are oriented alike.  So for a
non-negative bump the Thom form is non-negative on the second point, and its integral over the
second point is not zero.

## Main definitions

* `QuantisationTheory.BVBFV.RegularPrimitive.basedDifference`: the map `(y, z) ↦ (y, e z - e y)`.

## Main results

* `QuantisationTheory.BVBFV.RegularPrimitive.exists_radius`: how near the points have to be.
* `QuantisationTheory.BVBFV.RegularPrimitive.integral_slice_thom_ne_zero`: the integral.

This file contains lemmas and auxiliary definitions only.
-/

open Module Set Filter Function MeasureTheory
open AngularForm (Data derivAt leftInv toCentre stdBasis)
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.RegularPrimitive

variable {m K : ℕ} {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) N]

/-- The map `(y, z) ↦ (y, e z - e y)`. -/
def basedDifference (e : N → EuclideanSpace ℝ (Fin K)) (q : N × N) :
    N × EuclideanSpace ℝ (Fin K) :=
  (q.1, e q.2 - e q.1)

variable [IsManifold (𝓡 (m + 1)) ∞ N] (A : Data (𝓡 (m + 1)) N K)

/-- It is smooth. -/
theorem contMDiff_basedDifference :
    ContMDiff ((𝓡 (m + 1)).prod (𝓡 (m + 1)))
      ((𝓡 (m + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin K))) ∞ (basedDifference A.e) :=
  contMDiff_fst.prodMk ((A.contMDiff_e.comp contMDiff_snd).sub (A.contMDiff_e.comp contMDiff_fst))

/-- Near the diagonal the difference of distinct points is not normal at the first one. -/
theorem eventually_proj_difference_ne_zero (c : N) :
    ∀ᶠ q in 𝓝 (c, c), q.1 ≠ q.2 → A.proj q.1 (A.e q.2 - A.e q.1) ≠ 0 := by
  set φ := extChartAt (𝓡 (m + 1)) c with hφ
  have ha : φ c ∈ φ.target := mem_extChartAt_target c
  have hTo : IsOpen φ.target := isOpen_extChartAt_target c
  set G : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin K) := A.e ∘ φ.symm with hG
  have hGc : ContDiffAt ℝ ∞ G (φ c) :=
    (Data.contDiffOn_comp_symm A.contMDiff_e c).contDiffAt (hTo.mem_nhds ha)
  set L := fderiv ℝ G (φ c) with hL
  have hLin : L = A.derivIn c (φ c) := (fderivWithin_of_isOpen hTo ha).symm
  have hLi : Injective L := hLin ▸ AngularForm.injective_of_mem_immersive
    (A.derivIn_mem_immersive ha)
  obtain ⟨κ, hκ0, hκ⟩ := LinearMap.exists_antilipschitzWith L.toLinearMap
    (LinearMap.ker_eq_bot.2 hLi)
  have hPL : ∀ v, A.proj c (L v) = L v := fun v => by
    have h := AngularForm.rangeProj_apply_self (A.derivIn_mem_immersive ha) v
    rwa [A.rangeProj_derivIn ha, φ.left_inv (mem_extChartAt_source c), ← hLin] at h
  set η : ℝ := 1 / (4 * κ) with hη
  have hη0 : 0 < η := by positivity
  have h1 : ∀ᶠ p : EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1)) in
      𝓝 (φ c, φ c), ‖G p.1 - G p.2 - L (p.1 - p.2)‖ ≤ η * ‖p.1 - p.2‖ :=
    ((hGc.hasStrictFDerivAt (by simp)).isLittleO.def hη0)
  have hmap : Tendsto (fun q : N × N => (φ q.2, φ q.1)) (𝓝 (c, c)) (𝓝 (φ c, φ c)) :=
    ((continuousAt_extChartAt c).comp (f := Prod.snd) (x := (c, c)) continuousAt_snd).prodMk
      ((continuousAt_extChartAt c).comp (f := Prod.fst) (x := (c, c)) continuousAt_fst)
  have hP : ∀ᶠ q : N × N in 𝓝 (c, c), ‖A.proj q.1 - A.proj c‖ * ‖L‖ ≤ η := by
    have hc : ContinuousAt (fun q : N × N => ‖A.proj q.1 - A.proj c‖ * ‖L‖) (c, c) :=
      (((A.contMDiff_proj.continuous.comp continuous_fst).sub continuous_const).norm.mul
        continuous_const).continuousAt
    refine (hc.tendsto.eventually (Iio_mem_nhds ?_)).mono fun q hq => le_of_lt hq
    simpa using hη0
  have hsrc : ∀ᶠ q : N × N in 𝓝 (c, c), q.1 ∈ φ.source ∧ q.2 ∈ φ.source :=
    ((continuous_fst.tendsto (c, c)).eventually
      (extChartAt_source_mem_nhds (I := 𝓡 (m + 1)) c)).and
      ((continuous_snd.tendsto (c, c)).eventually (extChartAt_source_mem_nhds (I := 𝓡 (m + 1)) c))
  filter_upwards [hmap.eventually h1, hP, hsrc] with q hd hPq hs hne h0
  set v := φ q.2 - φ q.1 with hv
  simp only [hG, comp_apply, φ.left_inv hs.1, φ.left_inv hs.2] at hd
  have hbound : ‖L v‖ ≤ 2 * η * ‖v‖ := by
    have hsplit : L v = -A.proj q.1 (A.e q.2 - A.e q.1 - L v) -
        (A.proj q.1 - A.proj c) (L v) := by
      have h1 : A.proj q.1 (A.e q.2 - A.e q.1 - L v) = -A.proj q.1 (L v) := by
        rw [(A.proj q.1).map_sub, h0, zero_sub]
      rw [h1, _root_.sub_apply, hPL]
      abel
    calc ‖L v‖ = ‖-A.proj q.1 (A.e q.2 - A.e q.1 - L v) -
          (A.proj q.1 - A.proj c) (L v)‖ := congrArg norm hsplit
      _ ≤ η * ‖v‖ + ‖A.proj q.1 - A.proj c‖ * (‖L‖ * ‖v‖) := by
          refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_neg]
            exact (A.norm_proj_le _ _).trans hd
          · exact ((A.proj q.1 - A.proj c).le_opNorm _).trans
              (mul_le_mul_of_nonneg_left (L.le_opNorm _) (norm_nonneg _))
      _ ≤ 2 * η * ‖v‖ := by nlinarith [norm_nonneg v]
  have hlow : ‖v‖ ≤ κ * ‖L v‖ := by
    have h := hκ.le_mul_dist v 0
    simpa using h
  have hκ' : (0 : ℝ) < κ := by exact_mod_cast hκ0
  have hv0 : ‖v‖ = 0 := by
    have hmul : (κ : ℝ) * ‖L v‖ ≤ κ * (2 * η * ‖v‖) :=
      mul_le_mul_of_nonneg_left hbound hκ'.le
    have hκη : (κ : ℝ) * η = 1 / 4 := by
      rw [hη]
      field_simp
    nlinarith [norm_nonneg v]
  refine hne (φ.injOn hs.1 hs.2 (sub_eq_zero.1 (norm_eq_zero.1 hv0)).symm)

/-- The sign of a chart is a sign. -/
theorem chartSign_mul_chartSign (y : N) : A.chartSign y * A.chartSign y = 1 := by
  classical
  unfold Data.chartSign Manifold.frameSign
  split_ifs <;> norm_num

/-- Near the diagonal the two tangent spaces are oriented alike. -/
theorem eventually_chartSign_mul_det_pos (c : N) :
    ∀ᶠ q in 𝓝 (c, c), 0 < A.chartSign q.1 * A.chartSign q.2 *
      LinearMap.det ((leftInv (derivAt (𝓡 (m + 1)) A.e q.1)).comp
        (derivAt (𝓡 (m + 1)) A.e q.2)).toLinearMap := by
  set φ := extChartAt (𝓡 (m + 1)) c with hφ
  have ha : φ c ∈ φ.target := mem_extChartAt_target c
  have hTo : IsOpen φ.target := isOpen_extChartAt_target c
  have hdet : ∀ᶠ p : EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1)) in
      𝓝 (φ c, φ c), 0 < ContinuousLinearMap.det
        ((leftInv (A.derivIn c p.1)).comp (A.derivIn c p.2)) := by
    have hd : ContinuousAt (A.derivIn c) (φ c) :=
      (A.contDiffOn_derivIn c).continuousOn.continuousAt (hTo.mem_nhds ha)
    have hi : ContinuousAt leftInv (A.derivIn c (φ c)) :=
      AngularForm.contDiffOn_leftInv.continuousOn.continuousAt
        (AngularForm.isOpen_immersive.mem_nhds (A.derivIn_mem_immersive ha))
    have hc : ContinuousAt (fun p : EuclideanSpace ℝ (Fin (m + 1)) ×
        EuclideanSpace ℝ (Fin (m + 1)) => ContinuousLinearMap.det
          ((leftInv (A.derivIn c p.1)).comp (A.derivIn c p.2))) (φ c, φ c) :=
      ContinuousLinearMap.continuous_det.continuousAt.comp
        ((hi.comp_of_eq (hd.comp (f := Prod.fst) (x := (φ c, φ c)) continuousAt_fst) rfl).clm_comp
          (hd.comp (f := Prod.snd) (x := (φ c, φ c)) continuousAt_snd))
    refine hc.tendsto.eventually (Ioi_mem_nhds ?_)
    rw [AngularForm.leftInv_comp_self (A.derivIn_mem_immersive ha)]
    simp [ContinuousLinearMap.det]
  have hmap : Tendsto (fun q : N × N => (φ q.1, φ q.2)) (𝓝 (c, c)) (𝓝 (φ c, φ c)) :=
    ((continuousAt_extChartAt c).comp (f := Prod.fst) (x := (c, c)) continuousAt_fst).prodMk
      ((continuousAt_extChartAt c).comp (f := Prod.snd) (x := (c, c)) continuousAt_snd)
  have hsign : ∀ᶠ z in 𝓝 (φ c), A.signIn c z = A.signIn c (φ c) := by
    have h := A.signIn_eventuallyEq ha
    rwa [hTo.nhdsWithin_eq ha] at h
  have hsrc : ∀ᶠ q : N × N in 𝓝 (c, c), q.1 ∈ φ.source ∧ q.2 ∈ φ.source :=
    ((continuous_fst.tendsto (c, c)).eventually
      (extChartAt_source_mem_nhds (I := 𝓡 (m + 1)) c)).and
      ((continuous_snd.tendsto (c, c)).eventually (extChartAt_source_mem_nhds (I := 𝓡 (m + 1)) c))
  filter_upwards [hmap.eventually (hsign.prod_nhds hsign), hmap.eventually hdet, hsrc]
    with q hσ hpos hs
  have h1 : φ q.1 ∈ φ.target := φ.map_source hs.1
  have h2 : φ q.2 ∈ φ.target := φ.map_source hs.2
  obtain ⟨T₁, hT₁⟩ := Data.exists_equiv_toCentre (I := 𝓡 (m + 1)) hs.1
  obtain ⟨T₂, hT₂⟩ := Data.exists_equiv_toCentre (I := 𝓡 (m + 1)) hs.2
  set t₁ := LinearMap.det (toCentre (𝓡 (m + 1)) c q.1).toLinearMap with ht₁
  set t₂ := LinearMap.det (toCentre (𝓡 (m + 1)) c q.2).toLinearMap with ht₂
  have ht₁0 : t₁ ≠ 0 := by
    rw [ht₁, ← hT₁]
    exact (LinearEquiv.isUnit_det' T₁.toLinearEquiv).ne_zero
  have ht₂0 : t₂ ≠ 0 := by
    rw [ht₂, ← hT₂]
    exact (LinearEquiv.isUnit_det' T₂.toLinearEquiv).ne_zero
  set L := (leftInv (derivAt (𝓡 (m + 1)) A.e q.1)).comp (derivAt (𝓡 (m + 1)) A.e q.2) with hL
  set κ := ContinuousLinearMap.det ((leftInv (A.derivIn c (φ q.1))).comp (A.derivIn c (φ q.2)))
    with hκ
  have hcomp : L.comp (toCentre (𝓡 (m + 1)) c q.2) = (toCentre (𝓡 (m + 1)) c q.1).comp
      ((leftInv (A.derivIn c (φ q.1))).comp (A.derivIn c (φ q.2))) := by
    rw [A.derivIn_eq h1, A.derivIn_eq h2, φ.left_inv hs.1, φ.left_inv hs.2, ← hT₁,
      AngularForm.leftInv_comp (A.derivAt_mem_immersive q.1) T₁, hL]
    ext v : 1
    simp
  have hdd : LinearMap.det L.toLinearMap * t₂ = t₁ * κ := by
    rw [ht₁, ht₂, hκ, ← LinearMap.det_comp, ← LinearMap.det_comp]
    exact congrArg LinearMap.det (congrArg ContinuousLinearMap.toLinearMap hcomp)
  have hs1 : A.signIn c (φ q.1) = A.chartSign q.1 * (|t₁| / t₁) := by
    rw [Data.signIn, φ.left_inv hs.1]
  have hs2 : A.signIn c (φ q.2) = A.chartSign q.2 * (|t₂| / t₂) := by
    rw [Data.signIn, φ.left_inv hs.2]
  have hsq : A.signIn c (φ q.1) * A.signIn c (φ q.2) = 1 := by
    rw [hσ.1, hσ.2, Data.signIn_self, chartSign_mul_chartSign]
  have key : A.chartSign q.1 * A.chartSign q.2 * LinearMap.det L.toLinearMap =
      κ * (|t₁| / |t₂|) := by
    calc A.chartSign q.1 * A.chartSign q.2 * LinearMap.det L.toLinearMap
        = A.chartSign q.1 * A.chartSign q.2 * (t₁ * κ / t₂) := by
          rw [← hdd, mul_div_assoc, div_self ht₂0, mul_one]
      _ = A.signIn c (φ q.1) * A.signIn c (φ q.2) * (κ * (|t₁| / |t₂|)) := by
          have e₁ : |t₁| / t₁ * |t₁| = t₁ := by
            rw [div_mul_eq_mul_div, abs_mul_abs_self, mul_div_assoc, div_self ht₁0, mul_one]
          have e₂ : |t₂| / t₂ / |t₂| = t₂⁻¹ := by
            rw [div_div, div_mul_cancel_right₀ (abs_ne_zero.2 ht₂0)]
          calc A.chartSign q.1 * A.chartSign q.2 * (t₁ * κ / t₂)
              = A.chartSign q.1 * A.chartSign q.2 * κ * (|t₁| / t₁ * |t₁|) *
                  (|t₂| / t₂ / |t₂|) := by
                rw [e₁, e₂]
                ring
            _ = _ := by
                rw [hs1, hs2]
                ring
      _ = κ * (|t₁| / |t₂|) := by rw [hsq, one_mul]
  rw [key]
  exact mul_pos hpos (div_pos (abs_pos.2 ht₁0) (abs_pos.2 ht₂0))

/-- Near enough points have both properties. -/
theorem exists_radius [CompactSpace N] (he : Injective A.e) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q : N × N, ‖A.e q.2 - A.e q.1‖ ≤ δ →
      (q.1 ≠ q.2 → A.proj q.1 (A.e q.2 - A.e q.1) ≠ 0) ∧
        0 < A.chartSign q.1 * A.chartSign q.2 *
          LinearMap.det ((leftInv (derivAt (𝓡 (m + 1)) A.e q.1)).comp
            (derivAt (𝓡 (m + 1)) A.e q.2)).toLinearMap := by
  have hev : ∀ c : N, ∀ᶠ q in 𝓝 (c, c),
      (q.1 ≠ q.2 → A.proj q.1 (A.e q.2 - A.e q.1) ≠ 0) ∧
        0 < A.chartSign q.1 * A.chartSign q.2 *
          LinearMap.det ((leftInv (derivAt (𝓡 (m + 1)) A.e q.1)).comp
            (derivAt (𝓡 (m + 1)) A.e q.2)).toLinearMap := fun c =>
    (eventually_proj_difference_ne_zero A c).and (eventually_chartSign_mul_det_pos A c)
  choose V hV hVo hcV using fun c => eventually_nhds_iff.1 (hev c)
  have hcont : Continuous fun q : N × N => ‖A.e q.2 - A.e q.1‖ :=
    ((A.contMDiff_e.continuous.comp continuous_snd).sub
      (A.contMDiff_e.continuous.comp continuous_fst)).norm
  have hpos : ∀ q ∈ (⋃ c, V c)ᶜ, (0 : ℝ) < ‖A.e q.2 - A.e q.1‖ := fun q hq => by
    refine norm_pos_iff.2 (sub_ne_zero.2 fun h => hq (mem_iUnion.2 ⟨q.1, ?_⟩))
    rw [show q = (q.1, q.1) from Prod.ext rfl (he h)]
    exact hcV q.1
  obtain ⟨δ, hδ, hle⟩ := ((isOpen_iUnion hVo).isClosed_compl.isCompact).exists_forall_le'
    hcont.continuousOn hpos
  refine ⟨δ / 2, half_pos hδ, fun q hq => ?_⟩
  obtain ⟨c, hc⟩ := mem_iUnion.1 (not_not.1 fun h => by
    have := hle q h
    linarith)
  exact hV c q hc

/-- On motions of the vector only the value of the Thom form is the weight times a determinant. -/
theorem thomValue_vertical_apply {d : ℕ} {g : EuclideanSpace ℝ (Fin K) → ℝ} {ε : ℝ}
    (hg : ContDiff ℝ ∞ g) (hε : ∀ x, g x ≠ 0 → ‖x‖ ≤ ε) {δ : AngularForm.Jet d K}
    (hδ : δ.1 ∈ AngularForm.immersive) (u : EuclideanSpace ℝ (Fin K))
    (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin K))
    (v : Fin d → EuclideanSpace ℝ (Fin d)) :
    AngularForm.thomValue g δ u (fun i => ((0 : EuclideanSpace ℝ (Fin d)), T (v i))) =
      (∫ x, AngularForm.weight g δ u x) *
        (LinearMap.det ((leftInv δ.1).comp T).toLinearMap * (stdBasis d).det v) := by
  rw [AngularForm.thomValue, AngularForm.apply_integral
    (AngularForm.integrable_integrand hg hε hδ u), ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show AngularForm.weight g δ u x * AngularForm.detForm (stdBasis d)
    (fun i => AngularForm.slot δ x (0, T (v i))) = _
  rw [show (fun i => AngularForm.slot δ x (0, T (v i))) =
    fun i => ((leftInv δ.1).comp T) (v i) from funext fun i => by simp [AngularForm.slot],
    AngularForm.det_comp_stdBasis, AngularForm.detForm_apply]

/-- The value of the Thom form pulled back to pairs, on motions of the second point. -/
theorem pullback_thom_inr (y z : N) (v : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1))) :
    (Manifold.pullback ((𝓡 (m + 1)).prod (𝓡 (m + 1)))
        ((𝓡 (m + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin K))) (basedDifference A.e) A.thom (y, z))
        (fun i => ((0 : EuclideanSpace ℝ (Fin (m + 1))), v i)) =
      A.chartSign y * ((∫ x, AngularForm.weight A.g (A.jet y) (A.e z - A.e y) x) *
        (LinearMap.det ((leftInv (derivAt (𝓡 (m + 1)) A.e y)).comp
          (derivAt (𝓡 (m + 1)) A.e z)).toLinearMap * (stdBasis (m + 1)).det v)) := by
  have hd := hasMFDerivAt_fst (I := 𝓡 (m + 1)) (I' := 𝓡 (m + 1)) (y, z)
  have hz := (A.contMDiff_e.mdifferentiableAt (x := z) (by simp)).hasMFDerivAt
  have hy := (A.contMDiff_e.mdifferentiableAt (x := y) (by simp)).hasMFDerivAt
  have h : HasMFDerivAt ((𝓡 (m + 1)).prod (𝓡 (m + 1)))
      ((𝓡 (m + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin K))) (basedDifference A.e) (y, z) _ :=
    hd.prodMk ((hz.comp (y, z) (hasMFDerivAt_snd (I := 𝓡 (m + 1)) (I' := 𝓡 (m + 1)) (y, z))).sub
      (hy.comp (y, z) hd))
  refine (Manifold.pullback_apply _ _ _ _).trans ?_
  have hval : ∀ u : EuclideanSpace ℝ (Fin (m + 1)),
      mfderiv ((𝓡 (m + 1)).prod (𝓡 (m + 1))) ((𝓡 (m + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin K)))
          (basedDifference A.e) (y, z) ((0 : EuclideanSpace ℝ (Fin (m + 1))), u) =
        ((0 : EuclideanSpace ℝ (Fin (m + 1))), derivAt (𝓡 (m + 1)) A.e z u) := fun u => by
    rw [h.mfderiv]
    exact Prod.ext rfl ((congrArg₂ (· - ·) rfl (derivAt (𝓡 (m + 1)) A.e y).map_zero).trans
      (sub_zero _))
  refine (congrArg (A.thom (y, A.e z - A.e y)) (funext fun i => hval (v i))).trans ?_
  exact congrArg (A.chartSign y * ·) (thomValue_vertical_apply A.contDiff_g A.support_g
    (δ := A.jet y) (A.derivAt_mem_immersive y) (A.e z - A.e y) (derivAt (𝓡 (m + 1)) A.e z) v)

/-- On a positive basis the sign of the chart times the determinant is not negative. -/
theorem chartSign_mul_det_nonneg (z : N)
    (v : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))))) ℝ
      (EuclideanSpace ℝ (Fin (m + 1)))) (hv : v.orientation = A.orient z) :
    0 ≤ A.chartSign z * (stdBasis (m + 1)).det
      (fun i => v (Fin.cast finrank_euclideanSpace_fin.symm i)) := by
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))))) ℝ
      (EuclideanSpace ℝ (Fin (m + 1))) :=
    (stdBasis (m + 1)).reindex (finCongr finrank_euclideanSpace_fin.symm)
  have hb : (fun i => (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ) :
      EuclideanSpace ℝ (Fin (m + 1)))) = ⇑b := by
    funext i
    simp [b]
  set T := b.constr ℝ ⇑v with hT
  have hdetb : (stdBasis (m + 1)).det
      (fun i => v (Fin.cast finrank_euclideanSpace_fin.symm i)) = LinearMap.det T := by
    have h := Basis.det_comp (stdBasis (m + 1)) T (stdBasis (m + 1))
    rw [Basis.det_self, mul_one] at h
    rw [← h]
    congr 1
    funext i
    have hbi : stdBasis (m + 1) i = b (Fin.cast finrank_euclideanSpace_fin.symm i) := by
      simp [b]
    rw [comp_apply, hbi, hT, Basis.constr_basis]
  have hTv : ⇑T ∘ ⇑b = ⇑v := funext fun i => by simp [hT]
  have hdet : LinearMap.det T ≠ 0 := by
    have h : LinearMap.det ((b.equiv v (Equiv.refl _) : EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin (m + 1)))) ≠ 0 := (LinearEquiv.isUnit_det' _).ne_zero
    rwa [show ((b.equiv v (Equiv.refl _) : EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin (m + 1)))) = T from b.ext fun i => by simp [hT]] at h
  have h1 := Manifold.frameSign_comp_basis (A.orient z) b T hdet
  rw [hTv, Manifold.frameSign_basis_of_eq hv] at h1
  rw [hdetb, Data.chartSign, hb]
  have h2 : Manifold.frameSign (A.orient z) ⇑b * LinearMap.det T = |LinearMap.det T| := by
    calc Manifold.frameSign (A.orient z) ⇑b * LinearMap.det T
        = (SignType.sign (LinearMap.det T) * Manifold.frameSign (A.orient z) ⇑b) *
            |LinearMap.det T| := by
          conv_lhs => rw [← sign_mul_abs (LinearMap.det T)]
          ring
      _ = |LinearMap.det T| := by rw [← h1, one_mul]
  exact (abs_nonneg _).trans_eq h2.symm

/-- **The integral over the second point** of a form on pairs which is everywhere zero or the
Thom form of a non-negative bump, the latter on the diagonal and only at near enough points, is
not zero. -/
theorem integral_slice_thom_ne_zero [T2Space N] [CompactSpace N] (hs : A.s = 0)
    (hg : ∀ x, 0 ≤ A.g x) (hg0 : A.g 0 ≠ 0)
    {D : (q : N × N) → TangentSpace ((𝓡 (m + 1)).prod (𝓡 (m + 1))) q [⋀^Fin (m + 1)]→L[ℝ] ℝ}
    (hD : Manifold.IsSmoothForm ((𝓡 (m + 1)).prod (𝓡 (m + 1))) D)
    (hor : ∀ q, D q = 0 ∨ (D q = Manifold.pullback ((𝓡 (m + 1)).prod (𝓡 (m + 1)))
        ((𝓡 (m + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin K))) (basedDifference A.e) A.thom q ∧
      0 < A.chartSign q.1 * A.chartSign q.2 *
        LinearMap.det ((leftInv (derivAt (𝓡 (m + 1)) A.e q.1)).comp
          (derivAt (𝓡 (m + 1)) A.e q.2)).toLinearMap))
    (hdiag : ∀ y, D (y, y) = Manifold.pullback ((𝓡 (m + 1)).prod (𝓡 (m + 1)))
        ((𝓡 (m + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin K))) (basedDifference A.e) A.thom (y, y))
    (y : N) :
    Manifold.integral (𝓡 (m + 1)) A.orientation (fun z =>
      (D (y, z)).compContinuousLinearMap
        (show EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ]
            TangentSpace ((𝓡 (m + 1)).prod (𝓡 (m + 1))) (y, z) from
          ContinuousLinearMap.inr ℝ _ _)) ≠ 0 := by
  set α : (z : N) → TangentSpace (𝓡 (m + 1)) z [⋀^Fin (m + 1)]→L[ℝ] ℝ := fun z =>
    (D (y, z)).compContinuousLinearMap
      (show EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ]
          TangentSpace ((𝓡 (m + 1)).prod (𝓡 (m + 1))) (y, z) from
        ContinuousLinearMap.inr ℝ _ _) with hα
  have hαs : α = Manifold.pullback (𝓡 (m + 1)) ((𝓡 (m + 1)).prod (𝓡 (m + 1)))
      (fun z => (y, z)) D := funext fun z => ContinuousAlternatingMap.ext fun w => by
    have h := (hasMFDerivAt_const (I := 𝓡 (m + 1)) (I' := 𝓡 (m + 1)) y z).prodMk
      (hasMFDerivAt_id (I := 𝓡 (m + 1)) z)
    refine Eq.trans ?_ (Manifold.pullback_apply _ _ _ _).symm
    rw [show mfderiv (𝓡 (m + 1)) ((𝓡 (m + 1)).prod (𝓡 (m + 1))) (fun z : N => (y, z)) z = _ from
      h.mfderiv]
    rfl
  have hW : ∀ u x, 0 ≤ AngularForm.weight A.g (A.jet y) u x := fun u x =>
    mul_nonneg (ContDiffBump.nonneg_normed _ _) (hg _)
  have hnn : ∀ (z : N) (v : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))))) ℝ
      (TangentSpace (𝓡 (m + 1)) z)), v.orientation = A.orientation.toFun z →
      0 ≤ α z (fun i => v (Fin.cast finrank_euclideanSpace_fin.symm i)) := fun z v hv => by
    show 0 ≤ D (y, z) (fun i => ((0 : EuclideanSpace ℝ (Fin (m + 1))),
      (v (Fin.cast finrank_euclideanSpace_fin.symm i) : EuclideanSpace ℝ (Fin (m + 1)))))
    set u : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) := fun i =>
      v (Fin.cast finrank_euclideanSpace_fin.symm i)
    rcases hor (y, z) with h | ⟨h, hpos⟩
    · refine le_of_eq (Eq.symm ?_)
      rw [h]
      rfl
    refine le_of_le_of_eq ?_ (Eq.symm (Eq.trans ?_ (pullback_thom_inr A y z u)))
    swap
    · rw [h]
    set d := LinearMap.det ((leftInv (derivAt (𝓡 (m + 1)) A.e y)).comp
      (derivAt (𝓡 (m + 1)) A.e z)).toLinearMap with hd
    set w := (stdBasis (m + 1)).det
      (fun i => (v (Fin.cast finrank_euclideanSpace_fin.symm i) :
        EuclideanSpace ℝ (Fin (m + 1)))) with hw
    have hvw : 0 ≤ A.chartSign z * w := chartSign_mul_det_nonneg A z v hv
    have hI : 0 ≤ ∫ x, AngularForm.weight A.g (A.jet y) (A.e z - A.e y) x :=
      integral_nonneg fun x => hW _ x
    calc (0 : ℝ) ≤ (A.chartSign y * A.chartSign z * d) * ((A.chartSign z * w) *
          ∫ x, AngularForm.weight A.g (A.jet y) (A.e z - A.e y) x) :=
        mul_nonneg hpos.le (mul_nonneg hvw hI)
      _ = _ := by linear_combination (A.chartSign y * d * w *
          ∫ x, AngularForm.weight A.g (A.jet y) (A.e z - A.e y) x) * chartSign_mul_chartSign A z
  intro h0
  have hzero := Manifold.eq_zero_of_integral_eq_zero A.orientation (α := α)
    ((finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m + 1)).symm ▸ m.succ_pos)
    finrank_euclideanSpace_fin.symm hnn
    (hαs ▸ (hD.pullback (contMDiff_const.prodMk contMDiff_id)).continuousInCharts) h0
  have h1 : D (y, y) (fun i => ((0 : EuclideanSpace ℝ (Fin (m + 1))), stdBasis (m + 1) i)) = 0 :=
    congrArg (fun a : EuclideanSpace ℝ (Fin (m + 1)) [⋀^Fin (m + 1)]→L[ℝ] ℝ =>
      a (fun i => stdBasis (m + 1) i)) (congrFun hzero y)
  replace h1 := (pullback_thom_inr A y y (fun i => stdBasis (m + 1) i)).symm.trans
    ((congrArg (fun a => a (fun i => ((0 : EuclideanSpace ℝ (Fin (m + 1))),
      stdBasis (m + 1) i))) (hdiag y)).symm.trans h1)
  rw [sub_self, AngularForm.leftInv_comp_self (A.derivAt_mem_immersive y), Basis.det_self] at h1
  have hint : 0 < ∫ x, AngularForm.weight A.g (A.jet y) 0 x := by
    have hc : Continuous fun x => AngularForm.weight A.g (A.jet y) 0 x := by
      have h1 := AngularForm.contDiff_fibreBump (d := m + 1)
      have h2 : Continuous A.g := A.contDiff_g.continuous
      unfold AngularForm.weight AngularForm.normalPart
      fun_prop
    refine hc.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.intro (isCompact_closedBall 0
        (2 * ‖(A.jet y).1‖ + A.ε + ‖(0 : EuclideanSpace ℝ (Fin K)) - (A.jet y).2.2.1‖))
        fun x hx => by_contra fun hne => hx (mem_closedBall_zero_iff.2
          (AngularForm.norm_le_of_weight_ne_zero A.support_g hne))) (hW 0) (x := 0) ?_
    have hfb : AngularForm.fibreBump (m + 1) 0 ≠ 0 :=
      (ContDiffBump.support_normed_eq _ (μ := volume)).symm.subset
        (Metric.mem_ball_self (by norm_num))
    simpa [AngularForm.weight, AngularForm.normalPart, Data.jet, hs] using mul_ne_zero hfb hg0
  have hcs : A.chartSign y ≠ 0 := left_ne_zero_of_mul_eq_one (chartSign_mul_chartSign A y)
  refine mul_ne_zero hcs (mul_ne_zero hint.ne' ?_) h1
  simp

end QuantisationTheory.BVBFV.RegularPrimitive
