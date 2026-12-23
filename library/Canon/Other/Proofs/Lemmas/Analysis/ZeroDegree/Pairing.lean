import Canon.Other.Proofs.Lemmas.Manifold.CompactCutoff
import Canon.Other.Proofs.Lemmas.Topology.JacobianIntegral
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The pairing of a Jacobian with test functions

For a map `F` of `ι → ℝ` and a compact set `K` the pairing `η ↦ ∫_K det DF · η ∘ F` kills the
derivatives of the test functions supported away from the image of the boundary of `K`, so it does
not change when these are translated, and on those supported in a ball it is a multiple of the
integral. Near a regular value the multiple is the count of the preimages with signs.

## Main results

* `Canon.jacobianPairing_mul_integral`
* `Canon.exists_jacobianPairing_eq_signedCount`
-/

noncomputable section

open MeasureTheory Set Filter Function Topology Metric
open scoped ContDiff

namespace Canon

variable {ι : Type*} [Fintype ι]

/-- The pairing of a test function with the Jacobian of `F` over `K`. -/
def jacobianPairing (F : (ι → ℝ) → ι → ℝ) (K : Set (ι → ℝ)) (η : (ι → ℝ) → ℝ) : ℝ :=
  ∫ x in K, (fderiv ℝ F x).det * η (F x)

/-- The number of the solutions of `F x = y` in `K`, each counted with the sign of the Jacobian. -/
def signedCount (F : (ι → ℝ) → ι → ℝ) (K : Set (ι → ℝ)) (y : ι → ℝ) : ℤ :=
  ∑ᶠ x ∈ K ∩ F ⁻¹' {y}, (SignType.sign (fderiv ℝ F x).det : ℤ)

variable {F : (ι → ℝ) → ι → ℝ} {U K : Set (ι → ℝ)} {η : (ι → ℝ) → ℝ}

theorem continuousOn_det_fderiv (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) :
    ContinuousOn (fun x => (fderiv ℝ F x).det) U :=
  ContinuousLinearMap.continuous_det.comp_continuousOn
    (hF.continuousOn_fderiv_of_isOpen hU (by simp))

/-- The pairing kills the derivatives of the test functions supported away from the image of the
boundary. -/
theorem jacobianPairing_fderiv [DecidableEq ι] (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hη : ContDiff ℝ ∞ η)
    (hb : ∀ x ∈ K, F x ∈ tsupport η → x ∈ interior K) (i : ι) :
    jacobianPairing F K (fun y => fderiv ℝ η y (Pi.single i 1)) = 0 := by
  have hn : (2 : WithTop ℕ∞) ≠ 0 := by simp
  have hK' : IsCompact (K ∩ F ⁻¹' tsupport η) := hK.of_isClosed_subset
    ((hF.continuousOn.mono hKU).preimage_isClosed_of_isClosed hK.isClosed (isClosed_tsupport η))
    inter_subset_left
  obtain ⟨θ, N, hθ, hN, hKN, hθ1, hθK, -⟩ := exists_cutoff_of_isCompact (E := ι → ℝ) hK'
    isOpen_interior fun x hx => hb x hx.1 hx.2
  have hθ' : ContDiff ℝ ∞ θ := hθ.contDiff
  set Ψ : (ι → ℝ) → ι → ℝ := fun y => update y i (η y) with hΨ
  have hΨc : ContDiff ℝ ∞ Ψ := contDiff_pi.2 fun j => by
    rcases eq_or_ne j i with rfl | hj
    · simpa [hΨ] using hη
    · simpa [hΨ, hj] using contDiff_apply ℝ ℝ j
  set G : (ι → ℝ) → ι → ℝ := fun x => θ x • Ψ (F x) with hG
  have hθU : tsupport θ ⊆ U := hθK.trans (interior_subset.trans hKU)
  have hGc : ContDiff ℝ 2 G := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ U
    · exact (hθ'.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)).smul
        ((hΨc.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt.comp x
          (hF.contDiffAt (hU.mem_nhds hx)))
    · refine (contDiffAt_const (c := (0 : ι → ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport θ).isOpen_compl.mem_nhds fun h => hx (hθU h)] with y hy
      simp [G, image_eq_zero_of_notMem_tsupport hy]
  have hθc : HasCompactSupport θ :=
    hK.of_isClosed_subset (isClosed_tsupport θ) (hθK.trans interior_subset)
  have hzero : ∫ x, (fderiv ℝ G x).det = 0 := by
    simp only [det_fderiv_eq_det_gradientMatrix (hGc.differentiable hn _)]
    exact integral_det_gradientMatrix_eq_zero (fun j => contDiff_pi.1 hGc j) i
      (hθc.smul_right.comp_left (g := fun v : ι → ℝ => v i) rfl)
  rw [← hzero, jacobianPairing,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (f := fun x => (fderiv ℝ G x).det)]
  swap
  · intro x hx
    have hG0 : fderiv ℝ G x = 0 := by
      refine HasFDerivAt.fderiv ((hasFDerivAt_const (0 : ι → ℝ) x).congr_of_eventuallyEq ?_)
      filter_upwards [(isClosed_tsupport θ).isOpen_compl.mem_nhds
        fun h => hx (interior_subset (hθK h))] with y hy
      simp [G, image_eq_zero_of_notMem_tsupport hy]
    have : Nonempty ι := ⟨i⟩
    simp [hG0, ContinuousLinearMap.det]
  refine setIntegral_congr_fun hK.measurableSet fun x hx => ?_
  have hFd : DifferentiableAt ℝ F x :=
    (hF.differentiableOn hn).differentiableAt (hU.mem_nhds (hKU hx))
  by_cases hxη : F x ∈ tsupport η
  · -- near the support the cutoff is one
    have hev : G =ᶠ[𝓝 x] fun z => Ψ (F z) := by
      filter_upwards [hN.mem_nhds (hKN ⟨hx, hxη⟩)] with z hz
      simp [G, hθ1 z hz]
    have hd : fderiv ℝ G x = (fderiv ℝ Ψ (F x)).comp (fderiv ℝ F x) := by
      rw [hev.fderiv_eq]
      exact fderiv_comp x (hΨc.differentiable (by simp) _) hFd
    rw [hd, mul_comm, show ((fderiv ℝ Ψ (F x)).comp (fderiv ℝ F x)).det =
      (fderiv ℝ Ψ (F x)).det * (fderiv ℝ F x).det from LinearMap.det_comp _ _]
    congr 1
    set π : ι → (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ)
    have hder : HasFDerivAt Ψ (ContinuousLinearMap.pi fun j =>
        if j = i then fderiv ℝ η (F x) else π j) (F x) :=
      hasFDerivAt_pi'' fun j => by
        rcases eq_or_ne j i with rfl | hj
        · simpa [hΨ] using (hη.differentiable (by simp) (F x)).hasFDerivAt
        · simpa [hΨ, hj, π] using hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : ι => ℝ) j (F x)
    rw [hder.fderiv, ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
    have hM : LinearMap.toMatrix' ((ContinuousLinearMap.pi fun j =>
        if j = i then fderiv ℝ η (F x) else π j : (ι → ℝ) →L[ℝ] ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ι → ℝ) =
        Matrix.updateRow 1 i fun l => fderiv ℝ η (F x) (Pi.single l 1) := by
      ext j l
      rcases eq_or_ne j i with rfl | hj
      · simp [LinearMap.toMatrix'_apply]
      · simp [LinearMap.toMatrix'_apply, hj, π, Matrix.one_apply, Pi.single_apply]
    rw [hM]
    set r : ι → ℝ := fun l => fderiv ℝ η (F x) (Pi.single l 1) with hr
    have hsum : r = ∑ l, r l • (1 : Matrix ι ι ℝ) l := by
      ext j
      simp [Finset.sum_apply, Matrix.one_apply]
    rw [hsum, Matrix.det_updateRow_sum]
    simp [hr]
  · -- elsewhere the image lies in a hyperplane
    have h0 : fderiv ℝ η (F x) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hxη (tsupport_fderiv_subset ℝ h)
    simp only [h0, zero_apply, mul_zero]
    have hev : ∀ᶠ z in 𝓝 x, G z i = 0 := by
      filter_upwards [hFd.continuousAt.preimage_mem_nhds
        ((isClosed_tsupport η).isOpen_compl.mem_nhds hxη)] with z hz
      simp [G, hΨ, image_eq_zero_of_notMem_tsupport hz]
    rw [det_fderiv_eq_det_gradientMatrix (hGc.differentiable hn x)]
    refine (Matrix.det_eq_zero_of_row_eq_zero i fun l => ?_).symm
    simp [gradientMatrix,
      ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev).fderiv]

/-- The pairing does not change when a test function is translated away from the image of the
boundary. -/
theorem jacobianPairing_translate (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) (hK : IsCompact K)
    (hKU : K ⊆ U) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (v : ι → ℝ)
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, F x - s • v ∈ tsupport η → x ∈ interior K) :
    jacobianPairing F K (fun y => η (y - v)) = jacobianPairing F K η := by
  classical
  set J : (ι → ℝ) → ℝ := fun x => (fderiv ℝ F x).det
  have hJ : ContinuousOn J K := (continuousOn_det_fderiv hU hF).mono hKU
  have hFK : ContinuousOn F K := hF.continuousOn.mono hKU
  have hcont : ∀ g : (ι → ℝ) → ℝ, Continuous g → ∀ w,
      ContinuousOn (fun x => J x * g (F x - w)) K :=
    fun g hg w => hJ.mul (hg.comp_continuousOn (hFK.sub continuousOn_const))
  obtain ⟨C, hC⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hη.continuous_fderiv (by simp))
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hJ
  -- the derivative of the pairing along the translation vanishes
  have hder : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s => ∫ x in K, J x * η (F x - s • v)) 0 s := by
    intro s hs01
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict K) (F := fun s x => J x * η (F x - s • v))
      (F' := fun s x => J x * fderiv ℝ η (F x - s • v) (-v)) (x₀ := s) (s := univ)
      (bound := fun _ => A * (C * ‖v‖)) Filter.univ_mem
      (.of_forall fun s => (hcont η hη.continuous _).aestronglyMeasurable hK.measurableSet)
      ((hcont η hη.continuous _).integrableOn_compact hK)
      ((hcont (fun y => fderiv ℝ η y (-v)) ((hη.continuous_fderiv (by simp)).clm_apply
        continuous_const) _).aestronglyMeasurable hK.measurableSet)
      ((ae_restrict_iff' hK.measurableSet).2 (.of_forall fun x hx s _ => by
        rw [norm_mul]
        refine mul_le_mul (hA x hx) ((ContinuousLinearMap.le_opNorm _ _).trans ?_) (norm_nonneg _)
          ((norm_nonneg _).trans (hA x hx))
        rw [norm_neg]
        exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)))
      (integrableOn_const hK.measure_lt_top.ne)
      (.of_forall fun x s _ => by
        have h1 : HasDerivAt (fun s : ℝ => F x - s • v) (-v) s := by
          simpa using ((hasDerivAt_id s).smul_const v).const_sub (F x)
        exact ((hη.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s h1).const_mul _)
    refine h.2.congr_deriv ?_
    -- the integrand is a combination of derivatives of a translate
    set ηs : (ι → ℝ) → ℝ := fun y => η (y - s • v) with hηs
    have hsd : ContDiff ℝ ∞ ηs := hη.comp (contDiff_id.sub contDiff_const)
    have hsb : ∀ x ∈ K, F x ∈ tsupport ηs → x ∈ interior K := fun x hx h =>
      hb s hs01 x hx (closure_minimal (t := (fun y => y - s • v) ⁻¹' tsupport η)
        (fun y hy => subset_closure (s := support η) hy)
        ((isClosed_tsupport η).preimage (continuous_id.sub continuous_const)) h)
    have hfd : ∀ y, fderiv ℝ ηs y = fderiv ℝ η (y - s • v) := fun y => by
      have h := (hη.differentiable (by simp) (y - s • v)).hasFDerivAt.comp y
        ((hasFDerivAt_id y).sub_const (s • v))
      exact h.fderiv.trans (ContinuousLinearMap.comp_id _)
    have hexp : ∀ x ∈ K, J x * fderiv ℝ η (F x - s • v) (-v) =
        ∑ i, -v i * (J x * fderiv ℝ ηs (F x) (Pi.single i 1)) := fun x _ => by
      rw [hfd]
      conv_lhs => rw [pi_eq_sum_univ' (-v)]
      simp [map_sum, map_smul, Finset.mul_sum, mul_left_comm]
    rw [setIntegral_congr_fun hK.measurableSet hexp, integral_finsetSum]
    · refine Finset.sum_eq_zero fun i _ => ?_
      rw [integral_const_mul]
      exact mul_eq_zero_of_right _ (jacobianPairing_fderiv hU hF hK hKU hsd hsb i)
    · exact fun i _ => ((hJ.mul (((hsd.continuous_fderiv (by simp)).clm_apply
        continuous_const).comp_continuousOn hFK)).integrableOn_compact hK).const_mul _
  have hconst := constant_of_has_deriv_right_zero
    (fun s hs01 => (hder s hs01).continuousAt.continuousWithinAt)
    (fun s hs01 => (hder s (Ico_subset_Icc_self hs01)).hasDerivWithinAt) 1
    (right_mem_Icc.2 zero_le_one)
  simp only [one_smul, zero_smul, sub_zero] at hconst
  exact hconst

/-- On the test functions supported in a ball away from the image of the boundary the pairing is
a multiple of the integral. -/
theorem jacobianPairing_mul_integral (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) (hK : IsCompact K)
    (hKU : K ⊆ U) {r : ℝ} (hb : ∀ x ∈ K, ‖F x‖ ≤ 2 * r → x ∈ interior K)
    {f g : (ι → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (hfs : tsupport f ⊆ closedBall 0 r)
    (hg : ContDiff ℝ ∞ g) (hgs : tsupport g ⊆ closedBall 0 r) :
    jacobianPairing F K f * ∫ a, g a = jacobianPairing F K g * ∫ a, f a := by
  set J : (ι → ℝ) → ℝ := fun x => (fderiv ℝ F x).det
  have key : ∀ f g : (ι → ℝ) → ℝ, ContDiff ℝ ∞ f → tsupport f ⊆ closedBall 0 r →
      Continuous g → tsupport g ⊆ closedBall 0 r →
      jacobianPairing F K f * ∫ a, g a = ∫ x in K, J x * ∫ a, g a * f (F x - a) := by
    intro f g hf hfs hg hgs
    have hfc : HasCompactSupport f :=
      (isCompact_closedBall 0 r).of_isClosed_subset (isClosed_tsupport f) hfs
    have hgc : IsCompact (tsupport g) :=
      (isCompact_closedBall 0 r).of_isClosed_subset (isClosed_tsupport g) hgs
    set S := tsupport g
    have hout : ∀ a ∉ S, g a = 0 := fun a ha => image_eq_zero_of_notMem_tsupport ha
    have h1 : ∀ x, (∫ a, g a * f (F x - a)) = ∫ a in S, g a * f (F x - a) := fun x =>
      (setIntegral_eq_integral_of_forall_compl_eq_zero
        fun a ha => by rw [hout a ha, zero_mul]).symm
    have hFK : ContinuousOn (fun p : (ι → ℝ) × (ι → ℝ) => F p.1 - p.2) (K ×ˢ S) :=
      ((hF.continuousOn.mono hKU).comp continuousOn_fst fun p hp => hp.1).sub continuousOn_snd
    have hH : ContinuousOn (uncurry fun x a => J x * (g a * f (F x - a))) (K ×ˢ S) :=
      (((continuousOn_det_fderiv hU hF).mono hKU).comp continuousOn_fst fun p hp => hp.1).mul
        ((hg.comp_continuousOn continuousOn_snd).mul (hf.continuous.comp_continuousOn hFK))
    have hI : Integrable (uncurry fun x a => J x * (g a * f (F x - a)))
        ((volume.restrict K).prod (volume.restrict S)) := by
      rw [Measure.prod_restrict]
      exact hH.integrableOn_compact (hK.prod hgc)
    simp only [h1, ← integral_const_mul]
    rw [integral_integral_swap hI,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S)
        fun a ha => by rw [hout a ha, mul_zero]]
    refine setIntegral_congr_fun hgc.measurableSet fun a ha => ?_
    rw [← jacobianPairing_translate hU hF hK hKU hf hfc a fun s hs x hx h => hb x hx ?_,
      jacobianPairing, ← integral_mul_const]
    · exact integral_congr_ae (.of_forall fun x => by simp only [J]; ring)
    · have h1 := mem_closedBall_zero_iff.1 (hfs h)
      have h2 := mem_closedBall_zero_iff.1 (hgs ha)
      calc ‖F x‖ = ‖(F x - s • a) + s • a‖ := by rw [sub_add_cancel]
        _ ≤ ‖F x - s • a‖ + |s| * ‖a‖ :=
          (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs])
        _ ≤ 2 * r := by
          rw [abs_of_nonneg hs.1]
          nlinarith [norm_nonneg a, hs.2]
  have hswap : ∀ x, ∫ a, g a * f (F x - a) = ∫ a, f a * g (F x - a) := fun x => by
    rw [← integral_sub_left_eq_self (fun a => f a * g (F x - a)) volume (F x)]
    exact integral_congr_ae (.of_forall fun a => by simp [mul_comm])
  rw [key f g hf hfs hg.continuous hgs, key g f hg hgs hf.continuous hfs]
  simp only [hswap]

/-- Near a regular solution the map is injective and carries open sets to open sets. -/
theorem exists_isOpen_injOn_of_det_ne_zero (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) {p : ι → ℝ}
    (hp : p ∈ U) (hne : (fderiv ℝ F p).det ≠ 0) :
    ∃ O, IsOpen O ∧ p ∈ O ∧ O ⊆ U ∧ InjOn F O ∧ ∀ V ⊆ O, IsOpen V → IsOpen (F '' V) := by
  have hs : HasStrictFDerivAt F ((fderiv ℝ F p).toContinuousLinearEquivOfDetNeZero hne :
      (ι → ℝ) →L[ℝ] ι → ℝ) p := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact (hF.contDiffAt (hU.mem_nhds hp)).hasStrictFDerivAt (by simp)
  set e := hs.toOpenPartialHomeomorph F
  have he : (e : (ι → ℝ) → ι → ℝ) = F := hs.toOpenPartialHomeomorph_coe
  refine ⟨e.source ∩ U, e.open_source.inter hU, ⟨hs.mem_toOpenPartialHomeomorph_source, hp⟩,
    inter_subset_right, ?_, fun V hV hVo => ?_⟩
  · rw [← he]; exact e.injOn.mono inter_subset_left
  · rw [← he]; exact e.isOpen_image_of_subset_source hVo (hV.trans inter_subset_left)

/-- A regular value has finitely many preimages in a compact set. -/
theorem finite_inter_preimage_of_regular (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U)
    (hK : IsCompact K) (hKU : K ⊆ U) {y : ι → ℝ}
    (hy : ∀ x ∈ K, F x = y → (fderiv ℝ F x).det ≠ 0) : (K ∩ F ⁻¹' {y}).Finite := by
  have hP : IsCompact (K ∩ F ⁻¹' {y}) := hK.of_isClosed_subset
    ((hF.continuousOn.mono hKU).preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton)
    inter_subset_left
  choose! O hO hpO hOU hinj hopen using fun p (hp : p ∈ K ∩ F ⁻¹' {y}) =>
    exists_isOpen_injOn_of_det_ne_zero hU hF (hKU hp.1) (hy p hp.1 hp.2)
  obtain ⟨t, htP, ht, hcov⟩ := hP.elim_finite_subcover_image (c := O)
    (fun p hp => hO p hp) fun p hp => mem_iUnion₂.2 ⟨p, hp, hpO p hp⟩
  refine ht.subset fun q hq => ?_
  obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 (hcov hq)
  rwa [hinj p (htP hp) hqp (hpO p (htP hp)) (hq.2.trans (htP hp).2.symm)]

/-- On the test functions supported near a regular value the pairing is the count with signs of
the preimages times the integral. -/
theorem exists_jacobianPairing_eq_signedCount (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U)
    (hK : IsCompact K) (hKU : K ⊆ U) {y : ι → ℝ}
    (hy : ∀ x ∈ K, F x = y → x ∈ interior K ∧ (fderiv ℝ F x).det ≠ 0) :
    ∃ O ∈ 𝓝 y, ∀ η : (ι → ℝ) → ℝ, Continuous η → tsupport η ⊆ O →
      jacobianPairing F K η = signedCount F K y * ∫ a, η a := by
  classical
  set J : (ι → ℝ) → ℝ := fun x => (fderiv ℝ F x).det
  set P := K ∩ F ⁻¹' {y}
  have hPfin : P.Finite :=
    finite_inter_preimage_of_regular hU hF hK hKU fun x hx h => (hy x hx h).2
  choose! O hO hpO hOU hinj hopen using fun p (hp : p ∈ P) =>
    exists_isOpen_injOn_of_det_ne_zero hU hF (hKU hp.1) (hy p hp.1 hp.2).2
  obtain ⟨W, hW, hWdisj⟩ := hPfin.t2_separation
  -- the sign of the determinant is constant near each preimage
  set O' : (ι → ℝ) → Set (ι → ℝ) :=
    fun p => O p ∩ W p ∩ interior K ∩ {x | x ∈ U ∧ 0 < J p * J x}
  have hO' : ∀ p ∈ P, IsOpen (O' p) ∧ p ∈ O' p := fun p hp => by
    refine ⟨(((hO p hp).inter (hW p).2).inter isOpen_interior).inter ?_,
      ⟨⟨hpO p hp, (hW p).1⟩, (hy p hp.1 hp.2).1⟩, hKU hp.1,
      mul_self_pos.2 (hy p hp.1 hp.2).2⟩
    exact (continuousOn_const.mul (continuousOn_det_fderiv hU hF)).isOpen_inter_preimage hU
      isOpen_Ioi
  set bad := F '' (K \ ⋃ p ∈ P, O' p)
  have hbad : IsClosed bad := ((hK.diff (isOpen_biUnion fun p hp => (hO' p hp).1)
    ).image_of_continuousOn (hF.continuousOn.mono (sdiff_subset.trans hKU))).isClosed
  have hybad : y ∉ bad := fun ⟨x, hx, hxy⟩ =>
    hx.2 (mem_biUnion (show x ∈ P from ⟨hx.1, hxy⟩) (hO' x ⟨hx.1, hxy⟩).2)
  have him : ∀ p ∈ P, IsOpen (F '' O' p) := fun p hp =>
    hopen p hp _ (fun x hx => hx.1.1.1) (hO' p hp).1
  refine ⟨badᶜ ∩ ⋂ p ∈ P, F '' O' p,
    (hbad.isOpen_compl.inter (hPfin.isOpen_biInter fun p hp => him p hp)).mem_nhds
      ⟨hybad, mem_iInter₂.2 fun p hp => ⟨p, (hO' p hp).2, hp.2⟩⟩, fun η hη hηs => ?_⟩
  have hsub : ⋃ p ∈ hPfin.toFinset, O' p ⊆ K :=
    iUnion₂_subset fun p _ x hx => interior_subset hx.1.2
  have hint : IntegrableOn (fun x => J x * η (F x)) K :=
    (((continuousOn_det_fderiv hU hF).mono hKU).mul
      (hη.comp_continuousOn (hF.continuousOn.mono hKU))).integrableOn_compact hK
  rw [jacobianPairing, signedCount, finsum_mem_eq_finite_toFinset_sum _ hPfin,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hK.measurableSet hsub ?_, Int.cast_sum,
    Finset.sum_mul,
    integral_biUnion_finset _ (fun p hp => ((hO' p (hPfin.mem_toFinset.1 hp)).1).measurableSet)
      ?_ fun p _ => hint.mono_set fun x hx => interior_subset hx.1.2]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [hPfin.mem_toFinset] at hp
    have hJp : J p ≠ 0 := (hy p hp.1 hp.2).2
    have h := integral_image_eq_integral_abs_det_fderiv_smul volume (hO' p hp).1.measurableSet
      (fun x hx => ((hF.differentiableOn (by simp)).differentiableAt
        (hU.mem_nhds hx.2.1)).hasFDerivAt.hasFDerivWithinAt)
      ((hinj p hp).mono fun x hx => hx.1.1.1) η
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz =>
      image_eq_zero_of_notMem_tsupport fun hzs => hz (mem_iInter₂.1 (hηs hzs).2 p hp)] at h
    rw [h, ← integral_const_mul]
    refine setIntegral_congr_fun (hO' p hp).1.measurableSet fun x hx => ?_
    have hx' : 0 < J p * J x := hx.2.2
    rw [smul_eq_mul, ← mul_assoc]
    congr 1
    rcases lt_or_gt_of_ne hJp with hlt | hlt
    · rw [show SignType.sign (fderiv ℝ F p).det = -1 from sign_neg hlt,
        abs_of_neg (neg_of_mul_pos_right hx' hlt.le)]
      simp [J]
    · rw [show SignType.sign (fderiv ℝ F p).det = 1 from sign_pos hlt,
        abs_of_pos (pos_of_mul_pos_right hx' hlt.le)]
      simp [J]
  · intro p hp q hq hpq
    exact (hWdisj (by simpa using hp) (by simpa using hq) hpq).mono
      (fun x hx => hx.1.1.2) (fun x hx => hx.1.1.2)
  · intro x hx
    show J x * η (F x) = 0
    rw [image_eq_zero_of_notMem_tsupport (f := η) (x := F x) fun h => ?_, mul_zero]
    refine (hηs h).1 ⟨x, ⟨hx.1, fun hxO => hx.2 ?_⟩, rfl⟩
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hxO
    exact mem_biUnion (hPfin.mem_toFinset.2 hp) hxp

end Canon

end
