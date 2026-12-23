import Canon.Other.Proofs.Lemmas.Manifold.CompactCutoff
import Canon.Other.Proofs.Lemmas.Topology.JacobianIntegral
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The degree of a proper map of an open cone

For a smooth proper map `H` of an open convex cone `U` of `ℝ⁴` to itself the
functional `η ↦ ∫ det DH · η ∘ H` kills the derivatives of test functions, so it is invariant
under translations along `U` and is a multiple `k` of the integral. The multiple is the count
with signs of the preimages of a regular value, an integer, which does not change in proper
families and is multiplicative.

## Main results

* `Canon.IsProperConeMap.exists_degree`
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace Canon

variable {U : Set (Fin 4 → ℝ)} {H : (Fin 4 → ℝ) → Fin 4 → ℝ}

/-- An open convex cone. -/
structure IsOpenCone (U : Set (Fin 4 → ℝ)) : Prop where
  isOpen : IsOpen U
  nonempty : U.Nonempty
  add_mem : ∀ x ∈ U, ∀ y ∈ U, x + y ∈ U
  smul_mem : ∀ x ∈ U, ∀ c : ℝ, 0 < c → c • x ∈ U

/-- A smooth map of `U` to itself under which the preimage of a
compact subset lies in a compact subset. -/
structure IsProperConeMap (U : Set (Fin 4 → ℝ)) (H : (Fin 4 → ℝ) → Fin 4 → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ H U
  mapsTo : MapsTo H U U
  exists_compact : ∀ K ⊆ U, IsCompact K → ∃ K' ⊆ U, IsCompact K' ∧ ∀ x ∈ U, H x ∈ K → x ∈ K'

/-- The pairing of the pullback by `H` with a test function. -/
def pullbackIntegral (U : Set (Fin 4 → ℝ)) (H : (Fin 4 → ℝ) → Fin 4 → ℝ) (η : (Fin 4 → ℝ) → ℝ) : ℝ
    :=
  ∫ x in U, (fderiv ℝ H x).det * η (H x)

namespace IsProperConeMap

variable (hU : IsOpenCone U) (hH : IsProperConeMap U H)

include hU hH

/-- The Jacobian determinant is continuous on the cone. -/
theorem continuousOn_det : ContinuousOn (fun x => (fderiv ℝ H x).det) U :=
  ContinuousLinearMap.continuous_det.comp_continuousOn
    (hH.contDiffOn.continuousOn_fderiv_of_isOpen hU.isOpen (by simp))

/-- The pairing with a continuous test function is the integral over one compact set. -/
theorem exists_integrableOn {η : (Fin 4 → ℝ) → ℝ} (hη : Continuous η) (hc : HasCompactSupport η)
    (hs : tsupport η ⊆ U) :
    ∃ K ⊆ U, IsCompact K ∧ (∀ x ∈ U, H x ∈ tsupport η → x ∈ K) ∧
      IntegrableOn (fun x => (fderiv ℝ H x).det * η (H x)) U ∧
      pullbackIntegral U H η = ∫ x in K, (fderiv ℝ H x).det * η (H x) := by
  obtain ⟨K, hKU, hK, hKp⟩ := hH.exists_compact _ hs hc
  have hzero : ∀ x ∈ U \ K, (fderiv ℝ H x).det * η (H x) = 0 := fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport fun h => hx.2 (hKp x hx.1 h), mul_zero]
  refine ⟨K, hKU, hK, hKp, ?_,
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.isOpen.measurableSet
    hKU hzero⟩
  exact ((((hH.continuousOn_det hU).mono hKU).mul
    (hη.comp_continuousOn (hH.contDiffOn.continuousOn.mono hKU))).integrableOn_compact
      hK).of_forall_sdiff_eq_zero hU.isOpen.measurableSet hzero

/-- The pairing kills the derivatives of test functions. -/
theorem pullbackIntegral_fderiv {η : (Fin 4 → ℝ) → ℝ} (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport
    η)
    (hs : tsupport η ⊆ U) (i : Fin 4) :
    pullbackIntegral U H (fun y => fderiv ℝ η y (Pi.single i 1)) = 0 := by
  obtain ⟨K, hKU, hK, hKp⟩ := hH.exists_compact _ hs hc
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU.isOpen hKU
  set Ψ : (Fin 4 → ℝ) → Fin 4 → ℝ := fun y => Function.update y i (η y) with hΨ
  have hΨc : ContDiff ℝ ∞ Ψ := contDiff_pi.2 fun j => by
    rcases eq_or_ne j i with rfl | hj
    · simpa [hΨ] using hη
    · simpa [hΨ, hj] using contDiff_apply ℝ ℝ j
  obtain ⟨θ, N', hθ, hN', hKN', hθ1, hθU, -⟩ :=
    exists_cutoff_of_isCompact (E := (Fin 4 → ℝ)) hK isOpen_interior hKL
  have hθc : HasCompactSupport θ :=
    hL.of_isClosed_subset (isClosed_tsupport θ) (hθU.trans interior_subset)
  have hθU' : tsupport θ ⊆ U := (hθU.trans interior_subset).trans hLU
  set G : (Fin 4 → ℝ) → Fin 4 → ℝ := fun x => θ x • Ψ (H x) with hG
  have hθ' : ContDiff ℝ ∞ θ := hθ.contDiff
  have hGc : ContDiff ℝ ∞ G := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ U
    · exact hθ'.contDiffAt.smul
        (hΨc.contDiffAt.comp x (hH.contDiffOn.contDiffAt (hU.isOpen.mem_nhds hx)))
    · refine (contDiffAt_const (c := (0 : Fin 4 → ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport θ).isOpen_compl.mem_nhds fun h => hx (hθU' h)] with y hy
      simp [G, image_eq_zero_of_notMem_tsupport hy]
  have hGs : HasCompactSupport G := hθc.smul_right
  have hzero : ∫ x, (fderiv ℝ G x).det = 0 := by
    simp only [det_fderiv_eq_det_gradientMatrix ((hGc.differentiable (by simp)) _)]
    exact integral_det_gradientMatrix_eq_zero
      (fun j => (contDiff_pi.1 hGc j).of_le (mod_cast ENat.LEInfty.out)) i
      (hGs.comp_left (g := fun v : (Fin 4 → ℝ) => v i) rfl)
  rw [← hzero, pullbackIntegral,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) (f := fun x => (fderiv ℝ G x).det)]
  swap
  · intro x hx
    have : fderiv ℝ G x = 0 := by
      refine HasFDerivAt.fderiv ((hasFDerivAt_const (0 : Fin 4 → ℝ) x).congr_of_eventuallyEq ?_)
      filter_upwards [(isClosed_tsupport θ).isOpen_compl.mem_nhds fun h => hx (hθU' h)] with y hy
      simp [G, image_eq_zero_of_notMem_tsupport hy]
    simp [this, ContinuousLinearMap.det]
  refine setIntegral_congr_fun hU.isOpen.measurableSet fun x hx => ?_
  have hHd : DifferentiableAt ℝ H x :=
    (hH.contDiffOn.differentiableOn (by simp)).differentiableAt (hU.isOpen.mem_nhds hx)
  by_cases hxK : H x ∈ tsupport η
  · -- near the support the cutoff is one
    have hev : G =ᶠ[𝓝 x] fun z => Ψ (H z) := by
      filter_upwards [hN'.mem_nhds (hKN' (hKp x hx hxK))] with z hz
      simp [G, hθ1 z hz]
    have hd : fderiv ℝ G x = (fderiv ℝ Ψ (H x)).comp (fderiv ℝ H x) := by
      rw [hev.fderiv_eq]
      exact fderiv_comp x ((hΨc.differentiable (by simp)) _) hHd
    rw [hd, mul_comm, show ((fderiv ℝ Ψ (H x)).comp (fderiv ℝ H x)).det =
      (fderiv ℝ Ψ (H x)).det * (fderiv ℝ H x).det from LinearMap.det_comp _ _]
    congr 1
    have hder : HasFDerivAt Ψ (ContinuousLinearMap.pi fun j => if j = i then fderiv ℝ η
        (H x) else ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j) (H x) :=
      hasFDerivAt_pi'' fun j => by
        rcases eq_or_ne j i with rfl | hj
        · simpa [hΨ] using ((hη.differentiable (by simp)) (H x)).hasFDerivAt
        · simpa [hΨ, hj] using hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) j (H x)
    rw [hder.fderiv, ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
    have hM : LinearMap.toMatrix' (((ContinuousLinearMap.pi fun j => if j = i then fderiv ℝ η (H x)
        else ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j) : (Fin 4 → ℝ) →L[ℝ]
            (Fin 4 → ℝ)) :
          (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) = Matrix.updateRow 1 i fun l =>
              fderiv ℝ η (H x) (Pi.single l 1) := by
      ext j l
      rcases eq_or_ne j i with rfl | hj
      · simp [LinearMap.toMatrix'_apply]
      · simp [LinearMap.toMatrix'_apply, hj, Matrix.one_apply, Pi.single_apply]
    rw [hM]
    set r : (Fin 4 → ℝ) := fun l => fderiv ℝ η (H x) (Pi.single l 1) with hr
    have hsum : r = ∑ l, r l • (1 : Matrix (Fin 4) (Fin 4) ℝ) l := by
      ext j
      simp [Finset.sum_apply, Matrix.one_apply]
    rw [hsum, Matrix.det_updateRow_sum]
    simp [hr]
  · -- elsewhere the image lies in a hyperplane
    have h0 : fderiv ℝ η (H x) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hxK (tsupport_fderiv_subset ℝ h)
    simp only [h0, zero_apply, mul_zero]
    have hev : ∀ᶠ z in 𝓝 x, (G z) i = 0 := by
      filter_upwards [(hH.contDiffOn.continuousOn.continuousAt
          (hU.isOpen.mem_nhds hx)).preimage_mem_nhds
        ((isClosed_tsupport η).isOpen_compl.mem_nhds hxK)] with z hz
      simp [G, hΨ, image_eq_zero_of_notMem_tsupport hz]
    have hrow : ∀ v, fderiv ℝ G x v i = 0 := fun v => by
      have h1 : HasFDerivAt (fun z => G z i) ((ContinuousLinearMap.proj i).comp (fderiv ℝ G x)) x :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).hasFDerivAt.comp x
          ((hGc.differentiable (by simp)) x).hasFDerivAt
      have h2 := h1.unique ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev)
      exact congrArg (fun A : (Fin 4 → ℝ) →L[ℝ] ℝ => A v) h2
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
    exact (Matrix.det_eq_zero_of_row_eq_zero i fun l => by simp [LinearMap.toMatrix'_apply,
        hrow]).symm

/-- The pairing is invariant under translations along the cone. -/
theorem pullbackIntegral_translate {η : (Fin 4 → ℝ) → ℝ} (hη : ContDiff ℝ ∞ η) (hc :
    HasCompactSupport η)
    (hs : tsupport η ⊆ U) {v : (Fin 4 → ℝ)} (hv : v ∈ U) :
    pullbackIntegral U H (fun y => η (y - v)) = pullbackIntegral U H η := by
  obtain ⟨K, hKU, hK, hKp⟩ := hH.exists_compact
    ((fun p : (Fin 4 → ℝ) × ℝ => p.1 + p.2 • v) '' (tsupport η ×ˢ Icc 0 1)) (by
      rintro _ ⟨⟨y, s⟩, ⟨hy, hs01⟩, rfl⟩
      rcases hs01.1.eq_or_lt with h | h
      · show y + s • v ∈ U
        simp only at h
        rw [← h, zero_smul, add_zero]
        exact hs hy
      · exact hU.add_mem _ (hs hy) _ (hU.smul_mem _ hv s h))
    ((hc.isCompact.prod isCompact_Icc).image (by fun_prop))
  set J : (Fin 4 → ℝ) → ℝ := fun x => (fderiv ℝ H x).det
  have hJ : ContinuousOn J K := (hH.continuousOn_det hU).mono hKU
  have hHK : ContinuousOn H K := hH.contDiffOn.continuousOn.mono hKU
  have hzero : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ U \ K, H x - s • v ∉ tsupport η := fun s hs x hx h =>
    hx.2 (hKp x hx.1 ⟨(_, s), ⟨h, hs⟩, sub_add_cancel _ _⟩)
  have hval : ∀ s ∈ Icc (0 : ℝ) 1,
      pullbackIntegral U H (fun y => η (y - s • v)) = ∫ x in K, J x * η (H x - s • v) := fun s hs =>
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.isOpen.measurableSet hKU fun x hx => by
      show J x * η (H x - s • v) = 0
      rw [image_eq_zero_of_notMem_tsupport (hzero s hs x hx), mul_zero]
  have hF : ∀ g : (Fin 4 → ℝ) → ℝ, Continuous g → ∀ w,
      ContinuousOn (fun x => J x * g (H x - w)) K :=
    fun g hg w => hJ.mul (hg.comp_continuousOn (hHK.sub continuousOn_const))
  -- the derivative of the pairing along the translation vanishes
  have hder : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s => ∫ x in K, J x * η (H x - s • v)) 0 s := by
    intro s hs01
    obtain ⟨C, hC⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hη.continuous_fderiv (by simp))
    obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hJ
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict K) (F := fun s x => J x * η (H x - s • v))
      (F' := fun s x => J x * fderiv ℝ η (H x - s • v) (-v)) (x₀ := s) (s := univ)
      (bound := fun _ => A * (C * ‖v‖)) Filter.univ_mem
      (.of_forall fun s => (hF η hη.continuous _).aestronglyMeasurable hK.measurableSet)
      ((hF η hη.continuous _).integrableOn_compact hK)
      ((hF (fun y => fderiv ℝ η y (-v)) ((hη.continuous_fderiv (by simp)).clm_apply
        continuous_const) _).aestronglyMeasurable hK.measurableSet)
      ((ae_restrict_iff' hK.measurableSet).2 (.of_forall fun x hx s _ => by
        rw [norm_mul]
        refine mul_le_mul (hA x hx) ((ContinuousLinearMap.le_opNorm _ _).trans ?_) (norm_nonneg _)
          ((norm_nonneg _).trans (hA x hx))
        rw [norm_neg]
        exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)))
      (integrableOn_const hK.measure_lt_top.ne)
      (.of_forall fun x s _ => by
        have h1 : HasDerivAt (fun s : ℝ => H x - s • v) (-v) s := by
          simpa using ((hasDerivAt_id s).smul_const v).const_sub (H x)
        exact (((hη.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt s h1).const_mul _)
    refine h.2.congr_deriv ?_
    -- the integrand is a combination of derivatives of a test function
    set ηs : (Fin 4 → ℝ) → ℝ := fun y => η (y - s • v) with hηs
    have hsupp : tsupport ηs ⊆ (fun y => y + s • v) '' tsupport η := by
      refine closure_minimal (fun y hy => ⟨y - s • v, subset_closure hy, sub_add_cancel _ _⟩)
        (hc.isCompact.image (by fun_prop)).isClosed
    have hsU : tsupport ηs ⊆ U := fun y hy => by
      obtain ⟨y, hy', rfl⟩ := hsupp hy
      rcases hs01.1.eq_or_lt with h | h
      · show y + s • v ∈ U
        rw [← h, zero_smul, add_zero]
        exact hs hy'
      · exact hU.add_mem _ (hs hy') _ (hU.smul_mem _ hv s h)
    have hsc : HasCompactSupport ηs :=
      (hc.isCompact.image (by fun_prop : Continuous fun y : (Fin 4 → ℝ) => y +
          s • v)).of_isClosed_subset
        (isClosed_tsupport _) hsupp
    have hsd : ContDiff ℝ ∞ ηs := hη.comp (contDiff_id.sub contDiff_const)
    have hfd : ∀ y, fderiv ℝ ηs y = fderiv ℝ η (y - s • v) := fun y => by
      have h := ((hη.differentiable (by simp)) (y - s • v)).hasFDerivAt.comp y
        ((hasFDerivAt_id y).sub_const (s • v))
      exact h.fderiv.trans (ContinuousLinearMap.comp_id _)
    have hexp : ∀ x ∈ K, J x * fderiv ℝ η (H x - s • v) (-v) =
        ∑ i, -v i * (J x * fderiv ℝ ηs (H x) (Pi.single i 1)) := fun x _ => by
      rw [hfd]
      conv_lhs => rw [pi_eq_sum_univ' (-v)]
      simp [map_sum, map_smul, Finset.mul_sum, mul_left_comm]
    rw [setIntegral_congr_fun hK.measurableSet hexp, integral_finsetSum]
    · refine Finset.sum_eq_zero fun i _ => ?_
      have hcd : Continuous fun y => fderiv ℝ ηs y (Pi.single i 1) :=
        (hsd.continuous_fderiv (by simp)).clm_apply continuous_const
      have hi : pullbackIntegral U H (fun y => fderiv ℝ ηs y (Pi.single i 1)) =
          ∫ x in K, J x * fderiv ℝ ηs (H x) (Pi.single i 1) := by
        refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.isOpen.measurableSet hKU
          fun x hx => ?_
        show J x * fderiv ℝ ηs (H x) (Pi.single i 1) = 0
        rw [hfd, image_eq_zero_of_notMem_tsupport fun h =>
          hzero s hs01 x hx (tsupport_fderiv_subset ℝ h)]
        simp
      rw [integral_const_mul, ← hi, hH.pullbackIntegral_fderiv hU hsd hsc hsU i, mul_zero]
    · exact fun i _ => ((hJ.mul (((hsd.continuous_fderiv (by simp)).clm_apply
        continuous_const).comp_continuousOn hHK)).integrableOn_compact hK).const_mul _
  have hconst := constant_of_has_deriv_right_zero
    (fun s hs01 => (hder s hs01).continuousAt.continuousWithinAt)
    (fun s hs01 => (hder s (Ico_subset_Icc_self hs01)).hasDerivWithinAt) 1
    (right_mem_Icc.2 zero_le_one)
  simp only [one_smul, zero_smul, sub_zero] at hconst
  have h0 := hval 0 (left_mem_Icc.2 zero_le_one)
  have h1 := hval 1 (right_mem_Icc.2 zero_le_one)
  simp only [one_smul, zero_smul, sub_zero] at h0 h1
  rw [h1, hconst, ← h0]

/-- The pairing is a multiple of the integral. -/
theorem exists_ratio : ∃ k : ℝ, ∀ η : (Fin 4 → ℝ) → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
    tsupport η ⊆ U → pullbackIntegral U H η = k * ∫ y, η y := by
  obtain ⟨x₀, hx₀⟩ := hU.nonempty
  obtain ⟨ζ, hζs, hζc, hζd, hζr, hζ1⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (hU.isOpen.mem_nhds hx₀)
  have hζpos : 0 < ∫ y, ζ y := Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    hζd.continuous hζc (fun y => (hζr ⟨y, rfl⟩).1) (x := x₀) (by simp [hζ1])
  refine ⟨pullbackIntegral U H ζ / ∫ y, ζ y, fun η hη hc hs => ?_⟩
  set J : (Fin 4 → ℝ) → ℝ := fun x => (fderiv ℝ H x).det
  -- the pairing with a convolution
  have key : ∀ f g : (Fin 4 → ℝ) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
      Continuous g → HasCompactSupport g → tsupport g ⊆ U →
      pullbackIntegral U H f * ∫ a, g a = ∫ x in U, J x * ∫ a, g a * f (H x - a) := by
    intro f g hf hfc hfs hg hgc hgs
    obtain ⟨K, hKU, hK, hKp⟩ := hH.exists_compact
      ((fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => p.1 + p.2) '' (tsupport f ×ˢ tsupport g))
      (by rintro _ ⟨⟨y, a⟩, ⟨hy, ha⟩, rfl⟩; exact hU.add_mem _ (hfs hy) _ (hgs ha))
      ((hfc.isCompact.prod hgc.isCompact).image (by fun_prop))
    set S := tsupport g
    have hzero : ∀ x ∈ U \ K, ∀ a ∈ S, f (H x - a) = 0 := fun x hx a ha =>
      image_eq_zero_of_notMem_tsupport fun h =>
        hx.2 (hKp x hx.1 ⟨(_, a), ⟨h, ha⟩, sub_add_cancel _ _⟩)
    have hout : ∀ a ∉ S, g a = 0 := fun a ha => image_eq_zero_of_notMem_tsupport ha
    have h1 : ∀ x, (∫ a, g a * f (H x - a)) = ∫ a in S, g a * f (H x - a) := fun x =>
      (setIntegral_eq_integral_of_forall_compl_eq_zero
        fun a ha => by rw [hout a ha, zero_mul]).symm
    have h2 : ∫ x in U, J x * ∫ a, g a * f (H x - a) =
        ∫ x in K, ∫ a in S, J x * (g a * f (H x - a)) := by
      simp only [h1, ← integral_const_mul]
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.isOpen.measurableSet hKU
        fun x hx => setIntegral_eq_zero_of_forall_eq_zero fun a ha => ?_
      rw [hzero x hx a ha, mul_zero, mul_zero]
    have hF : ContinuousOn (Function.uncurry fun x a => J x * (g a * f (H x - a))) (K ×ˢ S) := by
      refine (((hH.continuousOn_det hU).mono hKU).comp continuousOn_fst fun p hp => hp.1).mul
        ((hg.comp_continuousOn continuousOn_snd).mul (hf.continuous.comp_continuousOn ?_))
      exact ((hH.contDiffOn.continuousOn.mono hKU).comp continuousOn_fst fun p hp => hp.1).sub
        continuousOn_snd
    have hI : Integrable (Function.uncurry fun x a => J x * (g a * f (H x - a)))
        ((volume.restrict K).prod (volume.restrict S)) := by
      rw [Measure.prod_restrict]
      exact hF.integrableOn_compact (hK.prod hgc.isCompact)
    rw [h2, integral_integral_swap hI, ← integral_const_mul,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S)
        fun a ha => by rw [hout a ha, mul_zero]]
    refine setIntegral_congr_fun hgc.isCompact.measurableSet fun a ha => ?_
    rw [← hH.pullbackIntegral_translate hU hf hfc hfs (hgs ha), pullbackIntegral,
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.isOpen.measurableSet hKU
        (f := fun x => (fderiv ℝ H x).det * f (H x - a))
        fun x hx => by rw [hzero x hx a ha, mul_zero],
      ← integral_mul_const]
    exact integral_congr_ae (.of_forall fun x => by simp only [J]; ring)
  have hswap : ∀ x, ∫ a, ζ a * η (H x - a) = ∫ a, η a * ζ (H x - a) := fun x => by
    rw [← integral_sub_left_eq_self (fun a => η a * ζ (H x - a)) volume (H x)]
    exact integral_congr_ae (.of_forall fun a => by simp [mul_comm])
  have h := key η ζ hη hc hs hζd.continuous hζc hζs
  simp only [hswap] at h
  rw [← key ζ η hζd hζc hζs hη.continuous hc hs] at h
  field_simp
  linarith

/-- The multiple is an integer, the count with signs of the preimages of a regular value. -/
theorem exists_degree : ∃ k : ℤ, ∀ η : (Fin 4 → ℝ) → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
    tsupport η ⊆ U → pullbackIntegral U H η = k * ∫ y, η y := by
  obtain ⟨k, hk⟩ := hH.exists_ratio hU
  suffices h : ∃ n : ℤ, k = n by
    obtain ⟨n, rfl⟩ := h
    exact ⟨n, hk⟩
  set J : (Fin 4 → ℝ) → ℝ := fun x => (fderiv ℝ H x).det
  have hd : ∀ x ∈ U, HasFDerivAt H (fderiv ℝ H x) x := fun x hx =>
    ((hH.contDiffOn.differentiableOn (by simp)).differentiableAt
      (hU.isOpen.mem_nhds hx)).hasFDerivAt
  obtain ⟨y, hyU, hreg⟩ : ∃ y ∈ U, ∀ x ∈ U, H x = y → J x ≠ 0 := by
    have h0 : volume (H '' {x | x ∈ U ∧ J x = 0}) = 0 :=
      addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
        (fun x hx => (hd x hx.1).hasFDerivWithinAt) fun x hx => hx.2
    have hne : ¬U ⊆ H '' {x | x ∈ U ∧ J x = 0} := fun h =>
      (hU.isOpen.measure_pos volume hU.nonempty).ne' (measure_mono_null h h0)
    obtain ⟨y, hy, hy'⟩ := not_subset.1 hne
    exact ⟨y, hy, fun x hx hxy hJ => hy' ⟨x, ⟨hx, hJ⟩, hxy⟩⟩
  obtain ⟨C, hC, hyC, hCU⟩ := exists_compact_between isCompact_singleton hU.isOpen
    (singleton_subset_iff.2 hyU)
  obtain ⟨K, hKU, hK, hKp⟩ := hH.exists_compact C hCU hC
  set P := {x | x ∈ U ∧ H x = y}
  have hPK : P ⊆ K := fun x hx => hKp x hx.1 (hx.2 ▸ interior_subset (hyC rfl))
  have hstrict : ∀ p ∈ P, ∃ O : Set (Fin 4 → ℝ), IsOpen O ∧ p ∈ O ∧ O ⊆ U ∧ InjOn H O ∧
      IsOpen (H '' O) ∧
      ∀ V ⊆ O, IsOpen V → IsOpen (H '' V) := by
    intro p hp
    have hne : (fderiv ℝ H p).det ≠ 0 := hreg p hp.1 hp.2
    have hs : HasStrictFDerivAt H ((fderiv ℝ H p).toContinuousLinearEquivOfDetNeZero hne :
        (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) p := by
      rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
      exact (hH.contDiffOn.contDiffAt (hU.isOpen.mem_nhds hp.1)).hasStrictFDerivAt (by simp)
    set e := hs.toOpenPartialHomeomorph H
    have he : (e : (Fin 4 → ℝ) → Fin 4 → ℝ) = H := hs.toOpenPartialHomeomorph_coe
    refine ⟨e.source ∩ U, e.open_source.inter hU.isOpen,
      ⟨hs.mem_toOpenPartialHomeomorph_source, hp.1⟩, inter_subset_right, ?_, ?_, fun V hV hVo => ?_⟩
    · rw [← he]; exact e.injOn.mono inter_subset_left
    · rw [← he]; exact e.isOpen_image_of_subset_source (e.open_source.inter hU.isOpen)
        inter_subset_left
    · rw [← he]; exact e.isOpen_image_of_subset_source hVo (hV.trans inter_subset_left)
  choose! O hO hpO hOU hinj hOim hopen using hstrict
  have hPfin : P.Finite := by
    have hPc : IsCompact P := by
      rw [show P = K ∩ H ⁻¹' {y} from Set.ext fun x =>
        ⟨fun h => ⟨hPK h, h.2⟩, fun h => ⟨hKU h.1, h.2⟩⟩]
      exact hK.of_isClosed_subset
          ((hH.contDiffOn.continuousOn.mono hKU).preimage_isClosed_of_isClosed
        hK.isClosed isClosed_singleton) inter_subset_left
    obtain ⟨t, htP, ht, hcov⟩ := hPc.elim_finite_subcover_image (b := P) (c := O)
      (fun p hp => hO p hp) fun p hp => mem_iUnion₂.2 ⟨p, hp, hpO p hp⟩
    refine ht.subset fun q hq => ?_
    obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 (hcov hq)
    rwa [hinj p (htP hp) hqp (hpO p (htP hp)) (hq.2.trans (htP hp).2.symm)]
  obtain ⟨W, hW, hWdisj⟩ := hPfin.t2_separation
  -- the sign of the determinant is constant near each preimage
  set O' : (Fin 4 → ℝ) → Set (Fin 4 → ℝ) := fun p => O p ∩ W p ∩ {x | x ∈ U ∧ 0 < J p * J x}
  have hO' : ∀ p ∈ P, IsOpen (O' p) ∧ p ∈ O' p := fun p hp => by
    refine ⟨((hO p hp).inter (hW p).2).inter ?_, ⟨hpO p hp, (hW p).1⟩, hp.1,
      mul_self_pos.2 (hreg p hp.1 hp.2)⟩
    exact (continuousOn_const.mul (hH.continuousOn_det hU)).isOpen_inter_preimage hU.isOpen
      isOpen_Ioi
  set bad := H '' (K \ ⋃ p ∈ P, O' p)
  have hbad : IsClosed bad :=
      ((hK.diff (isOpen_biUnion fun p hp => (hO' p hp).1)).image_of_continuousOn
    (hH.contDiffOn.continuousOn.mono (sdiff_subset.trans hKU))).isClosed
  have hybad : y ∉ bad := fun ⟨x, hx, hxy⟩ =>
    hx.2 (mem_biUnion (show x ∈ P from ⟨hKU hx.1, hxy⟩) (hO' x ⟨hKU hx.1, hxy⟩).2)
  have him : ∀ p ∈ P, IsOpen (H '' O' p) := fun p hp =>
    hopen p hp _ (inter_subset_left.trans inter_subset_left) (hO' p hp).1
  obtain ⟨η, hηs, hηc, hηd, hηr, hη1⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (s := (interior C ∩ badᶜ) ∩ ⋂ p ∈ P, H '' O' p) (x := y)
    (IsOpen.mem_nhds ((isOpen_interior.inter hbad.isOpen_compl).inter
      (hPfin.isOpen_biInter fun p hp => him p hp))
      ⟨⟨hyC rfl, hybad⟩, mem_iInter₂.2 fun p hp => ⟨p, (hO' p hp).2, hp.2⟩⟩)
  have hηU : tsupport η ⊆ U := hηs.trans fun z hz => hCU (interior_subset hz.1.1)
  have hηpos : 0 < ∫ z, η z := Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    hηd.continuous hηc (fun z => (hηr ⟨z, rfl⟩).1) (x := y) (by simp [hη1])
  obtain ⟨K', -, -, -, hint, -⟩ := hH.exists_integrableOn hU hηd.continuous hηc hηU
  classical
  refine ⟨∑ p ∈ hPfin.toFinset, (SignType.sign (J p) : ℤ), ?_⟩
  refine mul_right_cancel₀ hηpos.ne' ((hk η hηd hηc hηU).symm.trans ?_)
  have hsub : ⋃ p ∈ hPfin.toFinset, O' p ⊆ U := iUnion₂_subset fun p _ => fun x hx => hx.2.1
  rw [pullbackIntegral, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    hU.isOpen.measurableSet hsub ?_, Int.cast_sum, Finset.sum_mul,
    integral_biUnion_finset _ (fun p hp => ((hO' p (hPfin.mem_toFinset.1 hp)).1).measurableSet)
      ?_ fun p _ => hint.mono_set fun x hx => hx.2.1]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [hPfin.mem_toFinset] at hp
    have hJp : J p ≠ 0 := hreg p hp.1 hp.2
    have h := integral_image_eq_integral_abs_det_fderiv_smul volume (hO' p hp).1.measurableSet
      (fun x hx => (hd x hx.2.1).hasFDerivWithinAt)
      ((hinj p hp).mono (inter_subset_left.trans inter_subset_left)) η
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz =>
      image_eq_zero_of_notMem_tsupport fun hzs => hz (mem_iInter₂.1 (hηs hzs).2 p hp)] at h
    rw [h, ← integral_const_mul]
    refine setIntegral_congr_fun (hO' p hp).1.measurableSet fun x hx => ?_
    have hx' : 0 < J p * J x := hx.2.2
    rw [smul_eq_mul, ← mul_assoc]
    congr 1
    rcases lt_or_gt_of_ne hJp with hlt | hlt
    · rw [sign_neg hlt, abs_of_neg (neg_of_mul_pos_right hx' hlt.le)]
      simp [J]
    · rw [sign_pos hlt, abs_of_pos (pos_of_mul_pos_right hx' hlt.le)]
      simp [J]
  · intro p hp q hq hpq
    exact (hWdisj (by simpa using hp) (by simpa using hq) hpq).mono
      (inter_subset_left.trans inter_subset_right) (inter_subset_left.trans inter_subset_right)
  · intro x hx
    show J x * η (H x) = 0
    rw [image_eq_zero_of_notMem_tsupport (f := η) (x := H x) fun h => ?_, mul_zero]
    have h' := (hηs h).1
    refine h'.2 ⟨x, ⟨hKp x hx.1 (interior_subset h'.1), fun hxO => hx.2 ?_⟩, rfl⟩
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hxO
    exact mem_biUnion (hPfin.mem_toFinset.2 hp) hxp

omit hH in
/-- The pairing with a map equal to the identity. -/
theorem pullbackIntegral_id (h : ∀ x ∈ U, H x = x) {η : (Fin 4 → ℝ) → ℝ} (hs : tsupport η ⊆ U) :
    pullbackIntegral U H η = ∫ y, η y := by
  rw [pullbackIntegral, ← setIntegral_eq_integral_of_forall_compl_eq_zero (f := η) (s := U)
    fun y hy => image_eq_zero_of_notMem_tsupport fun h => hy (hs h)]
  refine setIntegral_congr_fun hU.isOpen.measurableSet fun x hx => ?_
  rw [(show H =ᶠ[𝓝 x] id from eventually_of_mem (hU.isOpen.mem_nhds hx) h).fderiv_eq, fderiv_id,
    h x hx]
  simp [ContinuousLinearMap.det]

omit hU hH in
/-- A composition of proper maps is proper. -/
theorem comp {H' : (Fin 4 → ℝ) → Fin 4 → ℝ} (hH' : IsProperConeMap U H') (hH : IsProperConeMap U H)
    :
    IsProperConeMap U (H' ∘ H) := by
  refine ⟨hH'.contDiffOn.comp hH.contDiffOn hH.mapsTo, hH'.mapsTo.comp hH.mapsTo,
    fun K hKU hK => ?_⟩
  obtain ⟨K', hK'U, hK', hp'⟩ := hH'.exists_compact K hKU hK
  obtain ⟨K'', hK''U, hK'', hp''⟩ := hH.exists_compact K' hK'U hK'
  exact ⟨K'', hK''U, hK'', fun x hx h => hp'' x hx (hp' _ (hH.mapsTo hx) h)⟩

/-- The pairing of a composition is the product. -/
theorem pullbackIntegral_comp {H' : (Fin 4 → ℝ) → Fin 4 → ℝ} (hH' : IsProperConeMap U H') {k k' : ℝ}
    (hk : ∀ η : (Fin 4 → ℝ) → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ U →
      pullbackIntegral U H η = k * ∫ y, η y)
    (hk' : ∀ η : (Fin 4 → ℝ) → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ U →
      pullbackIntegral U H' η = k' * ∫ y, η y)
    {η : (Fin 4 → ℝ) → ℝ} (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (hs : tsupport η ⊆ U) :
    pullbackIntegral U (H' ∘ H) η = k * k' * ∫ y, η y := by
  obtain ⟨K', hK'U, hK', hK'p⟩ := hH'.exists_compact _ hs hc
  set g : (Fin 4 → ℝ) → ℝ := U.indicator fun z => (fderiv ℝ H' z).det * η (H' z)
  have hgs : tsupport g ⊆ K' := by
    refine closure_minimal (fun z hz => ?_) hK'.isClosed
    by_contra hzK
    refine hz ?_
    show U.indicator _ z = 0
    by_cases hzU : z ∈ U
    · rw [Set.indicator_of_mem hzU,
        image_eq_zero_of_notMem_tsupport fun h => hzK (hK'p z hzU h), mul_zero]
    · exact Set.indicator_of_notMem hzU _
  have hdet : ContDiffOn ℝ ∞ (fun z => (fderiv ℝ H' z).det) U := by
    have hent : ∀ i j, ContDiffOn ℝ ∞ (fun z => fderiv ℝ H' z (Pi.single j 1) i) U := fun i j =>
      (contDiff_apply ℝ ℝ i).comp_contDiffOn
        ((hH'.contDiffOn.fderiv_of_isOpen hU.isOpen (by simp)).clm_apply contDiffOn_const)
    refine (ContDiffOn.sum (s := Finset.univ) fun (σ : Equiv.Perm (Fin 4)) _ =>
      (contDiffOn_const (c := ((Equiv.Perm.sign σ : ℤ) : ℝ))).mul
        (contDiffOn_prod (t := Finset.univ) fun i _ => hent (σ i) i)).congr fun z _ => ?_
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', Matrix.det_apply']
    simp [LinearMap.toMatrix'_apply]
  have hg : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ U
    · refine (((hdet.mul (hη.comp_contDiffOn hH'.contDiffOn)).contDiffAt
        (hU.isOpen.mem_nhds hz))).congr_of_eventuallyEq ?_
      filter_upwards [hU.isOpen.mem_nhds hz] with w hw
      exact Set.indicator_of_mem hw _
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hK'.isClosed.isOpen_compl.mem_nhds fun h => hz (hK'U h)] with w hw
      exact image_eq_zero_of_notMem_tsupport fun h => hw (hgs h)
  have hgc : HasCompactSupport g := hK'.of_isClosed_subset (isClosed_tsupport g) hgs
  calc pullbackIntegral U (H' ∘ H) η = pullbackIntegral U H g := by
        refine setIntegral_congr_fun hU.isOpen.measurableSet fun x hx => ?_
        have hHd := (hH.contDiffOn.differentiableOn (by simp)).differentiableAt
          (hU.isOpen.mem_nhds hx)
        have hH'd := (hH'.contDiffOn.differentiableOn (by simp)).differentiableAt
          (hU.isOpen.mem_nhds (hH.mapsTo hx))
        rw [fderiv_comp x hH'd hHd, show ((fderiv ℝ H' (H x)).comp (fderiv ℝ H x)).det =
          (fderiv ℝ H' (H x)).det * (fderiv ℝ H x).det from LinearMap.det_comp _ _]
        simp only [g, Set.indicator_of_mem (hH.mapsTo hx), Function.comp_apply]
        ring
    _ = k * ∫ z, g z := hk g hg hgc (hgs.trans hK'U)
    _ = k * k' * ∫ y, η y := by
        rw [mul_assoc, ← hk' η hη hc hs, MeasureTheory.integral_indicator hU.isOpen.measurableSet]
        rfl

omit hH in
/-- In a continuous proper family the multiple does not change. -/
theorem degree_eq_of_family {F : ℝ → (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, IsProperConeMap U (F s))
    (hFp : ∀ K ⊆ U, IsCompact K → ∃ K' ⊆ U, IsCompact K' ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, F s x ∈ K → x ∈ K')
    (hFc : ContinuousOn (fun p : ℝ × (Fin 4 → ℝ) => F p.1 p.2) (Icc 0 1 ×ˢ U))
    (hFd : ContinuousOn (fun p : ℝ × (Fin 4 → ℝ) => fderiv ℝ (F p.1) p.2) (Icc 0 1 ×ˢ U))
    {η : (Fin 4 → ℝ) → ℝ} (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (hs : tsupport η ⊆ U) :
    pullbackIntegral U (F 0) η = pullbackIntegral U (F 1) η := by
  obtain ⟨x₀, hx₀⟩ := hU.nonempty
  obtain ⟨ζ, hζs, hζc, hζd, hζr, hζ1⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (hU.isOpen.mem_nhds hx₀)
  have hζpos : 0 < ∫ y, ζ y := Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    hζd.continuous hζc (fun y => (hζr ⟨y, rfl⟩).1) (x := x₀) (by simp [hζ1])
  choose! k hk using fun s hs01 => (hF s hs01).exists_degree hU
  obtain ⟨K, hKU, hK, hKp⟩ := hFp _ hζs hζc
  set G : ℝ → (Fin 4 → ℝ) → ℝ := fun s x => (fderiv ℝ (F s) x).det * ζ (F s x)
  have hG : ContinuousOn (fun p : ℝ × (Fin 4 → ℝ) => G p.1 p.2) (Icc 0 1 ×ˢ K) :=
    ((ContinuousLinearMap.continuous_det.comp_continuousOn hFd).mul
      (hζd.continuous.comp_continuousOn hFc)).mono (prod_mono subset_rfl hKU)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hG
  have hval : ∀ s ∈ Icc (0 : ℝ) 1, (k s : ℝ) = (∫ x in K, G s x) / ∫ y, ζ y := fun s hs01 => by
    rw [eq_div_iff hζpos.ne', ← hk s hs01 ζ hζd hζc hζs]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.isOpen.measurableSet hKU
      fun x hx => ?_
    show (fderiv ℝ (F s) x).det * ζ (F s x) = 0
    rw [image_eq_zero_of_notMem_tsupport (f := ζ) fun h => hx.2 (hKp s hs01 x hx.1 h), mul_zero]
  have hsec : ∀ s ∈ Icc (0 : ℝ) 1, ContinuousOn (G s) K := fun s hs01 =>
    hG.comp (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨hs01, hx⟩
  have hcont : ContinuousOn (fun s => ∫ x in K, G s x) (Icc 0 1) := by
    refine MeasureTheory.continuousOn_of_dominated (bound := fun _ => M)
      (fun s hs01 => (hsec s hs01).aestronglyMeasurable hK.measurableSet)
      (fun s hs01 => (ae_restrict_iff' hK.measurableSet).2
        (.of_forall fun x hx => hM (s, x) ⟨hs01, hx⟩))
      (integrableOn_const hK.measure_lt_top.ne) ((ae_restrict_iff' hK.measurableSet).2
        (.of_forall fun x hx => ?_))
    exact hG.comp (continuousOn_id.prodMk continuousOn_const) fun s hs01 => ⟨hs01, hx⟩
  have hkc : ContinuousOn k (Icc (0 : ℝ) 1) :=
    Int.isClosedEmbedding_coe_real.isInducing.continuousOn_iff.2
      ((hcont.div_const _).congr hval)
  have hk01 := isPreconnected_Icc.constant hkc (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one)
  rw [hk 0 (left_mem_Icc.2 zero_le_one) η hη hc hs,
    hk 1 (right_mem_Icc.2 zero_le_one) η hη hc hs, hk01]

end IsProperConeMap

end Canon

end
