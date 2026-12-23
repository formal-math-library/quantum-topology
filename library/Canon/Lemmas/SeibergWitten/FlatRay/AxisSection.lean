/-
Vortex sections along a flat ray on which the field does not vanish.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.Winding
import Canon.Lemmas.SeibergWitten.FlatRay.Distances
import Canon.Lemmas.SeibergWitten.FlatRay.RayPart
import Canon.Lemmas.SeibergWitten.MovingField.Turn
import Canon.Lemmas.SeibergWitten.MovingField.VortexSection
import Canon.Lemmas.SeibergWitten.VortexPosition.Constants

/-!
# Vortex sections along a flat ray

Where the field does not vanish on a flat ray, the part of a solution along the field is a vortex
section at a small scale, for the complex structure given by the field, which is the standard one on
the ray. Over a point of the ray the form of its zeros has the integral `m` if the zeros wind `m`
times round the ray and are near it.

## Main results

* `SeibergWitten.FlatRay.fderiv_fieldStructure_rayVacuum`: the slope of the complex structure.
* `SeibergWitten.FlatRay.exists_isVortexSection_zoom`: vortex sections along a ray.
-/

open Complex EmbeddedContact Filter MeasureTheory Metric Set SeibergWitten.MovingField
open SeibergWitten.VortexPosition SeibergWitten.ZeroLine Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.FlatRay

variable {k : ℝ → ℝ}

private theorem contDiffAt_rayLength (hk : ContDiff ℝ ∞ k) {p : ℂ × ℂ} (h : 0 < rayFst k p) :
    ContDiffAt ℝ ∞ (rayLength k) p :=
  ContDiffAt.sqrt (((contDiff_rayFst hk).pow 2).add
    (contDiff_const.mul ((contDiff_raySnd hk).norm_sq ℝ))).contDiffAt (by positivity)

private theorem rayLength_add_pos {p : ℂ × ℂ} (h : 0 < rayFst k p) :
    0 < rayLength k p + rayFst k p :=
  add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) h

private theorem contDiffAt_rayVacuumFst (hk : ContDiff ℝ ∞ k) {p : ℂ × ℂ} (h : 0 < rayFst k p) :
    ContDiffAt ℝ ∞ (rayVacuumFst k) p :=
  ofRealCLM.contDiff.contDiffAt.comp p ((((contDiffAt_rayLength hk h).add
    (contDiff_rayFst hk).contDiffAt).div_const 2).sqrt (half_pos (rayLength_add_pos h)).ne')

private theorem rayVacuumFst_ne_zero {p : ℂ × ℂ} (h : 0 < rayLength k p + rayFst k p) :
    rayVacuumFst k p ≠ 0 :=
  ofReal_ne_zero.2 (Real.sqrt_pos.2 (half_pos h)).ne'

/-- The slope of the complex structure given by the field, on the ray. -/
theorem fderiv_fieldStructure_rayVacuum (hk : ContDiff ℝ ∞ k) {ζ : ℂ} (h : 0 < k ζ.im) (z : ℂ) :
    (fderiv ℝ (fieldStructure (rayVacuumFst k) (rayVacuumSnd k)) (ζ, 0) (0, z) (1, 0)).2 =
      (conj z - (deriv k ζ.im * z.re : ℝ)) / k ζ.im := by
  have hs := contDiffAt_rayVacuumFst hk (p := (ζ, 0)) h
  have h0 := rayLength_add_pos (p := (ζ, 0)) h
  have ht : ContDiffAt ℝ ∞ (rayVacuumSnd k) (ζ, 0) :=
    (contDiff_raySnd hk).contDiffAt.mul (hs.inv (rayVacuumFst_ne_zero h0))
  have hJ : DifferentiableAt ℝ (fieldStructure (rayVacuumFst k) (rayVacuumSnd k)) (ζ, 0) :=
    ((((contDiffOn_clm_apply.2 contDiffOn_fieldStructure).contDiffAt
      (isOpen_compl_singleton.mem_nhds fun h => rayVacuumFst_ne_zero h0 (congrArg Prod.fst h))).comp
        (f := fun p => (rayVacuumFst k p, rayVacuumSnd k p)) _ (hs.prodMk ht))).differentiableAt
          (by simp)
  have h1 : HasDerivAt (fun x : ℝ => (ζ, x • z)) (0, z) 0 :=
    (hasDerivAt_const _ _).prodMk (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const z)
  have h2 : HasDerivAt (fun x : ℝ => (fieldStructure (rayVacuumFst k) (rayVacuumSnd k)
      (ζ, x • z) (1, 0)).2) (fderiv ℝ (fieldStructure (rayVacuumFst k) (rayVacuumSnd k))
        (ζ, 0) (0, z) (1, 0)).2 0 := by
    have h3 := HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (ζ, x • z)) 0
      (by simpa using hJ.hasFDerivAt) h1
    exact ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0
      (h3.clm_apply (hasDerivAt_const _ _))).congr_deriv (by simp)
  have h3 (x : ℝ) : (fieldStructure (rayVacuumFst k) (rayVacuumSnd k) (ζ, x • z) (1, 0)).2 =
      x • ((conj z - (deriv k ζ.im * z.re : ℝ)) / rayLength k (ζ, x • z)) := by
    obtain ⟨h5, h6⟩ := norm_sq_rayVacuum (rayLength_add_pos (p := (ζ, x • z)) h)
    have h7 := norm_sq_add_norm_sq_eq_rayLength h5 h6
    have h8 (s t : ℂ × ℂ → ℂ) (p) : (fieldStructure s t p (1, 0)).2 =
        I / (‖s p‖ ^ 2 + ‖t p‖ ^ 2 : ℝ) * (2 * (conj (s p) * t p)) := by
      simp [fieldStructure, mul_assoc]
    have h9 : I * (2 * -(I / 2)) = 1 := by linear_combination -I_sq
    rw [h8, h7, h6, raySnd, real_smul, real_smul, map_mul, conj_ofReal, re_ofReal_mul]
    push_cast
    linear_combination (x * (conj z - (deriv k ζ.im : ℝ) * z.re) / rayLength k (ζ, x * z)) * h9
  have h4 : DifferentiableAt ℝ (fun x : ℝ => (conj z - (deriv k ζ.im * z.re : ℝ)) /
      (rayLength k (ζ, x • z) : ℂ)) 0 := by
    have h5 : 0 < rayFst k (ζ, (0 : ℝ) • z) := h
    have h6 : rayLength k (ζ, (0 : ℝ) • z) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    have h7 := DifferentiableAt.comp (g := rayLength k) (f := fun x : ℝ => (ζ, x • z)) 0
      ((contDiffAt_rayLength hk h5).differentiableAt (by simp)) h1.differentiableAt
    exact (differentiableAt_const _).div (ofRealCLM.differentiableAt.comp (0 : ℝ) h7)
      (ofReal_ne_zero.2 h6)
  have h5 := (hasDerivAt_id (0 : ℝ)).smul h4.hasDerivAt
  refine (h2.unique (h5.congr_of_eventuallyEq (.of_forall h3))).trans ?_
  simp [rayLength, rayFst, raySnd, Real.sqrt_sq h.le]

/-- Solutions with bounded mass, for multiples of the field. -/
private theorem exists_isThickSolution_div (D : ℝ) {a : ℝ} (ha : 0 < a) : ∃ D' : ℝ, ∀ {κ : ℝ}
    {U : Set (ℂ × ℂ)} {s t α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ},
    IsThickSolution s t α β A D κ U →
      let f := fun (η : ℂ × ℂ → ℂ) p => ((√a)⁻¹ : ℝ) * η p
      IsThickSolution (f s) (f t) (f α) (f β) A D' (a * κ) U := by
  obtain ⟨M, hM, hM₁, hM₂, hM₃⟩ : ∃ M, 1 ≤ M ∧ a ≤ M ∧ (√a)⁻¹ ≤ M ∧ a⁻¹ ≤ M := by
    have h1 : 0 < (√a)⁻¹ := by positivity
    have h2 : 0 < a⁻¹ := by positivity
    exact ⟨1 + a + (√a)⁻¹ + a⁻¹, by linarith, by linarith, by linarith, by linarith⟩
  refine ⟨D * M, ?_⟩
  intro κ U s t α β A h f
  have hD : 0 ≤ D := by simpa using h.integral_defect_le ∅ isCompact_empty (empty_subset U)
  have hDκ : 0 ≤ D * κ := by
    simpa using h.integral_curvature_le ∅ isCompact_empty (empty_subset U)
  have hf (η : ℂ × ℂ → ℂ) (p) : ‖f η p‖ ^ 2 = a⁻¹ * ‖η p‖ ^ 2 := by
    rw [norm_mul, norm_real, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, Real.sq_sqrt ha.le]
  have hf' (η θ : ℂ × ℂ → ℂ) (p) : conj (f η p) * f θ p = a⁻¹ * (conj (η p) * θ p) := by
    have h1 : ((√a : ℝ) : ℂ) ^ 2 = a := by rw [← ofReal_pow, Real.sq_sqrt ha.le]
    simp only [f, map_mul, conj_ofReal]
    push_cast
    rw [← h1]
    ring
  have hd (p) : defect (f s) (f t) (f α) (f β) p = a⁻¹ * defect s t α β p := by
    simp only [defect, hf]
    ring
  refine ⟨⟨h.isVacuumOn.isOpen, contDiffOn_const.mul h.isVacuumOn.contDiffOn_fst,
    contDiffOn_const.mul h.isVacuumOn.contDiffOn_snd, fun p hp => ?_, fun p hp n hn => ?_⟩,
    h.isSolutionOn.div_field ha (fun p hp => ?_) fun p hp => ?_, fun Q hQ hQU => ?_,
    fun Q hQ hQU => ?_⟩
  · rw [hf, hf, ← mul_add]
    have h1 : 1 ≤ M * a⁻¹ := by rwa [← div_eq_mul_inv, one_le_div ha]
    calc _ ≤ D * (‖s p‖ ^ 2 + ‖t p‖ ^ 2) := h.isVacuumOn.one_le p hp
      _ ≤ M * a⁻¹ * (D * (‖s p‖ ^ 2 + ‖t p‖ ^ 2)) := le_mul_of_one_le_left (by positivity) h1
      _ = _ := by ring
  · have h1 {η : ℂ × ℂ → ℂ} (hη : ContDiffOn ℝ ∞ η U) (h1 : ‖iteratedFDeriv ℝ n η p‖ ≤ D) :
        ‖iteratedFDeriv ℝ n (f η) p‖ ≤ D * M := by
      have h2 := iteratedFDeriv_const_smul_apply' (a := (√a)⁻¹) (i := n)
        ((hη.contDiffAt (h.isVacuumOn.isOpen.mem_nhds hp)).of_le (mod_cast le_top))
      have h3 : f η = fun p => (√a)⁻¹ • η p := rfl
      rw [h3, h2, norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]
      gcongr
    exact ⟨h1 h.isVacuumOn.contDiffOn_fst (h.isVacuumOn.norm_iteratedFDeriv_le p hp n hn).1,
      h1 h.isVacuumOn.contDiffOn_snd (h.isVacuumOn.norm_iteratedFDeriv_le p hp n hn).2⟩
  · rw [hf, hf]
    field_simp
  · rw [hf', ofReal_inv, mul_inv_cancel_left₀ (ofReal_ne_zero.2 ha.ne')]
  · simp only [hd, abs_mul, abs_of_pos (inv_pos.2 ha)]
    have h1 (p) : a * κ * (a⁻¹ * |defect s t α β p|) = κ * |defect s t α β p| := by
      field_simp
    simp only [h1]
    exact (h.integral_defect_le Q hQ hQU).trans (le_mul_of_one_le_right hD hM)
  · have h1 : 1 ≤ M * a := by rwa [← div_le_iff₀ ha, one_div]
    calc _ ≤ D * κ := h.integral_curvature_le Q hQ hQU
      _ ≤ M * a * (D * κ) := le_mul_of_one_le_left hDκ h1
      _ = _ := by ring

/-- Solutions with bounded mass at another scale. -/
private theorem exists_isThickSolution_zoom (D : ℝ) {l : ℝ} (hl : 0 < l) : ∃ D' : ℝ, ∀ {κ : ℝ}
    {U : Set (ℂ × ℂ)} {s t α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ},
    IsThickSolution s t α β A D κ U → IsThickSolution (zoomSection 0 l s) (zoomSection 0 l t)
      (zoomSection 0 l α) (zoomSection 0 l β) (zoomForm 0 l A) D' (l ^ 3 * κ)
        ((fun p => l • p) ⁻¹' U) := by
  obtain ⟨D₁, h1⟩ := exists_isThickSolution_comp_turn D hl
  obtain ⟨D₂, h2⟩ := exists_isThickSolution_div D₁ hl
  refine ⟨D₂, fun {κ U s t α β A} h => ?_⟩
  have h3 := h2 (h1 (a := 1) (b := 0) 0 (by simp) h)
  have h4 : turn 1 0 = .id ℝ (ℂ × ℂ) := by
    ext x <;> simp [turn_apply]
  have h5 (x : ℂ × ℂ) : ((0 : ℂ), (0 : ℂ)) + l • x = l • x := zero_add _
  simp only [h4, map_one, one_mul, map_zero, zero_mul, add_zero, sub_zero, zero_add,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_id] at h3
  unfold zoomSection zoomForm
  simp only [h5]
  convert h3 using 1
  ring

/-- If the zeros are near the ray, then their number over a point is the number of turns. -/
private theorem integral_windingForm_eq {m : ℕ} {D κ l : ℝ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}
    {α β : ℂ × ℂ → ℂ} (h : IsAxisSolution m D 2 κ k A α β) (hl : 0 < l) (hl' : l ≤ 1)
    (hm : ∀ p ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 2, ‖rayPart k α β p‖ ^ 2 < 3 / 4 → ‖p.2‖ ≤ l / 2) :
    ∫ z in ball 0 1, windingForm (fun p => rayPart k α β (l • p)) (zoomForm 0 l A) (0, z)
      ![(0, 1), (0, I)] = m := by
  obtain ⟨ξ, hξ, hξ'⟩ := h.exists_phase
  let U : Set (ℂ × ℂ) := (fun p => l • p) ⁻¹' (ball 0 2 ×ˢ ball 0 2)
  have hU : IsOpen U := (isOpen_ball.prod isOpen_ball).preimage (by fun_prop)
  have hu₀ : ContDiffOn ℝ ∞ (rayPart k α β) (ball 0 2 ×ˢ ball 0 2) :=
    h.isThickSolution.isVacuumOn.contDiffOn_firstPart h.isThickSolution.isSolutionOn
  have hu : ContDiffOn ℝ ∞ (fun p => rayPart k α β (l • p)) U :=
    hu₀.comp (contDiff_const_smul l).contDiffOn fun _ hp => hp
  have hA : ContDiffOn ℝ ∞ (zoomForm 0 l A) U := by
    have h1 : ContDiffOn ℝ ∞ (fun p => A (l • p)) U :=
      h.isThickSolution.isSolutionOn.contDiffOn_form.comp (contDiff_const_smul l).contDiffOn
        fun _ hp => hp
    exact (h1.const_smul l).congr fun p _ => congrArg (fun q => l • A q) (zero_add (l • p))
  let R : ℝ := 3 / (2 * l)
  have hlR : l * R = 3 / 2 := by
    simp only [R]
    field_simp
  have hR : 1 ≤ R := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  let q (θ : ℝ) : ℂ × ℂ := (0, (3 / 2 : ℝ) * exp (θ * I))
  have hq : Continuous q := by fun_prop
  have hq2 (θ : ℝ) : ‖(q θ).2‖ = 3 / 2 := by
    simp [q, norm_exp_ofReal_mul_I]
  have hq1 (θ : ℝ) : q θ ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 2 :=
    ⟨by simp [q], mem_ball_zero_iff.2 (by rw [hq2]; norm_num)⟩
  have hq0 (θ : ℝ) : q θ ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) 2 :=
    ⟨by simp [q], (hq1 θ).2⟩
  have hw (θ : ℝ) : 3 / 4 ≤ ‖rayPart k α β (q θ)‖ ^ 2 :=
    h.le_norm_sq _ (hq0 θ) (by rw [hq2]; norm_num)
  have hw0 (θ : ℝ) : ‖rayPart k α β (q θ)‖ ≠ 0 := fun h1 => by
    have := hw θ
    rw [h1] at this
    norm_num at this
  let ψ (θ : ℝ) : ℂ := Real.log ‖rayPart k α β (q θ)‖ + m * θ * I + I * ξ (q θ)
  have hψ : Continuous ψ := by
    have h1 : Continuous fun θ => rayPart k α β (q θ) := hu₀.continuousOn.comp_continuous hq hq0
    have h2 : Continuous fun θ => ξ (q θ) :=
      hξ.continuousOn.comp_continuous hq fun θ => ⟨hq1 θ, by rw [hq2]; norm_num⟩
    exact ((continuous_ofReal.comp (h1.norm.log hw0)).add (by fun_prop)).add
      (continuous_const.mul (continuous_ofReal.comp h2))
  have hψq (θ : ℝ) : rayPart k α β (q θ) = exp (ψ θ) := by
    have h1 := hξ' (q θ) (hq1 θ) (by rw [hq2]; norm_num)
    have h2 : exp (Real.log ‖rayPart k α β (q θ)‖) = ‖rayPart k α β (q θ)‖ := by
      rw [← ofReal_exp, Real.exp_log ((norm_nonneg _).lt_of_ne' (hw0 θ))]
    have h3 : ((3 / 2 : ℝ) : ℂ) ^ m ≠ 0 := by simp
    rw [hq2, mul_pow, ← exp_nat_mul] at h1
    rw [exp_add, exp_add, h2, mul_assoc (m : ℂ)]
    refine mul_right_cancel₀ h3 (h1.trans ?_)
    ring
  have hD (θ : ℝ) : l • ((0 : ℂ), R • exp (θ * I)) = q θ := by
    rw [Prod.smul_mk, smul_zero, smul_smul, hlR, real_smul]
  have hDU (z : ℂ) (hz : z ∈ closedBall 0 1) : ((0 : ℂ), R • z) ∈ U := by
    refine ⟨by simp, mem_ball_zero_iff.2 ?_⟩
    rw [Prod.smul_snd, smul_smul, hlR, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [mem_closedBall_zero_iff.1 hz]
  have h1 := sub_eq_integral_windingForm hU hu hA (D := fun z => (0, R • z))
    (contDiff_const.prodMk (contDiff_const_smul R)) hDU hψ fun θ => by
      rw [hD]
      exact ⟨hw θ, hψq θ⟩
  have h2 : ψ (2 * Real.pi) - ψ 0 = 2 * Real.pi * I * m := by
    have h3 : q (2 * Real.pi) = q 0 := by simp [q]
    simp only [ψ, h3]
    push_cast
    ring
  have h3 (z v : ℂ) : fderiv ℝ (fun z : ℂ => ((0 : ℂ), R • z)) z v = R • (0, v) := by
    have h4 : HasFDerivAt (fun z : ℂ => ((0 : ℂ), R • z)) ((0 : ℂ →L[ℝ] ℂ).prod (R • .id ℝ ℂ)) z :=
      (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_id z).const_smul R)
    rw [h4.fderiv]
    simp
  let f (z : ℂ) : ℝ := windingForm (fun p => rayPart k α β (l • p)) (zoomForm 0 l A) (0, z)
    ![(0, 1), (0, I)]
  have h4 (z : ℂ) : windingForm (fun p => rayPart k α β (l • p)) (zoomForm 0 l A) (0, R • z)
      ![fderiv ℝ (fun z : ℂ => ((0 : ℂ), R • z)) z 1,
        fderiv ℝ (fun z : ℂ => ((0 : ℂ), R • z)) z I] = R ^ 2 * f (R • z) := by
    have h5 : ![R • ((0 : ℂ), (1 : ℂ)), R • (0, I)] = fun i => R • ![(0, 1), (0, I)] i :=
      funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    rw [h3, h3, h5, ContinuousAlternatingMap.map_smul_univ]
    simp [f]
  have h5 : ∫ z in ball 0 1, R ^ 2 * f (R • z) = ∫ z in ball 0 R, f z := by
    rw [integral_const_mul, Measure.setIntegral_comp_smul_of_pos _ _ _ (by positivity),
      Complex.finrank_real_complex, smul_unitBall_of_pos (by positivity), smul_eq_mul,
      mul_inv_cancel_left₀ (by positivity)]
  have h6 : ∫ z in ball 0 1, f z = ∫ z in ball 0 R, f z := by
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball
      (ball_subset_ball hR) fun z hz => ?_).symm
    have h7 : ‖(l • ((0 : ℂ), z)).2‖ = l * ‖z‖ := by
      rw [Prod.smul_snd, norm_smul, Real.norm_of_nonneg hl.le]
    have h8 : l * ‖z‖ < 3 / 2 := hlR ▸ mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hz.1) hl
    have h9 : 1 ≤ ‖z‖ := by simpa using hz.2
    have h10 : l • ((0 : ℂ), z) ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 2 :=
      ⟨by simp, mem_ball_zero_iff.2 (h7.trans_lt (h8.trans (by norm_num)))⟩
    refine (congrArg (fun B => B ![(0, 1), (0, I)]) (windingForm_eq_zero hU hu hA (p := (0, z))
      ⟨by simp, h10.2⟩ ?_)).trans rfl
    by_contra! h11
    have := hm _ h10 h11
    rw [h7] at this
    nlinarith
  simp only [h4, h5, h2] at h1
  have h7 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  exact h6.trans (ofReal_injective (mul_left_cancel₀ h7 h1)).symm

/-- **Vortex sections along a ray**: the part of the spinor along the field, near the ray. -/
theorem exists_isVortexSection_zoom {δ l : ℝ} (hδ : δ ≤ 1 / 100) (hl : 0 < l) (hlδ : 400 * l ≤ δ)
    (D : ℝ) : ∃ K : ℝ, 0 < K ∧ ∀ {m : ℕ} {κ : ℝ} {k : ℝ → ℝ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}
      {α β : ℂ × ℂ → ℂ}, K ≤ κ → IsFlatProfile δ 2 k → (∀ t, |t| < 2 → δ / 4 ≤ k t) →
      IsAxisSolution m D 2 κ k A α β →
      let s := rayVacuumFst (zoomProfile 0 l k)
      let t := rayVacuumSnd (zoomProfile 0 l k)
      let u := fun p => rayPart k α β (l • p)
      let r := 2 * (l ^ 3 * κ)
      IsAlongAxis (fieldStructure s t) K ∧
        IsVortexSection (fieldStructure s t) K r (ball 0 2) u (zoomForm 0 l A) ∧
        HasSmallTorsion (fieldStructure s t) K r (ball 0 2) u (zoomForm 0 l A) ∧
        HasVortexTrace (fieldFrame s t) K r (ball 0 2) u (zoomForm 0 l A) ∧
        ∫ p in ball 0 2, ‖windingForm u (zoomForm 0 l A) p‖ ≤ K ∧
        ((∀ p ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 2, ‖rayPart k α β p‖ ^ 2 < 3 / 4 → ‖p.2‖ ≤ l / 2) →
          ∫ z in ball 0 1, windingForm u (zoomForm 0 l A) (0, z) ![(0, 1), (0, I)] = m) := by
  obtain ⟨D', H₁⟩ := exists_isThickSolution_zoom D hl
  obtain ⟨K, hK, H₂⟩ := exists_isVortexSection D' one_pos
  obtain ⟨C, H₃⟩ := exists_norm_iteratedFDeriv_le (contDiffOn_clm_apply.2 contDiffOn_fieldStructure)
    D'
  refine ⟨K / l ^ 3 + 2 * K + |C|, by positivity, ?_⟩
  intro m κ k A α β hκ hk hk' h s t u r
  have h0 : 0 < δ := by linarith
  have h1 : IsThickSolution s t (zoomSection 0 l α) (zoomSection 0 l β) (zoomForm 0 l A) D'
      (l ^ 3 * κ) ((fun p => l • p) ⁻¹' (ball 0 2 ×ˢ ball 0 2)) := by
    have h1 := H₁ h.isThickSolution
    rwa [← rayVacuumFst_zoom hl 0, ← rayVacuumSnd_zoom hl 0] at h1
  have hu : u = firstPart s t (zoomSection 0 l α) (zoomSection 0 l β) := by
    funext p
    refine Eq.trans ?_ (rayPart_zoom hl 0 α β p).symm
    exact congrArg (rayPart k α β) (zero_add (l • p)).symm
  have hl3 : 0 < l ^ 3 := by positivity
  have hκ' : K ≤ l ^ 3 * κ := by
    rw [← div_le_iff₀' hl3]
    linarith [abs_nonneg C]
  have hr : 0 < r := mul_pos two_pos (hK.trans_le hκ')
  have hlb {p : ℂ × ℂ} {c : ℝ} (hp : ‖p‖ < c) : ‖(l • p).1‖ < l * c ∧ ‖(l • p).2‖ < l * c := by
    rw [Prod.smul_fst, Prod.smul_snd, norm_smul, norm_smul, Real.norm_of_nonneg hl.le]
    exact ⟨mul_lt_mul_of_pos_left ((norm_fst_le p).trans_lt hp) hl,
      mul_lt_mul_of_pos_left ((norm_snd_le p).trans_lt hp) hl⟩
  have hU {p : ℂ × ℂ} (hp : ‖p‖ < 3) : l • p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) 2 :=
    have h8 : l * 3 < 2 := by linarith
    ⟨mem_ball_zero_iff.2 ((hlb hp).1.trans h8), mem_ball_zero_iff.2 ((hlb hp).2.trans h8)⟩
  have hst {p : ℂ × ℂ} (hp : ‖p‖ < 3) : 100 ≤ ‖s p‖ ^ 2 ∧ 20 * ‖t p‖ ≤ ‖s p‖ := by
    have hk1 : IsFlatProfile (1 / 100) 2 k :=
      ⟨hk.contDiff, fun t ht n hn => (hk.abs_iteratedDeriv_le t ht n hn).trans hδ⟩
    have e1 : rayFst (zoomProfile 0 l k) p = l⁻¹ * rayFst k ((0, 0) + l • p) :=
      rayFst_zoomProfile 0 p
    have e2 : raySnd (zoomProfile 0 l k) p = l⁻¹ • raySnd k ((0, 0) + l • p) :=
      raySnd_zoomProfile 0 p hl.ne'
    have e3 : ((0 : ℂ), (0 : ℂ)) + l • p = l • p := zero_add _
    rw [e3] at e1 e2
    have h7 : 100 ≤ rayFst (zoomProfile 0 l k) p := by
      rw [e1, ← div_eq_inv_mul, le_div_iff₀ hl]
      have := hk' (l • p).1.im ((abs_im_le_norm _).trans_lt (mem_ball_zero_iff.1 (hU hp).1))
      exact le_trans (by linarith) this
    have h8 : ‖raySnd (zoomProfile 0 l k) p‖ ≤ 2 := by
      have h9 := (hk1.norm_raySnd_bounds (mem_ball_zero_iff.1 (hU hp).1)).2
      rw [e2, norm_smul, norm_inv, Real.norm_of_nonneg hl.le, inv_mul_le_iff₀ hl]
      linarith [(hlb hp).2]
    obtain ⟨h9, h10⟩ : ‖s p‖ ^ 2 - ‖t p‖ ^ 2 = _ ∧ conj (s p) * t p = _ :=
      norm_sq_rayVacuum (rayLength_add_pos (k := zoomProfile 0 l k) (p := p) (by linarith))
    have h11 := congrArg norm h10
    rw [norm_mul, norm_conj] at h11
    constructor
    · linarith [sq_nonneg ‖t p‖]
    · by_contra! h12
      nlinarith [norm_nonneg (s p), norm_nonneg (t p), sq_nonneg ‖t p‖]
  have h23 {p : ℂ × ℂ} (hp : p ∈ ball 0 2) : ‖p‖ < 3 :=
    (mem_ball_zero_iff.1 hp).trans (by norm_num)
  obtain ⟨h2, h3, h4, h5, h6⟩ := H₂ (l ^ 3 * κ) hκ' h1 isOpen_ball isBounded_ball (V := ball 0 2)
    (fun p hp q hq => hU (by
      have h8 := mem_closedBall_iff_norm.1 hq
      have h9 := mem_ball_zero_iff.1 hp
      have h10 := norm_le_norm_add_norm_sub' q p
      linarith)) fun p hp => (hst (h23 hp)).2
  rw [← hu] at h3 h4 h5 h6
  have hK' : 2 * |K| ≤ K / l ^ 3 + 2 * K + |C| := by
    rw [abs_of_pos hK]
    have : 0 < K / l ^ 3 := by positivity
    linarith [abs_nonneg C]
  have hK'' : K ≤ K / l ^ 3 + 2 * K + |C| := by linarith [le_abs_self K, abs_nonneg K]
  refine ⟨⟨?_, h2.of_le hK'', fun ζ hζ x => ?_, fun p hp => ?_⟩, h3.of_le hr hK',
    h4.of_le h3.contDiffOn.continuousOn hr hK.le hK'', h5.of_le hr.le hK'', h6.trans hK'',
    fun hm => ?_⟩
  · exact (H₃ h1.isVacuumOn).1.mono fun p hp => hU (h23 hp)
  · have h7 : t (ζ, 0) = 0 := by simp [t, rayVacuumSnd, raySnd]
    have h8 : (‖s (ζ, 0)‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 fun h8 => by
      have := (hst (p := (ζ, 0)) (by simpa using hζ.trans (by norm_num))).1
      rw [h8] at this
      norm_num at this
    ext <;> simp [fieldStructure, h7] <;> field_simp
  · exact ((H₃ h1.isVacuumOn).2 p (hU (h23 hp)) 2 (by norm_num)).trans (by
      have : 0 < K / l ^ 3 := by positivity
      linarith [le_abs_self C])
  · exact integral_windingForm_eq h hl (by linarith) hm

end SeibergWitten.FlatRay
