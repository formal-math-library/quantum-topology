/-
Diffeomorphisms of the plane without two points that exchange the ends rigidly.
-/
import Canon.Lemmas.Manifold3.SeifertBlocks.Flattening
import Canon.Lemmas.Manifold3.Brieskorn.SeifertBlocks
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Swaps of the ends of the pants

The inversion and the reflection of the plane without `0` and `1`, bent near the end they fix,
permute the flattened circles near the ends rigidly, and so does every composite. On the pants
of Seifert blocks they give diffeomorphisms that carry the circles deep in one end onto those of
another, commute with conjugation and keep the orientation.

## Main results

* `Manifold3.SeifertBlocks.exists_pants_swap`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace Manifold3.SeifertBlocks

/-- A cut-off of the plane: `1` on the unit disc and `0` off the disc of radius `3/2`. -/
def planeCut (z : ℂ) : ℝ :=
  Real.smoothTransition (2 - ‖z‖ ^ 2)

theorem contDiff_planeCut : ContDiff ℝ ∞ planeCut :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

theorem planeCut_of_le {z : ℂ} (hz : ‖z‖ ≤ 1) : planeCut z = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg z])

theorem planeCut_of_ge {z : ℂ} (hz : 3 / 2 ≤ ‖z‖) : planeCut z = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith)

theorem planeCut_conj (z : ℂ) : planeCut (conj z) = planeCut z := by
  rw [planeCut, planeCut, RCLike.norm_conj]

theorem planeCut_mem (z : ℂ) : planeCut z ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem exists_fderiv_planeCut_le : ∃ C, 0 ≤ C ∧ ∀ z, ‖fderiv ℝ planeCut z‖ ≤ C := by
  have hc : Continuous (fderiv ℝ planeCut) := contDiff_planeCut.continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support
    (HasCompactSupport.intro' (isCompact_closedBall (0 : ℂ) 2) isClosed_closedBall fun z hz => by
      rw [mem_closedBall_zero_iff, not_le] at hz
      have he : planeCut =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
          (show 3 / 2 < ‖z‖ by linarith)] with w hw
        exact planeCut_of_ge hw.le
      rw [he.fderiv_eq]
      simp)
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

/-- A map with small differential, added to the identity, is a bijection of invertible
differential. -/
theorem bijective_add_small {f : ℂ → ℂ} (hf : Differentiable ℝ f)
    (hb : ∀ z, ‖fderiv ℝ f z‖ ≤ 1 / 2) :
    Bijective (fun z => z + f z) ∧ ∀ z, Bijective (fderiv ℝ (fun w => w + f w) z) := by
  have hl : LipschitzWith (1 / 2) f := lipschitzWith_of_nnnorm_fderiv_le hf fun z => by
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    simpa using hb z
  refine ⟨⟨fun z w h => ?_, fun y => ?_⟩, fun z => ?_⟩
  · have h1 := hl.dist_le_mul z w
    rw [dist_eq_norm, dist_eq_norm, show f z - f w = -(z - w) by
      simp only at h; linear_combination h, norm_neg] at h1
    simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at h1
    exact sub_eq_zero.1 (norm_eq_zero.1 (by linarith [norm_nonneg (z - w)]))
  · have hc : ContractingWith (1 / 2) fun z => y - f z :=
      ⟨by rw [← NNReal.coe_lt_coe]; norm_num,
        LipschitzWith.of_dist_le_mul fun z w => by
          rw [dist_sub_left]
          exact hl.dist_le_mul z w⟩
    refine ⟨ContractingWith.fixedPoint _ hc, ?_⟩
    have h : y - f (ContractingWith.fixedPoint _ hc) = ContractingWith.fixedPoint _ hc :=
      hc.fixedPoint_isFixedPt
    linear_combination -h
  · rw [fderiv_fun_add (f := fun w : ℂ => w) differentiableAt_fun_id (hf z), fderiv_fun_id]
    refine (fun hinj => ⟨hinj, (LinearMap.injective_iff_surjective
      (f := (_ : ℂ →L[ℝ] ℂ).toLinearMap)).1 hinj⟩) ?_
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    simp only [add_apply, ContinuousLinearMap.id_apply] at hv
    have h1 := (fderiv ℝ f z).le_opNorm v
    rw [show fderiv ℝ f z v = -v by linear_combination hv, norm_neg] at h1
    exact norm_eq_zero.1 (by nlinarith [hb z, norm_nonneg v])

/-- A differential invertible on a connected open set and positive somewhere in it is positive
everywhere in it. -/
theorem det_fderiv_pos_of_isPreconnected {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → E} {s : Set E} (hs : IsOpen s) (hc : IsPreconnected s)
    (hf : ContDiffOn ℝ 1 f s) (hbij : ∀ z ∈ s, Bijective (fderiv ℝ f z)) {z₀ : E} (hz₀ : z₀ ∈ s)
    (hpos : 0 < (fderiv ℝ f z₀).det) {z : E} (hz : z ∈ s) : 0 < (fderiv ℝ f z).det := by
  have hcont : ContinuousOn (fun w => (fderiv ℝ f w).det) s :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (hf.continuousOn_fderiv_of_isOpen hs le_rfl)
  have hne : ∀ w ∈ s, (fderiv ℝ f w).det ≠ 0 := fun w hw h =>
    (LinearMap.bot_lt_ker_of_det_eq_zero h).ne'
      (LinearMap.ker_eq_bot.2 (hbij w hw).1)
  by_contra hle
  obtain ⟨w, hw, hw0⟩ := hc.intermediate_value hz hz₀ hcont ⟨not_lt.1 hle, hpos.le⟩
  exact hne w hw hw0

/-- The determinant of a composite with a positive one on either side. -/
theorem det_fderiv_comp_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → E} {z : E} (hf : DifferentiableAt ℝ f (g z)) (hg : DifferentiableAt ℝ g z)
    (hfp : 0 < (fderiv ℝ f (g z)).det) (hgp : 0 < (fderiv ℝ g z).det) :
    0 < (fderiv ℝ (f ∘ g) z).det := by
  rw [fderiv_comp z hf hg, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp]
  exact mul_pos hfp hgp

/-- A diffeomorphism of the plane without `0` and `1` that permutes the flattened circles near
the ends by `e`, turned by the multiples `s` of half a turn, commutes with conjugation and keeps
the orientation. -/
structure IsFlatSwap (f : ℂ → ℂ) (e : Fin 3 → Fin 3) (s : Fin 3 → ℤ) : Prop where
  /-- The map is smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ f {0, 1}ᶜ
  /-- The map is a bijection of the plane without the two points. -/
  bijOn : BijOn f {0, 1}ᶜ {0, 1}ᶜ
  /-- The differential is invertible and positive. -/
  det_pos : ∀ z ∈ ({0, 1}ᶜ : Set ℂ), 0 < (fderiv ℝ f z).det
  /-- The map commutes with conjugation. -/
  map_conj : ∀ z, f (conj z) = conj (f z)
  /-- Near the ends the circles go rigidly to circles. -/
  ends : ∃ u₀ ≤ (0 : ℝ), ∀ j, ∀ u ≤ u₀, ∀ χ,
    f (flatCircle (fun _ => 1) j u χ) = flatCircle (fun _ => 1) (e j) u (χ + s j * π)

theorem isOpen_plane : IsOpen ({0, 1}ᶜ : Set ℂ) :=
  ((finite_singleton _).insert _).isClosed.isOpen_compl

theorem IsFlatSwap.comp {f g : ℂ → ℂ} {e e' : Fin 3 → Fin 3} {s s' : Fin 3 → ℤ}
    (hf : IsFlatSwap f e s) (hg : IsFlatSwap g e' s') :
    IsFlatSwap (f ∘ g) (e ∘ e') fun j => s' j + s (e' j) where
  contDiffOn := hf.contDiffOn.comp hg.contDiffOn hg.bijOn.mapsTo
  bijOn := hf.bijOn.comp hg.bijOn
  det_pos z hz := det_fderiv_comp_pos
    ((hf.contDiffOn.contDiffAt (isOpen_plane.mem_nhds (hg.bijOn.mapsTo hz))).differentiableAt
      (by simp))
    ((hg.contDiffOn.contDiffAt (isOpen_plane.mem_nhds hz)).differentiableAt (by simp))
    (hf.det_pos _ (hg.bijOn.mapsTo hz)) (hg.det_pos z hz)
  map_conj z := by simp [hg.map_conj, hf.map_conj]
  ends := by
    obtain ⟨u, hu0, hu⟩ := hf.ends
    obtain ⟨v, hv0, hv⟩ := hg.ends
    refine ⟨min u v, (min_le_left _ _).trans hu0, fun j w hw χ => ?_⟩
    rw [comp_apply, hv j w (hw.trans (min_le_right _ _)), hu _ w (hw.trans (min_le_left _ _))]
    simp only [comp_apply, Int.cast_add]
    ring_nf

theorem flatCircle_one {u : ℝ} (hu : u ≤ 0) (j : Fin 3) (χ : ℝ) :
    flatCircle (fun _ => 1) j u χ = ![((4 * Real.exp (-u) : ℝ) : ℂ) * Complex.exp (χ * Complex.I),
      ((Real.exp u / 4 : ℝ) : ℂ) * Complex.exp (-(χ : ℂ) * Complex.I),
      1 + ((Real.exp u / 4 : ℝ) : ℂ) * Complex.exp (-(χ : ℂ) * Complex.I)] j := by
  fin_cases j <;>
    simp [flatCircle, innerProfile_of_nonpos one_pos hu, outerProfile_of_nonpos one_pos hu] <;>
    ring

/-- The bend of the inversion near `1`. -/
def invBend (r : ℝ) (η : ℂ) : ℂ :=
  (planeCut ((r⁻¹ : ℝ) * η) : ℂ) * (η ^ 2 / (1 - η))

theorem invBend_of_ge {r : ℝ} (hr : 0 < r) {η : ℂ} (h : 3 / 2 * r ≤ ‖η‖) : invBend r η = 0 := by
  rw [invBend, planeCut_of_ge, Complex.ofReal_zero, zero_mul]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
  field_simp
  linarith

theorem exists_invBend_small :
    ∃ r, 0 < r ∧ r ≤ 1 / 8 ∧ ContDiff ℝ ∞ (invBend r) ∧ ∀ η, ‖fderiv ℝ (invBend r) η‖ ≤ 1 / 2 := by
  obtain ⟨C, hC0, hC⟩ := exists_fderiv_planeCut_le
  set r : ℝ := 1 / (9 * C + 40) with hr
  have hr0 : 0 < r := by positivity
  have hr8 : r ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hfar : ∀ η : ℂ, 3 / 2 * r < ‖η‖ → invBend r =ᶠ[𝓝 η] fun _ => 0 := fun η hη => by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hη] with w hw
    exact invBend_of_ge hr0 hw.le
  have hne : ∀ η : ℂ, ‖η‖ ≤ 3 / 2 * r → 1 - η ≠ 0 := fun η hη h => by
    rw [← sub_eq_zero.1 h] at hη
    simp at hη
    linarith
  set L : ℂ →L[ℝ] ℂ := (r⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℂ
  have hcut : ContDiff ℝ ∞ fun η : ℂ => planeCut ((r⁻¹ : ℝ) * η) :=
    contDiff_planeCut.comp (contDiff_const.mul contDiff_id)
  have hat : ∀ η : ℂ, ‖η‖ ≤ 3 / 2 * r → ContDiffAt ℝ ∞ (invBend r) η := fun η hη =>
    (Complex.ofRealCLM.contDiff.comp hcut).contDiffAt.mul
      (((contDiffAt_fun_id (𝕜 := ℂ)).pow 2).div (contDiffAt_const.sub contDiffAt_fun_id) (hne η hη)
        |>.restrict_scalars ℝ)
  refine ⟨r, hr0, hr8, contDiff_iff_contDiffAt.2 fun η => ?_, fun η => ?_⟩
  · by_cases hη : ‖η‖ ≤ 3 / 2 * r
    · exact hat η hη
    · exact contDiffAt_const.congr_of_eventuallyEq (hfar η (not_le.1 hη))
  by_cases hη : ‖η‖ ≤ 3 / 2 * r
  swap
  · rw [(hfar η (not_le.1 hη)).fderiv_eq]
    simp
  have h1 : HasFDerivAt (fun w : ℂ => planeCut ((r⁻¹ : ℝ) * w))
      ((fderiv ℝ planeCut ((r⁻¹ : ℝ) * η)).comp L) η := by
    refine ((contDiff_planeCut.differentiable (by simp) _).hasFDerivAt.comp η
      (f := fun w : ℂ => ((r⁻¹ : ℝ) : ℂ) * w) ?_)
    have hL : (fun w : ℂ => ((r⁻¹ : ℝ) : ℂ) * w) = L := by
      funext w
      simp [L, Complex.real_smul]
    rw [hL]
    exact L.hasFDerivAt
  have h2 : HasDerivAt (fun w : ℂ => w ^ 2 / (1 - w)) ((2 * η * (1 - η) + η ^ 2) / (1 - η) ^ 2) η := by
    refine ((hasDerivAt_pow 2 η).div ((hasDerivAt_id η).const_sub 1) (hne η hη)).congr_deriv ?_
    simp
  have h3 : HasFDerivAt (invBend r) _ η :=
    (Complex.ofRealCLM.hasFDerivAt.comp η h1).mul (h2.hasFDerivAt.restrictScalars ℝ)
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
  rw [h3.fderiv]
  set a := planeCut ((r⁻¹ : ℝ) * η)
  simp only [add_apply, smul_apply, comp_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, smul_eq_mul, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply]
  have hlow : 3 / 4 ≤ ‖1 - η‖ := by
    have := norm_sub_norm_le (1 : ℂ) η
    rw [norm_one] at this
    linarith
  have hd : ‖(fderiv ℝ planeCut ((r⁻¹ : ℝ) * η)) (L v)‖ ≤ C * (r⁻¹ * ‖v‖) := by
    refine ((fderiv ℝ planeCut _).le_opNorm _).trans (mul_le_mul (hC _) ?_ (norm_nonneg _) hC0)
    rw [show L v = r⁻¹ • v from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr0.le)]
  have hg : ‖η ^ 2 / (1 - η)‖ ≤ 3 * r ^ 2 := by
    rw [norm_div, norm_pow, div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg η, sq_nonneg r]
  have hg' : ‖(2 * η * (1 - η) + η ^ 2) / (1 - η) ^ 2‖ ≤ 14 * r := by
    have hn : ‖2 * η * (1 - η) + η ^ 2‖ ≤ 2 * ‖η‖ * (1 + ‖η‖) + ‖η‖ ^ 2 := by
      refine (norm_add_le _ _).trans (add_le_add ?_ (norm_pow _ _).le)
      rw [norm_mul, norm_mul, RCLike.norm_ofNat]
      gcongr
      simpa using norm_sub_le (1 : ℂ) η
    rw [norm_div, norm_pow, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg η, sq_nonneg (‖1 - η‖ - 3 / 4)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (planeCut_mem _).1]
  have hk : r⁻¹ * (3 * r ^ 2) * C + 14 * r ≤ 1 / 2 := by
    rw [show r⁻¹ * (3 * r ^ 2) * C = 3 * r * C by field_simp]
    have : r * (9 * C + 40) = 1 := by rw [hr]; field_simp
    nlinarith
  calc a * (‖v‖ * ‖(2 * η * (1 - η) + η ^ 2) / (1 - η) ^ 2‖) +
        ‖η ^ 2 / (1 - η)‖ * ‖(fderiv ℝ planeCut ((r⁻¹ : ℝ) * η)) (L v)‖
      ≤ 1 * (‖v‖ * (14 * r)) + 3 * r ^ 2 * (C * (r⁻¹ * ‖v‖)) :=
        add_le_add (mul_le_mul (planeCut_mem _).2 (mul_le_mul_of_nonneg_left hg' (norm_nonneg _))
          (by positivity) zero_le_one) (mul_le_mul hg hd (norm_nonneg _) (by positivity))
    _ = (r⁻¹ * (3 * r ^ 2) * C + 14 * r) * ‖v‖ := by ring
    _ ≤ 1 / 2 * ‖v‖ := mul_le_mul_of_nonneg_right hk (norm_nonneg _)

theorem conj_invBend (r : ℝ) (η : ℂ) : invBend r (conj η) = conj (invBend r η) := by
  simp only [invBend, map_mul, Complex.conj_ofReal, map_div₀, map_pow, map_sub, map_one]
  rw [show ((r⁻¹ : ℝ) : ℂ) * conj η = conj (((r⁻¹ : ℝ) : ℂ) * η) by simp, planeCut_conj]

/-- **The bent inversion** exchanges the outer end and that at `0`. -/
theorem exists_flatSwap_zero_one :
    ∃ f s, IsFlatSwap f (Equiv.swap (0 : Fin 3) 1) s := by
  obtain ⟨r, hr, hr8, hsm, hsmall⟩ := exists_invBend_small
  let H : ℂ → ℂ := fun w => w + invBend r (w - 1)
  have hcomp : ∀ z, fderiv ℝ (fun w => invBend r (w - 1)) z = fderiv ℝ (invBend r) (z - 1) :=
    fun z => fderiv_comp_sub _
  obtain ⟨hHb, hHd⟩ := bijective_add_small (f := fun w => invBend r (w - 1))
    ((hsm.comp (contDiff_id.sub contDiff_const)).differentiable (by simp))
    fun z => (hcomp z).symm ▸ hsmall _
  have hHfar : ∀ w : ℂ, 3 / 2 * r ≤ ‖w - 1‖ → H w = w := fun w hw => by
    simp [H, invBend_of_ge hr hw]
  have hH0 : H 0 = 0 := hHfar 0 (by simp; linarith)
  have hH1 : H 1 = 1 := by simp [H, invBend]
  have hHbij : BijOn H {0, 1}ᶜ {0, 1}ᶜ := by
    refine ⟨fun w hw h => hw ?_, hHb.1.injOn, fun y hy => ?_⟩
    · rcases h with h | h
      · exact Or.inl (hHb.1 (h.trans hH0.symm))
      · exact Or.inr (hHb.1 (h.trans hH1.symm))
    · obtain ⟨w, hw⟩ := hHb.2 y
      refine ⟨w, fun h => hy ?_, hw⟩
      rcases h with rfl | rfl
      · exact Or.inl (hw.symm.trans hH0)
      · exact Or.inr (hw.symm.trans hH1)
  have hinv : BijOn (fun w : ℂ => w⁻¹) {0, 1}ᶜ {0, 1}ᶜ :=
    ⟨fun w hw h => hw (by simpa using h), inv_injective.injOn,
      fun y hy => ⟨y⁻¹, fun h => hy (by simpa using h), inv_inv y⟩⟩
  have hHs : ContDiff ℝ ∞ H := contDiff_id.add (hsm.comp (contDiff_id.sub contDiff_const))
  have hHpos : ∀ z, 0 < (fderiv ℝ H z).det := fun z => by
    refine det_fderiv_pos_of_isPreconnected isOpen_univ isPreconnected_univ
      (hHs.of_le (by simp)).contDiffOn (fun w _ => hHd w) (mem_univ (3 : ℂ)) ?_ (mem_univ z)
    have h : H =ᶠ[𝓝 (3 : ℂ)] id := by
      filter_upwards [(isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds
        (show 3 / 2 * r < ‖(3 : ℂ) - 1‖ by norm_num; linarith)] with w hw
      exact hHfar w hw.le
    simp [h.fderiv_eq, ContinuousLinearMap.det]
  have hexp : ∀ χ : ℝ, Complex.exp (χ * Complex.I) * Complex.exp (-(χ : ℂ) * Complex.I) = 1 :=
    fun χ => by rw [← Complex.exp_add]; simp
  refine ⟨fun w => (H w)⁻¹, ![0, 0, 1],
    ⟨((contDiffOn_id (𝕜 := ℝ) (s := ({0, 1}ᶜ : Set ℂ))).inv fun w hw h => hw (Or.inl h)).comp hHs.contDiffOn hHbij.mapsTo,
      hinv.comp hHbij, fun z hz => ?_, fun z => ?_,
      min 0 (Real.log (4 * r)), min_le_left _ _, fun j u hu χ => ?_⟩⟩
  · have hHz : H z ≠ 0 := fun h => hHbij.mapsTo hz (Or.inl h)
    refine det_fderiv_comp_pos (f := fun w : ℂ => w⁻¹) (g := H)
      ((contDiffAt_id.inv hHz : ContDiffAt ℝ 1 (fun w : ℂ => w⁻¹) (H z)).differentiableAt one_ne_zero)
      (hHs.differentiable (by simp) z) ?_ (hHpos z)
    have hd : HasFDerivAt (fun w : ℂ => w⁻¹) _ (H z) :=
      ((hasDerivAt_inv hHz).hasFDerivAt).restrictScalars ℝ
    rw [hd.fderiv, ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI,
      Matrix.det_fin_two]
    have hne : -((H z) ^ 2)⁻¹ ≠ 0 := by simpa using hHz
    have := Complex.normSq_pos.2 hne
    simpa [LinearMap.toMatrix_apply, Complex.normSq_apply, mul_comm] using this
  · show (H (conj z))⁻¹ = conj (H z)⁻¹
    simp only [H, map_inv₀, map_add]
    rw [← conj_invBend, map_sub, map_one]
  have hu0 : u ≤ 0 := hu.trans (min_le_left _ _)
  have hu1 : Real.exp u / 4 ≤ r := by
    have := Real.exp_le_exp.2 (hu.trans (min_le_right _ _))
    rw [Real.exp_log (by positivity)] at this
    linarith
  rw [flatCircle_one hu0, flatCircle_one hu0]
  have he : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  have hsmall' : ‖((Real.exp u / 4 : ℝ) : ℂ) * Complex.exp (-(χ : ℂ) * Complex.I)‖ =
      Real.exp u / 4 := by
    rw [norm_mul, norm_exp_neg_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
    Equiv.swap_apply_left, Equiv.swap_apply_right, Int.cast_zero, zero_mul, add_zero]
  · have hbig : 3 / 2 * r ≤ ‖((4 * Real.exp (-u) : ℝ) : ℂ) * Complex.exp (χ * Complex.I) - 1‖ := by
      refine le_trans ?_ (norm_sub_norm_le _ _)
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_one,
        Real.norm_of_nonneg (by positivity)]
      nlinarith [Real.one_le_exp (show 0 ≤ -u by linarith)]
    rw [hHfar _ hbig, inv_eq_of_mul_eq_one_right]
    calc ((4 * Real.exp (-u) : ℝ) : ℂ) * Complex.exp (χ * Complex.I) *
          (((Real.exp u / 4 : ℝ) : ℂ) * Complex.exp (-(χ : ℂ) * Complex.I)) =
        ((Real.exp u * Real.exp (-u) : ℝ) : ℂ) *
          (Complex.exp (χ * Complex.I) * Complex.exp (-(χ : ℂ) * Complex.I)) := by push_cast; ring
      _ = 1 := by rw [he, hexp]; simp
  · have hfar : 3 / 2 * r ≤ ‖((Real.exp u / 4 : ℝ) : ℂ) * Complex.exp (-(χ : ℂ) * Complex.I) - 1‖ := by
      rw [norm_sub_rev]
      refine le_trans ?_ (norm_sub_norm_le _ _)
      rw [hsmall', norm_one]
      linarith
    rw [hHfar _ hfar, inv_eq_of_mul_eq_one_right]
    calc ((Real.exp u / 4 : ℝ) : ℂ) * Complex.exp (-(χ : ℂ) * Complex.I) *
          (((4 * Real.exp (-u) : ℝ) : ℂ) * Complex.exp (χ * Complex.I)) =
        ((Real.exp u * Real.exp (-u) : ℝ) : ℂ) *
          (Complex.exp (χ * Complex.I) * Complex.exp (-(χ : ℂ) * Complex.I)) := by push_cast; ring
      _ = 1 := by rw [he, hexp]; simp
  · rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
    set η := ((Real.exp u / 4 : ℝ) : ℂ) * Complex.exp (-(χ : ℂ) * Complex.I) with hη
    have hne : 1 - η ≠ 0 := fun h => by
      rw [← sub_eq_zero.1 h, norm_one] at hsmall'
      linarith
    have hH : H (1 + η) = (1 - η)⁻¹ := by
      simp only [H, invBend, add_sub_cancel_left]
      rw [planeCut_of_le (by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hsmall']
        rw [inv_mul_le_iff₀ hr]; linarith)]
      field_simp
      push_cast
      ring
    simp only [Matrix.cons_val, hH, inv_inv]
    rw [show -((χ + ((1 : ℤ) : ℝ) * π : ℝ) : ℂ) * Complex.I =
      -(χ : ℂ) * Complex.I + -((π : ℂ) * Complex.I) by push_cast; ring, Complex.exp_add,
      Complex.exp_neg, Complex.exp_pi_mul_I, hη]
    ring

/-- **The bent reflection** exchanges the ends at `0` and at `1`. -/
theorem exists_flatSwap_one_two :
    ∃ f s, IsFlatSwap f (Equiv.swap (1 : Fin 3) 2) s := by
  obtain ⟨C, hC0, hC⟩ := exists_fderiv_planeCut_le
  set k : ℝ := 1 / (2 * C + 2) with hk
  have hk0 : 0 < k := by positivity
  have hk2 : k ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  let φ : ℂ → ℂ := fun w => -(planeCut ((k : ℂ) * w) : ℂ)
  let H : ℂ → ℂ := fun w => w + φ w
  have hφ : ContDiff ℝ ∞ φ :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_planeCut.comp (contDiff_const.mul contDiff_id))).neg
  have hφd : ∀ z, ‖fderiv ℝ φ z‖ ≤ 1 / 2 := fun z => by
    set L : ℂ →L[ℝ] ℂ := k • ContinuousLinearMap.id ℝ ℂ
    have hL : (fun w : ℂ => (k : ℂ) * w) = L := by
      funext w
      simp [L, Complex.real_smul]
    have h1 : HasFDerivAt (fun w => planeCut ((k : ℂ) * w))
        ((fderiv ℝ planeCut ((k : ℂ) * z)).comp L) z :=
      (contDiff_planeCut.differentiable (by simp) _).hasFDerivAt.comp z
        (f := fun w : ℂ => (k : ℂ) * w) (hL ▸ L.hasFDerivAt)
    have h2 : HasFDerivAt φ _ z := (Complex.ofRealCLM.hasFDerivAt.comp z h1).neg
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
    rw [h2.fderiv, neg_apply, norm_neg]
    simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.norm_real]
    refine ((fderiv ℝ planeCut _).le_opNorm _).trans ?_
    rw [show L v = k • v from rfl, norm_smul, Real.norm_of_nonneg hk0.le]
    have hCk : C * k ≤ 1 / 2 := by
      rw [hk, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
      linarith
    calc _ ≤ C * (k * ‖v‖) := mul_le_mul_of_nonneg_right (hC _) (by positivity)
      _ ≤ 1 / 2 * ‖v‖ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hCk (norm_nonneg _)
  obtain ⟨hHb, hHd⟩ := bijective_add_small (hφ.differentiable (by simp)) hφd
  have hnear : ∀ w : ℂ, ‖w‖ ≤ 2 → H w = w - 1 := fun w hw => by
    simp only [H, φ]
    rw [planeCut_of_le (z := (k : ℂ) * w)
      (by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk0.le]; nlinarith [norm_nonneg w])]
    push_cast
    ring
  have hfar : ∀ w : ℂ, 3 / 2 / k ≤ ‖w‖ → H w = w := fun w hw => by
    simp only [H, φ]
    rw [planeCut_of_ge (by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk0.le]
      rwa [div_le_iff₀' hk0] at hw)]
    simp
  have hf : ContDiff ℝ ∞ fun w => -H w := (contDiff_id.add hφ).neg
  have h01 : ∀ w : ℂ, -H w ∈ ({0, 1} : Set ℂ) ↔ w ∈ ({0, 1} : Set ℂ) := by
    have e0 : H 0 = -1 := by rw [hnear 0 (by simp)]; ring
    have e1 : H 1 = 0 := by rw [hnear 1 (by simp)]; ring
    intro w
    constructor
    · rintro (h | h)
      · exact Or.inr (hHb.1 ((show H w = 0 by simpa using h).trans e1.symm))
      · exact Or.inl (hHb.1 ((show H w = -1 by linear_combination -(mem_singleton_iff.1 h : -H w = 1)).trans e0.symm))
    · rintro (rfl | rfl)
      · exact Or.inr (by rw [e0, neg_neg]; rfl)
      · exact Or.inl (by rw [e1, neg_zero])
  refine ⟨fun w => -H w, ![1, 1, 1], ⟨hf.contDiffOn,
    ⟨fun w hw => fun h => hw ((h01 w).1 h), fun w _ z _ h => hHb.1 (neg_injective h),
      fun y hy => ?_⟩, fun z _ => ?_, fun z => ?_,
    min 0 (-Real.log (3 / 8 / k)), min_le_left _ _, fun j u hu χ => ?_⟩⟩
  · obtain ⟨w, hw⟩ := hHb.2 (-y)
    have hy' : -H w = y := by linear_combination -(hw : H w = -y)
    exact ⟨w, fun h => hy (hy' ▸ (h01 w).2 h), hy'⟩
  · rw [fderiv_fun_neg, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_neg,
      ← neg_one_smul ℝ, LinearMap.det_smul, Complex.finrank_real_complex, neg_one_sq, one_mul]
    refine det_fderiv_pos_of_isPreconnected isOpen_univ isPreconnected_univ
      (((contDiff_id.add hφ).of_le (by simp)).contDiffOn (f := H)) (fun w _ => hHd w)
      (mem_univ (0 : ℂ)) ?_ (mem_univ z)
    have h : H =ᶠ[𝓝 (0 : ℂ)] fun w => w - 1 := by
      filter_upwards [closedBall_mem_nhds (0 : ℂ) two_pos] with w hw
      exact hnear w (mem_closedBall_zero_iff.1 hw)
    rw [h.fderiv_eq, fderiv_sub_const]
    simp [ContinuousLinearMap.det]
  · simp only [H, φ, map_neg, map_add, Complex.conj_ofReal]
    rw [show (k : ℂ) * conj z = conj ((k : ℂ) * z) by simp, planeCut_conj]
  have hu0 : u ≤ 0 := hu.trans (min_le_left _ _)
  have hsm : ∀ χ : ℝ, ‖((Real.exp u / 4 : ℝ) : ℂ) * Complex.exp (-(χ : ℂ) * Complex.I)‖ ≤ 1 :=
    fun χ => by
    rw [norm_mul, norm_exp_neg_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    linarith [Real.exp_le_one_iff.2 hu0]
  rw [flatCircle_one hu0, flatCircle_one hu0]
  have hpi : Complex.exp (((χ + ((1 : ℤ) : ℝ) * π : ℝ) : ℂ) * Complex.I) =
      -Complex.exp ((χ : ℂ) * Complex.I) := by
    rw [show ((χ + ((1 : ℤ) : ℝ) * π : ℝ) : ℂ) * Complex.I = (χ : ℂ) * Complex.I + π * Complex.I by
      push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  have hpi' : Complex.exp (-((χ + ((1 : ℤ) : ℝ) * π : ℝ) : ℂ) * Complex.I) =
      -Complex.exp (-(χ : ℂ) * Complex.I) := by
    rw [show -((χ + ((1 : ℤ) : ℝ) * π : ℝ) : ℂ) * Complex.I =
      -(χ : ℂ) * Complex.I + -((π : ℂ) * Complex.I) by push_cast; ring, Complex.exp_add,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    ring
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
    Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (show (0 : Fin 3) ≠ 1 by decide) (show (0 : Fin 3) ≠ 2 by decide)]
  · rw [hfar, hpi]
    · push_cast; ring
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      have := Real.exp_le_exp.2 (neg_le_neg (hu.trans (min_le_right _ _)))
      rw [neg_neg, Real.exp_log (by positivity)] at this
      calc 3 / 2 / k = 4 * (3 / 8 / k) := by ring
        _ ≤ _ := by linarith
  · rw [hnear _ (by linarith [hsm χ]), hpi']
    push_cast; ring
  · rw [hnear _ ((norm_add_le _ _).trans (by rw [norm_one]; linarith [hsm χ])), hpi']
    push_cast; ring

/-- The flattening commutes with conjugation. -/
theorem flatten_conj (β : Fin 3 → ℤ) (z : ℂ) : flatten β (conj z) = conj (flatten β z) := by
  have hr : ∀ (h : ℝ → ℝ) (c : ℝ), radialShift h (c : ℂ) (conj z) =
      conj (radialShift h (c : ℂ) z) := fun h c => by
    simp only [radialShift, map_mul, Complex.conj_ofReal, map_sub]
    rw [show conj z - (c : ℂ) = conj (z - (c : ℂ)) by simp, RCLike.norm_conj]
  have h0 := hr (outerStretch (β 0)) 0
  have h1 := hr (innerStretch (β 1)) 0
  have h2 := hr (innerStretch (β 2)) (3 / 4)
  simp only [Complex.ofReal_zero] at h0 h1
  rw [flatten, flatten, h0, h1, h2]
  simp only [map_mul, map_add, Complex.conj_ofReal]

/-- The pants are closed under conjugation. -/
theorem conj_mem_domain {z : ℂ} (hz : z ∈ domain) : conj z ∈ domain := by
  refine ⟨by simpa using hz.1, ?_⟩
  rintro (h | h)
  · exact hz.2 (Or.inl (by simpa using congrArg conj h))
  · have h' := congrArg conj (h : conj z = ((3 / 4 : ℝ) : ℂ))
    rw [Complex.conj_conj, Complex.conj_ofReal] at h'
    exact hz.2 (Or.inr h')

/-- **Swaps of the ends of the pants**: every exchange of the outer end with an inner one is made
near the ends rigidly by a positive diffeomorphism of the pants that commutes with conjugation. -/
theorem exists_pants_swap (i : Fin 3) :
    ∃ (σ : ℂ → ℂ) (u₀ : ℝ) (s : Fin 3 → ℤ), u₀ ≤ 0 ∧ ContDiffOn ℝ ∞ σ domain ∧
      BijOn σ domain domain ∧ (∀ z ∈ domain, 0 < (fderiv ℝ σ z).det) ∧
      (∀ z ∈ domain, σ (conj z) = conj (σ z)) ∧
      ∀ j, ∀ u ≤ u₀, ∀ χ, σ (ring j u χ) = ring (Equiv.swap 0 i j) u (χ + s j * π) := by
  obtain ⟨f, s, hf⟩ : ∃ f s, IsFlatSwap f (Equiv.swap (0 : Fin 3) i) s := by
    obtain ⟨f, s, hf⟩ := exists_flatSwap_zero_one
    obtain ⟨g, s', hg⟩ := exists_flatSwap_one_two
    fin_cases i
    · refine ⟨id, 0, ⟨contDiffOn_id, bijOn_id _, fun z _ => by simp [ContinuousLinearMap.det],
        fun z => rfl, 0, le_rfl, fun j u _ χ => by simp⟩⟩
    · exact ⟨f, s, hf⟩
    · have he : (Equiv.swap (1 : Fin 3) 2 : Fin 3 → Fin 3) ∘
          (Equiv.swap (0 : Fin 3) 1 ∘ Equiv.swap (1 : Fin 3) 2) = Equiv.swap (0 : Fin 3) 2 := by
        funext j
        fin_cases j <;> decide
      exact ⟨_, _, he ▸ hg.comp (hf.comp hg)⟩
  obtain ⟨u₀, hu₀, hend⟩ := hf.ends
  set β₁ : Fin 3 → ℤ := fun _ => 1
  have hβ : ∀ j, 0 < β₁ j := fun _ => one_pos
  have hfl := bijOn_flatten hβ
  have hun : BijOn (unflatten β₁) {0, 1}ᶜ domain := hfl.symm hfl.invOn_invFunOn.symm
  have hσmem : ∀ z ∈ domain, f (flatten β₁ z) ∈ ({0, 1}ᶜ : Set ℂ) := fun z hz =>
    hf.bijOn.mapsTo (hfl.mapsTo hz)
  have hFpos : ∀ z ∈ domain, 0 < (fderiv ℝ (flatten β₁) z).det := fun z hz => by
    have hI : Complex.I ∈ domain ∧ ∀ i, ¬NearEnd i Complex.I := by
      refine ⟨⟨mem_ball_zero_iff.2 (by simp), ?_⟩, ?_⟩
      · rintro (h | h)
        · exact Complex.I_ne_zero h
        · exact absurd (congrArg Complex.im h) (by simp)
      · have h : ‖Complex.I - ((3 / 4 : ℝ) : ℂ)‖ ^ 2 = 25 / 16 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp
          norm_num
        simp only [NearEnd, Fin.forall_fin_succ, Fin.forall_fin_zero, Fin.succ_zero_eq_one,
          Fin.succ_one_eq_two, Matrix.cons_val, and_true, not_lt, h, Complex.norm_I]
        norm_num
    refine det_fderiv_pos_of_isPreconnected isOpen_domain (isPreconnected_domain hβ)
      ((contDiffOn_flatten hβ).of_le (by simp)) (fun w hw => bijective_fderiv_flatten hβ hw) hI.1
      ?_ hz
    rw [(flatten_eventuallyEq hβ hI.1 hI.2).fderiv_eq, fderiv_const_mul differentiableAt_fun_id,
      fderiv_fun_id, ContinuousLinearMap.det]
    show 0 < LinearMap.det (((4 / 3 : ℝ) : ℂ) • (LinearMap.id : ℂ →ₗ[ℝ] ℂ))
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply]
  have hsσ : ContDiffOn ℝ ∞ (fun z => unflatten β₁ (f (flatten β₁ z))) domain :=
    (contDiffOn_unflatten hβ).comp (hf.contDiffOn.comp (contDiffOn_flatten hβ) hfl.mapsTo) hσmem
  refine ⟨fun z => unflatten β₁ (f (flatten β₁ z)), u₀, s, hu₀, hsσ,
    (hun.comp hf.bijOn).comp hfl, fun z hz => ?_, fun z hz => ?_, fun j u hu χ => ?_⟩
  · set w := f (flatten β₁ z) with hw
    obtain ⟨hd, hew⟩ := flatten_unflatten hβ (hσmem z hz)
    have hU : DifferentiableAt ℝ (unflatten β₁) w :=
      ((contDiffOn_unflatten hβ).contDiffAt (isOpen_plane.mem_nhds (hσmem z hz))).differentiableAt
        (by simp)
    -- the inverse of the flattening is positive
    have hUpos : 0 < (fderiv ℝ (unflatten β₁) w).det := by
      have hid : flatten β₁ ∘ unflatten β₁ =ᶠ[𝓝 w] id := by
        filter_upwards [isOpen_plane.mem_nhds (hσmem z hz)] with y hy
        exact (flatten_unflatten hβ hy).2
      have hc := (fderiv_comp w ((contDiffAt_flatten hβ hd).differentiableAt (by simp)) hU).symm.trans
        hid.fderiv_eq
      have := congrArg ContinuousLinearMap.det hc
      rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
        fderiv_id, show (ContinuousLinearMap.id ℝ ℂ).det = 1 from LinearMap.det_id]
        at this
      exact pos_of_mul_pos_right (this ▸ one_pos) (hFpos _ hd).le
    have hfd := (hf.contDiffOn.contDiffAt (isOpen_plane.mem_nhds (hfl.mapsTo hz))).differentiableAt
      (by simp)
    have hFd := (contDiffAt_flatten hβ hz).differentiableAt (by simp)
    exact det_fderiv_comp_pos (f := unflatten β₁) (g := f ∘ flatten β₁) hU (hfd.comp z hFd) hUpos
      (det_fderiv_comp_pos hfd hFd (hf.det_pos _ (hfl.mapsTo hz)) (hFpos z hz))
  · obtain ⟨hd, he⟩ := flatten_unflatten hβ (hσmem z hz)
    refine hfl.injOn (flatten_unflatten hβ (hσmem _ (conj_mem_domain hz))).1 (conj_mem_domain hd) ?_
    rw [(flatten_unflatten hβ (hσmem _ (conj_mem_domain hz))).2, flatten_conj, flatten_conj, he,
      hf.map_conj]
  · show unflatten β₁ (f (flatten β₁ (ring j u χ))) = _
    rw [flatten_ring, hend j u hu, unflatten_flatCircle hβ]

end Manifold3.SeifertBlocks

end
