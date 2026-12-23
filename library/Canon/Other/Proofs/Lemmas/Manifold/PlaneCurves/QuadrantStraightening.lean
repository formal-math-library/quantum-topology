import Canon.Other.Proofs.Lemmas.Analysis.DiffeomorphStep
import Canon.Other.Proofs.Lemmas.Analysis.FibreDiffeomorph
import Canon.Other.Proofs.Lemmas.Analysis.ParametricIntegral
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.HalfPlaneArcs
import Mathlib.Analysis.Complex.ReImTopology

/-!
# Straightening an arc across a quadrant

An immersion of a neighbourhood of a segment of the imaginary axis that keeps the quadrant and its
sides is near the segment a vertical map followed by a horizontal one, and each of them extends to
the plane along its lines. An arc across the quadrant that leaves the segment horizontally is then,
by the theorem on arcs in the half plane read through the square, the graph of an antitone
function.

## Main results

* `Canon.PlaneCurves.exists_quadrant_straightening`
-/

noncomputable section

open Complex Set Filter Function Topology
open scoped ContDiff Manifold

namespace Canon.PlaneCurves

/-- An open set containing a segment of the imaginary axis contains a box about it. -/
private lemma exists_box_subset {O : Set ℂ} (hO : IsOpen O) {b : ℝ}
    (h : ∀ X ∈ Icc (0 : ℝ) b, (X : ℂ) * I ∈ O) :
    ∃ δ > (0 : ℝ), Icc (-δ) δ ×ℂ Icc (-δ) (b + δ) ⊆ O := by
  rcases lt_or_ge b 0 with hb | hb
  · exact ⟨-b / 4, by linarith, fun z hz => by linarith [hz.2.1, hz.2.2]⟩
  obtain ⟨δ, hδ, hsub⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := b)).image
    (continuous_ofReal.mul continuous_const : Continuous fun X : ℝ => (X : ℂ) * I)
    ).exists_cthickening_subset_open hO (image_subset_iff.2 h)
  refine ⟨δ / 2, half_pos hδ, fun z hz => hsub (Metric.mem_cthickening_of_dist_le z
    ((max 0 (min z.im b) : ℝ) * I) δ _ ⟨_, ⟨le_max_left _ _,
      max_le hb (min_le_right _ _)⟩, rfl⟩ ?_)⟩
  rw [Complex.dist_eq]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h1 : |z.re| ≤ δ / 2 := abs_le.2 hz.1
  have h2 : |z.im - max 0 (min z.im b)| ≤ δ / 2 := by
    rw [abs_le]
    rcases le_total z.im b with h | h <;> rcases le_total 0 z.im with h' | h'
    · rw [min_eq_left h, max_eq_right h']; constructor <;> linarith
    · rw [min_eq_left h, max_eq_left h']; constructor <;> linarith [hz.2.1]
    · rw [min_eq_right h, max_eq_right hb]; constructor <;> linarith [hz.2.2]
    · rw [min_eq_right h, max_eq_right hb]; constructor <;> linarith [hz.2.2]
  simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
    sub_zero, add_zero]
  linarith

/-- A function that increases along the vertical lines in an open set extends from a compact part
of it to a diffeomorphism of the plane that keeps them. -/
private lemma exists_fibreExtension {f : ℂ → ℝ} {U K : Set ℂ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hd : ∀ z ∈ U, 0 < fderiv ℝ f z I) (hK : IsCompact K)
    (hKU : K ⊆ U) :
    ∃ Φ : ℂ ≃ₘ[ℝ] ℂ, (∀ z, (Φ z).re = z.re) ∧
      (∀ x : ℝ, StrictMono fun t : ℝ => (Φ (x + t * I)).im) ∧
      (∀ x : ℝ, ((x : ℂ) ∈ U → f x = 0) → (Φ x).im = 0) ∧
      ∀ z : ℂ, (∀ s ∈ uIcc 0 z.im, (z.re : ℂ) + s * I ∈ K) → (Φ z).im = f z := by
  obtain ⟨χ₀, hχ₀, hχ1, hχc, hχU⟩ := exists_contDiff_bump hK hU hKU
  set χ : ℂ → ℝ := fun z => Real.smoothTransition (χ₀ z)
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp hχ₀
  have hχK : ∀ z ∈ K, χ z = 1 := fun z hz => by
    simp [χ, (hχ1.filter_mono (nhds_le_nhdsSet hz)).self_of_nhds]
  have hoff : ∀ z ∉ tsupport χ₀, χ z = 0 := fun z hz => by
    simp [χ, image_eq_zero_of_notMem_tsupport hz]
  have hmul : ∀ g : ℂ → ℝ, ContDiffOn ℝ ∞ g U → ContDiff ℝ ∞ fun z => χ z * g z := fun g hg =>
    contDiff_iff_contDiffAt.2 fun z => by
      by_cases hz : z ∈ tsupport χ₀
      · exact hχ.contDiffAt.mul (hg.contDiffAt (hU.mem_nhds (hχU hz)))
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [(isClosed_tsupport χ₀).isOpen_compl.mem_nhds hz] with w hw
        simp [hoff w hw]
  set D : ℂ → ℝ := fun z => 1 + χ z * (fderiv ℝ f z I - 1)
  have hD : ContDiff ℝ ∞ D := contDiff_const.add (hmul _
    (((hf.fderiv_of_isOpen hU le_rfl).clm_apply contDiffOn_const).sub contDiffOn_const))
  obtain ⟨m, hm, hmD⟩ : ∃ m > 0, ∀ z, m ≤ D z := by
    obtain ⟨m, hm, hmT⟩ := hχc.exists_forall_le' (f := D) (a := 0) hD.continuous.continuousOn
      fun z hz => by
        have h1 := hd z (hχU hz)
        have h2 := Real.smoothTransition.le_one (χ₀ z)
        simp only [D, χ]
        rcases (Real.smoothTransition.nonneg (χ₀ z)).eq_or_lt with h | h
        · simp [← h]
        · nlinarith [mul_pos h h1]
    refine ⟨min m 1, lt_min hm one_pos, fun z => ?_⟩
    by_cases hz : z ∈ tsupport χ₀
    · exact (min_le_left _ _).trans (hmT z hz)
    · simp [D, hoff z hz]
  set F : ℂ → ℝ := fun z =>
    χ z.re * f z.re + z.im * ∫ u in (0 : ℝ)..1, D (z.re + (u * z.im : ℝ) * I)
  have hF : ContDiff ℝ ∞ F := by
    refine ((hmul f hf).comp (ofRealCLM.contDiff.comp reCLM.contDiff)).add
      (imCLM.contDiff.mul (contDiff_infty.2 fun n => ?_))
    refine contDiff_integral_unitInterval
      (F := fun q : ℂ × ℝ => D (q.1.re + (q.2 * q.1.im : ℝ) * I)) n ?_
    exact hD.comp ((ofRealCLM.contDiff.comp (reCLM.contDiff.comp contDiff_fst)).add
      ((ofRealCLM.contDiff.comp (contDiff_snd.mul (imCLM.contDiff.comp contDiff_fst))).mul
        contDiff_const))
  have hline : ∀ x t : ℝ, F (x + t * I) =
      χ x * f x + ∫ s in (0 : ℝ)..t, D (x + s * I) := fun x t => by
    have h := intervalIntegral.smul_integral_comp_mul_left
      (f := fun s : ℝ => D (x + s * I)) (a := 0) (b := 1) t
    simp only [mul_zero, mul_one, smul_eq_mul] at h
    simp only [F, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
      mul_one, sub_zero, add_zero, zero_add, ← h]
    simp only [mul_comm t]
  have hcont : ∀ x : ℝ, Continuous fun s : ℝ => D (x + s * I) := fun x =>
    hD.continuous.comp (by fun_prop)
  have hderiv : ∀ x t : ℝ, HasDerivAt (fun t : ℝ => F (x + t * I)) (D (x + t * I)) t :=
    fun x t => by
    simp only [hline]
    exact (intervalIntegral.integral_hasDerivAt_right ((hcont x).intervalIntegrable _ _)
      ((hcont x).stronglyMeasurableAtFilter _ _) (hcont x).continuousAt).const_add _
  have hmono : ∀ x : ℝ, StrictMono fun t : ℝ => F (x + t * I) := fun x =>
    strictMono_of_hasDerivAt_pos (hderiv x) fun t => hm.trans_le (hmD _)
  have hgrow : ∀ x t : ℝ, 0 ≤ t → F (x : ℂ) + m * t ≤ F (x + t * I) ∧
      F (x + (-t : ℝ) * I) ≤ F (x : ℂ) - m * t := fun x t ht => by
    have hmon : Monotone fun t : ℝ => F (x + t * I) - m * t :=
      monotone_of_hasDerivAt_nonneg (fun t => (hderiv x t).sub ((hasDerivAt_id t).const_mul m))
        fun t => by simpa using hmD _
    have h1 := hmon ht
    have h2 := hmon (neg_nonpos.2 ht)
    simp only [ofReal_zero, zero_mul, add_zero, mul_zero, sub_zero] at h1 h2
    exact ⟨by linarith, by linarith⟩
  set Ψ : ℂ → ℂ := fun z => z.re + F z * I
  have hΨre : ∀ z, (Ψ z).re = z.re := fun z => by simp [Ψ]
  have hΨim : ∀ z, (Ψ z).im = F z := fun z => by simp [Ψ]
  have hΨ : ContDiff ℝ ∞ Ψ := (ofRealCLM.contDiff.comp reCLM.contDiff).add
    ((ofRealCLM.contDiff.comp hF).mul contDiff_const)
  have hbij : Bijective Ψ := by
    constructor
    · intro z w h
      have hre : z.re = w.re := by rw [← hΨre z, h, hΨre]
      have him : F z = F w := by rw [← hΨim z, h, hΨim]
      refine Complex.ext hre ((hmono z.re).injective ?_)
      simp only [re_add_im]
      rw [hre, re_add_im, him]
    · intro w
      have hc : Continuous fun t : ℝ => F (w.re + t * I) := hF.continuous.comp (by fun_prop)
      obtain ⟨t, ht⟩ := hc.surjective
        (tendsto_atTop_mono' atTop ((eventually_ge_atTop 0).mono fun t ht => (hgrow w.re t ht).1)
          (tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop hm)))
        (tendsto_atBot_mono' atBot ((eventually_le_atBot 0).mono fun t ht => by
            simpa using (hgrow w.re (-t) (neg_nonneg.2 ht)).2)
          (tendsto_atBot_add_const_left _ _ (tendsto_id.const_mul_atBot hm))) w.im
      exact ⟨w.re + t * I, Complex.ext (by simp [Ψ]) (by rw [hΨim]; exact ht)⟩
  have hdinj : ∀ z, Injective (fderiv ℝ Ψ z) := fun z => by
    have hz := (hΨ.differentiable (by simp) z).hasFDerivAt
    have hr : ∀ v, (fderiv ℝ Ψ z v).re = v.re := fun v => by
      have h1 := (reCLM.hasFDerivAt.comp z hz).unique
        (reCLM.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall hΨre))
      exact DFunLike.congr_fun h1 v
    have hi : ∀ v, (fderiv ℝ Ψ z v).im = fderiv ℝ F z v := fun v => by
      have h1 := (imCLM.hasFDerivAt.comp z hz).unique
        ((hF.differentiable (by simp) z).hasFDerivAt.congr_of_eventuallyEq
          (Eventually.of_forall hΨim))
      exact DFunLike.congr_fun h1 v
    have hI : fderiv ℝ F z I = D z := by
      have h1 := ((hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt z.im
        ((Complex.ofRealCLM.hasDerivAt.mul_const I).const_add (z.re : ℂ))).unique
          (hderiv z.re z.im)
      simpa [re_add_im] using h1
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hv0 : v.re = 0 := by rw [← hr v, hv]; rfl
    have hv' : v = v.im • I := Complex.ext (by simp [hv0]) (by simp)
    have h2 : v.im * D z = 0 := by
      rw [← hI, ← smul_eq_mul, ← map_smul, ← hv', ← hi, hv]; rfl
    exact Complex.ext hv0 ((mul_eq_zero.1 h2).resolve_right (hm.trans_le (hmD z)).ne')
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_of_bijective hΨ hbij hdinj
  refine ⟨Φ, fun z => by rw [hΦ, hΨre], fun x => by simpa [hΦ, hΨim] using hmono x,
    fun x h0 => ?_, fun z hz => ?_⟩
  · rw [hΦ, hΨim]
    by_cases hx : (x : ℂ) ∈ tsupport χ₀
    · simp [F, h0 (hχU hx)]
    · simp [F, hoff _ hx]
  · rw [hΦ, hΨim]
    have hseg : ∀ s ∈ uIcc 0 z.im, D (z.re + s * I) = fderiv ℝ f (z.re + s * I) I := fun s hs => by
      simp [D, hχK _ (hz s hs)]
    have hint : ∫ s in (0 : ℝ)..z.im, D (z.re + s * I) = f z - f z.re := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ => f (z.re + s * I))
        (fun s hs => ?_) ((hcont _).intervalIntegrable _ _)]
      · simp [re_add_im]
      rw [hseg s hs]
      have h := ((hf.contDiffAt (hU.mem_nhds (hKU (hz s hs)))).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt s
          ((Complex.ofRealCLM.hasDerivAt.mul_const I).const_add (z.re : ℂ))
      simpa [Function.comp_def] using h
    have h := hline z.re z.im
    rw [re_add_im, hint, hχK _ (by simpa using hz 0 left_mem_uIcc)] at h
    linarith

/-- The reflection in the diagonal. -/
private def diagonal (z : ℂ) : ℂ := z.im + z.re * I

/-- The reflection in the diagonal is smooth. -/
private lemma contDiff_diagonal : ContDiff ℝ ∞ diagonal :=
  (ofRealCLM.contDiff.comp imCLM.contDiff).add
    ((ofRealCLM.contDiff.comp reCLM.contDiff).mul contDiff_const)

private lemma diagonal_diagonal (z : ℂ) : diagonal (diagonal z) = z := by
  apply Complex.ext <;> simp [diagonal]

/-- The derivative of the reflection in the diagonal. -/
private lemma hasFDerivAt_diagonal (z : ℂ) :
    HasFDerivAt diagonal (ofRealCLM.comp imCLM + (ofRealCLM.comp reCLM).smulRight I) z := by
  have : diagonal = ⇑(ofRealCLM.comp imCLM + (ofRealCLM.comp reCLM).smulRight I : ℂ →L[ℝ] ℂ) :=
    funext fun w => by simp [diagonal]
  rw [this]
  exact ContinuousLinearMap.hasFDerivAt _

/-- A function that is zero at a point and positive just beyond it has no negative derivative
there. -/
private lemma deriv_nonneg_of_right {g : ℝ → ℝ} {g' : ℝ} (hg : HasDerivAt g g' 0) (h0 : g 0 = 0)
    (hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < g t) : 0 ≤ g' := by
  refine ge_of_tendsto (hg.tendsto_slope.mono_left
    (nhdsWithin_mono (0 : ℝ) fun t (ht : t ∈ Ioi (0 : ℝ)) => ne_of_gt ht)) ?_
  filter_upwards [hpos, self_mem_nhdsWithin] with t ht (ht' : 0 < t)
  rw [slope_def_field, h0, sub_zero, sub_zero]
  exact (div_pos ht ht').le

/-- An immersion of a neighbourhood of the segment that keeps the quadrant and its sides extends
from a box about the segment to a diffeomorphism of the plane that keeps them. -/
private lemma exists_extension {ν : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hseg : ∀ X ∈ Icc (0 : ℝ) 1, (X : ℂ) * I ∈ U) (hν : ContDiffOn ℝ ∞ ν U)
    (hd : ∀ z ∈ U, Bijective (fderiv ℝ ν z))
    (him : ∀ z ∈ U, (0 < (ν z).im ↔ 0 < z.im) ∧ ((ν z).im = 0 ↔ z.im = 0))
    (hre : ∀ z ∈ U, 0 ≤ z.im → (0 < (ν z).re ↔ 0 < z.re) ∧ ((ν z).re = 0 ↔ z.re = 0)) :
    ∃ (H : ℂ ≃ₘ[ℝ] ℂ) (η : ℝ), 0 < η ∧ Icc (-η) η ×ℂ Icc (-η) (1 + η) ⊆ U ∧
      (∀ z ∈ Icc (-η) η ×ℂ Icc (-η) (1 + η), H z = ν z) ∧
      (∀ z, (0 < (H z).im ↔ 0 < z.im) ∧ ((H z).im = 0 ↔ z.im = 0)) ∧
      ∀ z, 0 ≤ z.im → (0 < (H z).re ↔ 0 < z.re) ∧ ((H z).re = 0 ↔ z.re = 0) := by
  have hat : ∀ z ∈ U, HasFDerivAt ν (fderiv ℝ ν z) z := fun z hz =>
    ((hν.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have him' : ∀ z ∈ U, fderiv ℝ (fun w => (ν w).im) z I = (fderiv ℝ ν z I).im := fun z hz => by
    rw [HasFDerivAt.fderiv (f := fun w => (ν w).im) (imCLM.hasFDerivAt.comp z (hat z hz))]
    rfl
  -- along the segment the height grows
  have hup : ∀ X : ℝ, HasDerivAt (fun t : ℝ => (X : ℂ) * I + (t : ℂ) * I) I 0 := fun X => by
    simpa using ((ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const I).const_add ((X : ℂ) * I)
  have hne : ∀ X ∈ Icc (0 : ℝ) 1, (fderiv ℝ ν (X * I) I).im ≠ 0 := fun X hX h => by
    have hz := hseg X hX
    rcases hX.1.eq_or_lt with rfl | h0
    · have h1 : (fderiv ℝ ν 0 1).im = 0 := by
        have hz' : (0 : ℂ) ∈ U := by simpa using hz
        have hc : HasDerivAt (fun t : ℝ => ν (t : ℂ)) (fderiv ℝ ν 0 1) 0 := by
          have h := HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) (f := fun t : ℝ => (t : ℂ))
            (f' := (1 : ℂ)) (l := ν) (l' := fderiv ℝ ν 0) (by simpa using hat 0 hz')
            (by simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp)
          simpa [Function.comp_def] using h
        refine (imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc).unique
          ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
        filter_upwards [(continuous_ofReal.tendsto (0 : ℝ)).eventually
          (hU.mem_nhds (by simpa using hz'))] with t ht
        exact (him _ ht).2.2 (ofReal_im t)
      obtain ⟨v, hv⟩ := (hd _ (by simpa using hz)).2 I
      have hI : (fderiv ℝ ν 0 I).im = 0 := by simpa using h
      have hv' : v = v.re • (1 : ℂ) + v.im • I := Complex.ext (by simp) (by simp)
      have := congrArg Complex.im hv
      rw [hv', map_add, map_smul, map_smul, add_im, smul_im, smul_im, h1, hI] at this
      simp at this
    · have hc := (hat _ hz).comp_hasDerivAt_of_eq (x := (0 : ℝ)) (hup X) (by simp)
      have hre0 : (fderiv ℝ ν (X * I) I).re = 0 := by
        refine (reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc).unique
          ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
        have hcont : Tendsto (fun t : ℝ => (X : ℂ) * I + (t : ℂ) * I) (𝓝 0) (𝓝 ((X : ℂ) * I)) := by
          simpa using (hup X).continuousAt.tendsto
        filter_upwards [hcont.eventually (hU.mem_nhds hz),
          Ioi_mem_nhds (show -X < 0 by linarith)] with t ht (ht' : -X < t)
        exact (hre _ ht (by simp; linarith)).2.2 (by simp)
      have := (hd _ hz).1 (a₁ := I) (a₂ := 0) (by rw [map_zero]; exact Complex.ext hre0 h)
      simp at this
  have hpos : ∀ X ∈ Icc (0 : ℝ) 1, 0 < (fderiv ℝ ν (X * I) I).im := by
    have h0 : 0 ≤ (fderiv ℝ ν ((0 : ℝ) * I) I).im := by
      have hz := hseg 0 (left_mem_Icc.2 zero_le_one)
      have hc := (hat _ hz).comp_hasDerivAt_of_eq (x := (0 : ℝ)) (hup 0) (by simp)
      refine deriv_nonneg_of_right (imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc) ?_ ?_
      · simpa using (him _ hz).2.2 (by simp)
      · have hcont : Tendsto (fun t : ℝ => ((0 : ℝ) : ℂ) * I + (t : ℂ) * I) (𝓝[>] 0)
            (𝓝 (((0 : ℝ) : ℂ) * I)) := by
          simpa using ((hup 0).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
        filter_upwards [hcont.eventually (hU.mem_nhds hz), self_mem_nhdsWithin]
          with t ht (ht' : 0 < t)
        exact (him _ ht).1.2 (by simpa using ht')
    have hc : ContinuousOn (fun X : ℝ => (fderiv ℝ ν (X * I) I).im) (Icc 0 1) :=
      continuous_im.comp_continuousOn (((hν.continuousOn_fderiv_of_isOpen hU (by simp)).comp
        (continuous_ofReal.mul continuous_const).continuousOn hseg).clm_apply continuousOn_const)
    intro X hX
    by_contra hn
    obtain ⟨Y, hY, hY0⟩ := isPreconnected_Icc.intermediate_value hX (left_mem_Icc.2 zero_le_one)
      hc ⟨not_lt.1 hn, h0⟩
    exact hne Y hY hY0
  set U₁ := U ∩ (fun z => fderiv ℝ (fun w => (ν w).im) z I) ⁻¹' Ioi 0
  have hνim : ContDiffOn ℝ ∞ (fun w => (ν w).im) U := imCLM.contDiff.comp_contDiffOn hν
  have hU₁ : IsOpen U₁ := (((hνim.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply
    continuousOn_const).isOpen_inter_preimage hU isOpen_Ioi)
  obtain ⟨δ, hδ, hbox⟩ := exists_box_subset hU₁ (b := 1)
    fun X hX => ⟨hseg X hX, show 0 < fderiv ℝ (fun w => (ν w).im) ((X : ℂ) * I) I by
      rw [him' _ (hseg X hX)]; exact hpos X hX⟩
  obtain ⟨V, hVre, hVmono, hV0, hVeq⟩ := exists_fibreExtension hU₁ (hνim.mono inter_subset_left)
    (fun z hz => hz.2) (isCompact_Icc.reProdIm isCompact_Icc) hbox
  have hVreal : ∀ x : ℝ, (V x).im = 0 := fun x => hV0 x fun hx => (him _ hx.1).2.2 (ofReal_im x)
  have hVsign : ∀ z, (0 < (V z).im ↔ 0 < z.im) ∧ ((V z).im = 0 ↔ z.im = 0) := fun z => by
    have h := hVmono z.re
    have h1 := h.lt_iff_lt (a := 0) (b := z.im)
    have h2 := h.injective.eq_iff (a := z.im) (b := 0)
    simp only [ofReal_zero, zero_mul, add_zero, hVreal, re_add_im] at h1 h2
    exact ⟨h1, h2⟩
  have hVν : ∀ z ∈ Icc (-δ) δ ×ℂ Icc (-δ) (1 + δ), (V z).im = (ν z).im := fun z hz =>
    hVeq z fun s hs => ⟨by simpa using hz.1, by
      have := uIcc_subset_Icc (show (0 : ℝ) ∈ Icc (-δ) (1 + δ) from ⟨by linarith, by linarith⟩)
        hz.2 hs
      simpa using this⟩
  -- in the new heights the horizontal part
  set W := V '' (Ioo (-δ) δ ×ℂ Ioo (-δ) (1 + δ))
  have hW : IsOpen W := V.toHomeomorph.isOpenMap _ (isOpen_Ioo.reProdIm isOpen_Ioo)
  set f₂ : ℂ → ℝ := fun w => (ν (V.symm w)).re
  have hmemW : ∀ w ∈ W, V.symm w ∈ U ∧ (ν (V.symm w)).im = w.im := by
    rintro _ ⟨z, hz, rfl⟩
    have hz' : z ∈ Icc (-δ) δ ×ℂ Icc (-δ) (1 + δ) :=
      ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
    rw [V.symm_apply_apply]
    exact ⟨(hbox hz').1, (hVν z hz').symm⟩
  have hνV : ∀ w ∈ W, ν (V.symm w) = (f₂ w : ℂ) + w.im * I := fun w hw => by
    rw [← (hmemW w hw).2, re_add_im]
  have hf₂ : ContDiffOn ℝ ∞ f₂ W := reCLM.contDiff.comp_contDiffOn
    (hν.comp V.symm.contMDiff.contDiff.contDiffOn fun w hw => (hmemW w hw).1)
  have hf₂d : ∀ w ∈ W, fderiv ℝ f₂ w 1 ≠ 0 := fun w hw h => by
    have hVd : HasFDerivAt V.symm (fderiv ℝ V.symm w) w :=
      (V.symm.contMDiff.contDiff.differentiable (by simp) w).hasFDerivAt
    have hVd' : HasFDerivAt V (fderiv ℝ V (V.symm w)) (V.symm w) :=
      (V.contMDiff.contDiff.differentiable (by simp) _).hasFDerivAt
    have hh := (hat _ (hmemW w hw).1).comp w hVd
    have hf : HasFDerivAt f₂ (fderiv ℝ f₂ w) w :=
      ((hf₂.contDiffAt (hW.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt
    have h2 : fderiv ℝ ν (V.symm w) (fderiv ℝ V.symm w 1) = 0 := by
      refine Complex.ext ?_ ?_
      · exact (DFunLike.congr_fun ((reCLM.hasFDerivAt.comp w hh).unique hf) 1).trans h
      · exact DFunLike.congr_fun ((imCLM.hasFDerivAt.comp w hh).unique
          (imCLM.hasFDerivAt.congr_of_eventuallyEq
            (eventually_of_mem (hW.mem_nhds hw) fun v hv => (hmemW v hv).2))) 1
    have h3 : fderiv ℝ V.symm w 1 = 0 := (hd _ (hmemW w hw).1).1 (h2.trans (map_zero _).symm)
    have h4 := DFunLike.congr_fun ((hVd'.comp w hVd).unique
      ((hasFDerivAt_id w).congr_of_eventuallyEq
        (Eventually.of_forall fun v => V.apply_symm_apply v))) (1 : ℂ)
    simp [h3] at h4
  have hsegV : ∀ Y ∈ Icc (0 : ℝ) (V I).im, (Y : ℂ) * I ∈ W := fun Y hY => by
    obtain ⟨X, hX, hXY⟩ := intermediate_value_Icc (f := fun X : ℝ => (V (X * I)).im) zero_le_one
      (continuous_im.comp (V.continuous.comp (continuous_ofReal.mul continuous_const))).continuousOn
      (by simpa [show (V 0).im = 0 by simpa using hVreal 0] using hY)
    refine ⟨X * I, ⟨by simpa using hδ, ?_⟩, Complex.ext (by simp [hVre]) (by simpa using hXY)⟩
    simpa using (show X ∈ Ioo (-δ) (1 + δ) from ⟨by linarith [hX.1], by linarith [hX.2]⟩)
  have hpre : ∀ w, 0 ≤ w.im → 0 ≤ (V.symm w).im ∧ (V.symm w).re = w.re := fun w hw => by
    refine ⟨?_, ?_⟩
    · have h := hVsign (V.symm w)
      rw [V.apply_symm_apply] at h
      rcases hw.eq_or_lt with h0 | h0
      exacts [(h.2.1 h0.symm).ge, (h.1.1 h0).le]
    · have h := hVre (V.symm w)
      rw [V.apply_symm_apply] at h
      exact h.symm
  have hzero : ∀ Y : ℝ, 0 ≤ Y → (Y : ℂ) * I ∈ W → f₂ (Y * I) = 0 := fun Y hY hw => by
    obtain ⟨h1, h2⟩ := hpre (Y * I) (by simpa using hY)
    exact (hre _ (hmemW _ hw).1 h1).2.2 (by simpa using h2)
  have hposV : ∀ Y ∈ Icc (0 : ℝ) (V I).im, 0 < fderiv ℝ f₂ (Y * I) 1 := fun Y hY => by
    have hw := hsegV Y hY
    refine (hf₂d _ hw).symm.lt_of_le ?_
    have hc := ((hf₂.contDiffAt (hW.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt
      |>.comp_hasDerivAt_of_eq (x := (0 : ℝ))
        ((ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add ((Y : ℂ) * I)) (by simp)
    refine deriv_nonneg_of_right (by simpa using hc) ?_ ?_
    · simpa using hzero Y hY.1 hw
    have hcont : Tendsto (fun t : ℝ => (Y : ℂ) * I + t) (𝓝[>] 0) (𝓝 ((Y : ℂ) * I)) := by
      exact (((continuous_const (y := (Y : ℂ) * I)).add continuous_ofReal).tendsto' (0 : ℝ)
        ((Y : ℂ) * I) (by simp)).mono_left nhdsWithin_le_nhds
    filter_upwards [hcont.eventually (hW.mem_nhds hw), self_mem_nhdsWithin] with t ht (ht' : 0 < t)
    obtain ⟨h1, h2⟩ := hpre ((Y : ℂ) * I + t) (by simpa using hY.1)
    exact (hre _ (hmemW _ ht).1 h1).1.2 (by rw [h2]; simpa using ht')
  set W₂ := W ∩ (fun w => fderiv ℝ f₂ w 1) ⁻¹' Ioi 0
  have hW₂ : IsOpen W₂ := ((hf₂.continuousOn_fderiv_of_isOpen hW (by simp)).clm_apply
    continuousOn_const).isOpen_inter_preimage hW isOpen_Ioi
  obtain ⟨δ₂, hδ₂, hbox₂⟩ := exists_box_subset hW₂ (b := (V I).im)
    fun Y hY => ⟨hsegV Y hY, hposV Y hY⟩
  set B := Icc (-δ₂) δ₂ ×ℂ Icc (-δ₂) ((V I).im + δ₂)
  obtain ⟨Φ, hΦre, hΦmono, hΦ0, hΦeq⟩ := exists_fibreExtension
    (f := fun u => f₂ (diagonal u)) (U := diagonal ⁻¹' W₂) (K := diagonal '' B)
    (hW₂.preimage contDiff_diagonal.continuous)
    ((hf₂.mono inter_subset_left).comp contDiff_diagonal.contDiffOn fun u hu => hu)
    (fun u hu => by
      have h1 := ((hf₂.contDiffAt (hW.mem_nhds hu.1)).differentiableAt (by simp)).hasFDerivAt
      rw [HasFDerivAt.fderiv (f := fun v => f₂ (diagonal v)) (h1.comp u (hasFDerivAt_diagonal u))]
      simpa using hu.2)
    ((isCompact_Icc.reProdIm isCompact_Icc).image contDiff_diagonal.continuous)
    (image_subset_iff.2 fun w hw => by
      show diagonal (diagonal w) ∈ W₂
      rw [diagonal_diagonal]; exact hbox₂ hw)
  let D : ℂ ≃ₘ[ℝ] ℂ :=
    { toFun := diagonal, invFun := diagonal
      left_inv := diagonal_diagonal, right_inv := diagonal_diagonal
      contMDiff_toFun := contDiff_diagonal.contMDiff
      contMDiff_invFun := contDiff_diagonal.contMDiff }
  set H := ((V.trans D).trans Φ).trans D
  have hH : ∀ z, H z = diagonal (Φ (diagonal (V z))) := fun z => rfl
  have hHim : ∀ z, (H z).im = (V z).im := fun z => by
    rw [hH]; simp [diagonal, hΦre]
  have hHre : ∀ z, (H z).re = (Φ (diagonal (V z))).im := fun z => by
    rw [hH]; simp [diagonal]
  obtain ⟨η, hη, hηsub⟩ := exists_box_subset (b := 1)
    ((isOpen_Ioo.reProdIm isOpen_Ioo).inter
      ((isOpen_Ioo.reProdIm isOpen_Ioo).preimage V.continuous) :
      IsOpen ((Ioo (-δ) δ ×ℂ Ioo (-δ) (1 + δ)) ∩
        V ⁻¹' (Ioo (-δ₂) δ₂ ×ℂ Ioo (-δ₂) ((V I).im + δ₂))))
    fun X hX => by
      refine ⟨⟨by simpa using hδ, by
        simpa using (show X ∈ Ioo (-δ) (1 + δ) from ⟨by linarith [hX.1], by linarith [hX.2]⟩)⟩,
        show (V ((X : ℂ) * I)).re ∈ Ioo (-δ₂) δ₂ by simpa [hVre] using hδ₂, ?_⟩
      have hmono := (hVmono 0).monotone
      have h1 := hmono hX.1
      have h2 := hmono hX.2
      simp only [ofReal_zero, zero_add, zero_mul, ofReal_one, one_mul,
        show (V 0).im = 0 by simpa using hVreal 0] at h1 h2
      exact ⟨by linarith, by linarith⟩
  refine ⟨H, η, hη, fun z hz => (hbox ⟨Ioo_subset_Icc_self (hηsub hz).1.1,
    Ioo_subset_Icc_self (hηsub hz).1.2⟩).1, fun z hz => ?_, fun z => by
      rw [hHim]; exact hVsign z, fun z hz => ?_⟩
  · obtain ⟨hz1, hz2⟩ := hηsub hz
    have hz1' : z ∈ Icc (-δ) δ ×ℂ Icc (-δ) (1 + δ) :=
      ⟨Ioo_subset_Icc_self hz1.1, Ioo_subset_Icc_self hz1.2⟩
    have hVz : (diagonal (V z)).im = z.re ∧ (diagonal (V z)).re = (V z).im := by
      simp [diagonal, hVre]
    refine Complex.ext ?_ ((hHim z).trans (hVν z hz1'))
    rw [hHre, hΦeq _ fun s hs => ?_]
    · show f₂ (diagonal (diagonal (V z))) = _
      rw [diagonal_diagonal]
      simp [f₂]
    refine ⟨(s : ℂ) + (V z).im * I, ⟨?_, ?_⟩, by simp [diagonal]⟩
    · rw [hVz.1] at hs
      have := uIcc_subset_Icc (show (0 : ℝ) ∈ Icc (-δ₂) δ₂ from ⟨by linarith, hδ₂.le⟩)
        (show z.re ∈ Icc (-δ₂) δ₂ by rw [← hVre]; exact Ioo_subset_Icc_self hz2.1) hs
      simpa using this
    · simpa using Ioo_subset_Icc_self hz2.2
  · rw [hHre]
    obtain ⟨Y, hY, hu⟩ : ∃ Y : ℝ, 0 ≤ Y ∧ diagonal (V z) = Y + z.re * I :=
      ⟨(V z).im, by rcases hz.eq_or_lt with h | h
                    exacts [((hVsign z).2.2 h.symm).ge, ((hVsign z).1.2 h).le],
        by apply Complex.ext <;> simp [diagonal, hVre]⟩
    rw [hu]
    have h0 : (Φ Y).im = 0 := hΦ0 Y fun hmem => by
      have hd' : diagonal (Y : ℂ) = (Y : ℂ) * I := by simp [diagonal]
      show f₂ (diagonal (Y : ℂ)) = 0
      rw [hd']
      have hm : diagonal (Y : ℂ) ∈ W₂ := hmem
      rw [hd'] at hm
      exact hzero Y hY hm.1
    have h1 := (hΦmono Y).lt_iff_lt (a := 0) (b := z.re)
    have h2 := (hΦmono Y).injective.eq_iff (a := z.re) (b := 0)
    simp only [ofReal_zero, zero_mul, add_zero, h0] at h1 h2
    exact ⟨h1, h2⟩

/-- An arc across the open quadrant from the imaginary axis to the real one, transversal to
both. -/
private structure IsQuadrantArc (w : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ w
  injOn : InjOn w (Icc 0 1)
  deriv_ne : ∀ t ∈ Icc (0 : ℝ) 1, deriv w t ≠ 0
  interior : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (w t).re ∧ 0 < (w t).im
  start : (w 0).re = 0 ∧ 0 < (w 0).im ∧ (deriv w 0).re ≠ 0
  finish : (w 1).im = 0 ∧ 0 < (w 1).re ∧ (deriv w 1).im ≠ 0

/-- An arc across the quadrant stays in the closed quadrant and misses the corner. -/
private lemma IsQuadrantArc.mem {w : ℝ → ℂ} (h : IsQuadrantArc w) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ (w t).re ∧ 0 ≤ (w t).im ∧ w t ≠ 0 := by
  rcases eq_or_lt_of_le ht.1 with rfl | h0
  · exact ⟨h.start.1.ge, h.start.2.1.le, fun e => by
      have := h.start.2.1; rw [e, zero_im] at this; exact this.false⟩
  rcases eq_or_lt_of_le ht.2 with rfl | h1
  · exact ⟨h.finish.2.1.le, h.finish.1.ge, fun e => by
      have := h.finish.2.1; rw [e, zero_re] at this; exact this.false⟩
  obtain ⟨hr, hi⟩ := h.interior t ⟨h0, h1⟩
  exact ⟨hr.le, hi.le, fun e => by rw [e, zero_re] at hr; exact hr.false⟩

/-- The square is injective on the closed quadrant. -/
private lemma injOn_sq_quadrant :
    InjOn (fun z : ℂ => z ^ 2) {z | 0 ≤ z.re ∧ 0 ≤ z.im} := fun z hz w hw e => by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 e with h | h
  · exact h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [neg_re, neg_im] at hre him
  exact Complex.ext (by linarith [hz.1, hw.1]) (by linarith [hz.2, hw.2])

/-- The square of an arc across the quadrant is an arc in the half plane. -/
private lemma IsQuadrantArc.sq {w : ℝ → ℂ} (h : IsQuadrantArc w) :
    IsHalfPlaneArc fun t => w t ^ 2 := by
  have hd : ∀ t, deriv (fun t => w t ^ 2) t = 2 * w t * deriv w t := fun t => by
    simpa using ((h.smooth.differentiable (by simp) t).hasDerivAt.fun_pow 2).deriv
  refine ⟨⟨univ, isOpen_univ, subset_univ _, (h.smooth.pow 2).contDiffOn⟩, fun t ht => ?_,
    fun s hs t ht e => h.injOn hs ht (injOn_sq_quadrant ⟨(h.mem hs).1, (h.mem hs).2.1⟩
      ⟨(h.mem ht).1, (h.mem ht).2.1⟩ e), fun t ht => ?_, ?_, ?_, ?_, ?_⟩
  · rw [hd]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (h.mem ht).2.2) (h.deriv_ne t ht)
  · obtain ⟨hr, hi⟩ := h.interior t ht
    simpa [pow_two] using add_pos (mul_pos hr hi) (mul_pos hi hr)
  · simp [pow_two, h.start.1]
  · simp [pow_two, h.finish.1]
  · rw [hd]
    simpa [h.start.1] using mul_ne_zero h.start.2.1.ne' h.start.2.2
  · rw [hd]
    simpa [h.finish.1] using mul_ne_zero h.finish.2.1.ne' h.finish.2.2

/-- Two arcs across the quadrant with the same ends and, near them, the same points differ by a
diffeomorphism of the plane with compact support in the open quadrant. -/
private lemma exists_diffeomorph_quadrant {u v : ℝ → ℂ} (hu : IsQuadrantArc u)
    (hv : IsQuadrantArc v) (h0 : v 0 = u 0) (h1 : v 1 = u 1)
    (he0 : ∀ᶠ t in 𝓝[≥] (0 : ℝ), v t ∈ u '' Icc 0 1)
    (he1 : ∀ᶠ t in 𝓝[≤] (1 : ℝ), v t ∈ u '' Icc 0 1) :
    ∃ (Φ : ℂ ≃ₘ[ℝ] ℂ) (K : Set ℂ), IsCompact K ∧ K ⊆ Ioi 0 ×ℂ Ioi 0 ∧
      (∀ z ∉ K, Φ z = z) ∧ Φ '' (u '' Icc 0 1) = v '' Icc 0 1 := by
  obtain ⟨M, K, hK, hKU, hfix, himg⟩ := exists_motion_halfPlaneArcs 1
    (fun _ t => u t ^ 2) (fun _ t => v t ^ 2) (fun _ => hu.sq) (fun _ => hv.sq)
    (Subsingleton.pairwise) (Subsingleton.pairwise) (fun _ => by simp [h0])
    (fun _ => by simp [h1])
    (fun _ => he0.mono fun t ⟨s, hs, e⟩ => ⟨s, hs, by simp [e]⟩)
    (fun _ => he1.mono fun t ⟨s, hs, e⟩ => ⟨s, hs, by simp [e]⟩)
  set e : ℂ → ℂ := fun x => Complex.exp (Complex.log x / 2)
  set V : Set ℂ := Ioi 0 ×ℂ Ioi 0
  have hsq : MapsTo (fun z : ℂ => z ^ 2) V upperHalfSet := fun z hz => by
    show 0 < (z ^ 2).im
    simpa [pow_two] using add_pos (mul_pos hz.1 hz.2) (mul_pos hz.2 hz.1)
  have hpos : ∀ x ∈ upperHalfSet, 0 < x.arg ∧ x.arg < Real.pi := fun x (hx : 0 < x.im) =>
    ⟨(arg_nonneg_iff.2 hx.le).lt_of_ne fun h => hx.ne' (arg_eq_zero_iff.1 h.symm).2,
      arg_lt_pi_iff.2 (.inr hx.ne')⟩
  have hm : MapsTo e upperHalfSet V := fun x hx => by
    obtain ⟨ha, hb⟩ := hpos x hx
    constructor
    · show 0 < (e x).re
      simp only [e, exp_re, div_ofNat_im, log_im]
      exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],
        by linarith⟩)
    · show 0 < (e x).im
      simp only [e, exp_im, div_ofNat_im, log_im]
      exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_mem_Ioo ⟨by linarith,
        by linarith [Real.pi_pos]⟩)
  have hl : ∀ x ∈ upperHalfSet, e x ^ 2 = x := fun x (hx : 0 < x.im) => by
    simp only [e]
    rw [← Complex.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero,
      Complex.exp_log fun h => by simp [h] at hx]
  have hclosed : V ⊆ {z | 0 ≤ z.re ∧ 0 ≤ z.im} := fun z hz => ⟨le_of_lt hz.1, le_of_lt hz.2⟩
  obtain ⟨M', hfix', heq⟩ := exists_motion_conj isOpen_upperHalfSet
    (isOpen_Ioi.reProdIm isOpen_Ioi) (e := e) (e' := fun z => z ^ 2)
    (fun x hx => ((contDiff_exp.contDiffAt.comp x (((Complex.contDiffAt_log
      (mem_slitPlane_iff.2 (.inr (ne_of_gt hx)))).restrict_scalars ℝ).div_const 2))
        ).contDiffWithinAt)
    (contDiff_id.pow 2).contDiffOn hm hsq hl
    (fun y hy => injOn_sq_quadrant (hclosed (hm (hsq hy))) (hclosed hy) (hl _ (hsq hy))) M hK hKU
    hfix
  let Φ : ℂ ≃ₘ[ℝ] ℂ :=
    { toFun := M'.toFun 1, invFun := M'.invFun 1
      left_inv := M'.left_inv 1, right_inv := M'.right_inv 1
      contMDiff_toFun := M'.contMDiff_toFun_apply 1
      contMDiff_invFun := M'.contMDiff_invFun_apply 1 }
  refine ⟨Φ, e '' K, hK.image_of_continuousOn ?_, fun z ⟨x, hx, hz⟩ => hz ▸ hm (hKU hx),
    hfix' 1, ?_⟩
  · exact continuousOn_of_forall_continuousAt fun x hx => continuous_exp.continuousAt.comp
      ((continuousAt_clog (mem_slitPlane_iff.2 (.inr (ne_of_gt (hKU hx))))).div_const 2)
  -- the square carries one motion to the other
  have key : ∀ z : ℂ, 0 ≤ z.re → 0 ≤ z.im →
      (0 ≤ (Φ z).re ∧ 0 ≤ (Φ z).im) ∧ Φ z ^ 2 = M.toFun 1 (z ^ 2) := fun z hr hi => by
    by_cases hz : z ∈ V
    · have hx := hsq hz
      have hU : M.toFun 1 (z ^ 2) ∈ upperHalfSet := by
        by_contra hn
        have := (LeftInverse.injective (M.left_inv 1)) (hfix 1 _ fun h => hn (hKU h))
        exact hn (by rw [this]; exact hx)
      have h : Φ z = e (M.toFun 1 (z ^ 2)) := by
        conv_lhs => rw [← injOn_sq_quadrant (hclosed (hm hx)) (hclosed hz) (hl _ hx)]
        exact heq 1 _ hx
      rw [h]
      exact ⟨hclosed (hm hU), hl _ hU⟩
    · have h : Φ z = z := hfix' 1 z fun ⟨x, hx, he⟩ => hz (he ▸ hm (hKU hx))
      rw [h]
      refine ⟨⟨hr, hi⟩, (hfix 1 _ fun hx => hz ?_).symm⟩
      have h2 : 0 < z.re * z.im := by
        have : 0 < (z ^ 2).im := hKU hx
        simp [pow_two] at this
        linarith [mul_comm z.re z.im]
      exact ⟨(pos_of_mul_pos_left h2 hi), (pos_of_mul_pos_right h2 hr)⟩
  have himg0 := himg 0
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    obtain ⟨h, hs⟩ := key _ (hu.mem ht).1 (hu.mem ht).2.1
    obtain ⟨t', ht', e'⟩ : Φ (u t) ^ 2 ∈ (fun t => v t ^ 2) '' Icc (0 : ℝ) 1 :=
      himg0 ▸ ⟨u t ^ 2, ⟨t, ht, rfl⟩, hs.symm⟩
    exact ⟨t', ht', injOn_sq_quadrant ⟨(hv.mem ht').1, (hv.mem ht').2.1⟩ h e'⟩
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨_, ⟨t', ht', rfl⟩, e'⟩ : v t ^ 2 ∈ M.toFun 1 '' ((fun t => u t ^ 2) '' Icc (0 : ℝ) 1) :=
      himg0 ▸ ⟨t, ht, rfl⟩
    obtain ⟨h, hs⟩ := key _ (hu.mem ht').1 (hu.mem ht').2.1
    exact ⟨u t', ⟨t', ht', rfl⟩,
      injOn_sq_quadrant h ⟨(hv.mem ht).1, (hv.mem ht).2.1⟩ (hs.trans e')⟩

/-- An antitone function that is `T` up to a point and `r - Y` from a later one on, both between
`max (r - T) 0` and `r`. -/
private lemma exists_antitone_step {T r : ℝ} (hT : 0 < T) (hr : 0 < r) :
    ∃ (a : ℝ → ℝ) (p q : ℝ), 0 < p ∧ p < q ∧ q < r ∧ ContDiff ℝ ∞ a ∧ Antitone a ∧
      (∀ Y ≤ p, a Y = T) ∧ (∀ Y, q ≤ Y → a Y = r - Y) ∧ ∀ Y < r, 0 < a Y := by
  set p := (max (r - T) 0 + r) / 2 with hp
  have h1 := le_max_left (r - T) 0
  have h2 := le_max_right (r - T) 0
  have h3 : max (r - T) 0 < r := max_lt (by linarith) hr
  set q := (p + r) / 2 with hq
  set s : ℝ → ℝ := fun Y => Real.smoothTransition ((Y - p) / (q - p))
  have hqp : 0 < q - p := by linarith
  have hs : Monotone s := fun Y Z h => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith) hqp.le)
  have hs0 : ∀ Y ≤ p, s Y = 0 := fun Y h =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hqp.le)
  refine ⟨fun Y => T - s Y * (T - r + Y), p, q, by linarith, by linarith, by linarith,
    contDiff_const.sub ((Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _)).mul (contDiff_const.add contDiff_id)),
    fun Y Z h => ?_, fun Y h => by simp [hs0 Y h], fun Y h => ?_, fun Y h => ?_⟩
  · rcases le_or_gt Z p with hZ | hZ
    · simp [hs0 Z hZ, hs0 Y (h.trans hZ)]
    have hn : 0 ≤ T - r + Z := by linarith
    rcases le_or_gt Y p with hY | hY
    · simpa [hs0 Y hY] using mul_nonneg (Real.smoothTransition.nonneg _) hn
    · exact sub_le_sub_left (mul_le_mul (hs h) (by linarith) (by linarith)
        (Real.smoothTransition.nonneg _)) T
  · have : s Y = 1 := Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hqp]; linarith)
    simp only [this]
    ring
  · have h4 : 0 ≤ s Y := Real.smoothTransition.nonneg _
    have h5 : s Y ≤ 1 := Real.smoothTransition.le_one _
    show 0 < T - s Y * (T - r + Y)
    rcases h5.eq_or_lt with h6 | h6
    · rw [h6]; linarith
    · nlinarith [mul_nonneg h4 (sub_nonneg.2 h.le), mul_pos (sub_pos.2 h6) hT]

/-- A diffeomorphism of the plane keeps the velocity of a curve from vanishing. -/
private lemma deriv_comp_ne_zero (Φ : ℂ ≃ₘ[ℝ] ℂ) {w : ℝ → ℂ} {t : ℝ}
    (hw : DifferentiableAt ℝ w t) (h : deriv w t ≠ 0) : deriv (Φ ∘ w) t ≠ 0 := fun e => h (by
  have hΦ : DifferentiableAt ℝ Φ (w t) := (Φ.contMDiff.contDiff.differentiable (by simp)) _
  have h2 : HasDerivAt (Φ.symm ∘ Φ ∘ w) (fderiv ℝ Φ.symm (Φ (w t)) 0) t :=
    ((Φ.symm.contMDiff.contDiff.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t
      (e ▸ (hΦ.comp t hw).hasDerivAt)
  rw [map_zero, show (Φ.symm ∘ Φ ∘ w) = w from funext fun s => Φ.symm_apply_apply _] at h2
  exact h2.deriv)

/-- An injective immersion of a neighbourhood of the segment `i [0, 1]` that keeps the quadrant and
its sides extends from a neighbourhood of the segment, possibly contracted towards the imaginary
axis, to a diffeomorphism of the plane that keeps the quadrant and its sides and carries the graph
of an antitone function to a given arc across the quadrant leaving the segment along an image of a
horizontal line. -/
theorem exists_quadrant_straightening {ν : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hseg : ∀ X ∈ Icc (0 : ℝ) 1, (X : ℂ) * I ∈ U) (hν : ContDiffOn ℝ ∞ ν U) (hinj : InjOn ν U)
    (hd : ∀ z ∈ U, Bijective (fderiv ℝ ν z))
    (him : ∀ z ∈ U, (0 < (ν z).im ↔ 0 < z.im) ∧ ((ν z).im = 0 ↔ z.im = 0))
    (hre : ∀ z ∈ U, 0 ≤ z.im → (0 < (ν z).re ↔ 0 < z.re) ∧ ((ν z).re = 0 ↔ z.re = 0))
    {Γ : ℝ → ℂ} {T : ℝ} (hT : T ∈ Ioo (0 : ℝ) 1) (hΓ : ContDiff ℝ ∞ Γ)
    (hΓinj : InjOn Γ (Icc 0 1)) (hΓd : ∀ s ∈ Icc (0 : ℝ) 1, deriv Γ s ≠ 0)
    (hΓ0 : Γ 0 = ν (T * I)) (hΓT : ∀ᶠ s in 𝓝[≥] (0 : ℝ), Γ s ∈ ν '' {z ∈ U | z.im = T})
    (hΓ1 : (Γ 1).im = 0 ∧ 0 < (Γ 1).re ∧ (deriv Γ 1).im ≠ 0)
    (hΓq : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < (Γ s).re ∧ 0 < (Γ s).im) :
    ∃ (H : ℂ ≃ₘ[ℝ] ℂ) (a : ℝ → ℝ) (c η r : ℝ), 1 ≤ c ∧ 0 < η ∧ η < r ∧
      (∀ z : ℂ, |z.re| ≤ η → z.im ∈ Icc (-η) (1 + η) →
        ((z.re / c : ℝ) : ℂ) + z.im * I ∈ U ∧ H z = ν ((z.re / c : ℝ) + z.im * I)) ∧
      (∀ z, (0 < (H z).im ↔ 0 < z.im) ∧ ((H z).im = 0 ↔ z.im = 0)) ∧
      (∀ z, 0 ≤ z.im → (0 < (H z).re ↔ 0 < z.re) ∧ ((H z).re = 0 ↔ z.re = 0)) ∧
      ContDiff ℝ ∞ a ∧ Antitone a ∧ (∀ Y ≤ η, a Y = T) ∧ a r = 0 ∧ (∀ Y < r, 0 < a Y) ∧
      (∀ Y, r < Y → a Y < 0) ∧
      H '' ((fun Y : ℝ => (Y : ℂ) + a Y * I) '' Icc 0 r) = Γ '' Icc 0 1 := by
  obtain ⟨H₁, η₁, hη₁, hboxU, hH₁, hH₁im, hH₁re⟩ := exists_extension hU hseg hν hd him hre
  set Γ₁ : ℝ → ℂ := H₁.symm ∘ Γ
  have hHΓ : ∀ s, H₁ (Γ₁ s) = Γ s := fun s => H₁.apply_symm_apply _
  have hΓ₁ : ContDiff ℝ ∞ Γ₁ := H₁.symm.contMDiff.contDiff.comp hΓ
  set O : Set ℂ := Ioo (-η₁) η₁ ×ℂ Ioo (-η₁) (1 + η₁)
  have hO : ∀ z ∈ O, z ∈ Icc (-η₁) η₁ ×ℂ Icc (-η₁) (1 + η₁) := fun z hz =>
    ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  have hTO : (T : ℂ) * I ∈ O :=
    ⟨by simpa using hη₁, by
      simpa using (show T ∈ Ioo (-η₁) (1 + η₁) from ⟨by linarith [hT.1], by linarith [hT.2]⟩)⟩
  have hΓ₁0 : Γ₁ 0 = T * I := by
    simp only [Γ₁, comp_apply, hΓ0, ← hH₁ _ (hO _ hTO)]
    exact H₁.symm_apply_apply _
  have hev0 : ∀ᶠ s in 𝓝[≥] (0 : ℝ), (Γ₁ s).im = T := by
    filter_upwards [hΓT, nhdsWithin_le_nhds ((hΓ₁.continuous.tendsto 0).eventually
      ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds (hΓ₁0.symm ▸ hTO : Γ₁ 0 ∈ O)))]
      with s ⟨z, ⟨hzU, hzT⟩, hz⟩ hs
    have h := (hH₁ _ (hO _ hs)).symm.trans ((hHΓ s).trans hz.symm)
    rw [hinj (hboxU (hO _ hs)) hzU h, hzT]
  have him1 : (Γ₁ 1).im = 0 := (hH₁im _).2.1 ((congrArg Complex.im (hHΓ 1)).trans hΓ1.1)
  set r := (Γ₁ 1).re
  have hr : 0 < r := ((hH₁re _ him1.ge).1).1 (by rw [hHΓ]; exact hΓ1.2.1)
  have hint : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < (Γ₁ s).re ∧ 0 < (Γ₁ s).im := fun s hs => by
    have h := (hH₁im (Γ₁ s)).1.1 (by rw [hHΓ]; exact (hΓq s hs).2)
    exact ⟨(hH₁re _ h.le).1.1 (by rw [hHΓ]; exact (hΓq s hs).1), h⟩
  have hd₁ : ∀ s ∈ Icc (0 : ℝ) 1, deriv Γ₁ s ≠ 0 := fun s hs =>
    deriv_comp_ne_zero H₁.symm (hΓ.differentiable (by simp) s) (hΓd s hs)
  have hd1 : (deriv Γ₁ 1).im ≠ 0 := fun h => hΓ1.2.2 (by
    have hH := (H₁.contMDiff.contDiff.differentiable (by simp) (Γ₁ 1)).hasFDerivAt
    have h1 : (fderiv ℝ H₁ (Γ₁ 1) 1).im = 0 := by
      have h := (imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hH.comp_hasDerivAt_of_eq
        (x := (0 : ℝ)) ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_add (Γ₁ 1)) (by simp))).unique
          ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
            (Eventually.of_forall fun t => (hH₁im _).2.2 (by simp [him1])))
      simpa using h
    have h2 : deriv Γ 1 = fderiv ℝ H₁ (Γ₁ 1) (deriv Γ₁ 1) := by
      rw [show Γ = H₁ ∘ Γ₁ from funext fun s => (hHΓ s).symm]
      exact (hH.comp_hasDerivAt 1 (hΓ₁.differentiable (by simp) 1).hasDerivAt).deriv
    rw [h2, show deriv Γ₁ 1 = (deriv Γ₁ 1).re • (1 : ℂ) from Complex.ext (by simp) (by simp [h]),
      map_smul, smul_im, h1, smul_zero])
  -- straighten the last germ
  obtain ⟨g, W, hW, hW0, hg, hg0, hgev⟩ :=
    exists_graph_of_transverse isOpen_univ (mem_univ (1 : ℝ)) hΓ₁.contDiffOn him1 hd1
  obtain ⟨J, J', hJ, hJ', hJl, hJr, hJim, hJfix, hJev⟩ := exists_diffeomorph_germ (g' := fun y =>
    r - y) hW hW0 hg (contDiff_const.sub contDiff_id).contDiffOn (by simpa using hg0) (half_pos hr)
  have hJleft : ∀ z : ℂ, z.re ≤ r / 2 → J z = z := fun z hz => hJfix z (.inl (by
    rw [hg0, abs_sub_comm]; exact le_abs.2 (.inl (by linarith))))
  have hJre : ∀ z, (0 < (J z).re ↔ 0 < z.re) ∧ ((J z).re = 0 ↔ z.re = 0) := fun z => by
    rcases le_or_gt z.re (r / 2) with h | h
    · simp [hJleft z h]
    have h' : r / 2 < (J z).re := by
      by_contra hn
      rw [hJl.injective (hJleft _ (not_lt.1 hn))] at hn
      exact hn h
    constructor <;> constructor <;> intro _ <;> linarith
  let Jd : ℂ ≃ₘ[ℝ] ℂ :=
    { toFun := J, invFun := J', left_inv := hJl, right_inv := hJr
      contMDiff_toFun := hJ.contMDiff, contMDiff_invFun := hJ'.contMDiff }
  set Γ₂ : ℝ → ℂ := J ∘ Γ₁
  have hΓ₂ : ContDiff ℝ ∞ Γ₂ := hJ.comp hΓ₁
  have hnear0 : ∀ᶠ s in 𝓝 (0 : ℝ), Γ₂ s = Γ₁ s ∧ (Γ₁ s).re < r / 2 := by
    filter_upwards [((continuous_re.comp hΓ₁.continuous).tendsto 0).eventually
      (gt_mem_nhds (show (Γ₁ 0).re < r / 2 by simpa [hΓ₁0] using half_pos hr))] with s hs
    exact ⟨hJleft _ (le_of_lt hs), hs⟩
  have hnear1 : ∀ᶠ s in 𝓝 (1 : ℝ),
      Γ₂ s = ((r - (Γ₁ s).im : ℝ) : ℂ) + (Γ₁ s).im * I := by
    filter_upwards [hgev, ((continuous_im.comp hΓ₁.continuous).tendsto' 1 0 him1).eventually hJev]
      with s hs hs'
    show J (Γ₁ s) = _
    rw [hs]
    simpa using hs'
  have hd0 : (deriv Γ₁ 0).re ≠ 0 := fun h => by
    refine hd₁ 0 (left_mem_Icc.2 zero_le_one) (Complex.ext h ?_)
    refine (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _
      (imCLM.hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ)
        (hΓ₁.differentiable (by simp) 0).hasDerivAt.hasDerivWithinAt)
      ((hasDerivWithinAt_const (0 : ℝ) (Ici 0) T).congr_of_eventuallyEq hev0 (by simp [hΓ₁0]))
  have hvq : IsQuadrantArc Γ₂ := by
    refine ⟨hΓ₂, (Jd.injective.comp H₁.symm.injective).comp_injOn hΓinj,
      fun s hs => deriv_comp_ne_zero Jd (hΓ₁.differentiable (by simp) s) (hd₁ s hs),
      fun s hs => ⟨(hJre _).1.2 (hint s hs).1, by simpa [Γ₂, hJim] using (hint s hs).2⟩, ?_, ?_⟩
    · rw [Filter.EventuallyEq.deriv_eq (hnear0.mono fun s hs => hs.1)]
      refine ⟨?_, ?_, hd0⟩ <;> rw [hnear0.self_of_nhds.1, hΓ₁0] <;> simp [hT.1]
    · refine ⟨by simp [Γ₂, hJim, him1], (hJre _).1.2 hr, ?_⟩
      have h := (imCLM.hasFDerivAt.comp_hasDerivAt (1 : ℝ)
        (hΓ₂.differentiable (by simp) 1).hasDerivAt).unique
          ((imCLM.hasFDerivAt.comp_hasDerivAt (1 : ℝ)
            (hΓ₁.differentiable (by simp) 1).hasDerivAt).congr_of_eventuallyEq
              (Eventually.of_forall fun s => by simp [Γ₂, hJim]))
      intro h0
      exact hd1 (h.symm.trans h0)
  -- the model
  obtain ⟨a, p, q, hp, hpq, hqr, ha, hanti, hap, haq, hapos⟩ := exists_antitone_step hT.1 hr
  set u : ℝ → ℂ := fun t => ((t * r : ℝ) : ℂ) + a (t * r) * I
  have hu : ContDiff ℝ ∞ u := (ofRealCLM.contDiff.comp (contDiff_id.mul contDiff_const)).add
    ((ofRealCLM.contDiff.comp (ha.comp (contDiff_id.mul contDiff_const))).mul contDiff_const)
  have hud : ∀ t, HasDerivAt u ((r : ℂ) + (deriv a (t * r) * r : ℝ) * I) t := fun t => by
    have h1 : HasDerivAt (fun t => t * r) r t := by simpa using (hasDerivAt_id t).mul_const r
    exact h1.ofReal_comp.add
      (((ha.differentiable (by simp) _).hasDerivAt.comp t h1).ofReal_comp.mul_const I)
  have hud' : ∀ t, (deriv u t).re = r ∧ (deriv u t).im = deriv a (t * r) * r := fun t => by
    simp [(hud t).deriv]
  have har : deriv a r = -1 := by
    rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Ici_mem_nhds hqr) haq)]
    simp
  have huq : IsQuadrantArc u := by
    refine ⟨hu, fun s _ t _ e => ?_, fun t _ e => ?_, fun t ht => ?_, ?_, ?_⟩
    · have := congrArg Complex.re e
      simp [u, hr.ne'] at this
      exact this
    · have := (hud' t).1
      rw [e, zero_re] at this
      exact hr.ne this
    · simpa [u] using And.intro (mul_pos ht.1 hr)
        (hapos (t * r) (mul_lt_of_lt_one_left hr ht.2))
    · refine ⟨by simp [u], by simpa [u, hap 0 hp.le] using hT.1, ?_⟩
      rw [(hud' 0).1]; exact hr.ne'
    · refine ⟨by simp [u, haq r hqr.le], by simpa [u] using hr, ?_⟩
      rw [(hud' 1).2, one_mul, har]
      simpa using hr.ne'
  have hmem : ∀ Y ∈ Icc (0 : ℝ) r, (Y : ℂ) + a Y * I ∈ u '' Icc 0 1 := fun Y hY =>
    ⟨Y / r, ⟨div_nonneg hY.1 hr.le, div_le_one_of_le₀ hY.2 hr.le⟩,
      by simp only [u, div_mul_cancel₀ Y hr.ne']⟩
  have hgraph : u '' Icc 0 1 = (fun Y : ℝ => (Y : ℂ) + a Y * I) '' Icc 0 r := by
    refine Subset.antisymm ?_ (image_subset_iff.2 hmem)
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨t * r, ⟨mul_nonneg ht.1 hr.le, mul_le_of_le_one_left hr.le ht.2⟩, rfl⟩
  obtain ⟨Φ, K, hK, hKq, hΦfix, hΦimg⟩ := exists_diffeomorph_quadrant huq hvq
    (by rw [hnear0.self_of_nhds.1, hΓ₁0]; simp [u, hap 0 hp.le])
    (by rw [hnear1.self_of_nhds]; simp [u, him1, haq r hqr.le])
    (by
      filter_upwards [hev0, nhdsWithin_le_nhds hnear0, nhdsWithin_le_nhds
        ((((continuous_re.comp hΓ₁.continuous).tendsto' 0 0 (by simp [hΓ₁0]))).eventually
          (gt_mem_nhds hp)), Icc_mem_nhdsGE zero_lt_one] with s h1 ⟨h2, h3⟩ (h4 : _ < p) hs
      have h0 : 0 ≤ (Γ₂ s).re := (hvq.mem hs).1
      rw [h2] at h0 ⊢
      have := hmem (Γ₁ s).re ⟨h0, by linarith⟩
      rwa [hap _ (show (Γ₁ s).re ≤ p from h4.le), ← h1, re_add_im] at this)
    (by
      filter_upwards [nhdsWithin_le_nhds hnear1, nhdsWithin_le_nhds
        (((continuous_im.comp hΓ₁.continuous).tendsto' 1 0 him1).eventually
          (gt_mem_nhds (sub_pos.2 hqr))), Icc_mem_nhdsLE zero_lt_one] with s h1 (h2 : _ < r - q) hs
      have h0 : 0 ≤ (Γ₂ s).im := (hvq.mem hs).2.1
      simp only [Γ₂, comp_apply, hJim] at h0 h2
      have := hmem (r - (Γ₁ s).im) ⟨by linarith, by linarith⟩
      rw [haq _ (by linarith), sub_sub_cancel] at this
      rwa [h1])
  obtain ⟨m, hm, hmK⟩ := hK.exists_forall_le' (f := Complex.re) (a := 0)
    continuous_re.continuousOn fun z hz => (hKq hz).1
  set η := min (min η₁ p) (min (r / 2) (m / 2))
  have hη : 0 < η := lt_min (lt_min hη₁ hp) (lt_min (half_pos hr) (half_pos hm))
  have hη1 : η ≤ η₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hη2 : η ≤ p := (min_le_left _ _).trans (min_le_right _ _)
  have hη3 : η ≤ r / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη4 : η ≤ m / 2 := (min_le_right _ _).trans (min_le_right _ _)
  -- the motion keeps the sides
  have hΦsign : ∀ z, (0 < (Φ z).im ↔ 0 < z.im) ∧ ((Φ z).im = 0 ↔ z.im = 0) ∧
      (0 < (Φ z).re ↔ 0 < z.re) ∧ ((Φ z).re = 0 ↔ z.re = 0) := fun z => by
    by_cases hz : z ∈ K
    · have hz' : Φ z ∈ K := by
        by_contra hn
        exact hn ((Φ.injective (hΦfix _ hn)).symm ▸ hz)
      obtain ⟨h1, h2⟩ := hKq hz
      obtain ⟨h3, h4⟩ := hKq hz'
      exact ⟨iff_of_true h4 h2, iff_of_false (ne_of_gt h4) (ne_of_gt h2), iff_of_true h3 h1,
        iff_of_false (ne_of_gt h3) (ne_of_gt h1)⟩
    · simp [hΦfix z hz]
  have hJ'im : ∀ z, (J' z).im = z.im := fun z => by rw [← hJim (J' z), hJr z]
  refine ⟨(Φ.trans Jd.symm).trans H₁, a, 1, η, r, le_rfl, hη, by linarith, fun z hzr hzi => ?_,
    fun z => ?_, fun z hz => ?_, ha, hanti, fun Y hY => hap Y (hY.trans hη2),
    by rw [haq r hqr.le, sub_self], hapos,
    fun Y hY => by rw [haq Y (hqr.le.trans hY.le)]; linarith, ?_⟩
  · have hbox : z ∈ Icc (-η₁) η₁ ×ℂ Icc (-η₁) (1 + η₁) :=
      ⟨abs_le.1 (hzr.trans hη1), by linarith [hzi.1], by linarith [hzi.2]⟩
    have h1 : Φ z = z := hΦfix z fun hz => by linarith [hmK z hz, le_abs_self z.re]
    have h2 : J' z = z := by
      conv_lhs => rw [← hJleft z (by linarith [le_abs_self z.re])]
      exact hJl z
    rw [div_one, re_add_im]
    exact ⟨hboxU hbox, by show H₁ (J' (Φ z)) = _; rw [h1, h2, hH₁ z hbox]⟩
  · show (0 < (H₁ (J' (Φ z))).im ↔ _) ∧ ((H₁ (J' (Φ z))).im = 0 ↔ _)
    rw [(hH₁im _).1, (hH₁im _).2, hJ'im, (hΦsign z).1, (hΦsign z).2.1]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · show (0 < (H₁ (J' (Φ z))).re ↔ _) ∧ ((H₁ (J' (Φ z))).re = 0 ↔ _)
    have hz' : 0 ≤ (J' (Φ z)).im := by
      rw [hJ'im]
      rcases hz.eq_or_lt with h | h
      exacts [((hΦsign z).2.1.2 h.symm).ge, ((hΦsign z).1.2 h).le]
    have h := hJre (J' (Φ z))
    rw [hJr] at h
    rw [(hH₁re _ hz').1, (hH₁re _ hz').2, ← h.1, ← h.2, (hΦsign z).2.2.1, (hΦsign z).2.2.2]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · rw [← hgraph]
    show (fun z => H₁ (J' (Φ z))) '' _ = _
    rw [← image_image (fun w => H₁ (J' w)) Φ, hΦimg, image_image]
    simp only [Γ₂, comp_apply, hJl _, hHΓ]

end Canon.PlaneCurves

end
