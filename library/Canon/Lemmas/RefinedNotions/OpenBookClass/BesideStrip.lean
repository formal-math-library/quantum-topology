/-
Lemmas only: the points beside a curve in a strip about an arc of it.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Sides
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.HS.CircleBand
import Canon.Lemmas.FloerAnalysis.ISO.BandCoordinates

/-!
# Points beside a curve in a strip

An arc of a curve on a surface is the axis of a positively oriented strip.  Seen outward from a
point of the axis, the points on the left of the curve are above the axis on the one half of the arc
and below it on the other.

## Main results

* `RefinedNotions.OpenBookClass.eventually_sidePoint_eq_strip`
-/

open Set Filter Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Isotopy (bandDeriv)
open scoped Manifold ContDiff Topology

noncomputable section

namespace RefinedNotions.OpenBookClass

/-- Near a point where the derivative is not zero a function grows or falls as it says. -/
theorem eventually_sub_mul_pos {g : ℝ → ℝ} {b x : ℝ} (h : HasDerivAt g b x) (hb : b ≠ 0) :
    ∀ᶠ y in 𝓝[≠] x, 0 < (g y - g x) * (y - x) * b := by
  filter_upwards [((hasDerivAt_iff_tendsto_slope.1 h).mul_const b).eventually
    (lt_mem_nhds (mul_self_pos.2 hb)), self_mem_nhdsWithin] with y hy hyx
  have h1 : y - x ≠ 0 := sub_ne_zero.2 hyx
  have h2 := mul_pos (mul_self_pos.2 h1) hy
  rwa [slope_def_field, show (y - x) * (y - x) * ((g y - g x) / (y - x) * b) =
    (g y - g x) * (y - x) * b by field_simp] at h2

/-- A linear map multiplies areas by its determinant. -/
theorem apply_mul_sub_apply_mul (L : ℂ →L[ℝ] ℝ × ℝ) (a b : ℂ) :
    (L a).1 * (L b).2 - (L a).2 * (L b).1 = signedArea a b *
      ((L 1).1 * (L Complex.I).2 - (L 1).2 * (L Complex.I).1) := by
  have h : ∀ a : ℂ, L a = a.re • L 1 + a.im • L Complex.I := fun a => by
    rw [← map_smul, ← map_smul, ← map_add]
    exact congrArg L (by simp [Complex.re_add_im])
  rw [h a, h b, signedArea]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- **Beside a curve in a strip.**  Seen outward from the middle of the strip, the points on the
left of the curve lie above the axis on the one half and below it on the other. -/
theorem eventually_sidePoint_eq_strip {V : Circle → S}
    (hV : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ V) {T : ℝ × ℝ → S}
    (hT : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ T (1 / 2, 0))
    (hpos : 0 < signedArea (bandDeriv T (1 / 2, 0) ((1 : ℝ), (0 : ℝ)))
      (bandDeriv T (1 / 2, 0) ((0 : ℝ), (1 : ℝ))))
    (hTV : ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)), T p ∈ range V ↔ p.2 = 0) {θ : ℝ}
    (hθ : V (Circle.exp θ) = T (1 / 2, 0)) {W : Set ℝ} (hW : W ∈ 𝓝 (1 / 2 : ℝ)) :
    ∀ᶠ e in 𝓝[≠] θ, ∃ q ∈ W, q ≠ 1 / 2 ∧ V (Circle.exp e) = T (q, 0) ∧
      ∀ U ∈ 𝓝 (q, (0 : ℝ)), ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ p ∈ U, 0 < p.2 * (q - 1 / 2) ∧
        sidePoint V e (SignType.sign (e - θ) * δ) = T p := by
  have hVf := Diag.isCurveFamily_of_isSmoothEmbedding (c := fun _ : Fin 1 => V) (fun _ => hV)
    fun i j h => absurd (Subsingleton.elim i j) h
  have hVc := hVf.contMDiff 0
  set x₀ := T (1 / 2, 0) with hx₀
  set χ := chartAt ℂ x₀ with hχ
  have hχ0 : x₀ ∈ χ.source := mem_chart_source ℂ x₀
  obtain ⟨Φ, hΦ0, hΦ⟩ := id hT
  have hΦx : Φ (1 / 2, 0) = x₀ := (hΦ hΦ0).symm
  have hxt : x₀ ∈ Φ.target := hΦx ▸ Φ.map_source hΦ0
  have hTΦ : ∀ y ∈ Φ.target, T (Φ.symm y) = y := fun y hy =>
    (hΦ (Φ.map_target hy)).trans (Φ.right_inv hy)
  -- the inverse of the strip in the chart
  let E : ℂ → ℝ × ℝ := fun z => Φ.symm (χ.symm z)
  have hEχ : ∀ y ∈ χ.source, E (χ y) = Φ.symm y := fun y hy => congrArg Φ.symm (χ.left_inv hy)
  have hE0 : E (χ x₀) = (1 / 2, 0) := (hEχ _ hχ0).trans (hΦx ▸ Φ.left_inv hΦ0)
  have hE : ContDiffAt ℝ ∞ E (χ x₀) := by
    refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) (χ x₀)
      (g := Φ.symm) (f := χ.symm) ?_ ?_)
    · rw [χ.left_inv hχ0]
      exact Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds hxt)
    · exact (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := x₀)).contMDiffAt
        (χ.open_target.mem_nhds (χ.map_source hχ0))
  have hdE : ContinuousAt (fderiv ℝ E) (χ x₀) :=
    (hE.fderiv_right (m := 0) (by simp)).continuousAt
  let det : ℂ → ℝ := fun z => (fderiv ℝ E z 1).1 * (fderiv ℝ E z Complex.I).2 -
    (fderiv ℝ E z 1).2 * (fderiv ℝ E z Complex.I).1
  have hdet : 0 < det (χ x₀) := by
    have h1 : HasFDerivAt (fun p => χ (T p)) (bandDeriv T (1 / 2, 0)) ((1 / 2 : ℝ), (0 : ℝ)) := by
      have := (hT.mdifferentiableAt (by simp)).hasMFDerivAt.2
      simp only [mfld_simps] at this
      exact hasFDerivWithinAt_univ.1 this
    have h2 : fderiv ℝ E (χ x₀) ∘L bandDeriv T (1 / 2, 0) = .id ℝ (ℝ × ℝ) := by
      refine ((hE.differentiableAt (by simp)).hasFDerivAt.comp ((1 / 2 : ℝ), (0 : ℝ)) h1).unique
        ((hasFDerivAt_id _).congr_of_eventuallyEq ?_)
      filter_upwards [Φ.open_source.mem_nhds hΦ0, (hT.contMDiffAt.continuousAt).preimage_mem_nhds
        (χ.open_source.mem_nhds hχ0)] with p hp hp'
      exact (hEχ _ hp').trans ((congrArg Φ.symm (hΦ hp)).trans (Φ.left_inv hp))
    have h3 := apply_mul_sub_apply_mul (fderiv ℝ E (χ x₀)) (bandDeriv T (1 / 2, 0) (1, 0))
      (bandDeriv T (1 / 2, 0) (0, 1))
    have h4 : ∀ v, fderiv ℝ E (χ x₀) (bandDeriv T (1 / 2, 0) v) = v := DFunLike.congr_fun h2
    rw [h4, h4] at h3
    norm_num at h3
    exact pos_of_mul_pos_right (h3 ▸ one_pos) hpos.le
  -- the curve in the strip
  let c : ℝ → ℂ := fun φ => χ (V (Circle.exp φ))
  let w : ℝ → ℂ := fun φ => coordVelocity V x₀ (Circle.exp φ)
  have hc0 : c θ = χ x₀ := congrArg χ hθ
  have hθs : V (Circle.exp θ) ∈ χ.source := by rwa [hθ]
  have hθt : V (Circle.exp θ) ∈ Φ.target := by rwa [hθ]
  have hVs : ∀ᶠ φ in 𝓝 θ, V (Circle.exp φ) ∈ χ.source ∧ V (Circle.exp φ) ∈ Φ.target :=
    (hVc.continuous.continuousAt (x := θ)).preimage_mem_nhds ((χ.open_source.inter
      Φ.open_target).mem_nhds ⟨hθs, hθt⟩)
  have hcc : ContinuousAt c θ :=
    (χ.continuousAt hθs).comp (f := fun φ => V (Circle.exp φ)) hVc.continuous.continuousAt
  have hwc : ContinuousAt w θ :=
    (continuousAt_coordVelocity hVc hθs).comp Circle.exp.continuous.continuousAt
  have hEc : Tendsto (fun φ => E (c φ)) (𝓝 θ) (𝓝 (1 / 2, 0)) := by
    have := (hc0 ▸ hE.continuousAt : ContinuousAt E (c θ)).comp hcc
    rwa [ContinuousAt, comp_apply, hc0, hE0] at this
  have h2 : ∀ᶠ φ in 𝓝 θ, (E (c φ)).2 = 0 := by
    filter_upwards [hEc.eventually hTV, hVs] with φ hφ hs
    exact hφ.1 ⟨Circle.exp φ, by rw [hEχ _ hs.1, hTΦ _ hs.2]⟩
  let a : ℝ → ℝ := fun φ => (fderiv ℝ E (c φ) (w φ)).1
  have hac : ContinuousAt a θ :=
    continuous_fst.continuousAt.comp
      ((ContinuousAt.comp (hc0 ▸ hdE : ContinuousAt (fderiv ℝ E) (c θ)) hcc).clm_apply hwc)
  have hcz : Tendsto c (𝓝 θ) (𝓝 (χ x₀)) := by rwa [ContinuousAt, hc0] at hcc
  have hEd : ∀ᶠ φ in 𝓝 θ, DifferentiableAt ℝ E (c φ) := by
    filter_upwards [hcz.eventually ((hE.of_le (m := 1) (by simp)).eventually (by simp))] with φ hφ
    exact hφ.differentiableAt one_ne_zero
  have hdc : ∀ᶠ φ in 𝓝 θ, 0 < det (c φ) := by
    have h := fun z : ℂ => hdE.clm_apply (continuousAt_const (y := z))
    exact hcz.eventually ((((h 1).fst.mul (h Complex.I).snd).sub
      ((h 1).snd.mul (h Complex.I).fst)).eventually (lt_mem_nhds hdet))
  have hder : ∀ᶠ φ in 𝓝 θ, HasDerivAt (fun φ => E (c φ)) (fderiv ℝ E (c φ) (w φ)) φ := by
    filter_upwards [hEd, hVs] with φ hφ hs
    exact hφ.hasFDerivAt.comp_hasDerivAt φ (hasDerivAt_coordVelocity hVc hs.1)
  -- the points beside the curve
  have hside : ∀ᶠ φ in 𝓝 θ, 0 < a φ * (fderiv ℝ E (c φ) (Complex.I * w φ)).2 := by
    filter_upwards [hder, h2.eventually_nhds, hdc, hVs] with φ h h0 hd hs
    have h1 : (fderiv ℝ E (c φ) (w φ)).2 = 0 :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt φ h).unique
        ((hasDerivAt_const φ (0 : ℝ)).congr_of_eventuallyEq h0)
    have h3 := apply_mul_sub_apply_mul (fderiv ℝ E (c φ)) (w φ) (Complex.I * w φ)
    rw [h1, zero_mul, sub_zero] at h3
    rw [h3]
    refine mul_pos ?_ hd
    have h4 := Complex.normSq_pos.2 (coordVelocity_ne_zero (hVf.velocity_ne_zero 0 _) hs.1)
    simpa [signedArea, Complex.normSq_apply] using h4
  have haθ : a θ ≠ 0 := (mul_ne_zero_iff.1 hside.self_of_nhds.ne').1
  have haa : ∀ᶠ φ in 𝓝 θ, 0 < a φ * a θ :=
    (hac.mul_const (a θ)).eventually (lt_mem_nhds (mul_self_pos.2 haθ))
  filter_upwards [eventually_sub_mul_pos
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt θ hder.self_of_nhds) haθ,
    self_mem_nhdsWithin, nhdsWithin_le_nhds (hEc.fst_nhds.eventually hW), nhdsWithin_le_nhds h2,
    nhdsWithin_le_nhds hEd, nhdsWithin_le_nhds hVs, nhdsWithin_le_nhds hside,
    nhdsWithin_le_nhds haa] with e he heθ heW he2 hed hes hesd hea
  have hθ1 : (E (c θ)).1 = 1 / 2 := by rw [hc0, hE0]
  change 0 < ((E (c e)).1 - (E (c θ)).1) * (e - θ) * a θ at he
  rw [hθ1] at he
  have hEe : E (c e) = ((E (c e)).1, 0) := Prod.ext rfl he2
  refine ⟨(E (c e)).1, heW, fun h => ?_, ?_, fun U hU => ?_⟩
  · rw [h, sub_self, zero_mul, zero_mul] at he
    exact he.false
  · rw [← hEe, hEχ _ hes.1, hTΦ _ hes.2]
  set b := (fderiv ℝ E (c e) (Complex.I * w e)).2
  set s : ℝ := ((SignType.sign (e - θ) : SignType) : ℝ)
  have hs : 0 < s * (e - θ) := by
    rw [sign_mul_self]
    exact abs_pos.2 (sub_ne_zero.2 heθ)
  have h0 : sidePoint V e 0 = V (Circle.exp e) := by
    simp only [sidePoint, Complex.ofReal_zero, zero_mul, add_zero]
    exact (chartAt ℂ _).left_inv (mem_chart_source ℂ _)
  have hp : HasDerivAt (fun ε => E (χ (sidePoint V e ε)))
      (fderiv ℝ E (c e) (Complex.I * w e)) 0 :=
    hed.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hasDerivAt_chartAt_sidePoint hes.1)
      (congrArg χ h0.symm)
  have hs0 : Tendsto (fun δ => s * δ) (𝓝[>] (0 : ℝ)) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_const_mul s).tendsto' 0 0 (mul_zero s)).mono_left
      nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun δ hδ =>
        mul_ne_zero (left_ne_zero_of_mul hs.ne') (ne_of_gt hδ)⟩
  have hs1 := hs0.mono_right nhdsWithin_le_nhds
  have hpU : ∀ᶠ ε in 𝓝 (0 : ℝ), E (χ (sidePoint V e ε)) ∈ U :=
    hp.continuousAt.preimage_mem_nhds (by
      rw [h0]
      exact hEe ▸ hU)
  filter_upwards [hs0.eventually (eventually_sub_mul_pos
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hp)
        (right_ne_zero_of_mul hesd.ne')), hs1.eventually hpU, self_mem_nhdsWithin,
    hs1.eventually ((tendsto_sidePoint V e).eventually ((χ.open_source.inter
      Φ.open_target).mem_nhds hes))] with δ hδ hδU hδ0 hδs
  refine ⟨_, hδU, ?_, by rw [hEχ _ hδs.1, hTΦ _ hδs.2]⟩
  change 0 < ((E (χ (sidePoint V e (s * δ)))).2 - (E (χ (sidePoint V e 0))).2) * (s * δ - 0) * b
    at hδ
  rw [h0, show (E (χ (V (Circle.exp e)))).2 = 0 from he2, sub_zero, sub_zero] at hδ
  have h1 := mul_pos (mul_pos hδ he) (mul_pos (mul_pos hesd hea) hs)
  refine pos_of_mul_pos_left (b := δ * (s * b * (e - θ) * a θ * a e) ^ 2) ?_
    (mul_nonneg (le_of_lt hδ0) (sq_nonneg _))
  convert h1 using 1
  ring

end RefinedNotions.OpenBookClass

end
