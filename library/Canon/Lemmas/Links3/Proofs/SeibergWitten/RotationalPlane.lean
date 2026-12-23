import Canon.Lemmas.Links3.Riemannian.ConformalChange
import Canon.Lemmas.Links3.Riemannian.FlatMetric
import Canon.Lemmas.Riemannian.LocalModels
import Canon.Lemmas.SeibergWitten.SolidTorus.Frame

/-!
# The curvature of a rotationally symmetric metric of the plane

The proofs on vortices in a solid torus have a formula for the curvature of the metric
`q (|w|²) |dw|²` of the plane.  It is the sectional curvature of the metric.

## Main result

* `Published3.Links.RotationalPlane.gaussCurvature_eq_sectionalCurvature`: the two curvatures agree.
-/

open Filter SeibergWitten.SolidTorus
open scoped Topology RealInnerProductSpace

namespace Published3.Links.RotationalPlane

/-- The formula for the curvature, when the length of the coordinate vectors is an exponential. -/
private theorem gaussCurvature_eq {q F : ℝ → ℝ} {σ : ℝ} (hF : ContDiffAt ℝ 2 F σ)
    (h : radialScale q =ᶠ[𝓝 σ] fun s => Real.exp (-F s)) :
    gaussCurvature q σ =
      -(4 * Real.exp (-F σ) ^ 2 * (deriv F σ + σ * deriv (deriv F) σ)) := by
  have hF1 : ∀ᶠ s in 𝓝 σ, DifferentiableAt ℝ F s :=
    (hF.eventually (by simp)).mono fun s hs => hs.differentiableAt (by simp)
  have h1 : deriv (radialScale q) =ᶠ[𝓝 σ] fun s => Real.exp (-F s) * -deriv F s :=
    h.deriv.trans (hF1.mono fun s hs => hs.hasDerivAt.neg.exp.deriv)
  have hF2 : HasDerivAt (deriv F) (deriv (deriv F) σ) σ :=
    ((hF.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt
  have h2 : deriv (deriv (radialScale q)) σ = _ :=
    h1.deriv_eq.trans (hF1.self_of_nhds.hasDerivAt.neg.exp.mul hF2.neg).deriv
  rw [gaussCurvature, h2, h1.self_of_nhds, h.self_of_nhds]
  simp only [Pi.neg_apply]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The differential of a function of the squared distance from the origin. -/
private theorem fderiv_radial {F : ℝ → ℝ} {w : E} (hF : DifferentiableAt ℝ F (‖w‖ ^ 2)) :
    fderiv ℝ (fun z : E => F (‖z‖ ^ 2)) w = (2 * deriv F (‖w‖ ^ 2)) • innerSL ℝ w := by
  refine ((hF.hasDerivAt.comp_hasFDerivAt w
    (hasStrictFDerivAt_norm_sq w).hasFDerivAt).congr_fderiv ?_).fderiv
  ext v
  simp
  ring

/-- The second derivative of a function of the squared distance from the origin. -/
private theorem fderiv_fderiv_radial {F : ℝ → ℝ} {w : E} (hF : ContDiffAt ℝ 2 F (‖w‖ ^ 2))
    (u v : E) : fderiv ℝ (fderiv ℝ fun z : E => F (‖z‖ ^ 2)) w u v =
      4 * deriv (deriv F) (‖w‖ ^ 2) * ⟪w, u⟫ * ⟪w, v⟫ + 2 * deriv F (‖w‖ ^ 2) * ⟪u, v⟫ := by
  have hF1 : ∀ᶠ s in 𝓝 (‖w‖ ^ 2), DifferentiableAt ℝ F s :=
    (hF.eventually (by simp)).mono fun s hs => hs.differentiableAt (by simp)
  have hF2 : DifferentiableAt ℝ (deriv F) (‖w‖ ^ 2) :=
    (hF.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)
  have hc : ContinuousAt (fun z : E => ‖z‖ ^ 2) w := by fun_prop
  have h1 : fderiv ℝ (fun z : E => F (‖z‖ ^ 2)) =ᶠ[𝓝 w]
      fun z => (2 * deriv F (‖z‖ ^ 2)) • innerSL ℝ z :=
    (hc.eventually hF1).mono fun z hz => fderiv_radial hz
  have h2 := (hF2.hasDerivAt.comp_hasFDerivAt w
    (hasStrictFDerivAt_norm_sq w).hasFDerivAt).const_mul 2
  let B : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  have hB (a b : E) : B a b = ⟪a, b⟫ := rfl
  have h4 : fderiv ℝ (fderiv ℝ fun z : E => F (‖z‖ ^ 2)) w = _ :=
    h1.fderiv_eq.trans (h2.smul B.hasFDerivAt).fderiv
  rw [h4]
  simp [hB]
  ring

/-- **The curvature of a rotationally symmetric metric of the plane** is the sectional curvature.
Here `E` is any Euclidean plane, and `u`, `v` are any independent vectors. -/
theorem gaussCurvature_eq_sectionalCurvature (hE : Module.finrank ℝ E = 2) {q : ℝ → ℝ} {w : E}
    (hq : ContDiffAt ℝ 2 q (‖w‖ ^ 2)) (hpos : 0 < q (‖w‖ ^ 2)) {u v : E}
    (huv : LinearIndependent ℝ ![u, v]) :
    gaussCurvature q (‖w‖ ^ 2) = Riemannian.sectionalCurvature
      (fun z => q (‖z‖ ^ 2) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)) w u v := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  let B : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  have hB (a b : E) : B a b = ⟪a, b⟫ := rfl
  let F : ℝ → ℝ := fun s => Real.log (q s) / 2
  let φ : E → ℝ := fun z => F (‖z‖ ^ 2)
  have hF : ContDiffAt ℝ 2 F (‖w‖ ^ 2) := (hq.log hpos.ne').div_const 2
  have hφ : ContDiffAt ℝ 2 φ w := hF.comp w (contDiff_norm_sq ℝ).contDiffAt
  have hq0 : ∀ᶠ s in 𝓝 (‖w‖ ^ 2), 0 < q s := hq.continuousAt.eventually (lt_mem_nhds hpos)
  have hr : radialScale q =ᶠ[𝓝 (‖w‖ ^ 2)] fun s => Real.exp (-F s) := by
    filter_upwards [hq0] with s hs
    rw [radialScale, Real.exp_neg, Real.exp_half, Real.exp_log hs]
  have hc : ContinuousAt (fun z : E => ‖z‖ ^ 2) w := by fun_prop
  have hg : (fun z => q (‖z‖ ^ 2) • B) =ᶠ[𝓝 w]
      Published3.Riemannian.conformalMetric (fun _ => B) φ := by
    filter_upwards [hc.eventually hq0] with z hz
    rw [Published3.Riemannian.conformalMetric, show 2 * φ z = Real.log (q (‖z‖ ^ 2)) from
      mul_div_cancel₀ _ two_ne_zero, Real.exp_log hz]
  -- the metric of the plane and the function are regular on a neighbourhood
  obtain ⟨U, hUφ, hU, hwU⟩ := eventually_nhds_iff.1 (hφ.eventually (by simp))
  have hm : Riemannian.IsMetricOn (fun _ : E => B) U :=
    ⟨hU, contDiffOn_const, fun _ a b => real_inner_comm b a,
      fun _ _ a ha => real_inner_self_pos.2 ha⟩
  have hd (a : E) : fderiv ℝ φ w a = 2 * deriv F (‖w‖ ^ 2) * ⟪w, a⟫ := by
    rw [fderiv_radial (hF.differentiableAt (by simp))]
    simp
  have hgrad (a : E) : B (Published3.Riemannian.gradient (fun _ => B) φ w) a = fderiv ℝ φ w a :=
    Published3.Riemannian.metric_gradient_apply hm hwU a
  have hgg : B (Published3.Riemannian.gradient (fun _ => B) φ w)
      (Published3.Riemannian.gradient (fun _ => B) φ w) = 4 * deriv F (‖w‖ ^ 2) ^ 2 * ‖w‖ ^ 2 := by
    rw [hgrad, hd, real_inner_comm, ← hB, hgrad, hd, real_inner_self_eq_norm_sq]
    ring
  have hT (a b : E) : Published3.Riemannian.conformalTensor (fun _ => B) φ w a b =
      (4 * deriv (deriv F) (‖w‖ ^ 2) - 4 * deriv F (‖w‖ ^ 2) ^ 2) * ⟪w, a⟫ * ⟪w, b⟫ +
        (2 * deriv F (‖w‖ ^ 2) + 2 * deriv F (‖w‖ ^ 2) ^ 2 * ‖w‖ ^ 2) * ⟪a, b⟫ := by
    rw [Published3.Riemannian.conformalTensor, Published3.Riemannian.FlatMetric.hessian_eq,
      fderiv_fderiv_radial hF, hgg, hd, hd, hB]
    ring
  have hR : Riemannian.curvature (fun _ => B) w u v u = 0 := by
    simp [Riemannian.curvature, Published3.Riemannian.FlatMetric.christoffel_eq_zero]
  have hA (a b : E) : B (Published3.Riemannian.conformalEndomorphism (fun _ => B) φ w a) b =
      Published3.Riemannian.conformalTensor (fun _ => B) φ w a b :=
    Published3.Riemannian.metric_conformalEndomorphism hm hwU hφ a b
  -- the point is a combination of the two vectors
  obtain ⟨a, b, hab⟩ : ∃ a b : ℝ, a • u + b • v = w := by
    have htop := huv.span_eq_top_of_card_eq_finrank' (by simp [hE])
    have hw : w ∈ Submodule.span ℝ (Set.range ![u, v]) := htop ▸ Submodule.mem_top
    rw [Matrix.range_cons_cons_empty] at hw
    exact Submodule.mem_span_pair.1 hw
  have hG := Riemannian.gram_pos B (fun a b => real_inner_comm b a)
    (fun a ha => real_inner_self_pos.2 ha) huv
  rw [Riemannian.LocalModels.sectionalCurvature_congr hg, gaussCurvature_eq hF hr,
    Riemannian.sectionalCurvature, Published3.Riemannian.curvature_conformalMetric hm hwU
      (fun z hz => (hUφ z hz).contDiffWithinAt), hR]
  simp only [Published3.Riemannian.conformalMetric_apply, map_add, map_sub, map_smul, add_apply,
    sub_apply, smul_apply, map_zero, zero_apply, hA, hT, smul_eq_mul]
  have he : Real.exp (-F (‖w‖ ^ 2)) ^ 2 = (Real.exp (2 * φ w))⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1
    simp [φ]
  have he0 := (Real.exp_pos (2 * φ w)).ne'
  have hwu : ⟪w, u⟫ = a * ⟪u, u⟫ + b * ⟪u, v⟫ := by
    rw [← hab, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm u v]
  have hwv : ⟪w, v⟫ = a * ⟪u, v⟫ + b * ⟪v, v⟫ := by
    rw [← hab, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hww : ‖w‖ ^ 2 = a * ⟪w, u⟫ + b * ⟪w, v⟫ := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_smul_right, ← real_inner_smul_right,
      ← inner_add_right, hab]
  rw [he]
  generalize Real.exp (2 * φ w) = e at he0 ⊢
  generalize deriv F (‖w‖ ^ 2) = F₁
  generalize deriv (deriv F) (‖w‖ ^ 2) = F₂
  simp only [hB] at hG ⊢
  rw [real_inner_comm u v, hww, hwu, hwv]
  generalize ⟪u, u⟫ = x at hG ⊢
  generalize ⟪v, v⟫ = y at hG ⊢
  generalize ⟪u, v⟫ = z at hG ⊢
  have h1 : e * x * (e * y) - (e * z) ^ 2 = e ^ 2 * (x * y - z ^ 2) := by ring
  rw [h1, eq_div_iff (mul_ne_zero (pow_ne_zero 2 he0) hG.ne')]
  field_simp
  ring

end Published3.Links.RotationalPlane
