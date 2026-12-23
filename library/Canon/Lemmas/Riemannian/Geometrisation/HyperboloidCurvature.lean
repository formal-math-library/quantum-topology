/-
The curvature of the hyperboloid.
-/
import Canon.Lemmas.Hyperbolic.Rigidity.LocalDevelop
import Canon.Lemmas.Riemannian.Geometrisation.MetricComap

/-!
# The curvature of the hyperboloid

In the coordinates given by the projection to `E` the metric of the hyperboloid is
`⟨a, b⟩ - ⟨v, a⟩ ⟨v, b⟩ / (1 + ‖v‖²)`.

* `Hyperbolic.HyperboloidCoord.christoffel_metric`: its Christoffel symbols are
  `Γ(a, b) = -g(a, b) v`.
* `Hyperbolic.HyperboloidCoord.sectionalCurvature_metric`: its sectional curvatures are `-1`.
* `Hyperbolic.HyperboloidCoord.exists_hyperbolicMetric`: `ℝⁿ` with this metric is a manifold of
  constant curvature `-1`.
-/

open Bundle
open scoped Manifold ContDiff RealInnerProductSpace Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Hyperbolic.HyperboloidCoord

open Riemannian (christoffel christoffelCLM curvature IsMetricOn sectionalCurvature)
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The metric of the hyperboloid is symmetric. -/
theorem metric_comm (v a b : E) : metric v a b = metric v b a := by
  rw [metric_apply, metric_apply, real_inner_comm b a, mul_comm ⟪v, a⟫]

/-- The metric of the hyperboloid is positive definite. -/
theorem metric_apply_self_pos (v : E) {a : E} (ha : a ≠ 0) : 0 < metric v a a := by
  rw [metric_apply, real_inner_self_eq_norm_sq, sub_pos, inv_mul_lt_iff₀ (by positivity)]
  have h := real_inner_mul_inner_self_le v a
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  have : 0 < ‖a‖ := norm_pos_iff.2 ha
  nlinarith

variable [FiniteDimensional ℝ E]

/-- The metric of the hyperboloid is a smooth metric in coordinates. -/
theorem isMetricOn_metric : IsMetricOn (metric : E → E →L[ℝ] E →L[ℝ] ℝ) Set.univ where
  isOpen := isOpen_univ
  contDiffOn := by
    refine contDiffOn_univ.2 (contDiff_clm_apply_iff.2 fun a => contDiff_clm_apply_iff.2 fun b => ?_)
    simp only [metric_apply]
    have h1 : ∀ c : E, ContDiff ℝ ∞ fun v : E => ⟪v, c⟫ := fun c =>
      (contDiff_id (𝕜 := ℝ) (E := E)).inner ℝ (contDiff_const (c := c))
    exact contDiff_const.sub (((contDiff_const.add (contDiff_norm_sq ℝ)).inv fun v => by
      positivity).mul ((h1 a).mul (h1 b)))
  symm := metric_comm
  pos v _ _ ha := metric_apply_self_pos v ha

/-- The derivative of the metric of the hyperboloid. -/
theorem fderiv_metric_apply (p u a b : E) : fderiv ℝ metric p u a b =
    -(1 + ‖p‖ ^ 2)⁻¹ * (⟪u, a⟫ * ⟪p, b⟫ + ⟪p, a⟫ * ⟪u, b⟫) +
      ((1 + ‖p‖ ^ 2) ^ 2)⁻¹ * (2 * ⟪p, u⟫) * (⟪p, a⟫ * ⟪p, b⟫) := by
  have hd : DifferentiableAt ℝ (metric : E → E →L[ℝ] E →L[ℝ] ℝ) p :=
    (isMetricOn_metric.contDiffAt (Set.mem_univ p)).differentiableAt (by simp)
  have hne : (1 + ‖p‖ ^ 2) ≠ 0 := by positivity
  have h1 : ∀ c : E, HasFDerivAt (fun v : E => ⟪v, c⟫) ((innerSL ℝ).flip c) p := fun c =>
    ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).flip c).hasFDerivAt
  have hs : HasFDerivAt (fun v : E => 1 + ‖v‖ ^ 2) (2 • innerSL ℝ p) p :=
    ((hasStrictFDerivAt_norm_sq p).hasFDerivAt).const_add 1
  have h := (((hasDerivAt_inv hne).comp_hasFDerivAt p hs).mul ((h1 a).mul (h1 b))).const_sub ⟪a, b⟫
  have e := congrArg (fun L : E →L[ℝ] ℝ => L u)
    ((hd.hasFDerivAt.clm_apply (hasFDerivAt_const a p)).clm_apply
      (hasFDerivAt_const b p) |>.unique (h.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun v => metric_apply v a b)))
  simp at e
  rw [e, innerSL_apply_apply, innerSL_apply_apply, real_inner_comm a u, real_inner_comm b u]
  ring

/-- **The Christoffel symbols of the hyperboloid** are `Γ(a, b) = -g(a, b) v`. -/
theorem christoffel_metric (p a b : E) : christoffel metric p a b = -(metric p a b) • p := by
  have hinv := isMetricOn_metric.isInvertible (Set.mem_univ p)
  have key : metric p (-(metric p a b) • p) = Riemannian.christoffelLower metric p a b := by
    refine ContinuousLinearMap.ext fun w => ?_
    rw [Riemannian.christoffelLower_eq, map_smul, smul_apply, smul_eq_mul, fderiv_metric_apply,
      fderiv_metric_apply, fderiv_metric_apply, metric_apply, metric_apply,
      real_inner_self_eq_norm_sq, real_inner_comm b a, real_inner_comm w a, real_inner_comm w b]
    have hne : (1 + ‖p‖ ^ 2) ≠ 0 := by positivity
    field_simp
    ring
  rw [christoffel, ← key, hinv.inverse_apply_self]

/-- **The hyperboloid has sectional curvature `-1`.** -/
theorem sectionalCurvature_metric (p : E) {u v : E} (huv : LinearIndependent ℝ ![u, v]) :
    sectionalCurvature metric p u v = -1 := by
  have hm := isMetricOn_metric (E := E)
  have hp := Set.mem_univ p
  set g := (metric : E → E →L[ℝ] E →L[ℝ] ℝ) with hg
  have hC : ∀ z a b, christoffelCLM g z a b = -(g z a b) • z := fun z a b => by
    rw [Riemannian.christoffelCLM_apply, hg, christoffel_metric]
  have hDg : ∀ a b c, fderiv ℝ g p a b c = -(g p a b * g p p c) - g p a c * g p b p :=
    fun a b c => by
      rw [Riemannian.fderiv_eq_christoffel hm.symm (hm.isInvertible hp), hg, christoffel_metric,
        christoffel_metric]
      simp
      ring
  have hDC : ∀ c a b, fderiv ℝ (christoffelCLM g) p c a b =
      -(fderiv ℝ g p c a b) • p - g p a b • c := fun c a b => by
    have hCd := (hm.differentiableAt_christoffelCLM hp).hasFDerivAt
    have hgd := ((hm.contDiffAt hp).differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasFDerivAt
    have h1 := (hCd.clm_apply (hasFDerivAt_const a p)).clm_apply (hasFDerivAt_const b p)
    have h2 := (((hgd.clm_apply (hasFDerivAt_const a p)).clm_apply
      (hasFDerivAt_const b p)).neg).smul (hasFDerivAt_id p)
    have e := congrArg (fun L : E →L[ℝ] E => L c)
      (h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => hC z a b)))
    simp [-Riemannian.christoffelCLM_apply] at e
    rw [e]
    module
  have hR : curvature g p u v u = -(g p v u) • u + g p u u • v := by
    rw [hm.curvature_eq hp]
    simp only [hC, hDC, hDg, map_smul, smul_eq_mul, hm.symm p v u, hm.symm p p u]
    module
  rw [sectionalCurvature, hR]
  have hu : u ≠ 0 := by simpa using huv.ne_zero 0
  have hgu := hm.pos p hp u hu
  have hden : g p u u * g p v v - g p u v ^ 2 ≠ 0 := by
    intro h0
    set w := g p u u • v - g p u v • u with hw
    have hw0 : w ≠ 0 := fun e => hgu.ne'
      (LinearIndependent.pair_iff.1 huv (-g p u v) (g p u u) (by
        rw [← e, hw]
        module)).2
    refine (hm.pos p hp w hw0).ne' ?_
    have : g p w w = g p u u * (g p u u * g p v v - g p u v ^ 2) := by
      simp [hw, hm.symm p v u]
      ring
    rw [this, h0, mul_zero]
  rw [div_eq_iff hden]
  simp [hm.symm p v u]
  ring

/-- `ℝⁿ` with the metric of the hyperboloid is a manifold of constant curvature `-1`. -/
theorem exists_hyperbolicMetric (n : ℕ) :
    ∃ g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : EuclideanSpace ℝ (Fin n) => TangentSpace (𝓡 n) x),
      (∀ v a b, g.inner v a b = metric v a b) ∧ Riemannian.HasConstantCurvature g (-1) := by
  let G : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := metric
  have hchart : ∀ (B : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ),
      ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)),
        chartMetric B e = B := fun B e he => by
    rw [chartedSpaceSelf_atlas.1 he]
    funext y
    ext a b
    simp [chartMetric]
  obtain ⟨g, hg⟩ := Riemannian.exists_metric_of_form G (fun x v w => metric_comm x v w)
    (fun x v hv => metric_apply_self_pos x hv) fun e he y _ => by
      rw [hchart G e he]
      exact isMetricOn_metric.contDiffAt (Set.mem_univ y)
  refine ⟨g, hg, fun e he y _ u v huv => ?_⟩
  have hgG : (g.inner : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) = G :=
    funext fun x => ContinuousLinearMap.ext fun a => ContinuousLinearMap.ext (hg x a)
  rw [show chartMetric g.inner e = G from (hchart g.inner e he).trans hgG]
  exact sectionalCurvature_metric y huv

end Hyperbolic.HyperboloidCoord

end
