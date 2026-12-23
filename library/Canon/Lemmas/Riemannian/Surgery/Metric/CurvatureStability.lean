/-
Positive sectional curvature is stable under C²-small changes of the metric.
-/
import Canon.Lemmas.Riemannian.Coordinate.JetStability
import Canon.Lemmas.Riemannian.Geometrisation.CurvatureLimit

/-!
# Positive sectional curvature is open in the `C²` topology

* `Riemannian.jetCurvatureForm`: the form `g(R(u, v) v, u)` as a function of the value and the
  first two derivatives of the metric at the point.
* `Riemannian.exists_forall_sectionalCurvature_pos`: near a metric of positive curvature on a
  compact set every metric that is close with two derivatives has positive curvature there.
-/

open scoped ContDiff Topology
open Metric Set

set_option maxSynthPendingDepth 5

namespace Riemannian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The value and the first two derivatives of a metric at a point. -/
abbrev MetricJet2 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)

/-- The value and the first two derivatives of `g` at `y`. -/
noncomputable def metricJet2 (g : E → E →L[ℝ] E →L[ℝ] ℝ) (y : E) : MetricJet2 E :=
  (g y, fderiv ℝ g y, fderiv ℝ (fderiv ℝ g) y)

/-- The Christoffel symbols of the first kind from a jet. -/
noncomputable def jetChristoffelLower (J : MetricJet2 E) (u v : E) : E →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • (J.2.1 u v + J.2.1 v u - (J.2.1.flip u).flip v)

/-- The Christoffel vector from a jet. -/
noncomputable def jetChristoffel (J : MetricJet2 E) (u v : E) : E :=
  J.1.inverse (jetChristoffelLower J u v)

/-- The form `g(R(u, v) v, u)` from a jet. -/
noncomputable def jetCurvatureForm (J : MetricJet2 E) (u v : E) : ℝ :=
  (J.2.2 u v v u + J.2.2 u v v u - J.2.2 u u v v) / 2 - J.2.1 u (jetChristoffel J v v) u
    - ((J.2.2 v u v u + J.2.2 v v u u - J.2.2 v u u v) / 2 - J.2.1 v (jetChristoffel J u v) u)
    + jetChristoffelLower J u (jetChristoffel J v v) u
    - jetChristoffelLower J v (jetChristoffel J u v) u

variable [FiniteDimensional ℝ E] {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {y : E}

/-- The form of the curvature of a metric is the form of its jet. -/
theorem IsMetricOn.apply_curvature_eq_jet (h : IsMetricOn g U) (hy : y ∈ U) (u v : E) :
    g y (curvature g y u v v) u = jetCurvatureForm (metricJet2 g y) u v :=
  h.apply_curvature_eq hy u v v u

/-- The form of the curvature is continuous in the jet and the two vectors. -/
theorem continuousAt_jetCurvatureForm {p : MetricJet2 E × E × E} (hp : p.1.1.IsInvertible) :
    ContinuousAt (fun p : MetricJet2 E × E × E => jetCurvatureForm p.1 p.2.1 p.2.2) p := by
  have hl : Continuous fun q : MetricJet2 E × E × E => q.1.2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_fst)
  have hq : Continuous fun q : MetricJet2 E × E × E => q.1.2.2 :=
    continuous_snd.comp (continuous_snd.comp continuous_fst)
  have hu : Continuous fun q : MetricJet2 E × E × E => q.2.1 := continuous_fst.comp continuous_snd
  have hv : Continuous fun q : MetricJet2 E × E × E => q.2.2 := continuous_snd.comp continuous_snd
  have hD : ∀ {a b c : MetricJet2 E × E × E → E}, ContinuousAt a p → ContinuousAt b p →
      ContinuousAt c p → ContinuousAt (fun q => q.1.2.1 (a q) (b q) (c q)) p :=
    fun ha hb hc => ((hl.continuousAt.clm_apply ha).clm_apply hb).clm_apply hc
  have hDD : ∀ {a b c d : MetricJet2 E × E × E → E}, ContinuousAt a p → ContinuousAt b p →
      ContinuousAt c p → ContinuousAt d p →
      ContinuousAt (fun q => q.1.2.2 (a q) (b q) (c q) (d q)) p :=
    fun ha hb hc hd =>
      (((hq.continuousAt.clm_apply ha).clm_apply hb).clm_apply hc).clm_apply hd
  have hLow : ∀ {a b : MetricJet2 E × E × E → E}, ContinuousAt a p → ContinuousAt b p →
      ContinuousAt (fun q => jetChristoffelLower q.1 (a q) (b q)) p := by
    intro a b ha hb
    simp only [jetChristoffelLower]
    refine ((((hl.continuousAt.clm_apply ha).clm_apply hb).add
      ((hl.continuousAt.clm_apply hb).clm_apply ha)).sub ?_).const_smul (1 / 2 : ℝ)
    have hf : ContinuousAt (fun q => (q.1.2.1.flip (a q)).flip) p :=
      (ContinuousLinearMap.flipₗᵢ ℝ _ _ _).continuous.continuousAt.comp
        (((ContinuousLinearMap.flipₗᵢ ℝ _ _ _).continuous.continuousAt.comp
          hl.continuousAt).clm_apply ha)
    exact hf.clm_apply hb
  have hΓ : ∀ {a b : MetricJet2 E × E × E → E}, ContinuousAt a p → ContinuousAt b p →
      ContinuousAt (fun q => jetChristoffel q.1 (a q) (b q)) p := fun ha hb =>
    (ContinuousAt.comp (f := fun q : MetricJet2 E × E × E => q.1.1)
      (hp.contDiffAt_map_inverse (n := 0)).continuousAt
      (continuous_fst.comp continuous_fst).continuousAt).clm_apply (hLow ha hb)
  have u' := hu.continuousAt (x := p)
  have v' := hv.continuousAt (x := p)
  exact ((((((hDD u' v' v' u').add (hDD u' v' v' u')).sub (hDD u' u' v' v')).div_const 2).sub
    (hD u' (hΓ v' v') u')).sub
    (((((hDD v' u' v' u').add (hDD v' v' u' u')).sub (hDD v' u' u' v')).div_const 2).sub
      (hD v' (hΓ u' v') u'))).add ((hLow u' (hΓ v' v')).clm_apply u') |>.sub
    ((hLow v' (hΓ u' v')).clm_apply u')

/-- The form of the curvature depends only on the plane: adding a multiple of `u` to `v`. -/
theorem IsMetricOn.apply_curvature_add_smul (h : IsMetricOn g U) (hy : y ∈ U) (u v : E) (c : ℝ) :
    g y (curvature g y u (v + c • u) (v + c • u)) u = g y (curvature g y u v v) u := by
  have h2 : ∀ a b d, curvature g y a (b + c • a) d = curvature g y a b d := fun a b d => by
    simp only [h.curvature_eq hy, map_add, map_smul, add_apply, smul_apply]
    module
  have h3 : curvature g y u v (v + c • u) = curvature g y u v v + c • curvature g y u v u := by
    simp only [h.curvature_eq hy, map_add, map_smul]
    module
  have h4 : g y (curvature g y u v u) u = 0 := by
    linarith [h.apply_curvature_swap hy u v u u]
  rw [h2, h3]
  simp [h4]

/-- The form of the curvature is homogeneous of degree two in each vector. -/
theorem IsMetricOn.apply_curvature_smul (h : IsMetricOn g U) (hy : y ∈ U) (u v : E) (r s : ℝ) :
    g y (curvature g y (r • u) (s • v) (s • v)) (r • u) =
      (r * s) ^ 2 * g y (curvature g y u v v) u := by
  simp only [h.curvature_eq hy, map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply,
    smul_eq_mul]
  ring

/-- Positive curvature on orthonormal pairs is positive curvature on all pairs. -/
theorem IsMetricOn.sectionalCurvature_pos_of_orthonormal (h : IsMetricOn g U) (hy : y ∈ U)
    (hpos : ∀ u v : E, ‖u‖ = 1 → ‖v‖ = 1 → inner ℝ u v = (0 : ℝ) →
      0 < g y (curvature g y u v v) u)
    {u v : E} (huv : LinearIndependent ℝ ![u, v]) : 0 < sectionalCurvature g y u v := by
  refine div_pos ?_ (gram_pos (g y) (h.symm y) (h.pos y hy) huv)
  rw [h.apply_curvature_swap hy u v u v, neg_neg]
  have hu : u ≠ 0 := by simpa using huv.ne_zero 0
  have hv : v + (-(inner ℝ u v / ‖u‖ ^ 2)) • u ≠ 0 := fun h0 => by
    obtain ⟨-, h1⟩ := LinearIndependent.pair_iff.1 huv (-(inner ℝ u v / ‖u‖ ^ 2)) 1
      (by rw [one_smul, add_comm]; exact h0)
    exact one_ne_zero h1
  set w := v + (-(inner ℝ u v / ‖u‖ ^ 2)) • u with hw
  rw [← h.apply_curvature_add_smul hy u v (-(inner ℝ u v / ‖u‖ ^ 2)), ← hw]
  have huw : inner ℝ u w = (0 : ℝ) := by
    rw [hw, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [norm_ne_zero_iff.2 hu]
    ring
  have key := hpos (‖u‖⁻¹ • u) (‖w‖⁻¹ • w) (norm_smul_inv_norm hu) (norm_smul_inv_norm hv)
    (by rw [real_inner_smul_left, real_inner_smul_right, huw, mul_zero, mul_zero])
  rw [h.apply_curvature_smul hy] at key
  exact pos_of_mul_pos_right key (sq_nonneg _)

/-- The orthonormal pairs of vectors form a compact set. -/
theorem isCompact_orthonormalPairs :
    IsCompact {q : E × E | ‖q.1‖ = 1 ∧ ‖q.2‖ = 1 ∧ inner ℝ q.1 q.2 = (0 : ℝ)} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_
    ((isBounded_closedBall (x := (0 : E × E)) (r := 1)).subset fun q hq => ?_)
  · exact (isClosed_eq continuous_fst.norm continuous_const).inter
      ((isClosed_eq continuous_snd.norm continuous_const).inter
        (isClosed_eq (continuous_fst.inner continuous_snd) continuous_const))
  · obtain ⟨h1, h2, -⟩ := hq
    simp [Prod.norm_def, h1, h2]

/-- Positive curvature of a jet on a pair is an open condition. -/
theorem isOpen_jetCurvatureForm_pos :
    IsOpen {p : MetricJet2 E × E × E |
      p.1.1.IsInvertible ∧ 0 < jetCurvatureForm p.1 p.2.1 p.2.2} := by
  have hopen : IsOpen {p : MetricJet2 E × E × E | p.1.1.IsInvertible} :=
    (ContinuousLinearEquiv.isOpen (𝕜 := ℝ) (E := E) (F := E →L[ℝ] ℝ)).preimage
      (continuous_fst.comp continuous_fst)
  refine isOpen_iff_mem_nhds.2 fun p hp => ?_
  exact Filter.inter_mem (hopen.mem_nhds hp.1)
    ((continuousAt_jetCurvatureForm hp.1).eventually (eventually_gt_nhds hp.2))

omit [FiniteDimensional ℝ E] in
/-- The jet of a metric is continuous. -/
theorem continuousOn_metricJet2 (hg : IsMetricOn g U) : ContinuousOn (metricJet2 g) U :=
  hg.contDiffOn.continuousOn.prodMk
    ((hg.contDiffOn.continuousOn_fderiv_of_isOpen hg.isOpen (by simp)).prodMk
      ((hg.contDiffOn.fderiv_of_isOpen hg.isOpen (m := ∞) (by simp)).continuousOn_fderiv_of_isOpen
        hg.isOpen (by simp)))

/-- On an orthonormal pair positive sectional curvature gives a positive form. -/
theorem IsMetricOn.apply_curvature_pos (h : IsMetricOn g U) (hy : y ∈ U) {u v : E} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (huv : inner ℝ u v = (0 : ℝ))
    (hpos : ∀ u v, LinearIndependent ℝ ![u, v] → 0 < sectionalCurvature g y u v) :
    0 < g y (curvature g y u v v) u := by
  have hli : LinearIndependent ℝ ![u, v] := LinearIndependent.pair_iff.2 fun a b hab => by
    have h1 := congrArg (inner ℝ u) hab
    have h2 := congrArg (inner ℝ v) hab
    simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, inner_zero_right,
      real_inner_comm u v, hu, hv, huv] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have := hpos u v hli
  rw [sectionalCurvature, h.apply_curvature_swap hy, neg_neg, div_pos_iff_of_pos_right
    (gram_pos (g y) (h.symm y) (h.pos y hy) hli)] at this
  exact this

/-- **Positive sectional curvature is stable**: near a metric of positive curvature on a compact
set, every metric whose value and first two derivatives at a point of the set are within `η` of
those of the given one has positive curvature at that point. -/
theorem exists_forall_sectionalCurvature_pos (hg : IsMetricOn g U) {S : Set E} (hS : IsCompact S)
    (hSU : S ⊆ U)
    (hpos : ∀ x ∈ S, ∀ u v, LinearIndependent ℝ ![u, v] → 0 < sectionalCurvature g x u v) :
    ∃ η > 0, ∀ (g' : E → E →L[ℝ] E →L[ℝ] ℝ) (V : Set E), IsMetricOn g' V →
      ∀ x ∈ S, x ∈ V → ‖g' x - g x‖ < η → ‖fderiv ℝ g' x - fderiv ℝ g x‖ < η →
        ‖fderiv ℝ (fderiv ℝ g') x - fderiv ℝ (fderiv ℝ g) x‖ < η →
        ∀ u v, LinearIndependent ℝ ![u, v] → 0 < sectionalCurvature g' x u v := by
  have hW : IsOpen {p : MetricJet2 E × E × E × E |
      p.1.1.IsInvertible ∧ 0 < jetCurvatureForm p.1 p.2.2.1 p.2.2.2} :=
    isOpen_jetCurvatureForm_pos.preimage
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  obtain ⟨η, hη, h⟩ := exists_forall_triple_prod_mem (hS.prod (isCompact_orthonormalPairs (E := E)))
    (f := fun z : E × E × E => metricJet2 g z.1)
    ((continuousOn_metricJet2 hg).comp continuousOn_fst fun z hz => hSU hz.1) hW
    (fun z hz => ⟨hg.isInvertible (hSU hz.1),
      hg.apply_curvature_eq_jet (hSU hz.1) z.2.1 z.2.2 ▸
        hg.apply_curvature_pos (hSU hz.1) hz.2.1 hz.2.2.1 hz.2.2.2 (hpos z.1 hz.1)⟩)
  refine ⟨η, hη, fun g' V hg' x hx hxV h0 h1 h2 u v huv =>
    hg'.sectionalCurvature_pos_of_orthonormal hxV (fun p q hp hq hpq => ?_) huv⟩
  rw [hg'.apply_curvature_eq_jet hxV]
  exact (h (x, p, q) ⟨hx, hp, hq, hpq⟩ (metricJet2 g' x) h0 h1 h2).2

end Riemannian
