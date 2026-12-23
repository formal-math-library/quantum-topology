import Canon.Geometry.Manifold.EmbeddedSubmanifoldWithCorners
import Canon.Lemmas.Checks.SmoothTriangulation
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Submanifolds of manifolds with corners in charts

A submanifold of a manifold with corners is a topological embedding that is smooth with injective
differential.  Both conditions may be read off in any charts: the coordinate expression, which is
defined on a part of a quadrant, extends to a smooth map of the whole space, and the derivative of
the extension is injective.  The derivative does not depend on the extension.

## Main results

* `Manifold.isEmbeddedSubmanifold_iff_forall_chart`: submanifolds in charts.
* `Manifold.fderiv_eq_of_eq_on_quadrant`: the derivative does not depend on the extension.
-/

open scoped Manifold ContDiff Topology
open Set Function

namespace Manifold

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

/-- A chart of a smooth manifold and its inverse are differentiable. -/
theorem mdifferentiable_of_mem_maximalAtlas {ψ : OpenPartialHomeomorph X H}
    (hψ : ψ ∈ IsManifold.maximalAtlas I ∞ X) : ψ.MDifferentiable I I :=
  ⟨(contMDiffOn_of_mem_maximalAtlas hψ).mdifferentiableOn (by simp),
    (contMDiffOn_symm_of_mem_maximalAtlas hψ).mdifferentiableOn (by simp)⟩

variable [IsManifold I ∞ X] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J ∞ Y]

/-- The differential of a map is injective exactly when the derivative of an extension of its
expression in charts is. -/
theorem injective_mfderiv_iff_injective_fderiv {i : Y → X} {y : Y}
    (hi : MDifferentiableAt J I i y) {φ : OpenPartialHomeomorph Y H'}
    (hφ : φ ∈ IsManifold.maximalAtlas J ∞ Y) (hy : y ∈ φ.source) {ψ : OpenPartialHomeomorph X H}
    (hψ : ψ ∈ IsManifold.maximalAtlas I ∞ X) (hx : i y ∈ ψ.source) {g : E' → E}
    (hg : DifferentiableAt ℝ g (J (φ y))) (h : ∀ᶠ z in 𝓝 y, g (J (φ z)) = I (ψ (i z))) :
    Injective (mfderiv J I i y) ↔ Injective (fderiv ℝ g (J (φ y))) := by
  have : IsManifold I 1 X := .of_le (n := ∞) (by simp)
  have : IsManifold J 1 Y := .of_le (n := ∞) (by simp)
  have dφ := mdifferentiable_of_mem_maximalAtlas hφ
  have dψ := mdifferentiable_of_mem_maximalAtlas hψ
  have h1 := (hg.hasFDerivAt.hasMFDerivAt.comp y (J.hasMFDerivAt.comp y
    (dφ.mdifferentiableAt hy).hasMFDerivAt)).congr_of_eventuallyEq (h.mono fun _ e => e.symm)
  have h2 := I.hasMFDerivAt.comp y ((dψ.mdifferentiableAt hx).hasMFDerivAt.comp y hi.hasMFDerivAt)
  have e (v : TangentSpace J y) : (fderiv ℝ g (J (φ y)) (mfderiv J J φ y v) : E) =
      mfderiv I I ψ (i y) (mfderiv J I i y v) := DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) v
  have bφ := dφ.mfderiv_bijective hy
  constructor
  · intro hinj v w hvw
    obtain ⟨v, rfl⟩ := bφ.2 v
    obtain ⟨w, rfl⟩ := bφ.2 w
    exact congrArg _ (hinj (dψ.mfderiv_injective hx ((e v).symm.trans (hvw.trans (e w)))))
  · exact fun hinj v w hvw => bφ.1 (hinj ((e v).trans ((congrArg _ hvw).trans (e w).symm)))

end General

variable {n : ℕ}

/-- Near a point of a quadrant a function that is smooth on the quadrant agrees with a smooth
function on the whole space. -/
theorem exists_contDiff_extension_quadrant {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {f : EuclideanQuadrant n → V} {O : Set (EuclideanQuadrant n)} (hO : IsOpen O)
    (hf : ContMDiffOn (modelWithCornersEuclideanQuadrant n) 𝓘(ℝ, V) ∞ f O)
    {p : EuclideanQuadrant n} (hp : p ∈ O) :
    ∃ g : EuclideanSpace ℝ (Fin n) → V, ContDiff ℝ ∞ g ∧ ∀ᶠ q in 𝓝 p, g q.1 = f q := by
  let J := modelWithCornersEuclideanQuadrant n
  have hsymm (q : EuclideanQuadrant n) : J.symm q.1 = q := J.left_inv q
  obtain ⟨r, hr, hrO⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((hO.preimage J.continuous_symm).mem_nhds (show J.symm p.1 ∈ O from (hsymm p).symm ▸ hp))
  let b : ContDiffBump p.1 := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hF : ContDiffOn ℝ ∞ (fun v => b v • f (J.symm v)) (range J) := by
    refine contDiffOn_of_locally_contDiffOn fun v hv => ?_
    by_cases hvO : J.symm v ∈ O
    · refine ⟨J.symm ⁻¹' O, hO.preimage J.continuous_symm, hvO, b.contDiff.contDiffOn.smul ?_⟩
      exact contMDiffOn_iff_contDiffOn.1 (hf.comp (J.contMDiffOn_symm.mono inter_subset_left)
        fun w hw => hw.2)
    · refine ⟨(Metric.closedBall p.1 r)ᶜ, Metric.isClosed_closedBall.isOpen_compl,
        fun h => hvO (hrO h), contDiffOn_const (c := (0 : V)) |>.congr fun w hw => ?_⟩
      rw [b.zero_of_le_dist (not_le.1 fun h => hw.2 h).le, zero_smul]
  let L := EuclideanSpace.equiv (Fin n) ℝ
  obtain ⟨g, hg, hgf⟩ := Checks.exists_contDiff_extension_orthant Finset.univ
    ((fun v => b v • f (J.symm v)) ∘ L.symm)
    (hF.comp L.symm.contDiff.contDiffOn fun c hc =>
      ⟨⟨L.symm c, fun i => hc i (Finset.mem_univ i)⟩, rfl⟩)
  refine ⟨g ∘ L, hg.comp L.contDiff, ?_⟩
  filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds b.eventuallyEq_one]
    with q hq
  have h1 : g (L q.1) = b q.1 • f (J.symm q.1) := hgf _ fun i _ => q.2 i
  exact h1.trans (by rw [hsymm, show b q.1 = 1 from hq, one_smul])

/-- The derivative at a point of a quadrant depends on the values on the quadrant alone. -/
theorem fderiv_eq_of_eq_on_quadrant {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g g' : EuclideanSpace ℝ (Fin n) → V} {p : EuclideanQuadrant n}
    (hg : DifferentiableAt ℝ g p.1) (hg' : DifferentiableAt ℝ g' p.1)
    (h : ∀ᶠ q : EuclideanQuadrant n in 𝓝 p, g q.1 = g' q.1) :
    fderiv ℝ g p.1 = fderiv ℝ g' p.1 := by
  have h1 := hg.hasFDerivAt.hasMFDerivAt.comp p (modelWithCornersEuclideanQuadrant n).hasMFDerivAt
  have h2 := hg'.hasFDerivAt.hasMFDerivAt.comp p (modelWithCornersEuclideanQuadrant n).hasMFDerivAt
  exact hasMFDerivAt_unique h1 (h2.congr_of_eventuallyEq h)

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanQuadrant m) X]
  [IsManifold (modelWithCornersEuclideanQuadrant m) ∞ X]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanQuadrant n) Y]
  [IsManifold (modelWithCornersEuclideanQuadrant n) ∞ Y]

/-- **Submanifolds in charts.**  A map `i : Y → X` of manifolds with corners is a submanifold
exactly when it is a topological embedding and, for every chart `φ` of `Y` at a point `y` and every
chart `ψ` of `X` at `i y`, the map `ψ ∘ i ∘ φ⁻¹` agrees near `φ y` with a smooth map of the whole
space whose derivative at `φ y` is injective. -/
theorem isEmbeddedSubmanifold_iff_forall_chart {i : Y → X} :
    IsEmbeddedSubmanifold (modelWithCornersEuclideanQuadrant n)
      (modelWithCornersEuclideanQuadrant m) i ↔ Topology.IsEmbedding i ∧
    ∀ y, ∀ φ ∈ IsManifold.maximalAtlas (modelWithCornersEuclideanQuadrant n) ∞ Y, y ∈ φ.source →
      ∀ ψ ∈ IsManifold.maximalAtlas (modelWithCornersEuclideanQuadrant m) ∞ X, i y ∈ ψ.source →
        ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m), ContDiff ℝ ∞ g ∧
          (∀ᶠ q in 𝓝 (φ y), g q.1 = (ψ (i (φ.symm q))).1) ∧
            Injective (fderiv ℝ g (φ y).1) := by
  let J := modelWithCornersEuclideanQuadrant n
  let I := modelWithCornersEuclideanQuadrant m
  constructor
  · refine fun hi => ⟨hi.isEmbedding, fun y φ hφ hy ψ hψ hx => ?_⟩
    obtain ⟨g, hg, hgi⟩ := exists_contDiff_extension_quadrant (p := φ y)
      (f := fun q => I (ψ (i (φ.symm q)))) (O := φ.target ∩ φ.symm ⁻¹' (i ⁻¹' ψ.source))
      (φ.symm.isOpen_inter_preimage (ψ.open_source.preimage hi.isEmbedding.continuous))
      (I.contMDiff.comp_contMDiffOn ((contMDiffOn_of_mem_maximalAtlas hψ).comp
        (hi.contMDiff.comp_contMDiffOn
          ((contMDiffOn_symm_of_mem_maximalAtlas hφ).mono inter_subset_left)) fun q hq => hq.2))
      ⟨φ.map_source hy, by simpa [φ.left_inv hy] using hx⟩
    refine ⟨g, hg, hgi, (injective_mfderiv_iff_injective_fderiv
      (hi.contMDiff.mdifferentiableAt (by simp)) hφ hy hψ hx (hg.differentiable (by simp) _) ?_).1
        (hi.injective_mfderiv y)⟩
    filter_upwards [(φ.continuousAt hy).eventually hgi, φ.open_source.mem_nhds hy] with z hz hzφ
    exact hz.trans (by rw [φ.left_inv hzφ])
  · rintro ⟨hemb, h⟩
    have key (y : Y) := h y (chartAt _ y) (IsManifold.chart_mem_maximalAtlas y)
      (mem_chart_source _ y) (chartAt _ (i y)) (IsManifold.chart_mem_maximalAtlas _)
      (mem_chart_source _ _)
    have hsmooth : ContMDiff J I ∞ i := fun y => by
      obtain ⟨g, hg, hgi, -⟩ := key y
      have hgi' : ∀ᶠ q in 𝓝 (chartAt (EuclideanQuadrant n) y y),
          (extChartAt I (i y) ∘ i ∘ (extChartAt J y).symm) (J q) = g (J q) := by
        filter_upwards [hgi] with q hq
        simp only [comp_apply, extChartAt_coe, extChartAt_coe_symm, J.left_inv]
        exact hq.symm
      refine contMDiffAt_iff.2 ⟨hemb.continuous.continuousAt,
        hg.contDiffWithinAt.congr_of_eventuallyEq ?_ hgi'.self_of_nhds⟩
      rw [extChartAt_coe, comp_apply, ← J.map_nhds_eq]
      exact Filter.eventually_map.2 hgi'
    refine ⟨hemb, hsmooth, fun y => ?_⟩
    obtain ⟨g, hg, hgi, hinj⟩ := key y
    refine (injective_mfderiv_iff_injective_fderiv (hsmooth.mdifferentiableAt (by simp))
      (IsManifold.chart_mem_maximalAtlas y) (mem_chart_source _ y)
      (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source _ _)
      (hg.differentiable (by simp) _) ?_).2 hinj
    filter_upwards [((chartAt _ y).continuousAt (mem_chart_source _ y)).eventually hgi,
      chart_source_mem_nhds (EuclideanQuadrant n) y] with z hz hzφ
    exact hz.trans (by rw [(chartAt _ y).left_inv hzφ]; rfl)

end Manifold
