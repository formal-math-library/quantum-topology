/-
The shadow of a collar band: a flat band in the section, read in plane coordinates.
-/
import Canon.Lemmas.Skein.RelFibred.Curves
import Canon.Lemmas.Skein.HalfPlaneBand

/-!
# The shadow of a collar band

Let `p : W → F` be a smooth map to a surface with a smooth section `s`, and let `χ` be smooth
local coordinates of the surface with values in the closed half-plane.  The collar band
`Skein.RelFibred.collarBand s χ` is the flat band `(σ, t) ↦ s (χ⁻¹ (σ, t))` in the section.  Its
shadow is the point `χ⁻¹ (σ, t)` itself, so that, read in smooth plane coordinates of the
surface, the shadow of the band is a local diffeomorphism at the points of positive depth `σ`:
a flat band in the section has an immersed shadow and is nowhere vertical.

## Main results

* `Skein.RelFibred.contDiffAt_chart_collarBand`,
  `Skein.RelFibred.injective_fderiv_chart_collarBand`:
  the shadow of a collar band read in a plane chart is smooth with injective differential at the
  points of positive depth.
* `Skein.RelFibred.isInteriorPoint_collarBand`: the points of positive depth of a collar band are
  interior points.
* `Skein.RelFibred.contMDiffOn_collarBand`: a collar band is smooth on the closed half-plane of
  parameters.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred SurfaceDiagram Diagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {p : W → F} {s : F → W}
  {χ : OpenPartialHomeomorph F (EuclideanHalfSpace 2)}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}

/-! ### The point of the half-plane -/

/-- The underlying point of the plane of `halfPoint x y` is `(max x 0, y)`. -/
theorem halfPoint_val (x y : ℝ) : (halfPoint x y).1 = !₂[max x 0, y] :=
  rfl

/-- The point of the half-plane with given coordinates depends smoothly on the coordinates, on
the closed half-plane of coordinates. -/
theorem contMDiffOn_halfPoint :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun r : ℝ × ℝ => halfPoint r.1 r.2) {r | 0 ≤ r.1} := by
  intro q hq
  rw [HalfPlaneBand.contMDiffWithinAt_halfSpace_iff]
  have h : ContDiffWithinAt ℝ ∞ (fun r : ℝ × ℝ => (!₂[r.1, r.2] : EuclideanSpace ℝ (Fin 2)))
      {r | 0 ≤ r.1} q := by
    rw [contDiffWithinAt_euclidean]
    intro i
    fin_cases i
    · exact contDiffWithinAt_fst
    · exact contDiffWithinAt_snd
  refine h.congr (fun r hr => ?_) ?_
  · rw [halfPoint_val, max_eq_left hr]
  · rw [halfPoint_val, max_eq_left hq]

/-- At the points of positive first coordinate the point of the half-plane depends smoothly on
its coordinates. -/
theorem contMDiffAt_halfPoint {q : ℝ × ℝ} (hq : 0 < q.1) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun r : ℝ × ℝ => halfPoint r.1 r.2) q :=
  contMDiffOn_halfPoint.contMDiffAt (Filter.mem_of_superset
    ((isOpen_lt continuous_const continuous_fst).mem_nhds (show q ∈ {r : ℝ × ℝ | 0 < r.1} from hq))
    fun r (hr : 0 < r.1) => show 0 ≤ r.1 from hr.le)

/-! ### The shadow of a collar band -/

/-- The coordinates, in the chart `χ` of the half-plane, of the shadow of a point of `W`, as a
point of the plane of the parameters of the collar band. -/
def collarCoord (p : W → F) (χ : OpenPartialHomeomorph F (EuclideanHalfSpace 2)) (x : W) : ℝ × ℝ :=
  ((χ (p x)).1 0, (χ (p x)).1 1)

omit [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The coordinates of the shadow of a point of a collar band are its parameters. -/
theorem collarCoord_collarBand (hps : ∀ y, p (s y) = y) {q : ℝ × ℝ} (hq : 0 ≤ q.1)
    (hmem : halfPoint q.1 q.2 ∈ χ.target) : collarCoord p χ (collarBand s χ q) = q := by
  rw [collarCoord, proj_collarBand hps, χ.right_inv hmem, halfPoint_val]
  refine Prod.ext ?_ ?_
  · simp [max_eq_left hq]
  · simp

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The coordinates of the shadow are smooth near every point whose shadow lies in the domain of
the chart. -/
theorem contMDiffAt_collarCoord (hp : ContMDiff I (𝓡∂ 2) ∞ p) (hχ : IsSmoothChart (𝓡∂ 2) χ)
    {x : W} (hx : p x ∈ χ.source) : ContMDiffAt I 𝓘(ℝ, ℝ × ℝ) ∞ (collarCoord p χ) x := by
  have h1 : ContMDiffAt I (𝓡∂ 2) ∞ (fun y => χ (p y)) x :=
    (hχ.1.contMDiffAt (χ.open_source.mem_nhds hx)).comp x hp.contMDiffAt
  have h2 : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (fun y => (χ (p y)).1) x :=
    (ModelWithCorners.contMDiff (I := 𝓡∂ 2) (n := ∞)).contMDiffAt.comp x h1
  have h3 : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => (v 0, v 1) :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.prodMk
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  exact h3.contMDiff.contMDiffAt.comp x h2

omit [TopologicalSpace W] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The shadow of a collar band, read in smooth plane coordinates of the surface, is smooth at
the points of positive depth. -/
theorem contDiffAt_chart_collarBand (hps : ∀ y, p (s y) = y) (hχ : IsSmoothChart (𝓡∂ 2) χ)
    (he : IsSmoothChart (𝓡 2) e) {q : ℝ × ℝ} (hq : 0 < q.1) (hmem : halfPoint q.1 q.2 ∈ χ.target)
    (hsrc : χ.symm (halfPoint q.1 q.2) ∈ e.source) :
    ContDiffAt ℝ ∞ (fun r : ℝ × ℝ => e (p (collarBand s χ r))) q := by
  have h0 : (fun r : ℝ × ℝ => e (p (collarBand s χ r))) =
      fun r : ℝ × ℝ => e (χ.symm (halfPoint r.1 r.2)) :=
    funext fun r => by rw [proj_collarBand hps]
  rw [h0]
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun r : ℝ × ℝ => halfPoint r.1 r.2) q :=
    contMDiffAt_halfPoint hq
  have h2 : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ χ.symm (halfPoint q.1 q.2) :=
    hχ.2.contMDiffAt (χ.open_target.mem_nhds hmem)
  have h3 : ContMDiffAt (𝓡∂ 2) (𝓡 2) ∞ e (χ.symm (halfPoint q.1 q.2)) :=
    he.1.contMDiffAt (e.open_source.mem_nhds hsrc)
  exact contMDiffAt_iff_contDiffAt.1 (h3.comp q (h2.comp q h1))

omit [TopologicalSpace W] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The shadow of a collar band, read in smooth plane coordinates of the surface, has an
injective differential at the points of positive depth: the coordinates of the half-plane chart
give back the parameters. -/
theorem injective_fderiv_chart_collarBand (hps : ∀ y, p (s y) = y)
    (hχ : IsSmoothChart (𝓡∂ 2) χ) (he : IsSmoothChart (𝓡 2) e) {q : ℝ × ℝ} (hq : 0 < q.1)
    (hmem : halfPoint q.1 q.2 ∈ χ.target) (hsrc : χ.symm (halfPoint q.1 q.2) ∈ e.source) :
    Function.Injective (fderiv ℝ (fun r : ℝ × ℝ => e (p (collarBand s χ r))) q) := by
  set Φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun r => e (p (collarBand s χ r)) with hΦ
  have hΦq : Φ q = e (χ.symm (halfPoint q.1 q.2)) := by
    change e (p (collarBand s χ q)) = _
    rw [proj_collarBand hps]
  have hΦd : HasFDerivAt Φ (fderiv ℝ Φ q) q :=
    ((contDiffAt_chart_collarBand hps hχ he hq hmem hsrc).differentiableAt (by simp)).hasFDerivAt
  -- the inverse change of coordinates
  set Ψ : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ :=
    fun v => ((χ (e.symm v)).1 0, (χ (e.symm v)).1 1) with hΨ
  have hΨd : DifferentiableAt ℝ Ψ (Φ q) := by
    have h1 : ContMDiffAt (𝓡 2) (𝓡∂ 2) ∞ e.symm (Φ q) :=
      he.2.contMDiffAt (e.open_target.mem_nhds (hΦq ▸ e.map_source hsrc))
    have h2 : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ χ (e.symm (Φ q)) := by
      rw [hΦq, e.left_inv hsrc]
      exact hχ.1.contMDiffAt (χ.open_source.mem_nhds (χ.map_target hmem))
    have h3 : ContMDiffAt (𝓡 2) (𝓡∂ 2) ∞ (fun v => χ (e.symm v)) (Φ q) := h2.comp (Φ q) h1
    have h4 : ContDiffAt ℝ ∞ (fun v => (χ (e.symm v)).1) (Φ q) := by
      have h3' : ContMDiffWithinAt (𝓡 2) (𝓡∂ 2) ∞ (fun v => χ (e.symm v)) univ (Φ q) :=
        h3.contMDiffWithinAt
      exact contDiffWithinAt_univ.1 (HalfPlaneBand.contMDiffWithinAt_halfSpace_iff.1 h3')
    have h5 : DifferentiableAt ℝ (fun v => (χ (e.symm v)).1) (Φ q) := h4.differentiableAt (by simp)
    exact ((EuclideanSpace.proj (0 : Fin 2)).differentiableAt.comp (Φ q) h5).prodMk
      ((EuclideanSpace.proj (1 : Fin 2)).differentiableAt.comp (Φ q) h5)
  -- near `q` the two changes of coordinates are inverse to each other
  have hcont : ContinuousAt (fun r : ℝ × ℝ => halfPoint r.1 r.2) q :=
    (contMDiffAt_halfPoint hq).continuousAt
  have hev : (Ψ ∘ Φ) =ᶠ[𝓝 q] id := by
    have e1 : ∀ᶠ r : ℝ × ℝ in 𝓝 q, 0 < r.1 :=
      (isOpen_lt continuous_const continuous_fst).mem_nhds hq
    have e2 : ∀ᶠ r : ℝ × ℝ in 𝓝 q, halfPoint r.1 r.2 ∈ χ.target :=
      hcont.preimage_mem_nhds (χ.open_target.mem_nhds hmem)
    have hc2 : ContinuousAt (fun r : ℝ × ℝ => χ.symm (halfPoint r.1 r.2)) q :=
      ContinuousAt.comp (g := χ.symm) (f := fun r : ℝ × ℝ => halfPoint r.1 r.2)
        (χ.continuousAt_symm hmem) hcont
    have e3 : ∀ᶠ r : ℝ × ℝ in 𝓝 q, χ.symm (halfPoint r.1 r.2) ∈ e.source :=
      hc2.preimage_mem_nhds (e.open_source.mem_nhds hsrc)
    filter_upwards [e1, e2, e3] with r h1 h2 h3
    simp only [Function.comp_apply, hΨ, hΦ, id]
    rw [proj_collarBand hps, e.left_inv h3, χ.right_inv h2, halfPoint_val]
    refine Prod.ext ?_ ?_
    · simp [max_eq_left h1.le]
    · simp
  have hcomp : HasFDerivAt (Ψ ∘ Φ) ((fderiv ℝ Ψ (Φ q)).comp (fderiv ℝ Φ q)) q :=
    hΨd.hasFDerivAt.comp q hΦd
  have hid : HasFDerivAt (Ψ ∘ Φ) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) q :=
    (hasFDerivAt_id q).congr_of_eventuallyEq hev
  have hAB := hcomp.unique hid
  intro v v' hvv'
  have hv := DFunLike.congr_fun hAB v
  have hv' := DFunLike.congr_fun hAB v'
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hv hv'
  rw [← hv, ← hv', hvv']

/-! ### Collar bands are smooth, with interior points at positive depth -/

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The points of positive depth of a collar band are interior points. -/
theorem isInteriorPoint_collarBand (hps : IsSectioned I (𝓡∂ 2) p s) (hχ : IsSmoothChart (𝓡∂ 2) χ)
    {q : ℝ × ℝ} (hq : 0 < q.1) (hmem : halfPoint q.1 q.2 ∈ χ.target) :
    I.IsInteriorPoint (collarBand s χ q) := by
  refine hps.isInteriorPoint_section ?_
  rw [(hχ.isLocalDiffeomorphAt (χ.map_target hmem)).isInteriorPoint_iff (by simp),
    χ.right_inv hmem, ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,
    ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace,
    extChartAt_self_apply]
  intro hb
  have h0 : (0 : ℝ) = (halfPoint q.1 q.2).1 0 := hb
  rw [halfPoint_val] at h0
  have h1 : (!₂[max q.1 0, q.2] : EuclideanSpace ℝ (Fin 2)) 0 = max q.1 0 := rfl
  rw [h1, max_eq_left hq.le] at h0
  exact hq.ne h0

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A collar band is smooth on every set of parameters of nonnegative depth which the chart
covers. -/
theorem contMDiffOn_collarBand (hps : IsSectioned I (𝓡∂ 2) p s) (hχ : IsSmoothChart (𝓡∂ 2) χ)
    {T : Set (ℝ × ℝ)} (hT : ∀ r ∈ T, 0 ≤ r.1 ∧ halfPoint r.1 r.2 ∈ χ.target) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (collarBand s χ) T :=
  hps.contMDiff_section.comp_contMDiffOn
    (hχ.2.comp (contMDiffOn_halfPoint.mono fun r hr => (hT r hr).1) fun r hr => (hT r hr).2)

end Skein.RelFibred
