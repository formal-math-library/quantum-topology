/-
The half line `EuclideanHalfSpace 1`: coordinate, points, induced self-maps and their smoothness.
-/
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Canon.Manifold.HalfLine

/-!
# Smooth maps to and from the half line

Lemmas on the coordinate `Manifold.halfLineCoord`, the points `Manifold.halfLineMk t` and the
self-maps `Manifold.halfLineMap φ` of the half line `EuclideanHalfSpace 1`, the parameter space of
collars.

## Main results

* `Manifold.contMDiff_modelSpace_iff`: a map between model spaces is `C^n` iff its expression
  through the models with corners is `C^n` on the range of the source model.
* `Manifold.contMDiff_halfLineCoord`: the coordinate is smooth.
* `Manifold.contMDiff_iff_halfLineCoord_comp` and its `At`, `On`, `WithinAt` forms: a map into the
  half line is `C^n` iff its coordinate is.
* `Manifold.contMDiff_halfLineMap`: a smooth `φ` that is nonnegative on `[0, ∞)` induces a smooth
  self-map of the half line.
-/

open scoped ContDiff Topology Manifold
open Set WithLp

noncomputable section

namespace Manifold

section ModelSpace

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {n : WithTop ℕ∞}

/-- A map between model spaces is `C^n` exactly when its expression through the two models with
corners is `C^n` on the range of the source model. -/
theorem contMDiff_modelSpace_iff {f : H → H'} :
    ContMDiff I I' n f ↔ ContDiffOn 𝕜 n (I' ∘ f ∘ I.symm) (range I) := by
  have he : OpenPartialHomeomorph.refl H ∈ IsManifold.maximalAtlas I n H := by
    have := IsManifold.chart_mem_maximalAtlas (I := I) (n := n) (H := H) (M := H)
      (x := I.symm 0)
    rwa [chartAt_self_eq] at this
  have he' : OpenPartialHomeomorph.refl H' ∈ IsManifold.maximalAtlas I' n H' := by
    have := IsManifold.chart_mem_maximalAtlas (I := I') (n := n) (H := H') (M := H')
      (x := I'.symm 0)
    rwa [chartAt_self_eq] at this
  rw [← contMDiffOn_univ, contMDiffOn_iff_of_mem_maximalAtlas' he he' (by simp) (by simp [MapsTo])]
  simp [OpenPartialHomeomorph.extend]

end ModelSpace

/-- The coordinate of a point of the half line is nonnegative. -/
theorem halfLineCoord_nonneg (p : EuclideanHalfSpace 1) : 0 ≤ halfLineCoord p := p.2

/-- The coordinate of `halfLineMk t` is `max t 0`. -/
@[simp] theorem halfLineCoord_mk (t : ℝ) : halfLineCoord (halfLineMk t) = max t 0 := by
  simp [halfLineCoord, halfLineMk]

/-- For `t ≥ 0` the coordinate of `halfLineMk t` is `t`. -/
theorem halfLineCoord_mk_of_nonneg {t : ℝ} (ht : 0 ≤ t) : halfLineCoord (halfLineMk t) = t := by
  simp [ht]

/-- A point of the half line is determined by its coordinate. -/
@[simp] theorem halfLineMk_coord (p : EuclideanHalfSpace 1) : halfLineMk (halfLineCoord p) = p := by
  apply Subtype.ext
  ext i
  rw [Subsingleton.elim i 0]
  simp [halfLineMk, halfLineCoord, p.2]

/-- Two points of the half line with the same coordinate are equal. -/
theorem halfLine_ext {p q : EuclideanHalfSpace 1} (h : halfLineCoord p = halfLineCoord q) :
    p = q := by
  rw [← halfLineMk_coord p, ← halfLineMk_coord q, h]

/-- The coordinate of the half line is continuous. -/
theorem continuous_halfLineCoord : Continuous halfLineCoord := by
  unfold halfLineCoord
  fun_prop

/-- The map `t ↦ halfLineMk t` from the line to the half line is continuous. -/
theorem continuous_halfLineMk : Continuous halfLineMk := by
  unfold halfLineMk
  refine Continuous.subtype_mk ?_ _
  have h : (fun t : ℝ => (EuclideanSpace.single (0 : Fin 1) (max t 0) : EuclideanSpace ℝ (Fin 1))) =
      fun t : ℝ => toLp 2 (fun _ : Fin 1 => max t 0) := by
    funext t
    ext i
    rw [Subsingleton.elim i 0]
    simp
  rw [h]
  fun_prop

/-- The coordinate of the half line is smooth. -/
theorem contMDiff_halfLineCoord {n : WithTop ℕ∞} : ContMDiff (𝓡∂ 1) 𝓘(ℝ) n halfLineCoord := by
  rw [contMDiff_modelSpace_iff]
  have h : ContDiff ℝ n (fun v : EuclideanSpace ℝ (Fin 1) => v 0) := by fun_prop
  refine h.contDiffOn.congr ?_
  rintro v ⟨x, rfl⟩
  simp only [Function.comp_apply, ModelWithCorners.left_inv]
  rfl

section Maps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : WithTop ℕ∞}

/-- A map into the half line is `C^n` within a set at a point exactly when its coordinate is. -/
theorem contMDiffWithinAt_iff_halfLineCoord_comp {f : M → EuclideanHalfSpace 1} {s : Set M}
    {x : M} :
    ContMDiffWithinAt I (𝓡∂ 1) n f s x ↔
      ContMDiffWithinAt I 𝓘(ℝ) n (fun z => halfLineCoord (f z)) s x := by
  refine ⟨fun h => contMDiff_halfLineCoord.contMDiffAt.comp_contMDiffWithinAt x h, fun h => ?_⟩
  rw [contMDiffWithinAt_iff_target]
  have hcont : ContinuousWithinAt f s x := by
    have h1 : ContinuousWithinAt (fun z => halfLineMk (halfLineCoord (f z))) s x :=
      continuous_halfLineMk.continuousAt.comp_continuousWithinAt h.continuousWithinAt
    simpa using h1
  refine ⟨hcont, ?_⟩
  have hlin : ContDiff ℝ n
      (fun t : ℝ => (toLp 2 (fun _ : Fin 1 => t) : EuclideanSpace ℝ (Fin 1))) := by
    fun_prop
  have h2 : ContMDiffWithinAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) n
      (fun z => (toLp 2 (fun _ : Fin 1 => halfLineCoord (f z)) : EuclideanSpace ℝ (Fin 1))) s x :=
    hlin.contMDiff.contMDiffAt.comp_contMDiffWithinAt x h
  refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_) ?_
  · simp only [mfld_simps, chartAt_self_eq]
    ext i
    rw [Subsingleton.elim i 0]
    rfl
  · simp only [mfld_simps, chartAt_self_eq]
    ext i
    rw [Subsingleton.elim i 0]
    rfl

/-- A map into the half line is `C^n` at a point exactly when its coordinate is. -/
theorem contMDiffAt_iff_halfLineCoord_comp {f : M → EuclideanHalfSpace 1} {x : M} :
    ContMDiffAt I (𝓡∂ 1) n f x ↔ ContMDiffAt I 𝓘(ℝ) n (fun z => halfLineCoord (f z)) x :=
  contMDiffWithinAt_iff_halfLineCoord_comp

/-- A map into the half line is `C^n` on a set exactly when its coordinate is. -/
theorem contMDiffOn_iff_halfLineCoord_comp {f : M → EuclideanHalfSpace 1} {s : Set M} :
    ContMDiffOn I (𝓡∂ 1) n f s ↔ ContMDiffOn I 𝓘(ℝ) n (fun z => halfLineCoord (f z)) s :=
  forall₂_congr fun _ _ => contMDiffWithinAt_iff_halfLineCoord_comp

/-- A map into the half line is `C^n` exactly when its coordinate is a `C^n` real function. -/
theorem contMDiff_iff_halfLineCoord_comp {f : M → EuclideanHalfSpace 1} :
    ContMDiff I (𝓡∂ 1) n f ↔ ContMDiff I 𝓘(ℝ) n (fun z => halfLineCoord (f z)) :=
  forall_congr' fun _ => contMDiffAt_iff_halfLineCoord_comp

/-- A nonnegative `C^n` real function on a manifold is `C^n` as a map into the half line. -/
theorem contMDiff_halfLineMk_comp {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) n f) (h0 : ∀ x, 0 ≤ f x) :
    ContMDiff I (𝓡∂ 1) n (fun x => halfLineMk (f x)) := by
  rw [contMDiff_iff_halfLineCoord_comp]
  refine hf.congr fun x => ?_
  simp [h0 x]

end Maps

/-- The coordinate of the image of `p` under `halfLineMap φ` is `φ` of the coordinate of `p`,
provided this number is nonnegative. -/
theorem halfLineCoord_map {φ : ℝ → ℝ} {p : EuclideanHalfSpace 1}
    (h : 0 ≤ φ (halfLineCoord p)) : halfLineCoord (halfLineMap φ p) = φ (halfLineCoord p) := by
  simp [halfLineMap, h]

/-- The identity function induces the identity of the half line. -/
@[simp] theorem halfLineMap_id (p : EuclideanHalfSpace 1) : halfLineMap id p = p := by
  simp [halfLineMap]

/-- The self-maps of the half line induced by `ψ` and then `φ` compose to the one induced by
`φ ∘ ψ`, at points where `ψ` is nonnegative. -/
theorem halfLineMap_halfLineMap {φ ψ : ℝ → ℝ} {p : EuclideanHalfSpace 1}
    (h : 0 ≤ ψ (halfLineCoord p)) : halfLineMap φ (halfLineMap ψ p) = halfLineMap (φ ∘ ψ) p := by
  simp [halfLineMap, h]

/-- Two real functions that agree at the coordinate of `p` induce the same image of `p`. -/
theorem halfLineMap_congr {φ ψ : ℝ → ℝ} {p : EuclideanHalfSpace 1}
    (h : φ (halfLineCoord p) = ψ (halfLineCoord p)) : halfLineMap φ p = halfLineMap ψ p := by
  simp [halfLineMap, h]

/-- A point whose coordinate is fixed by `φ` is fixed by `halfLineMap φ`. -/
theorem halfLineMap_eq_self {φ : ℝ → ℝ} {p : EuclideanHalfSpace 1}
    (h : φ (halfLineCoord p) = halfLineCoord p) : halfLineMap φ p = p := by
  simp [halfLineMap, h]

/-- The self-map of the half line induced by `φ` sends the point of coordinate `t ≥ 0` to the
point of coordinate `φ t`. -/
theorem halfLineMap_mk (φ : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    halfLineMap φ (halfLineMk t) = halfLineMk (φ t) := by
  change halfLineMk (φ (halfLineCoord (halfLineMk t))) = halfLineMk (φ t)
  rw [halfLineCoord_mk_of_nonneg ht]

/-- The self-map of the half line induced by a smooth real function which is nonnegative on
`[0, ∞)` is smooth. -/
theorem contMDiff_halfLineMap {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (h0 : ∀ t, 0 ≤ t → 0 ≤ φ t) :
    ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ (halfLineMap φ) :=
  contMDiff_halfLineMk_comp (hφ.contMDiff.comp contMDiff_halfLineCoord)
    fun x => h0 _ (halfLineCoord_nonneg x)

end Manifold
