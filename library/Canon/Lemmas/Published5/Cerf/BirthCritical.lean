/-
The critical points of a function on a four-manifold that is the model of a birth in a chart.
-/
import Canon.Lemmas.Manifold.FiberwiseCritical
import Canon.Lemmas.Manifold.Morse
import Canon.Lemmas.Published5.Cerf.CubicFamily
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Critical points of the model of a birth on a manifold

If a function on a four-manifold is the model of a birth in a chart, then its critical points there
are non-degenerate, and their index is one or two.

## Main results

* `Published5.Cerf.nondegenerate_and_index_of_eventuallyEq`: non-degeneracy and index.
* `Published5.Cerf.isCriticalPoint_symm_iff`: the critical points in a ball.
-/

open Manifold Metric Set
open scoped Manifold ContDiff Topology

namespace Published5.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]

/-- A smooth chart is differentiable both ways. -/
theorem mDifferentiable_of_mem_maximalAtlas
    {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M) :
    c.MDifferentiable (𝓡 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) :=
  ⟨(contMDiffOn_of_mem_maximalAtlas hc).mdifferentiableOn (by simp),
    (contMDiffOn_symm_of_mem_maximalAtlas hc).mdifferentiableOn (by simp)⟩

/-- A critical point of the model is non-degenerate, unless it is the origin, and its index is the
number of negative coefficients of the second derivative. -/
theorem nondegenerate_and_index_of_eventuallyEq [IsManifold (𝓡 4) ∞ M] {f : M → ℝ}
    {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M) {z : M} (hz : z ∈ c.source) {σ : ℝ}
    (hf : f =ᶠ[𝓝 z] birthModel σ ∘ c) (h0 : fderiv ℝ (birthModel σ) (c z) = 0) (hne : c z 0 ≠ 0) :
    IsNondegenerateCriticalPointB (𝓡 4) f z ∧
      morseIndexB (𝓡 4) f z = {j : Fin 4 | ![6 * c z 0, -2, 2, 2] j < 0}.ncard := by
  have h1 : ContMDiffAt (𝓡 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 2 c z :=
    ((contMDiffOn_of_mem_maximalAtlas hc).contMDiffAt (c.open_source.mem_nhds hz)).of_le
      ENat.LEInfty.out
  have h2 : ContDiffAt ℝ 2 (birthModel σ) (c z) :=
    ((contDiff_birthModel _).of_le ENat.LEInfty.out).contDiffAt
  have h3 := (mDifferentiable_of_mem_maximalAtlas hc).mfderiv_bijective hz
  refine ⟨isNondegenerateCriticalPoint_of_eventuallyEq_comp BoundarylessManifold.isInteriorPoint h1
    h3 h2 h0 (fun w hw => ?_) hf, ?_⟩
  · by_contra hn
    push Not at hn
    refine hw (PiLp.ext fun j => ?_)
    have h4 := hn (EuclideanSpace.single j 1)
    rw [fderiv_fderiv_birthModel] at h4
    fin_cases j <;> simpa [hne] using h4
  · rw [morseIndex_of_eventuallyEq_comp BoundarylessManifold.isInteriorPoint h1 h3 h2 h0 hf]
    refine QuadraticForm.sigNeg_of_equiv_weightedSumSquares
      ⟨⟨WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ), fun u => ?_⟩⟩
    have h4 := fderiv_fderiv_birthModel σ (c z) u u
    simp [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four, h4]
    ring

/-- The critical points of a function that is the model in a closed ball of a chart. -/
theorem isCriticalPoint_symm_iff {F : M → ℝ} (hF : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ F)
    {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M) {r σ : ℝ} (hr : 0 < r)
    (hrc : closedBall 0 r ⊆ c.target)
    (h : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) r, F (c.symm x) = birthModel σ x)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ closedBall 0 r) :
    IsCriticalPoint (𝓡 4) F (c.symm x) ↔ 3 * x 0 ^ 2 + σ = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 := by
  have hd := mDifferentiable_of_mem_maximalAtlas hc
  have hxc := c.map_target (hrc hx)
  have hr' := c.right_inv (hrc hx)
  have h1 : F =ᶠ[𝓝 (c.symm x)] (F ∘ c.symm) ∘ c := by
    filter_upwards [c.open_source.mem_nhds hxc] with z hz
    exact (congrArg F (c.left_inv hz)).symm
  have h2 : DifferentiableAt ℝ (F ∘ c.symm) x :=
    ((hF.mdifferentiableAt (by simp)).comp x (hd.symm.mdifferentiableAt (hrc hx))).differentiableAt
  have h3 := (uniqueDiffOn_convex (convex_closedBall (0 : EuclideanSpace ℝ (Fin 4)) r)
    ((nonempty_ball.2 hr).mono ball_subset_interior_closedBall)) x hx
  rw [isCriticalPoint_congr_of_eventuallyEq h1, isCriticalPoint_comp_iff
    (hd.mdifferentiableAt hxc) (hd.mfderiv_bijective hxc).surjective (by rwa [hr']), hr',
    ← h2.fderivWithin h3, fderivWithin_congr (f₁ := F ∘ c.symm) h (h x hx),
    ((contDiff_birthModel σ).differentiable (by simp) x).fderivWithin h3,
    fderiv_birthModel_eq_zero_iff]

/-- The number of negative coefficients where the first one is positive. -/
theorem ncard_of_pos {a : ℝ} (ha : 0 < a) :
    {j : Fin 4 | ![6 * a, -2, 2, 2] j < 0}.ncard = 1 := by
  have h : {j : Fin 4 | ![6 * a, -2, 2, 2] j < 0} = {1} := by
    ext j
    fin_cases j <;> simp [ha.le]
  rw [h, ncard_singleton]

/-- The number of negative coefficients where the first one is negative. -/
theorem ncard_of_neg {a : ℝ} (ha : a < 0) :
    {j : Fin 4 | ![6 * a, -2, 2, 2] j < 0}.ncard = 2 := by
  have h : {j : Fin 4 | ![6 * a, -2, 2, 2] j < 0} = {0, 1} := by
    ext j
    fin_cases j <;> simp [mul_neg_iff, ha]
  rw [h, ncard_pair (by decide)]

end Published5.Cerf
