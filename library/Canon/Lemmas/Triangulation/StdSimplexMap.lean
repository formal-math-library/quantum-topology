/-
Points of the geometric realisation obtained by pushing a standard simplex forward.
-/
import Canon.Triangulation.Basic
import Mathlib.Data.Finset.Sort

/-!
# Pushing the standard simplex onto a face of a realisation

For a map `v : κ → ι` of finite index types, Mathlib's `stdSimplex.map v` pushes a point of the
standard simplex of `κ → ℝ` forward to the standard simplex of `ι → ℝ`, adding up the coordinates
over each fibre of `v`.  The image point vanishes outside the range of `v`, so it lies in the
closed face spanned by any set of indices that contains the range.
-/

namespace AbstractSimplicialComplex

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The push-forward of a point of a standard simplex along `v` lies in the closed face spanned
by any set `s` of indices containing all values of `v`. -/
theorem map_mem_closedFace (v : κ → ι) {s : Finset ι} (hv : ∀ j, v j ∈ s)
    (x : stdSimplex ℝ κ) : (stdSimplex.map v x : ι → ℝ) ∈ closedFace s := by
  classical
  refine ⟨(stdSimplex.map v x).2, fun i hi => ?_⟩
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [Finset.mem_filter] at hj
  exact absurd (hj.2 ▸ hv j) hi

/-- The push-forward of a point of a standard simplex along `v` lies in the realisation of `K`
as soon as the values of `v` lie in a face of `K`. -/
theorem map_mem_realization (K : AbstractSimplicialComplex ι) (v : κ → ι) {s : Finset ι}
    (hs : s ∈ K.faces) (hv : ∀ j, v j ∈ s) (x : stdSimplex ℝ κ) :
    (stdSimplex.map v x : ι → ℝ) ∈ K.stdRealization :=
  Set.mem_biUnion hs (map_mem_closedFace v hv x)

end AbstractSimplicialComplex
