/-
The transition map from the cubing chart of the line to its identity chart, and charts of
one-point spaces.
-/
import Canon.Lemmas.Manifold.CubicLine

/-!
# The cube root as a transition map

* `Manifold.not_cubing_symm_trans_refl_eqOnSource`: for `r ≠ 0`, the transition map from the
  cubing chart `x ↦ x ^ 3` of the line to its identity chart, the cube root, is not a local
  diffeomorphism of class `C^r`.
* `Manifold.cubing_symm_trans_self_eqOnSource`: the transition map from the cubing chart to
  itself is the identity of the line.
* `OpenPartialHomeomorph.notMem_source_of_subsingleton`: a space with at most one point has no
  chart around a point with values in a space without isolated points.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Manifold

/-- For `r ≠ 0`, no local diffeomorphism of class `C^r` of the line is the transition map from
the cubing chart to the identity chart: that map is the cube root, which is not differentiable
at `0`. -/
theorem not_cubing_symm_trans_refl_eqOnSource {r : WithTop ℕ∞} (hr : r ≠ 0)
    {g : OpenPartialHomeomorph ℝ ℝ} (hg : g ∈ contDiffGroupoid r 𝓘(ℝ, ℝ))
    (h : cubing.toOpenPartialHomeomorph.symm ≫ₕ OpenPartialHomeomorph.refl ℝ ≈ g) : False := by
  have hs : g.source = univ := by
    rw [← h.source_eq]
    simp
  have he : EqOn cubing.symm g univ := by
    have h1 := h.eqOn
    simpa using h1
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hg
  have h1 : ContDiffOn ℝ r g univ := by
    have h2 := hg.1
    simp only [contDiffPregroupoid, mfld_simps] at h2
    rwa [hs] at h2
  have h3 : ContDiffOn ℝ r cubing.symm univ := h1.congr he
  exact not_differentiableAt_cubing_symm ((h3.differentiableOn hr).differentiableAt Filter.univ_mem)

/-- The transition map from the cubing chart of the line to itself is the identity of the
line. -/
theorem cubing_symm_trans_self_eqOnSource :
    cubing.toOpenPartialHomeomorph.symm ≫ₕ cubing.toOpenPartialHomeomorph ≈
      OpenPartialHomeomorph.refl ℝ := by
  have h := cubing.toOpenPartialHomeomorph.symm_trans_self
  simpa [OpenPartialHomeomorph.ofSet_univ_eq_refl] using h

end Manifold

/-- A space with at most one point has no chart around a point with values in a space without
isolated points: the image of the chart would be an open one-point set. -/
theorem OpenPartialHomeomorph.notMem_source_of_subsingleton {X H : Type*} [TopologicalSpace X]
    [Subsingleton X] [TopologicalSpace H] [∀ y : H, (𝓝[≠] y).NeBot]
    (φ : OpenPartialHomeomorph X H) (x : X) : x ∉ φ.source := by
  intro hx
  have h1 : φ.target = {φ x} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨φ.map_source hx, fun y hy => ?_⟩
    rw [← φ.right_inv hy, Subsingleton.elim (φ.symm y) x]
  exact not_isOpen_singleton (φ x) (h1 ▸ φ.open_target)
