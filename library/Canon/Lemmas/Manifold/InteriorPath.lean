/-
Paths through the interior of a manifold with boundary.
-/
import Canon.Lemmas.Manifold.InteriorPush

/-!
# Paths through the interior of a manifold

## Main statement

* `Manifold.exists_path_isInteriorPoint`: two interior points of a finite-dimensional Hausdorff
  manifold, possibly with boundary, that are joined by a path are joined by a path through
  interior points.
-/

open scoped Manifold
open Set

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace H S] [IsManifold I 1 S]

/-- Two interior points that are joined by a path are joined by a path through interior
points. -/
theorem exists_path_isInteriorPoint {x y : S} (hx : I.IsInteriorPoint x)
    (hy : I.IsInteriorPoint y) (q : Path x y) :
    ∃ q' : Path x y, ∀ t, I.IsInteriorPoint (q' t) := by
  obtain ⟨h, hc, h0, hfix, hint, hK⟩ :=
    exists_interiorPush (I := I) hy (isCompact_range q.continuous)
  -- the point `x` is first moved along its track, then the pushed path is run
  let p₁ : Path x (h (1, x)) :=
    { toFun := fun t => h (t, x)
      continuous_toFun := hc.comp (continuous_id.prodMk continuous_const)
      source' := h0 x
      target' := rfl }
  let p₂ : Path (h (1, x)) y :=
    { toFun := fun t => h (1, q t)
      continuous_toFun := hc.comp (continuous_const.prodMk q.continuous)
      source' := by rw [q.source]
      target' := by rw [q.target, hfix] }
  refine ⟨p₁.trans p₂, fun t => ?_⟩
  rw [Path.trans_apply]
  split_ifs
  · exact hint _ _ hx
  · exact hK _ (mem_range_self _)

end Manifold
