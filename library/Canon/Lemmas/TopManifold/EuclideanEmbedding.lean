/-
Spaces whose interior embeds openly in Euclidean space are orientable.
-/
import Canon.Lemmas.SingularHomology.ChartBall
import Canon.Lemmas.TopManifold.DoubleOrientation
import Canon.TopManifold.Orientation

/-!
# Orientations of open subsets of Euclidean space

Euclidean space is orientable, and an orientation restricts to open subsets.  So a space is
orientable if its interior has an open embedding into Euclidean space of the same dimension.

## Main results

* `TopManifold.nonempty_orientation_of_isOpenEmbedding_euclidean`
-/

open AlgebraicTopology Set Topology SingularHomology

namespace TopManifold

/-- A space whose interior has an open embedding into `ℝⁿ` is orientable. -/
theorem nonempty_orientation_of_isOpenEmbedding_euclidean {n : ℕ} [NeZero n] {M : Type}
    [TopologicalSpace M] (g : ↥(manifoldInterior n M) → EuclideanSpace ℝ (Fin n))
    (hg : IsOpenEmbedding g) : Nonempty (Orientation n M) := by
  obtain ⟨ν⟩ := ROrientation.nonempty_euclideanSpace ℤ n
  obtain ⟨ρ, -⟩ := ROrientation.exists_map_eq g hg ν
  have : T2Space ↥(manifoldInterior n M) := hg.isEmbedding.t2Space
  refine ⟨⟨fun x => ρ.toFun x, fun x => ?_⟩⟩
  have : Nonempty ↥(manifoldInterior n M) := ⟨x⟩
  obtain ⟨e, hx, het⟩ := exists_chart_target_eq_univ (hg.toOpenPartialHomeomorph g) (x := x)
    (mem_univ x)
  obtain ⟨r, hr, μB, hB, hμB⟩ := homologyAlong.exists_ball_of_isLocallyConsistent ℤ
    ρ.isLocallyConsistent (fun y => (ρ.toFun y).span_eq_top) e hx
  exact ⟨e, hx, het, r, hr, μB, hB, hμB⟩

end TopManifold
