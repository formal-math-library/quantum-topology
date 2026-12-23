/-
The actions of the generators of a Heegaard diagram in a plug.
-/
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FirstLabel
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SegmentClusters

/-!
# The actions of generators are not negative

## Main result

* `SeibergWitten.HeegaardPlug.IsThinning.action_nonneg`
-/

open Filter HeegaardFloer Set
open scoped ContDiff Manifold

namespace SeibergWitten.HeegaardPlug

/-- **The actions of generators** are not negative. -/
theorem IsThinning.action_nonneg {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
    {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o}
    {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ} {thin : ℕ → Set (E.Surface × ℝ)}
    {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L}
    (hD : IsPlugDiagram E.upper E.lower c T) (hF : IsThinning F)
    (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) (x : E.Generator)
    (n : ℕ) : 0 ≤ (F n).action x.1 := by
  obtain ⟨k, hk⟩ := hv.exists
  rw [hF.action_eq n, ← hF.action_eq k]
  refine PlugField.action_nonneg hk.hasMildZeros fun hp => ?_
  obtain ⟨i, hi⟩ := mem_iUnion.1 (mem_circleSet_of_mem_points (b := E.lower) ⟨x.2.2, x.2.1⟩ hp).1
  exact disjoint_left.1 (hD.disjoint_lower i) hi ⟨0, by simp, rfl⟩

end SeibergWitten.HeegaardPlug
