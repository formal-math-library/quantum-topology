/-
Weights and tile coefficients of arcs on the orbits of cusps.
-/
import Canon.Lemmas.MarkedSurface.TaggedArc.TaggedDictionary
import Canon.MarkedSurface.SnakeGraph.ClusterArc

/-!
# Weights and tile coefficients on the orbits of cusps

Read on the orbits of pairs of cusps of a lifted triangulation, the labels that an arc encloses are
those of the arcs whose orbits its orbit is a loop around.

## Main results

* `MarkedSurface.mem_enclosedLabels_iff`: the enclosed labels.
* `MarkedSurface.arcWeight_eq_mul_prod`, `MarkedSurface.arcCoefficient_eq_div_prod`: the weights and
  the coefficients.
-/

open Set
open scoped Manifold

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [T2Space S] [CompactSpace S] {M : Finset S} {G C E ι : Type*} [Group G] [CircularOrder C]
  [MulAction G C] [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → {x : S // x ∉ (↑M : Set S)}} {cusp : C → Filter E}
  (L : FareySet.IdealTriangulation G p cusp ι) {κ : Type*} [Fintype κ] (T : κ → Arc (𝓡∂ 2) M)

/-- The labels enclosed by an arc are those whose orbit its orbit is a loop around. -/
theorem mem_enclosedLabels_iff (i r : κ) :
    r ∈ enclosedLabels T i ↔
      ∃ q, FareySet.IsLoopAround (arcOrbit L (T i)) (arcOrbit L (T r)) q := by
  classical
  simp only [enclosedLabels, Finset.mem_filter, Finset.mem_univ, true_and, isEnclosingLoop_iff L]
  exact ⟨fun ⟨_, q, _, h⟩ => ⟨q, h⟩, fun ⟨q, h⟩ => ⟨_, q, rfl, h⟩⟩

open Classical in
/-- The weight of an arc read on the orbits. -/
theorem arcWeight_eq_mul_prod {R : Type*} [CommMonoid R] (x : κ → R) (i : κ) :
    arcWeight T x i = x i *
      ∏ r with ∃ q, FareySet.IsLoopAround (arcOrbit L (T i)) (arcOrbit L (T r)) q, x r := by
  rw [arcWeight]
  congr 1
  exact Finset.prod_congr (Finset.ext fun r => by simp [mem_enclosedLabels_iff L]) fun _ _ => rfl

open Classical in
/-- The tile coefficient of an arc read on the orbits. -/
theorem arcCoefficient_eq_div_prod [DecidableEq κ] {R : Type*} [CommGroup R] (y : κ → R) (i : κ) :
    arcCoefficient T y i = y i /
      ∏ l with ∃ q, FareySet.IsLoopAround (arcOrbit L (T l)) (arcOrbit L (T i)) q, y l := by
  rw [arcCoefficient]
  congr 1
  exact Finset.prod_congr (Finset.ext fun l => by simp [mem_enclosedLabels_iff L]) fun _ _ => rfl

end MarkedSurface
