/-
Half-plane charts at the marked points of a surface, and the framed points read in them.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.Skein.HalfPlaneBall
import Canon.Lemmas.Skein.RelFibred.CollarShadow
import Canon.Lemmas.Skein.RelFibred.ThinClean

/-!
# End charts of a marked surface

Each marked point of an oriented surface gets a half-plane chart centred at it.  In these charts
two systems of framed points are written down, each given by a list of charts: the framed points
over the marked points in the thickened surface `F × ℝ`, one above the other, and the framed
points on the middle level of `F × [0, 1]` just after the marked points, one after the other in
the direction of the boundary.

## Main definitions

* `MixedLemmas.Skein.IsEndCharts o B κ`: the charts `κ i` are end charts of `(F, B)`.
* `MixedLemmas.Skein.fibreEnds κ β`: the framed points over the marked points.
* `MixedLemmas.Skein.levelEnds κ β`: the framed points after the marked points.
-/

open scoped Manifold ContDiff
open Set Skein Skein.RelFibred

noncomputable section

namespace MixedLemmas.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {r k : ℕ}

/-- The maps `κ i` are **end charts** of the surface `F` with the orientation `o` and the marked
points `B`: smooth charts onto the closed half-plane with pairwise disjoint domains, the marked
points being their origins.  They reverse the orientation, so the second coordinate increases
along the boundary in its direction. -/
structure IsEndCharts (o : Manifold.Orientation (𝓡∂ 2) F) (B : Set F)
    (κ : Fin r → OpenPartialHomeomorph F (EuclideanHalfSpace 2)) : Prop where
  /-- The charts are smooth. -/
  isSmoothChart : ∀ i, SurfaceDiagram.IsSmoothChart (𝓡∂ 2) (κ i)
  /-- Their image is the whole half-plane. -/
  target_eq : ∀ i, (κ i).target = univ
  /-- Their domains are pairwise disjoint. -/
  disjoint : Pairwise fun i j => Disjoint (κ i).source (κ j).source
  /-- The marked points are the origins of the charts. -/
  range_eq : (range fun i => (κ i).symm (halfPoint 0 0)) = B
  /-- Each of their domains lies in the domain of a preferred chart. -/
  source_subset : ∀ i, ∃ x₀, (κ i).source ⊆ (chartAt (EuclideanHalfSpace 2) x₀).source
  /-- The charts reverse the orientation. -/
  preservesAt : ∀ i, ∀ x ∈ (κ i).source,
    o.PreservesAt (-HalfPlaneBand.halfPlaneOrientation) (κ i) x

/-- The framed points **over the marked points**, one for each member of the list `β` of charts:
the `i`-th is the segment `[-1, 1]` of the boundary about the origin of the chart `κ (β i)`, at
the height `i + 1`. -/
def fibreEnds (κ : Fin r → OpenPartialHomeomorph F (EuclideanHalfSpace 2)) (β : Fin k → Fin r)
    (i : Fin k) (t : ℝ) : F × ℝ :=
  ((κ (β i)).symm (halfPoint 0 t), (i : ℝ) + 1)

/-- The framed points **after the marked points**, one for each member of the list `β` of charts:
the `i`-th is the segment of length `2` of the boundary about the point `exp (i + 1)` of the chart
`κ (β i)`, on the middle level of the thickened surface.  A flow which moves the boundary in the
charts with speed `1` carries the centre of the `i`-th framed point over the marked points there
in the time `exp (i + 1)`. -/
def levelEnds (κ : Fin r → OpenPartialHomeomorph F (EuclideanHalfSpace 2)) (β : Fin k → Fin r)
    (i : Fin k) (t : ℝ) : F × unitInterval :=
  ((κ (β i)).symm (halfPoint 0 (t + Real.exp (i + 1))), ⟨1 / 2, by norm_num, by norm_num⟩)

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A boundary point of a surface in a half-plane chart is given by its second coordinate. -/
theorem symm_halfPoint_of_mem_boundary {χ : OpenPartialHomeomorph F (EuclideanHalfSpace 2)}
    {x : F} (hx : x ∈ χ.source) (hb : x ∈ (𝓡∂ 2).boundary F) :
    χ.symm (halfPoint 0 ((χ x).1 1)) = x := by
  have h0 : (χ x).1 0 = 0 := (Brouwer.isBoundaryPoint_halfSpace_iff χ hx).1 hb
  have h1 := halfPoint_eta (χ x)
  rw [h0] at h1
  rw [h1, χ.left_inv hx]

variable {o : Manifold.Orientation (𝓡∂ 2) F} {B : Set F}
  {κ : Fin r → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}

namespace IsEndCharts

/-- The points given by their coordinates in an end chart lie in its domain. -/
theorem symm_mem (hκ : IsEndCharts o B κ) (i : Fin r) (z : EuclideanHalfSpace 2) :
    (κ i).symm z ∈ (κ i).source :=
  (κ i).map_target ((hκ.target_eq i).ge (mem_univ z))

/-- The coordinates of the point with given coordinates. -/
theorem apply_symm (hκ : IsEndCharts o B κ) (i : Fin r) (z : EuclideanHalfSpace 2) :
    κ i ((κ i).symm z) = z :=
  (κ i).right_inv ((hκ.target_eq i).ge (mem_univ z))

/-- A point lies in the domain of one end chart only. -/
theorem eq_of_mem (hκ : IsEndCharts o B κ) {i j : Fin r} {x : F} (hi : x ∈ (κ i).source)
    (hj : x ∈ (κ j).source) : i = j := by
  by_contra h
  exact disjoint_left.1 (hκ.disjoint h) hi hj

/-- A point has coordinates in one end chart only. -/
theorem symm_eq_symm_iff (hκ : IsEndCharts o B κ) {i j : Fin r} {z w : EuclideanHalfSpace 2} :
    (κ i).symm z = (κ j).symm w ↔ i = j ∧ z = w := by
  refine ⟨fun h => ?_, fun ⟨h, h'⟩ => by rw [h, h']⟩
  obtain rfl := hκ.eq_of_mem (hκ.symm_mem i z) (h ▸ hκ.symm_mem j w)
  exact ⟨rfl, by rw [← hκ.apply_symm i z, h, hκ.apply_symm]⟩

/-- The points with given coordinates on the edges of the end charts are all different. -/
theorem eq_of_symm_eq (hκ : IsEndCharts o B κ) {i j : Fin r} {y y' : ℝ}
    (h : (κ i).symm (halfPoint 0 y) = (κ j).symm (halfPoint 0 y')) : i = j ∧ y = y' :=
  (hκ.symm_eq_symm_iff.1 h).imp_right fun h => (halfPoint_injOn le_rfl le_rfl h).2

/-- The edge of an end chart lies in the boundary of the surface. -/
theorem isBoundaryPoint (hκ : IsEndCharts o B κ) (i : Fin r) (y : ℝ) :
    (𝓡∂ 2).IsBoundaryPoint ((κ i).symm (halfPoint 0 y)) := by
  rw [Brouwer.isBoundaryPoint_halfSpace_iff (κ i) (hκ.symm_mem i _), hκ.apply_symm]
  exact max_self 0

/-- The point with the coordinates `(0, y)` in an end chart depends smoothly on `y`. -/
theorem contMDiff_symm_halfPoint (hκ : IsEndCharts o B κ) (i : Fin r) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ fun y => (κ i).symm (halfPoint 0 y) :=
  (hκ.isSmoothChart i).2.comp_contMDiff (contMDiffOn_halfPoint.comp_contMDiff
    (contMDiff_const.prodMk_space contMDiff_id) fun _ => le_refl (0 : ℝ))
    fun _ => (hκ.target_eq i).ge (mem_univ _)

end IsEndCharts

end MixedLemmas.Skein
