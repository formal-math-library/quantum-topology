/-
An arc of the closed annulus with both ends on one boundary circle: a diagram without lifts.
-/
import Canon.Skein.MullerBasis
import Canon.Lemmas.Skein.AnnulusCharts
import Canon.Lemmas.Skein.TangleDiagram.VerticalArcs

/-!
# An arc with both ends on a boundary circle

The closed annulus `[0, 1] × Circle` carries the product of the orientation of the segment by
increasing parameter and of the counterclockwise orientation of the circle.  On its boundary
circle `{0} × Circle` one can go from any point to any other point in the direction of the
boundary, so a stated tangle with points over two different points of this circle is not
positively ordered, whatever their heights.

The stated tangle `Skein.AnnulusArc.turnTangle` over the arc `t ↦ (t (1 - t), exp (i t))`, whose
two ends lie on this circle, stands in diagram position.  A stated tangle that projects onto the
same arc has points over both ends of the arc, so none of them is positively ordered.

## Main statements

* `Skein.AnnulusArc.fact_finrank_model`: the model space of the closed annulus has dimension
  two.
* `Skein.AnnulusArc.boundaryPrecedes_of_ne`: of two different points of the circle
  `{0} × Circle` each one comes before the other one.
* `Skein.AnnulusArc.not_isPositivelyOrdered_of_mem`: a stated tangle with points over two
  different points of this circle is not positively ordered.
* `Skein.AnnulusArc.isInDiagramPosition_turnTangle`: the tangle over the arc stands in diagram
  position.
* `Skein.AnnulusArc.not_isPositivelyOrdered_of_image_turnTangle`: the image of this tangle under
  a map that moves every point along its vertical line is not positively ordered.
-/

open scoped Manifold ContDiff
open Set

namespace Skein.AnnulusArc

open Skein.HalfPlaneBoundary

/-- The model space of the closed annulus `[0, 1] × Circle` has dimension two. -/
theorem fact_finrank_model :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2) :=
  ⟨by rw [Module.finrank_prod, finrank_euclideanSpace_fin]⟩

/-- On the boundary circle `{0} × Circle` of the closed annulus, with the product of the
orientation of the segment and of the counterclockwise orientation of the circle, every point
comes before every other point in the direction of the boundary: an orientation-preserving
chart at the boundary covers any arc of the circle that is shorter than the whole circle. -/
theorem boundaryPrecedes_of_ne {v w : Circle} (h : v ≠ w) :
    BoundaryPrecedes ((Manifold.Orientation.icc 0 1).prod Surface.circleOrientation)
      ((⊥ : Icc (0 : ℝ) 1), v) ((⊥ : Icc (0 : ℝ) 1), w) := by
  obtain ⟨s, t, h1, h2, rfl, rfl⟩ := exists_angles_of_ne h
  obtain ⟨ψ, hψ, h3, h4⟩ := exists_isOrientedHalfDisc_of_lt h1 h2
  refine ⟨ψ, hψ, bpt 3, bpt_mem_standardHalfDisc (by norm_num), bpt (-3),
    bpt_mem_standardHalfDisc (by norm_num), bpt_val_zero 3, bpt_val_zero (-3), ?_, h3, h4⟩
  rw [bpt_val_one, bpt_val_one]
  norm_num

/-- A stated tangle of the closed annulus with points over two different points of the boundary
circle `{0} × Circle` is not positively ordered, whatever the heights of these points: each of
the two would have to be lower than the other one. -/
theorem not_isPositivelyOrdered_of_mem
    {T : StatedSurfaceTangle ((𝓡∂ 1).prod (𝓡 1)) (Icc (0 : ℝ) 1 × Circle)} {v w : Circle}
    {a b : ℝ} (hv : (((⊥ : Icc (0 : ℝ) 1), v), a) ∈ T.1.1)
    (hw : (((⊥ : Icc (0 : ℝ) 1), w), b) ∈ T.1.1) (hne : v ≠ w) :
    ¬ T.IsPositivelyOrdered ((Manifold.Orientation.icc 0 1).prod Surface.circleOrientation) :=
  fun h => lt_asymm (h _ hv _ hw (boundaryPrecedes_of_ne hne))
    (h _ hw _ hv (boundaryPrecedes_of_ne hne.symm))

variable {h₀ h₁ : ℝ}

/-- The vertical band over the arc `t ↦ (t (1 - t), exp (i t))` of the annulus stands in diagram
position: the arc is embedded, so its projection has no double point. -/
theorem isDiagramPosition_turnPath (hh : 1 < |h₀ - h₁|)
    (c : Fin 0 → ℝ × ℝ → (Icc (0 : ℝ) 1 × Circle) × ℝ) :
    IsDiagramPosition ((𝓡∂ 1).prod (𝓡 1))
      (((𝓡∂ 1).prod (𝓡 1)).boundary (Icc (0 : ℝ) 1 × Circle)) c
      (fun _ : Fin 1 => verticalBand turnPath (fun t => h₀ + (h₁ - h₀) * t) (1 / 2)) := by
  refine isDiagramPosition_verticalArcs (γ := fun _ => turnPath)
    (η := fun _ t => h₀ + (h₁ - h₀) * t) (r := fun _ => 1 / 2) c (isTangleParam_turnPath hh c)
    ?_ ?_ ?_
  · intro j t ht
    exact mfderivWithin_turnPath_ne_zero ht
  · refine finite_empty.subset ?_
    rintro z ⟨j, j', t, ht, t', ht', hne, hz, hz'⟩
    exact hne (Prod.ext (Subsingleton.elim _ _) (injOn_turnPath ht ht' (hz.trans hz'.symm)))
  · intro j j' t ht t' ht' hne heq
    exact absurd (Prod.ext (Subsingleton.elim _ _) (injOn_turnPath ht ht' heq)) hne

variable {L : Type*}

/-- The stated tangle over the arc of the annulus with both ends on the circle `{0} × Circle`
stands in diagram position. -/
theorem isInDiagramPosition_turnTangle (hh : 1 < |h₀ - h₁|) (ε₀ ε₁ : L) :
    (turnTangle h₀ h₁ hh ε₀ ε₁).IsInDiagramPosition :=
  ⟨0, 1, _, _, _, isDiagramPosition_turnPath hh _, rfl⟩

/-- A stated tangle of the annulus whose points are the images of the points of the tangle over
the arc under a map `(z, h) ↦ (z, f (z, h))`, which moves every point along its vertical line, is
not positively ordered: it has points over the two ends `(0, 1)` and `(0, exp i)` of the arc. -/
theorem not_isPositivelyOrdered_of_image_turnTangle (hh : 1 < |h₀ - h₁|) (ε₀ ε₁ : ℤˣ)
    {T : StatedSurfaceTangle ((𝓡∂ 1).prod (𝓡 1)) (Icc (0 : ℝ) 1 × Circle)}
    {f : (Icc (0 : ℝ) 1 × Circle) × ℝ → ℝ}
    (hT : T.1.1 = (fun p : (Icc (0 : ℝ) 1 × Circle) × ℝ => (p.1, f p)) ''
      (turnTangle h₀ h₁ hh ε₀ ε₁).1.1) :
    ¬ T.IsPositivelyOrdered ((Manifold.Orientation.icc 0 1).prod Surface.circleOrientation) :=
  not_isPositivelyOrdered_of_mem (T := T)
    (hT ▸ mem_image_of_mem _ (left_mem_turnTangle hh ε₀ ε₁))
    (hT ▸ mem_image_of_mem _ (right_mem_turnTangle hh ε₀ ε₁)) one_ne_exp_one

end Skein.AnnulusArc
