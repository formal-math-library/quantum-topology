/-
Embedded rectangles over the plane, in coordinates.
-/
import Canon.Skein.BoundaryTangle
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Planar bands

A band with two ends in the thickening `K × ℝ` of a region `K` of the plane is given by a map `g`
of the rectangle `[0, 1] × [-1, 1]` to the plane and a height function `z`.  This file states, in
these coordinates, what makes the pair a band with vertical ends, and what makes a family of
such pairs a deformation; the isotopies of arcs of the disc are built from formulas in the
plane and checked against these two predicates.

## Main definitions

* `Skein.DiscArc.IsPlanarBand K P Q g z`: the pair `(g, z)` is an embedded rectangle of
  `K × ℝ` that leaves `K` exactly along its two ends, which are vertical segments over the points
  `P` and `Q`, run through upwards.
* `Skein.DiscArc.IsPlanarPath K P Q ord G Z`: a smooth family of such rectangles over the
  parameters of `[0, 1]`; if `ord` holds, the heights of the two ends stay different.
-/

open scoped ContDiff
open Set

noncomputable section

namespace Skein.DiscArc

/-- The pair `(g, z)` of a map to the plane and a height function is a *planar band* of the
region `K`, from the point `P` to the point `Q`: on the rectangle `[0, 1] × [-1, 1]` the
two maps are smooth, the map `(g, z)` is injective with injective differential, the points with
`0 < t < 1` go into `K`, and the two ends `t = 0` and `t = 1` are vertical segments over `P` and
over `Q`, run through upwards. -/
structure IsPlanarBand (K : Set (EuclideanSpace ℝ (Fin 2))) (P Q : EuclideanSpace ℝ (Fin 2))
    (g : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) (z : ℝ × ℝ → ℝ) : Prop where
  contDiffOn_fst : ContDiffOn ℝ ∞ g bandRect
  contDiffOn_snd : ContDiffOn ℝ ∞ z bandRect
  injOn : ∀ p ∈ bandRect, ∀ q ∈ bandRect, g p = g q → z p = z q → p = q
  immersion : ∀ p ∈ bandRect, ∀ v : ℝ × ℝ, fderivWithin ℝ g bandRect p v = 0 →
    fderivWithin ℝ z bandRect p v = 0 → v = 0
  mem : ∀ p ∈ bandRect, 0 < p.1 → p.1 < 1 → g p ∈ K
  start : ∀ s ∈ Icc (-1 : ℝ) 1, g (0, s) = P
  finish : ∀ s ∈ Icc (-1 : ℝ) 1, g (1, s) = Q
  strictMonoOn_start : StrictMonoOn (fun s => z (0, s)) (Icc (-1) 1)
  strictMonoOn_finish : StrictMonoOn (fun s => z (1, s)) (Icc (-1) 1)

/-- The maps `G u` and `Z u` form a *planar path* of bands of `K` from `P` to `Q`: they depend
smoothly on the parameter `u ∈ [0, 1]` jointly with the variables of the rectangle, each pair
`(G u, Z u)` is a planar band and, when `ord` holds, no height of the first end is a height of
the second end. -/
structure IsPlanarPath (K : Set (EuclideanSpace ℝ (Fin 2))) (P Q : EuclideanSpace ℝ (Fin 2))
    (ord : Prop) (G : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) (Z : ℝ → ℝ × ℝ → ℝ) : Prop where
  contDiffOn_fst : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => G q.1 q.2) (Icc 0 1 ×ˢ bandRect)
  contDiffOn_snd : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => Z q.1 q.2) (Icc 0 1 ×ˢ bandRect)
  band : ∀ u ∈ Icc (0 : ℝ) 1, IsPlanarBand K P Q (G u) (Z u)
  ends : ord → ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ s' ∈ Icc (-1 : ℝ) 1,
    Z u (0, s) ≠ Z u (1, s')

end Skein.DiscArc
