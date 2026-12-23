import Canon.Manifold3.PointedHeegaardDiagram
import Canon.Lemmas.Manifold3.PointedHeegaardDiagram
import Canon.Lemmas.Manifold3.PointedDiagramCongr
import Canon.Lemmas.Manifold3.PointedClifford
import Canon.Lemmas.Manifold3.PointedSphere
import Canon.Lemmas.Manifold3.PointedEquator
import Canon.Lemmas.Manifold3.EquatorDiagram
import Canon.Lemmas.Manifold3.PointedSphereCircle
import Canon.Lemmas.Manifold3.SphereHandleslide
import Canon.Lemmas.Manifold3.PlaneHexagon
import Canon.HeegaardFloer.Hat.Sanity
import Canon.Lemmas.Manifold3.AttachingCircles
import Canon.Lemmas.Manifold3.InessentialCircle
import Canon.Lemmas.Manifold3.Heegaard

/-!
# Tests for pointed Heegaard diagrams, polygons, nice diagrams and admissible diagrams

* One basepoint: a pointed Heegaard diagram with one basepoint is a Heegaard diagram whose
  lower and upper circles cross transversally, with a point of the surface off the circles; in
  genus zero it is a splitting into two balls with a point on the splitting sphere.
* The 3-sphere: the two hemispheres with a point on the equator, the standard diagram of genus
  one on the Clifford torus with a basepoint off the two circles, and a diagram of genus zero
  with two basepoints: two great circles of the equator two-sphere, each of which cuts it into
  two half spheres with one basepoint each. The diagram with two basepoints is nice and
  admissible.
* Not pointed Heegaard diagrams: a basepoint on a circle, the lower circles taken again as upper
  circles, two parallel circles on the Clifford torus, a small circle that cuts the Clifford
  torus into two pieces, no basepoint at all.
* Two basepoints never lie in one piece of the surface cut along the lower circles, so with two
  basepoints or more the lower circles separate the surface.
* Two circles in each family: on the 3-sphere with three basepoints, two disjoint lower circles
  and two disjoint upper circles form a pointed Heegaard diagram; two circles that touch are
  neither the lower nor the upper circles of one.
* Only the images of the circles are used: simple closed curves with the same images form a
  pointed Heegaard diagram again.
* Polygons: the complement of the two circles of the standard diagram of genus one is a square
  and not a bigon; the plane without circles is a polygon without corners; a polygon is never
  compact, and without crossings it has no corner; the number of corners does not depend on the
  crossing charts used to count them.
* Nice diagrams: the standard diagram of genus one is nice; a connected surface without circles
  is nice as soon as it holds a basepoint, and a compact one is not nice without basepoints; in
  a nice diagram whose lower circles miss the upper circles every region holds a basepoint.
* Admissible diagrams: the standard diagram of genus one is admissible with a basepoint and not
  admissible without basepoints; in an admissible diagram every piece of the surface cut along
  the lower circles alone, or along the upper circles alone, holds a basepoint; a sum of such
  pieces with integer multiplicities, zero at the basepoints and without negative values, is
  zero; more basepoints keep a diagram nice and admissible.
* Two great circles on the two-sphere, which cross twice: the four regions are bigons, the
  diagram is nice, it is admissible with basepoints in two opposite regions and not admissible
  with all basepoints on one side of a circle.
* The product of the two-sphere and the circle: two equators that do not meet and a basepoint
  form a pointed Heegaard diagram that is neither nice nor admissible: one of the two annuli
  holds no basepoint.
* A hexagon in the plane, with its sides alternately on three lower and three upper segments:
  it is a polygon with six corners, and the diagram is not nice unless the hexagon holds a
  basepoint.
* Embeddings of the ambient space carry polygons, nice diagrams and admissible diagrams to
  polygons, nice diagrams and admissible diagrams.
* Cell codes: on the standard diagram of genus one and on the two great circles, the diagram is
  nice or admissible exactly when its code is.
-/

namespace Manifold3

open Set Topology Metric
open scoped RealInnerProductSpace

/-! ### Pointed Heegaard diagrams -/

section General

variable {M : Type*} [TopologicalSpace M] [T2Space M] {g k : ℕ} {H₁ H₂ : Set M}

/-- Link (one basepoint). A pointed Heegaard diagram with one basepoint is the same as a
Heegaard diagram whose lower and upper circles cross transversally at every common point,
together with a point of the Heegaard surface off all circles. -/
theorem isPointedHeegaardDiagram_one_iff_isHeegaardDiagram {α β : Fin g → Circle → M}
    {w : Fin 1 → M} :
    IsPointedHeegaardDiagram g 1 H₁ H₂ α β w ↔
      IsHeegaardDiagram g H₁ H₂ α β ∧
        (∀ p ∈ circleSet α ∩ circleSet β,
          ∃ c, IsCrossingChart (H₁ ∩ H₂) (circleSet α) (circleSet β) p c) ∧
        w 0 ∈ (H₁ ∩ H₂) \ (circleSet α ∪ circleSet β) :=
  isPointedHeegaardDiagram_one_iff

/-- Link (genus zero, one basepoint). Without circles, a pointed Heegaard diagram with one
basepoint is a Heegaard splitting of genus zero with a point on the splitting sphere. -/
theorem isPointedHeegaardDiagram_zero_one_iff {α β : Fin 0 → Circle → M} {w : Fin 1 → M} :
    IsPointedHeegaardDiagram 0 1 H₁ H₂ α β w ↔ IsHeegaardSplitting 0 H₁ H₂ ∧ w 0 ∈ H₁ ∩ H₂ := by
  constructor
  · intro h
    obtain ⟨hD, -, hw⟩ := isPointedHeegaardDiagram_one_iff.1 h
    exact ⟨hD.isHeegaardSplitting, hw.1⟩
  · rintro ⟨hs, hw⟩
    refine isPointedHeegaardDiagram_one_iff.2 ⟨isHeegaardDiagram_zero_iff.2 hs, fun p hp => ?_,
      hw, ?_⟩
    · rw [circleSet_of_isEmpty] at hp
      exact absurd hp.1 (notMem_empty p)
    · rw [circleSet_of_isEmpty, circleSet_of_isEmpty]
      simp

/-- Failing example. A family with a basepoint on a lower circle is not a pointed Heegaard
diagram. -/
theorem not_isPointedHeegaardDiagram_of_basepoint_mem_lower
    {α β : Fin (g + k - 1) → Circle → M} {w : Fin k → M} (i : Fin k) (j : Fin (g + k - 1))
    (u : Circle) (hw : w i = α j u) : ¬ IsPointedHeegaardDiagram g k H₁ H₂ α β w :=
  fun h => (h.basepoint_mem i).2 (Or.inl (mem_circleSet.2 ⟨j, u, hw.symm⟩))

/-- Failing example. The lower circles taken again as upper circles never form a pointed
Heegaard diagram, as soon as there is a circle: a circle does not cross itself transversally. -/
theorem not_isPointedHeegaardDiagram_same_circles {α : Fin (g + k - 1) → Circle → M}
    {w : Fin k → M} (hn : 0 < g + k - 1) : ¬ IsPointedHeegaardDiagram g k H₁ H₂ α α w :=
  not_isPointedHeegaardDiagram_self hn

/-- Failing example. Without basepoints nothing is a pointed Heegaard diagram. -/
theorem not_isPointedHeegaardDiagram_no_basepoint {α β : Fin (g + 0 - 1) → Circle → M}
    {w : Fin 0 → M} : ¬ IsPointedHeegaardDiagram g 0 H₁ H₂ α β w :=
  not_isPointedHeegaardDiagram_zero

variable {α β : Fin (g + k - 1) → Circle → M} {w : Fin k → M}

/-- Property. Two different basepoints of a pointed Heegaard diagram lie in different pieces of
the Heegaard surface cut along the lower circles. -/
theorem IsPointedHeegaardDiagram.basepoint_notMem_lower_component
    (h : IsPointedHeegaardDiagram g k H₁ H₂ α β w) {i j : Fin k} (hij : i ≠ j) :
    w j ∉ connectedComponentIn ((H₁ ∩ H₂) \ circleSet α) (w i) := by
  have hi : w i ∈ (H₁ ∩ H₂) \ circleSet α :=
    ⟨(h.basepoint_mem i).1, fun hA => (h.basepoint_mem i).2 (Or.inl hA)⟩
  exact fun hj => hij (h.eq_of_mem_lower_component hi (mem_connectedComponentIn hi) hj)

/-- Property. Two different basepoints of a pointed Heegaard diagram lie in different pieces of
the Heegaard surface cut along the upper circles. -/
theorem IsPointedHeegaardDiagram.basepoint_notMem_upper_component
    (h : IsPointedHeegaardDiagram g k H₁ H₂ α β w) {i j : Fin k} (hij : i ≠ j) :
    w j ∉ connectedComponentIn ((H₁ ∩ H₂) \ circleSet β) (w i) := by
  have hi : w i ∈ (H₁ ∩ H₂) \ circleSet β :=
    ⟨(h.basepoint_mem i).1, fun hB => (h.basepoint_mem i).2 (Or.inr hB)⟩
  exact fun hj => hij ((h.upper_component _ hi).unique (mem_connectedComponentIn hi) hj)

/-- Property. With two basepoints or more the lower circles of a pointed Heegaard diagram
separate the Heegaard surface; with one basepoint they do not. -/
theorem IsPointedHeegaardDiagram.not_isPreconnected_diff_lower
    (h : IsPointedHeegaardDiagram g k H₁ H₂ α β w) (hk : 2 ≤ k) :
    ¬ IsPreconnected ((H₁ ∩ H₂) \ circleSet α) :=
  h.not_isPreconnected_lower hk

/-- Property. A space with a pointed Heegaard diagram is compact. -/
theorem IsPointedHeegaardDiagram.compactSpace (h : IsPointedHeegaardDiagram g k H₁ H₂ α β w) :
    CompactSpace M :=
  h.isHeegaardSplitting.compactSpace

/-- Property. A space with a pointed Heegaard diagram is connected. -/
theorem IsPointedHeegaardDiagram.connectedSpace
    (h : IsPointedHeegaardDiagram g k H₁ H₂ α β w) : ConnectedSpace M :=
  h.isHeegaardSplitting.connectedSpace

/-- Property. The notion uses the circles through their images only: families of simple closed
curves with the same images as the circles of a pointed Heegaard diagram form a pointed Heegaard
diagram with the same basepoints. -/
theorem IsPointedHeegaardDiagram.of_range_eq {α' β' : Fin (g + k - 1) → Circle → M}
    (h : IsPointedHeegaardDiagram g k H₁ H₂ α β w) (hα : ∀ i, IsEmbedding (α' i))
    (hβ : ∀ i, IsEmbedding (β' i)) (eα : ∀ i, range (α' i) = range (α i))
    (eβ : ∀ i, range (β' i) = range (β i)) : IsPointedHeegaardDiagram g k H₁ H₂ α' β' w :=
  h.congr hα hβ eα eβ

end General

/-- Example (the 3-sphere, genus zero, one basepoint). The two closed hemispheres of the
3-sphere, no circles, and a point of the equator sphere form a pointed Heegaard diagram. -/
theorem isPointedHeegaardDiagram_hemispheres
    (α β : Fin 0 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (w : Fin 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hw : ⟪(w 0 : EuclideanSpace ℝ (Fin 4)), EuclideanSpace.single 0 1⟫ = 0) :
    IsPointedHeegaardDiagram 0 1
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        0 ≤ ⟪(x : EuclideanSpace ℝ (Fin 4)), EuclideanSpace.single 0 1⟫}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        ⟪(x : EuclideanSpace ℝ (Fin 4)), EuclideanSpace.single 0 1⟫ ≤ 0} α β w :=
  isPointedHeegaardDiagram_zero_one_iff.2
    ⟨isHeegaardSplitting_hemispheres (E := EuclideanSpace ℝ (Fin 4)) (by simp)
      (EuclideanSpace.single 0 1) (by simp), hw.ge, hw.le⟩

/-- Example (the 3-sphere, genus zero, two basepoints). The hyperplane `x 3 = 0` cuts the unit
sphere of `EuclideanSpace ℝ (Fin 4)` into two closed hemispheres, which meet in the equator
two-sphere. The great circle `u ↦ (Re u, 0, Im u, 0)` as the one lower circle, the great circle
`u ↦ (0, Re u, Im u, 0)` as the one upper circle, and two basepoints on the equator two-sphere,
one with `0 < x 0`, `0 < x 1` and one with `x 0 < 0`, `x 1 < 0`, form a pointed Heegaard diagram
of genus zero with two basepoints: each circle bounds a disc in each hemisphere and cuts the
equator two-sphere into two half spheres, and each half sphere holds exactly one basepoint. -/
theorem isPointedHeegaardDiagram_equator_two
    {α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {w : Fin 2 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hα : ∀ i u, (α i u : EuclideanSpace ℝ (Fin 4)) = !₂[(u : ℂ).re, 0, (u : ℂ).im, 0])
    (hβ : ∀ j u, (β j u : EuclideanSpace ℝ (Fin 4)) = !₂[0, (u : ℂ).re, (u : ℂ).im, 0])
    (hw0 : (w 0 : EuclideanSpace ℝ (Fin 4)) 3 = 0 ∧
      0 < (w 0 : EuclideanSpace ℝ (Fin 4)) 0 ∧ 0 < (w 0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hw1 : (w 1 : EuclideanSpace ℝ (Fin 4)) 3 = 0 ∧
      (w 1 : EuclideanSpace ℝ (Fin 4)) 0 < 0 ∧ (w 1 : EuclideanSpace ℝ (Fin 4)) 1 < 0) :
    IsPointedHeegaardDiagram 0 2
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        0 ≤ ⟪(x : EuclideanSpace ℝ (Fin 4)), EuclideanSpace.single 3 1⟫}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        ⟪(x : EuclideanSpace ℝ (Fin 4)), EuclideanSpace.single 3 1⟫ ≤ 0} α β w :=
  isPointedHeegaardDiagram_greatCircles hα hβ hw0 hw1

/-- Example (existence, two basepoints). Such circles and basepoints exist: a pointed Heegaard
diagram of genus zero with two basepoints on the 3-sphere, with the basepoints
`(3 / 5, 4 / 5, 0, 0)` and `(-3 / 5, -4 / 5, 0, 0)`. -/
theorem exists_isPointedHeegaardDiagram_equator_two :
    ∃ (α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (w : Fin 2 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (∀ i u, (α i u : EuclideanSpace ℝ (Fin 4)) = !₂[(u : ℂ).re, 0, (u : ℂ).im, 0]) ∧
      (∀ j u, (β j u : EuclideanSpace ℝ (Fin 4)) = !₂[0, (u : ℂ).re, (u : ℂ).im, 0]) ∧
      (w 0 : EuclideanSpace ℝ (Fin 4)) = !₂[3 / 5, 4 / 5, 0, 0] ∧
      (w 1 : EuclideanSpace ℝ (Fin 4)) = !₂[-3 / 5, -4 / 5, 0, 0] ∧
      IsPointedHeegaardDiagram 0 2
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          0 ≤ ⟪(x : EuclideanSpace ℝ (Fin 4)), EuclideanSpace.single 3 1⟫}
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          ⟪(x : EuclideanSpace ℝ (Fin 4)), EuclideanSpace.single 3 1⟫ ≤ 0} α β w :=
  exists_isPointedHeegaardDiagram_greatCircles

/-- Example (two basepoints, nice). The two great circles cut the equator two-sphere into four
regions with two corners each, so this diagram is nice, whatever the basepoints are. -/
theorem isNiceDiagram_equator_two
    {α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hα : ∀ i u, (α i u : EuclideanSpace ℝ (Fin 4)) = !₂[(u : ℂ).re, 0, (u : ℂ).im, 0])
    (hβ : ∀ j u, (β j u : EuclideanSpace ℝ (Fin 4)) = !₂[0, (u : ℂ).re, (u : ℂ).im, 0])
    (b : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    IsNiceDiagram
      ({x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          0 ≤ ⟪(x : EuclideanSpace ℝ (Fin 4)), EuclideanSpace.single 3 1⟫} ∩
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          ⟪(x : EuclideanSpace ℝ (Fin 4)), EuclideanSpace.single 3 1⟫ ≤ 0}) α β b :=
  isNiceDiagram_greatCircles hα hβ b

/-- Example (two basepoints, admissible). With the two basepoints of the pointed diagram, which
lie in opposite regions, the diagram is admissible: a periodic domain vanishes on the regions
of the two basepoints, and its multiplicities on the other two regions add up to zero. -/
theorem isAdmissibleDiagram_equator_two
    {α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {w : Fin 2 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hα : ∀ i u, (α i u : EuclideanSpace ℝ (Fin 4)) = !₂[(u : ℂ).re, 0, (u : ℂ).im, 0])
    (hβ : ∀ j u, (β j u : EuclideanSpace ℝ (Fin 4)) = !₂[0, (u : ℂ).re, (u : ℂ).im, 0])
    (hw0 : (w 0 : EuclideanSpace ℝ (Fin 4)) 3 = 0 ∧
      0 < (w 0 : EuclideanSpace ℝ (Fin 4)) 0 ∧ 0 < (w 0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hw1 : (w 1 : EuclideanSpace ℝ (Fin 4)) 3 = 0 ∧
      (w 1 : EuclideanSpace ℝ (Fin 4)) 0 < 0 ∧ (w 1 : EuclideanSpace ℝ (Fin 4)) 1 < 0) :
    IsAdmissibleDiagram
      ({x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          0 ≤ ⟪(x : EuclideanSpace ℝ (Fin 4)), EuclideanSpace.single 3 1⟫} ∩
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          ⟪(x : EuclideanSpace ℝ (Fin 4)), EuclideanSpace.single 3 1⟫ ≤ 0}) α β (range w) :=
  isAdmissibleDiagram_greatCircles hα hβ hw0 hw1 (mem_range_self 0) (mem_range_self 1)

/-- Example (two basepoints: pointed, nice and admissible at once). The 3-sphere has a pointed
Heegaard diagram of genus zero with two basepoints that is nice and admissible with respect to
its basepoints. -/
theorem exists_isPointedHeegaardDiagram_two_and_isNiceDiagram_and_isAdmissibleDiagram :
    ∃ (H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (w : Fin 2 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsPointedHeegaardDiagram 0 2 H₁ H₂ α β w ∧ IsNiceDiagram (H₁ ∩ H₂) α β (range w) ∧
        IsAdmissibleDiagram (H₁ ∩ H₂) α β (range w) :=
  exists_isPointedHeegaardDiagram_isNiceDiagram_isAdmissibleDiagram_greatCircles

section Clifford

variable {α β : Fin 1 → Circle → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}}

/-- Example (the 3-sphere, genus one, one basepoint). The Clifford torus cuts the unit sphere of
`ℂ × ℂ` into the solid tori `‖p.1‖ ≤ ‖p.2‖` (lower) and `‖p.2‖ ≤ ‖p.1‖` (upper). The lower
circle `u ↦ (u, 1) / √2`, the upper circle `u ↦ (1, u) / √2` and any point of the torus off the
two circles form a pointed Heegaard diagram of genus one with one basepoint. -/
theorem isPointedHeegaardDiagram_clifford_torus
    (hα : ∀ i u, (α i u : ℂ × ℂ) = ((u : ℂ) / √2, ((1 : Circle) : ℂ) / √2))
    (hβ : ∀ j u, (β j u : ℂ × ℂ) = (((1 : Circle) : ℂ) / √2, (u : ℂ) / √2))
    {w : Fin 1 → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}}
    (hw : w 0 ∈
      ({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}) \
        (circleSet α ∪ circleSet β)) :
    IsPointedHeegaardDiagram 1 1
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖}
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖} α β w :=
  isPointedHeegaardDiagram_clifford hα hβ hw

/-- Example (the curves and the basepoint exist). There are circles with these coordinates and
a basepoint, and they form a pointed Heegaard diagram of genus one of the 3-sphere. -/
theorem exists_isPointedHeegaardDiagram_clifford_torus :
    ∃ (α β : Fin 1 → Circle → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1})
      (w : Fin 1 → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}),
      (∀ i u, (α i u : ℂ × ℂ) = ((u : ℂ) / √2, ((1 : Circle) : ℂ) / √2)) ∧
      (∀ j u, (β j u : ℂ × ℂ) = (((1 : Circle) : ℂ) / √2, (u : ℂ) / √2)) ∧
      IsPointedHeegaardDiagram 1 1
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖}
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}
        α β w := by
  obtain ⟨α, hα⟩ := exists_clifford_circle 1
  obtain ⟨β, hβ⟩ := exists_clifford_circle_swap 1
  exact ⟨α, β, fun _ => _, hα, hβ, isPointedHeegaardDiagram_clifford hα hβ
    (cliffordPoint_mem_diff hα hβ (pi_add_two_arctan_mem 0) (pi_add_two_arctan_mem 0))⟩

/-- Example (pointed, nice and admissible at once). The 3-sphere has a pointed Heegaard diagram
that is nice and admissible with respect to its basepoints: the standard diagram of genus one
with one basepoint. -/
theorem exists_isPointedHeegaardDiagram_and_isNiceDiagram_and_isAdmissibleDiagram :
    ∃ (g k : ℕ) (H₁ H₂ : Set {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1})
      (α β : Fin (g + k - 1) → Circle → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1})
      (w : Fin k → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}),
      IsPointedHeegaardDiagram g k H₁ H₂ α β w ∧ IsNiceDiagram (H₁ ∩ H₂) α β (range w) ∧
        IsAdmissibleDiagram (H₁ ∩ H₂) α β (range w) := by
  obtain ⟨α, hα⟩ := exists_clifford_circle 1
  obtain ⟨β, hβ⟩ := exists_clifford_circle_swap 1
  have hw := cliffordPoint_mem_diff hα hβ (pi_add_two_arctan_mem 0) (pi_add_two_arctan_mem 0)
  exact ⟨1, 1, _, _, α, β, fun _ => _, isPointedHeegaardDiagram_clifford hα hβ hw,
    isNiceDiagram_clifford hα hβ _, isAdmissibleDiagram_clifford hα hβ hw (mem_range_self 0)⟩

/-- Failing example. On the Clifford torus, a second circle `u ↦ (u, b) / √2` parallel to the
lower circle is not an upper circle, whatever the basepoint: it bounds no disc in the upper
solid torus. -/
theorem not_isPointedHeegaardDiagram_clifford_torus_parallel (b : Circle)
    (hβ : ∀ j u, (β j u : ℂ × ℂ) = ((u : ℂ) / √2, (b : ℂ) / √2))
    {w : Fin 1 → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}} :
    ¬ IsPointedHeegaardDiagram 1 1
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖}
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖} α β w :=
  fun h => not_isHeegaardDiagram_clifford_meridians b hβ h.isHeegaardDiagram

/-- Failing example (a lower circle that cuts the surface). On the Clifford torus the level set
`re p.1 + re p.2 = 1 / √2` is a small circle around the point `(1, 1) / √2`. A curve that runs
exactly over it is not the lower circle of a pointed Heegaard diagram with one basepoint,
whatever the upper circle and the basepoint: it cuts the torus into two pieces, and one of them
holds no basepoint. -/
theorem not_isPointedHeegaardDiagram_clifford_torus_inessential
    (hα : ∀ i, range (α i) = {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} |
      ‖(p : ℂ × ℂ).1‖ = ‖(p : ℂ × ℂ).2‖ ∧ (p : ℂ × ℂ).1.re + (p : ℂ × ℂ).2.re = 1 / √2})
    {w : Fin 1 → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}} :
    ¬ IsPointedHeegaardDiagram 1 1
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖}
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖} α β w :=
  fun h => not_isConnected_cliffordTorus_diff hα h.isHeegaardDiagram.lower_connected

/-- Failing example (an upper circle that cuts the surface). The same small circle is not the
upper circle of a pointed Heegaard diagram with one basepoint either. -/
theorem not_isPointedHeegaardDiagram_clifford_torus_inessential_upper
    (hβ : ∀ j, range (β j) = {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} |
      ‖(p : ℂ × ℂ).1‖ = ‖(p : ℂ × ℂ).2‖ ∧ (p : ℂ × ℂ).1.re + (p : ℂ × ℂ).2.re = 1 / √2})
    {w : Fin 1 → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}} :
    ¬ IsPointedHeegaardDiagram 1 1
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖}
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖} α β w :=
  fun h => not_isConnected_cliffordTorus_diff hβ h.isHeegaardDiagram.upper_connected

/-! ### Polygons -/

/-- Example (a square). The complement of the two circles of the standard diagram of genus one
in the Clifford torus is a polygon with `n` corners exactly for `n = 4`: it is an open disc, and
all four quarters at the one crossing point lie in it. -/
theorem isPolygonRegion_clifford_torus_iff
    (hα : ∀ i u, (α i u : ℂ × ℂ) = ((u : ℂ) / √2, ((1 : Circle) : ℂ) / √2))
    (hβ : ∀ j u, (β j u : ℂ × ℂ) = (((1 : Circle) : ℂ) / √2, (u : ℂ) / √2)) {n : ℕ} :
    IsPolygonRegion
      ({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖})
      (circleSet α) (circleSet β) n
      (({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}) \
        (circleSet α ∪ circleSet β)) ↔ n = 4 :=
  isPolygonRegion_clifford_iff hα hβ

/-- Failing example. The complement of the two circles of the standard diagram of genus one is
not a bigon. -/
theorem not_isPolygonRegion_clifford_torus_two
    (hα : ∀ i u, (α i u : ℂ × ℂ) = ((u : ℂ) / √2, ((1 : Circle) : ℂ) / √2))
    (hβ : ∀ j u, (β j u : ℂ × ℂ) = (((1 : Circle) : ℂ) / √2, (u : ℂ) / √2)) :
    ¬ IsPolygonRegion
      ({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖})
      (circleSet α) (circleSet β) 2
      (({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}) \
        (circleSet α ∪ circleSet β)) := by
  intro h
  have h4 := (isPolygonRegion_clifford_iff hα hβ).1 h
  norm_num at h4

end Clifford

section Polygon

variable {M : Type*} [TopologicalSpace M] {S A B R : Set M} {n : ℕ}

/-- Example (no corners). The plane without any circles is a polygon without corners. -/
theorem isPolygonRegion_zero_plane : IsPolygonRegion (univ : Set ℂ) ∅ ∅ 0 univ :=
  isPolygonRegion_zero_univ_complex

/-- Failing example. A compact set is not a polygon: a polygon is an open disc. -/
theorem not_isPolygonRegion_of_isCompact (hR : IsCompact R) : ¬ IsPolygonRegion S A B n R :=
  fun h => h.not_isCompact hR

/-- Property. A polygon is a connected subset of the surface that meets neither set. -/
theorem IsPolygonRegion.isConnected_and_subset (h : IsPolygonRegion S A B n R) :
    IsConnected R ∧ R ⊆ S \ (A ∪ B) :=
  ⟨h.isConnected, h.subset⟩

/-- Property. Where the two sets do not meet there is no crossing, so a polygon has no
corner. -/
theorem IsPolygonRegion.eq_zero_of_disjoint (h : IsPolygonRegion S A B n R)
    (hAB : Disjoint A B) : n = 0 :=
  h.eq_zero_of_inter_eq_empty hAB.inter_eq

/-- Property (the choice of crossing charts is harmless). A region is a polygon with `n` corners
exactly when it is an open disc, every crossing has a crossing chart, and every family of
crossing charts, one at each crossing, counts `n` quarter discs in the region. -/
theorem isPolygonRegion_iff_forall_charts :
    IsPolygonRegion S A B n R ↔
      (∃ y ∈ S \ (A ∪ B), R = connectedComponentIn (S \ (A ∪ B)) y) ∧
        Nonempty (R ≃ₜ ball (0 : ℂ) 1) ∧
        (∀ p ∈ A ∩ B, ∃ c, IsCrossingChart S A B p c) ∧
        ∀ c : (A ∩ B : Set M) → OpenPartialHomeomorph S ℂ,
          (∀ p : (A ∩ B : Set M), IsCrossingChart S A B p (c p)) →
            {d : (A ∩ B : Set M) × ZMod 4 | HeegaardFloer.cornerSet (c d.1) d.2 ⊆ R}.encard = n :=
  isPolygonRegion_iff_forall

/-- Property. The number of corners of a polygon is determined by the region: a bigon is not a
square. -/
theorem IsPolygonRegion.corners_unique {m : ℕ} (h : IsPolygonRegion S A B n R)
    (h' : IsPolygonRegion S A B m R) : n = m :=
  h.corners_eq h'

/-- Property (embeddings). An embedding of the ambient space carries a polygon with `n` corners
to a polygon with `n` corners of the image surface with the image sets: polygons depend on the
surface and the two sets on it alone. -/
theorem IsPolygonRegion.image_of_isEmbedding {N : Type*} [TopologicalSpace N] {f : M → N}
    (hf : IsEmbedding f) (h : IsPolygonRegion S A B n R) :
    IsPolygonRegion (f '' S) (f '' A) (f '' B) n (f '' R) :=
  h.image hf

end Polygon

/-! ### Nice diagrams -/

section Nice

variable {α β : Fin 1 → Circle → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}}

/-- Example (genus one). The standard diagram of genus one of the 3-sphere is nice, for every
set of basepoints: its one region is a square. -/
theorem isNiceDiagram_clifford_torus
    (hα : ∀ i u, (α i u : ℂ × ℂ) = ((u : ℂ) / √2, ((1 : Circle) : ℂ) / √2))
    (hβ : ∀ j u, (β j u : ℂ × ℂ) = (((1 : Circle) : ℂ) / √2, (u : ℂ) / √2))
    (b : Set {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) :
    IsNiceDiagram
      ({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖})
      α β b :=
  isNiceDiagram_clifford hα hβ b

end Nice

section NiceGeneral

variable {M : Type*} [TopologicalSpace M] {S b b' : Set M}

/-- Example (no circles). A connected surface without circles, with a basepoint on it, is a
nice diagram: its one region holds the basepoint. -/
theorem isNiceDiagram_of_isPreconnected_of_mem {α β : Fin 0 → Circle → M}
    (hS : IsPreconnected S) {w : M} (hw : w ∈ S) : IsNiceDiagram S α β {w} :=
  isNiceDiagram_of_isPreconnected hS hw rfl

/-- Failing example. A compact surface with a point, without circles and without basepoints, is
not a nice diagram: its regions are compact, so they are not polygons. -/
theorem not_isNiceDiagram_of_isCompact {α β : Fin 0 → Circle → M} (hS : IsCompact S)
    (hne : S.Nonempty) : ¬ IsNiceDiagram S α β ∅ :=
  not_isNiceDiagram_empty_of_isCompact hS hne

variable {n : ℕ} {α β : Fin n → Circle → M}

/-- Property. In a nice diagram whose lower circles do not meet the upper circles, every region
holds a basepoint: a region without basepoint would be a bigon or a square, and there are no
corners. -/
theorem IsNiceDiagram.not_disjoint_region_of_disjoint (h : IsNiceDiagram S α β b)
    (hAB : Disjoint (circleSet α) (circleSet β)) {y : M}
    (hy : y ∈ S \ (circleSet α ∪ circleSet β)) :
    ¬ Disjoint (connectedComponentIn (S \ (circleSet α ∪ circleSet β)) y) b :=
  h.not_disjoint_of_inter_eq_empty hAB.inter_eq hy

/-- Property. A nice diagram stays nice when basepoints are added. -/
theorem IsNiceDiagram.mono_basepoints (h : IsNiceDiagram S α β b) (hb : b ⊆ b') :
    IsNiceDiagram S α β b' :=
  h.mono hb

/-- Failing example (general; a hexagon). A diagram with a region that holds no basepoint and is
a polygon with `m` corners, where `m` is neither two nor four (a hexagon, say), is not nice. -/
theorem not_isNiceDiagram_of_isPolygonRegion {m : ℕ} {R : Set M}
    (hR : IsPolygonRegion S (circleSet α) (circleSet β) m R) (hd : Disjoint R b)
    (h2 : m ≠ 2) (h4 : m ≠ 4) : ¬ IsNiceDiagram S α β b :=
  fun h => (h.eq_two_or_eq_four hR hd).elim h2 h4

/-- Property. In a nice diagram, a region without basepoints is not compact. -/
theorem IsNiceDiagram.not_isCompact_region (h : IsNiceDiagram S α β b) {y : M}
    (hy : y ∈ S \ (circleSet α ∪ circleSet β))
    (hd : Disjoint (connectedComponentIn (S \ (circleSet α ∪ circleSet β)) y) b) :
    ¬ IsCompact (connectedComponentIn (S \ (circleSet α ∪ circleSet β)) y) :=
  h.not_isCompact hy hd

/-- Property (embeddings). An embedding of the ambient space carries a nice diagram to a nice
diagram: the image surface with the image circles and the image basepoints. -/
theorem IsNiceDiagram.image_of_isEmbedding {N : Type*} [TopologicalSpace N] {f : M → N}
    (hf : IsEmbedding f) (h : IsNiceDiagram S α β b) :
    IsNiceDiagram (f '' S) (fun i => f ∘ α i) (fun i => f ∘ β i) (f '' b) :=
  h.image hf

end NiceGeneral

/-! ### Admissible diagrams -/

section Admissible

variable {α β : Fin 1 → Circle → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}}

/-- Example (genus one). The standard diagram of genus one of the 3-sphere, with one basepoint
on the torus off the two circles, is admissible. -/
theorem isAdmissibleDiagram_clifford_torus
    (hα : ∀ i u, (α i u : ℂ × ℂ) = ((u : ℂ) / √2, ((1 : Circle) : ℂ) / √2))
    (hβ : ∀ j u, (β j u : ℂ × ℂ) = (((1 : Circle) : ℂ) / √2, (u : ℂ) / √2))
    {w : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}}
    (hw : w ∈
      ({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}) \
        (circleSet α ∪ circleSet β)) :
    IsAdmissibleDiagram
      ({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖})
      α β {w} :=
  isAdmissibleDiagram_clifford hα hβ hw rfl

/-- Failing example. Without basepoints the standard diagram of genus one of the 3-sphere is
not admissible: the whole torus, every region taken once, is a periodic domain. -/
theorem not_isAdmissibleDiagram_clifford_torus_empty
    (hα : ∀ i u, (α i u : ℂ × ℂ) = ((u : ℂ) / √2, ((1 : Circle) : ℂ) / √2))
    (hβ : ∀ j u, (β j u : ℂ × ℂ) = (((1 : Circle) : ℂ) / √2, (u : ℂ) / √2)) :
    ¬ IsAdmissibleDiagram
      ({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖})
      α β ∅ :=
  not_isAdmissibleDiagram_clifford_empty hα hβ

end Admissible

section AdmissibleGeneral

variable {M : Type*} [TopologicalSpace M] {S b b' : Set M}

/-- Example (no circles). A connected surface without circles, with a basepoint on it, is an
admissible diagram. -/
theorem isAdmissibleDiagram_of_isPreconnected_of_mem {α β : Fin 0 → Circle → M}
    (hS : IsPreconnected S) {w : M} (hw : w ∈ S) : IsAdmissibleDiagram S α β {w} :=
  isAdmissibleDiagram_of_isPreconnected hS hw rfl

variable {n : ℕ} {α β : Fin n → Circle → M}

/-- The source's form of the condition. A diagram is admissible exactly when every periodic
domain that avoids the basepoints and is not zero has a positive and a negative multiplicity. -/
theorem isAdmissibleDiagram_iff_forall_isPeriodicDomain_exists_pos_and_neg :
    IsAdmissibleDiagram S α β b ↔
      ∀ φ : M → ℤ, IsPeriodicDomain S (circleSet α) (circleSet β) b φ →
        (∃ y ∈ S \ (circleSet α ∪ circleSet β), φ y ≠ 0) →
          (∃ y ∈ S \ (circleSet α ∪ circleSet β), 0 < φ y) ∧
            ∃ y ∈ S \ (circleSet α ∪ circleSet β), φ y < 0 :=
  isAdmissibleDiagram_iff_exists_pos_and_neg

/-- Failing example. Without basepoints, a diagram with a point of the surface off the circles
is not admissible: the whole surface, every region taken once, is a periodic domain. -/
theorem not_isAdmissibleDiagram_empty_of_mem {y : M}
    (hy : y ∈ S \ (circleSet α ∪ circleSet β)) : ¬ IsAdmissibleDiagram S α β ∅ :=
  not_isAdmissibleDiagram_empty hy

/-- Property, and the source of failing examples such as two parallel circles with a basepoint
on one side only. In an admissible diagram, every piece of the surface cut along the upper
circles alone that has a point off the lower circles holds a basepoint: otherwise the piece,
taken once, is a periodic domain without negative multiplicity. -/
theorem IsAdmissibleDiagram.not_disjoint_upper_piece (h : IsAdmissibleDiagram S α β b)
    {y : M} (hy : y ∈ S \ (circleSet α ∪ circleSet β)) :
    ¬ Disjoint (connectedComponentIn (S \ circleSet β) y) b :=
  h.not_disjoint_upper_component hy

/-- Property. In an admissible diagram, every piece of the surface cut along the lower circles
alone that has a point off the upper circles holds a basepoint. -/
theorem IsAdmissibleDiagram.not_disjoint_lower_piece (h : IsAdmissibleDiagram S α β b)
    {y : M} (hy : y ∈ S \ (circleSet α ∪ circleSet β)) :
    ¬ Disjoint (connectedComponentIn (S \ circleSet α) y) b :=
  h.not_disjoint_lower_component hy

/-- Property. In an admissible diagram whose lower circles do not meet the upper circles, every
region holds a basepoint: a region without basepoint, taken once, is a periodic domain without
negative multiplicity. -/
theorem IsAdmissibleDiagram.not_disjoint_region_of_disjoint (h : IsAdmissibleDiagram S α β b)
    (hAB : Disjoint (circleSet α) (circleSet β)) {y : M}
    (hy : y ∈ S \ (circleSet α ∪ circleSet β)) :
    ¬ Disjoint (connectedComponentIn (S \ (circleSet α ∪ circleSet β)) y) b :=
  h.not_disjoint_of_inter_eq_empty hAB.inter_eq hy

/-- Property. An admissible diagram stays admissible when basepoints are added. -/
theorem IsAdmissibleDiagram.mono_basepoints (h : IsAdmissibleDiagram S α β b) (hb : b ⊆ b') :
    IsAdmissibleDiagram S α β b' :=
  h.mono hb

/-- Property. A diagram all of whose regions hold a basepoint is admissible. -/
theorem isAdmissibleDiagram_of_forall_region_not_disjoint
    (h : ∀ y ∈ S \ (circleSet α ∪ circleSet β),
      ¬ Disjoint (connectedComponentIn (S \ (circleSet α ∪ circleSet β)) y) b) :
    IsAdmissibleDiagram S α β b :=
  isAdmissibleDiagram_of_forall_not_disjoint h

/-- Property (periodic domains). In an admissible diagram, a function without negative values
that is constant on every piece of the surface cut along the upper circles alone, and zero at
the basepoints, is zero off the circles. Such a function is a periodic domain: its boundary
consists of whole upper circles, so it has no end points on the lower circles. -/
theorem IsAdmissibleDiagram.eq_zero_of_const_on_upper_pieces (h : IsAdmissibleDiagram S α β b)
    {φ : M → ℤ}
    (hφ : ∀ x ∈ S \ circleSet β, ∀ y ∈ connectedComponentIn (S \ circleSet β) x, φ y = φ x)
    (hb : ∀ y ∈ b, φ y = 0) (h0 : ∀ y ∈ S \ (circleSet α ∪ circleSet β), 0 ≤ φ y) {y : M}
    (hy : y ∈ S \ (circleSet α ∪ circleSet β)) : φ y = 0 :=
  h φ (isPeriodicDomain_of_forall_upper_component hφ hb) h0 y hy

/-- Property (periodic domains). In an admissible diagram, a function without negative values
that is constant on every piece of the surface cut along the lower circles alone, and zero at
the basepoints, is zero off the circles: it is a periodic domain, with a boundary of whole lower
circles. -/
theorem IsAdmissibleDiagram.eq_zero_of_const_on_lower_pieces (h : IsAdmissibleDiagram S α β b)
    {φ : M → ℤ}
    (hφ : ∀ x ∈ S \ circleSet α, ∀ y ∈ connectedComponentIn (S \ circleSet α) x, φ y = φ x)
    (hb : ∀ y ∈ b, φ y = 0) (h0 : ∀ y ∈ S \ (circleSet α ∪ circleSet β), 0 ≤ φ y) {y : M}
    (hy : y ∈ S \ (circleSet α ∪ circleSet β)) : φ y = 0 :=
  h φ (isPeriodicDomain_of_forall_lower_component hφ hb) h0 y hy

/-- Property (the periodic domains of Manolescu, Ozsváth and Sarkar, Definition 2.2). A sum of
pieces `∑ (a_i A_i + b_i B_i)`, where the `A_i` are the pieces of the surface cut along the lower
circles and the `B_i` the pieces cut along the upper circles, is a function `f + g` with `f`
constant on every `A_i` and `g` constant on every `B_i`. In an admissible diagram such a sum
without negative values which is zero at the basepoints is zero off the circles: it is a
periodic domain, with a boundary of whole circles. -/
theorem IsAdmissibleDiagram.eq_zero_of_add_const_on_pieces (h : IsAdmissibleDiagram S α β b)
    {f g : M → ℤ}
    (hf : ∀ x ∈ S \ circleSet α, ∀ y ∈ connectedComponentIn (S \ circleSet α) x, f y = f x)
    (hg : ∀ x ∈ S \ circleSet β, ∀ y ∈ connectedComponentIn (S \ circleSet β) x, g y = g x)
    (hb : ∀ y ∈ b, f y + g y = 0)
    (h0 : ∀ y ∈ S \ (circleSet α ∪ circleSet β), 0 ≤ f y + g y) {y : M}
    (hy : y ∈ S \ (circleSet α ∪ circleSet β)) : f y + g y = 0 :=
  h _ ((isPeriodicDomain_of_forall_lower_component hf fun _ hy => absurd hy
    (notMem_empty _)).add (isPeriodicDomain_of_forall_upper_component hg fun _ hy => absurd hy
    (notMem_empty _)) hb) h0 y hy

/-- Property (embeddings). An embedding of the ambient space carries an admissible diagram to an
admissible diagram: the image surface with the image circles and the image basepoints. -/
theorem IsAdmissibleDiagram.image_of_isEmbedding {N : Type*} [TopologicalSpace N] {f : M → N}
    (hf : IsEmbedding f) (h : IsAdmissibleDiagram S α β b) :
    IsAdmissibleDiagram (f '' S) (fun i => f ∘ α i) (fun i => f ∘ β i) (f '' b) :=
  h.image hf

end AdmissibleGeneral

/-! ### Two great circles on the two-sphere -/

section Sphere

variable {α β : Fin 1 → Circle → {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}}

/-- Example (a bigon; two crossings). On the two-sphere of the pairs `(ζ, t)` with
`‖ζ‖ ^ 2 + t ^ 2 = 1`, take the great circle `Im ζ = 0` as lower circle and the great circle
`Re ζ = 0` as upper circle; they cross at the two poles. The region over the open first
quadrant of the `ζ`-plane is a polygon with `n` corners exactly for `n = 2`: a bigon, with one
corner at each pole. -/
theorem isPolygonRegion_sphere_quadrant_iff
    (hα : ∀ i u, (α i u : ℂ × ℝ) = (((u : ℂ).re : ℂ), (u : ℂ).im))
    (hβ : ∀ j u, (β j u : ℂ × ℝ) = (((u : ℂ).re : ℂ) * Complex.I, (u : ℂ).im)) {n : ℕ} :
    IsPolygonRegion univ (circleSet α) (circleSet β) n
      {q : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1} |
        0 < (q : ℂ × ℝ).1.re ∧ 0 < (q : ℂ × ℝ).1.im} ↔ n = 2 := by
  have h : {q : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1} |
      0 < (q : ℂ × ℝ).1.re ∧ 0 < (q : ℂ × ℝ).1.im} = HeegaardFloer.sphereQuarter 0 :=
    Set.ext fun q => (mem_sphereQuarter_zero_iff q).symm
  rw [h]
  exact isPolygonRegion_sphereQuarter_iff hα hβ 0

/-- Example (two crossings). The two great circles on the two-sphere form a nice diagram, for
every set of basepoints: each of the four regions is a bigon. -/
theorem isNiceDiagram_sphere_great_circles
    (hα : ∀ i u, (α i u : ℂ × ℝ) = (((u : ℂ).re : ℂ), (u : ℂ).im))
    (hβ : ∀ j u, (β j u : ℂ × ℝ) = (((u : ℂ).re : ℂ) * Complex.I, (u : ℂ).im))
    (b : Set {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}) : IsNiceDiagram univ α β b :=
  isNiceDiagram_sphere hα hβ b

/-- Example (two basepoints). The two great circles on the two-sphere, with one basepoint over
the open first quadrant and one over the open third quadrant of the `ζ`-plane, form an
admissible diagram: a periodic domain vanishes on the two regions of the basepoints, so its
multiplicities on the other two regions add up to zero, and without a negative multiplicity
both are zero. -/
theorem isAdmissibleDiagram_sphere_opposite
    (hα : ∀ i u, (α i u : ℂ × ℝ) = (((u : ℂ).re : ℂ), (u : ℂ).im))
    (hβ : ∀ j u, (β j u : ℂ × ℝ) = (((u : ℂ).re : ℂ) * Complex.I, (u : ℂ).im))
    {w w' : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}}
    (hw : 0 < (w : ℂ × ℝ).1.re ∧ 0 < (w : ℂ × ℝ).1.im)
    (hw' : (w' : ℂ × ℝ).1.re < 0 ∧ (w' : ℂ × ℝ).1.im < 0) :
    IsAdmissibleDiagram univ α β {w, w'} :=
  isAdmissibleDiagram_sphere hα hβ (j := 0) ((mem_sphereQuarter_zero_iff w).2 hw)
    ((mem_sphereQuarter_two_iff w').2 hw') (mem_insert _ _) (mem_insert_of_mem _ rfl)

/-- Failing example (all basepoints on one side). The two great circles on the two-sphere, with
all basepoints on the side `Re ζ < 0` of the upper circle, do not form an admissible diagram:
the other side of the upper circle, every region of it taken once, is a periodic domain that
avoids the basepoints and has no negative multiplicity. -/
theorem not_isAdmissibleDiagram_sphere_one_side
    (hα : ∀ i u, (α i u : ℂ × ℝ) = (((u : ℂ).re : ℂ), (u : ℂ).im))
    (hβ : ∀ j u, (β j u : ℂ × ℝ) = (((u : ℂ).re : ℂ) * Complex.I, (u : ℂ).im))
    {b : Set {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}} (hb : ∀ y ∈ b, (y : ℂ × ℝ).1.re < 0) :
    ¬ IsAdmissibleDiagram univ α β b :=
  not_isAdmissibleDiagram_sphere_of_re_neg hα hβ hb

end Sphere

/-! ### The sphere with three basepoints: two circles in each family -/

section ThreePointed

open SphereSlide UnknotDiagram

/-- Example (the 3-sphere, genus zero, three basepoints, two circles in each family). On the two
hemispheres of the 3-sphere, with the equatorial sphere seen through the stereographic
projection and the three basepoints `0`, `1` and the pole, the lower circles of radius `1 / 4`
about `0` and about `1` and the upper circles of radii `1 / 8` and `2` about `0` form a pointed
Heegaard diagram: the two circles of each family are disjoint and cut the sphere into three
pieces with one basepoint each. -/
theorem isPointedHeegaardDiagram_sphere_three :
    IsPointedHeegaardDiagram 0 3 lower upper ![circ 0 (1 / 4), circ 1 (1 / 4)]
      ![circ 0 (1 / 8), circ 0 2] basepoints :=
  isPointedHeegaardDiagram_before (by norm_num) (by norm_num) (by norm_num)

/-- Failing example (a rational homology sphere with several basepoints; no generators). The
lower and upper circles of the pointed diagram of genus zero of the 3-sphere above do not meet,
and this diagram is not admissible: the annulus between the circles of radii `1 / 8` and `1 / 4`
about `0` holds no basepoint. So with several basepoints admissibility is not automatic for a
rational homology sphere, and such a diagram has no point of intersection of the two tori. -/
theorem not_isAdmissibleDiagram_sphere_three :
    Disjoint (circleSet ![circ 0 (1 / 4), circ 1 (1 / 4)])
        (circleSet ![circ 0 (1 / 8), circ 0 2]) ∧
      ¬ IsAdmissibleDiagram (lower ∩ upper) ![circ 0 (1 / 4), circ 1 (1 / 4)]
        ![circ 0 (1 / 8), circ 0 2] (range basepoints) := by
  have hd : Disjoint (circleSet ![circ 0 (1 / 4), circ 1 (1 / 4)])
      (circleSet ![circ 0 (1 / 8), circ 0 2]) := by
    rw [circleSet_pair, circleSet_pair, disjoint_union_left, disjoint_union_right,
      disjoint_union_right]
    have aux : ∀ {c ρ c' ρ' : ℝ}, 0 < ρ → 0 < ρ' →
        (∀ ζ : ℂ, ‖ζ - c‖ = ρ → ‖ζ - c'‖ ≠ ρ') →
        Disjoint (range (circ c ρ)) (range (circ c' ρ')) := by
      intro c ρ c' ρ' hρ hρ' h
      refine disjoint_left.2 ?_
      rintro _ ⟨u, rfl⟩ h'
      exact h _ ((stereo_mem_range_circ hρ).1 ⟨u, rfl⟩) ((stereo_mem_range_circ hρ').1 h')
    refine ⟨⟨aux (by norm_num) (by norm_num) fun ζ h h' => ?_,
      aux (by norm_num) (by norm_num) fun ζ h h' => ?_⟩,
      aux (by norm_num) (by norm_num) fun ζ h h' => ?_,
      aux (by norm_num) (by norm_num) fun ζ h h' => ?_⟩
    · linarith
    · linarith
    · have h2 := one_le_norm_add_norm ζ
      linarith
    · have h2 := norm_sub_zero_le ζ
      linarith
  refine ⟨hd, fun h => ?_⟩
  have hy : stereo ((3 / 16 : ℝ) : ℂ) ∈ (UnknotDiagram.lower ∩ upper) \
      (circleSet ![circ 0 (1 / 4), circ 1 (1 / 4)] ∪
        circleSet ![circ 0 (1 / 8), circ 0 2]) := by
    rw [circleSet_pair, circleSet_pair]
    refine ⟨stereo_mem _, ?_⟩
    simp only [mem_union, not_or]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
      rw [stereo_mem_range_circ (by norm_num), ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs] <;> norm_num [abs_eq]
  have hneg : side 0 (1 / 4) (stereo ((3 / 16 : ℝ) : ℂ)) < 0 := by
    rw [side_stereo_neg_iff 0 (by norm_num)]
    norm_num [Complex.norm_real]
  have hpos : 0 < side 0 (1 / 8) (stereo ((3 / 16 : ℝ) : ℂ)) := by
    rw [side_stereo_pos_iff 0 (by norm_num)]
    norm_num [Complex.norm_real]
  refine h.not_disjoint_region_of_disjoint hd hy (disjoint_left.2 fun x hx hxb => ?_)
  set C := connectedComponentIn ((lower ∩ upper) \
    (circleSet ![circ 0 (1 / 4), circ 1 (1 / 4)] ∪ circleSet ![circ 0 (1 / 8), circ 0 2]))
    (stereo ((3 / 16 : ℝ) : ℂ)) with hC
  have hne : ∀ ρ : ℝ, 0 < ρ → range (circ 0 ρ) ⊆
      circleSet ![circ 0 (1 / 4), circ 1 (1 / 4)] ∪ circleSet ![circ 0 (1 / 8), circ 0 2] →
      ∀ z ∈ C, side 0 ρ z ≠ 0 := by
    intro ρ hρ hsub z hz h0
    obtain ⟨hzS, hzc⟩ := connectedComponentIn_subset _ _ hz
    rcases eq_or_ne z pole with rfl | hp
    · rw [side_pole] at h0
      norm_num at h0
    · obtain ⟨ζ, rfl⟩ := exists_stereo_eq hzS hp
      refine hzc (hsub ((stereo_mem_range_circ hρ).2 ?_))
      refine le_antisymm (not_lt.1 fun h' => ?_) (not_lt.1 fun h' => ?_)
      · exact ((side_stereo_pos_iff 0 hρ.le ζ).2 h').ne' h0
      · exact ((side_stereo_neg_iff 0 hρ.le ζ).2 h').ne h0
  have hyC : stereo ((3 / 16 : ℝ) : ℂ) ∈ C := mem_connectedComponentIn hy
  have h4 : side 0 (1 / 4) x < 0 := by
    have := HeegaardFloer.pos_of_isPreconnected_of_ne_zero isPreconnected_connectedComponentIn
      (continuous_side 0 (1 / 4)).neg.continuousOn
      (fun z hz => neg_ne_zero.2 (hne (1 / 4) (by norm_num)
        (fun w hw => Or.inl (by rw [circleSet_pair]; exact Or.inl hw)) z hz))
      hyC hx (neg_pos.2 hneg)
    exact neg_pos.1 this
  have h8 : 0 < side 0 (1 / 8) x :=
    HeegaardFloer.pos_of_isPreconnected_of_ne_zero isPreconnected_connectedComponentIn
      (continuous_side 0 (1 / 8)).continuousOn
      (hne (1 / 8) (by norm_num)
        (fun w hw => Or.inr (by rw [circleSet_pair]; exact Or.inl hw)))
      hyC hx hpos
  obtain ⟨i, rfl⟩ := hxb
  fin_cases i
  · rw [show basepoints _ = stereo 0 from rfl, side_stereo_pos_iff 0 (by norm_num)] at h8
    norm_num at h8
  · rw [show basepoints _ = stereo 1 from rfl, side_stereo_neg_iff 0 (by norm_num)] at h4
    norm_num at h4
  · rw [show basepoints _ = pole from rfl, side_pole] at h4
    norm_num at h4

/-- Failing example (two lower circles that touch). The circles of radius `1 / 2` about `0` and
about `1` touch at the point `1 / 2`. They are not the lower circles of a pointed Heegaard
diagram with three basepoints, whatever the upper circles and the basepoints: distinct lower
circles are disjoint. -/
theorem not_isPointedHeegaardDiagram_sphere_tangent_lower
    (β : Fin (0 + 3 - 1) → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (w : Fin 3 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ¬ IsPointedHeegaardDiagram 0 3 lower upper ![circ 0 (1 / 2), circ 1 (1 / 2)] β w := by
  intro h
  have h0 : stereo (1 / 2) ∈ range (circ 0 (1 / 2)) :=
    (stereo_mem_range_circ (by norm_num)).2 (by norm_num)
  have h1 : stereo (1 / 2) ∈ range (circ 1 (1 / 2)) :=
    (stereo_mem_range_circ (by norm_num)).2 (by norm_num)
  exact disjoint_left.1 (h.lower_disjoint (show (0 : Fin (0 + 3 - 1)) ≠ 1 by decide)) h0 h1

/-- Failing example (two upper circles that touch). Likewise the circles of radius `1 / 2` about
`0` and about `1` are not the upper circles of a pointed Heegaard diagram with three
basepoints: distinct upper circles are disjoint. -/
theorem not_isPointedHeegaardDiagram_sphere_tangent_upper
    (α : Fin (0 + 3 - 1) → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (w : Fin 3 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ¬ IsPointedHeegaardDiagram 0 3 lower upper α ![circ 0 (1 / 2), circ 1 (1 / 2)] w := by
  intro h
  have h0 : stereo (1 / 2) ∈ range (circ 0 (1 / 2)) :=
    (stereo_mem_range_circ (by norm_num)).2 (by norm_num)
  have h1 : stereo (1 / 2) ∈ range (circ 1 (1 / 2)) :=
    (stereo_mem_range_circ (by norm_num)).2 (by norm_num)
  exact disjoint_left.1 (h.upper_disjoint (show (0 : Fin (0 + 3 - 1)) ≠ 1 by decide)) h0 h1

end ThreePointed

/-! ### The product of the two-sphere and the circle -/

section SphereCircle

variable {α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}

/-- Example (`S² × S¹`, genus one, one basepoint; circles that do not meet). The equator of the
two-sphere cuts the product of the two-sphere and the circle into the two solid tori over the
closed hemispheres. The equator over a point `a` of the circle as lower circle, the equator over
another point `b` as upper circle and a basepoint of the Heegaard torus over a third point form
a pointed Heegaard diagram of genus one with one basepoint. -/
theorem isPointedHeegaardDiagram_sphere_times_circle {a b : Circle} (hab : a ≠ b)
    (hα₁ : ∀ i u, ((α i u).1 : EuclideanSpace ℝ (Fin 3)) = !₂[(u : ℂ).re, (u : ℂ).im, 0])
    (hα₂ : ∀ i u, (α i u).2 = a)
    (hβ₁ : ∀ j u, ((β j u).1 : EuclideanSpace ℝ (Fin 3)) = !₂[(u : ℂ).re, (u : ℂ).im, 0])
    (hβ₂ : ∀ j u, (β j u).2 = b)
    {w : Fin 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
    (hw : ((w 0).1 : EuclideanSpace ℝ (Fin 3)) 2 = 0 ∧ (w 0).2 ≠ a ∧ (w 0).2 ≠ b) :
    IsPointedHeegaardDiagram 1 1
      {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle |
        (p.1 : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0}
      {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle |
        0 ≤ (p.1 : EuclideanSpace ℝ (Fin 3)) 2} α β w :=
  isPointedHeegaardDiagram_sphereCircle hab hα₁ hα₂ hβ₁ hβ₂ hw

/-- Failing example (not nice). For the equators over the points `1` and `-1` of the circle and
basepoints over the upper half of the circle only, this diagram is not nice: the annulus of the
Heegaard torus over the lower half of the circle is a region without basepoint, and it has no
corner since the circles do not meet. -/
theorem not_isNiceDiagram_sphere_times_circle
    (hα₁ : ∀ i u, ((α i u).1 : EuclideanSpace ℝ (Fin 3)) = !₂[(u : ℂ).re, (u : ℂ).im, 0])
    (hα₂ : ∀ i u, (α i u).2 = 1)
    (hβ₁ : ∀ j u, ((β j u).1 : EuclideanSpace ℝ (Fin 3)) = !₂[(u : ℂ).re, (u : ℂ).im, 0])
    (hβ₂ : ∀ j u, (β j u).2 = -1)
    {b : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)}
    (hb : ∀ y ∈ b, 0 < (y.2 : ℂ).im) :
    ¬ IsNiceDiagram
      ({p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle |
          (p.1 : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0} ∩
        {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle |
          0 ≤ (p.1 : EuclideanSpace ℝ (Fin 3)) 2}) α β b :=
  not_isNiceDiagram_sphereCircle hα₁ hα₂ hβ₁ hβ₂ hb

/-- Failing example (not admissible; circles that do not meet). For the equators over the
points `1` and `-1` of the circle and basepoints over the upper half of the circle only, this
diagram is not admissible, although it has no generator: the annulus over the lower half of the
circle, taken once, is a periodic domain that avoids the basepoints and has no negative
multiplicity. -/
theorem not_isAdmissibleDiagram_sphere_times_circle
    (hα₁ : ∀ i u, ((α i u).1 : EuclideanSpace ℝ (Fin 3)) = !₂[(u : ℂ).re, (u : ℂ).im, 0])
    (hα₂ : ∀ i u, (α i u).2 = 1)
    (hβ₁ : ∀ j u, ((β j u).1 : EuclideanSpace ℝ (Fin 3)) = !₂[(u : ℂ).re, (u : ℂ).im, 0])
    (hβ₂ : ∀ j u, (β j u).2 = -1)
    {b : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)}
    (hb : ∀ y ∈ b, 0 < (y.2 : ℂ).im) :
    ¬ IsAdmissibleDiagram
      ({p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle |
          (p.1 : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0} ∩
        {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle |
          0 ≤ (p.1 : EuclideanSpace ℝ (Fin 3)) 2}) α β b :=
  not_isAdmissibleDiagram_sphereCircle hα₁ hα₂ hβ₁ hβ₂ hb

/-- Failing example (all at once). There is a pointed Heegaard diagram that is neither nice nor
admissible with respect to its basepoint: the equators over `1` and `-1` in the product of the
two-sphere and the circle, with a basepoint over the point `i` of the circle. -/
theorem exists_isPointedHeegaardDiagram_not_isNiceDiagram_not_isAdmissibleDiagram :
    ∃ (α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)
      (w : Fin 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle),
      IsPointedHeegaardDiagram 1 1
        {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle |
          (p.1 : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0}
        {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle |
          0 ≤ (p.1 : EuclideanSpace ℝ (Fin 3)) 2} α β w ∧
      ¬ IsNiceDiagram
        ({p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle |
            (p.1 : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0} ∩
          {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle |
            0 ≤ (p.1 : EuclideanSpace ℝ (Fin 3)) 2}) α β (range w) ∧
      ¬ IsAdmissibleDiagram
        ({p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle |
            (p.1 : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0} ∩
          {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle |
            0 ≤ (p.1 : EuclideanSpace ℝ (Fin 3)) 2}) α β (range w) :=
  exists_isPointedHeegaardDiagram_sphereCircle

end SphereCircle

/-! ### A hexagon in the plane -/

section Hexagon

variable {α β : Fin 3 → Circle → ℂ}

/-- Example (a hexagon). In the plane take as lower circles the segments `u ↦ c + 3 Re u · d` of
the lines `Re z = 1`, `Im z = -1` and `Im z - Re z = 1`, and as upper circles their reflections
in the origin, on the lines `Re z = -1`, `Im z = 1` and `Im z - Re z = -1`. The six lines
carry, alternately, the sides of the open hexagon `|Re z| < 1`, `|Im z| < 1`,
`|Im z - Re z| < 1`, and the segments run beyond its corners. The hexagon is a polygon with `n`
corners exactly for `n = 6`. -/
theorem isPolygonRegion_plane_hexagon_iff
    (hα : ∀ k u, α k u = ![1, -1 - Complex.I, Complex.I] k +
      3 * ((u : ℂ).re : ℂ) * ![-Complex.I, -1, 1 + Complex.I] k)
    (hβ : ∀ k u, β k u = -(![1, -1 - Complex.I, Complex.I] k +
      3 * ((u : ℂ).re : ℂ) * ![-Complex.I, -1, 1 + Complex.I] k)) {n : ℕ} :
    IsPolygonRegion univ (circleSet α) (circleSet β) n
      {z : ℂ | |z.re| < 1 ∧ |z.im| < 1 ∧ |z.im - z.re| < 1} ↔ n = 6 :=
  ⟨fun h => h.corners_eq (hexagon_spec hα hβ), fun h => h ▸ hexagon_spec hα hβ⟩

/-- Failing example (an unpointed hexagon). The six segments around the hexagon do not form a
nice diagram when no basepoint lies in the hexagon: the hexagon is a region without basepoint
which is neither a bigon nor a square. -/
theorem not_isNiceDiagram_plane_hexagon
    (hα : ∀ k u, α k u = ![1, -1 - Complex.I, Complex.I] k +
      3 * ((u : ℂ).re : ℂ) * ![-Complex.I, -1, 1 + Complex.I] k)
    (hβ : ∀ k u, β k u = -(![1, -1 - Complex.I, Complex.I] k +
      3 * ((u : ℂ).re : ℂ) * ![-Complex.I, -1, 1 + Complex.I] k)) {b : Set ℂ}
    (hb : ∀ z ∈ b, ¬(|z.re| < 1 ∧ |z.im| < 1 ∧ |z.im - z.re| < 1)) :
    ¬ IsNiceDiagram univ α β b := fun h => by
  have h6 := h.eq_two_or_eq_four (m := 6) (hexagon_spec hα hβ)
    (disjoint_left.2 fun z hz hzb => hb z hzb hz)
  omega

end Hexagon

/-! ### Cell codes -/

section Codes

open HeegaardFloer

/-- Link (cell codes; the standard diagram of genus one). For every code read off the standard
diagram of genus one of the 3-sphere with a basepoint, on its torus `T`, the code is nice and
admissible, and so is the diagram. -/
theorem isNiceCode_and_isNiceDiagram_clifford_torus
    {α β : Fin 1 → Circle → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}}
    (hα : ∀ i u, (α i u : ℂ × ℂ) = ((u : ℂ) / √2, ((1 : Circle) : ℂ) / √2))
    (hβ : ∀ j u, (β j u : ℂ × ℂ) = (((1 : Circle) : ℂ) / √2, (u : ℂ) / √2))
    {T : Set {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}}
    (hT : T =
      ({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}))
    {w : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}}
    {edge : Fin 1 × ZMod 4 → Fin 1 × ZMod 4} {circ : Fin 1 × Bool → Fin 1}
    {P : Finset (Fin 1 × ZMod 4)}
    (h : IsCellCode T (Function.uncurry α) (Function.uncurry β) w edge circ P) :
    (IsNiceCode edge P ∧ IsNiceDiagram T α β {w}) ∧
      IsAdmissibleCode edge P ∧ IsAdmissibleDiagram T α β {w} := by
  subst hT
  obtain ⟨-, -, -, -, -, -, -, ⟨hw, -⟩, -⟩ := id h
  obtain ⟨rfl, rfl⟩ := (isCellCode_clifford_iff hα hβ hw edge circ P).1 h
  obtain rfl : circ = fun _ => 0 := funext fun _ => Subsingleton.elim _ _
  rw [← circleSet_eq_range_uncurry, ← circleSet_eq_range_uncurry] at hw
  exact ⟨⟨isNiceCode_torusEdge, isNiceDiagram_clifford hα hβ _⟩, isAdmissibleCode_torusEdge,
    isAdmissibleDiagram_clifford hα hβ hw rfl⟩

/-- Link (cell codes; two great circles). The two great circles on the two-sphere, with one
basepoint over the open second quadrant of the `ζ`-plane, have the code `productEdge` with the
corners `(0, 1)` and `(1, 0)` in the region of the basepoint. The code is nice and not
admissible, and so is the diagram. -/
theorem isNiceCode_and_isNiceDiagram_sphere
    {α β : Fin 1 → Circle → {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}}
    (hα : ∀ i u, (α i u : ℂ × ℝ) = (((u : ℂ).re : ℂ), (u : ℂ).im))
    (hβ : ∀ j u, (β j u : ℂ × ℝ) = (((u : ℂ).re : ℂ) * Complex.I, (u : ℂ).im))
    {w : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}}
    (hw : (w : ℂ × ℝ).1.re < 0 ∧ 0 < (w : ℂ × ℝ).1.im) :
    IsCellCode univ (Function.uncurry α) (Function.uncurry β) w productEdge (fun _ => 0)
        {(0, 1), (1, 0)} ∧
      (IsNiceCode productEdge {(0, 1), (1, 0)} ∧ IsNiceDiagram univ α β {w}) ∧
      ¬ IsAdmissibleCode productEdge {(0, 1), (1, 0)} ∧
      ¬ IsAdmissibleDiagram univ α β {w} :=
  ⟨isCellCode_sphere_productEdge (fun q => hα q.1 q.2) (fun q => hβ q.1 q.2) hw,
    ⟨not_isAdmissibleCode_productEdge.1, isNiceDiagram_sphere hα hβ _⟩,
    not_isAdmissibleCode_productEdge.2,
    not_isAdmissibleDiagram_sphere_of_re_neg hα hβ fun y hy => by
      rw [mem_singleton_iff.1 hy]
      exact hw.1⟩

end Codes

end Manifold3
