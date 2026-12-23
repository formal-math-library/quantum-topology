/-
Tests for nice pointed Heegaard diagrams.
-/
import Canon.Manifold3.NicePointedDiagram
import Canon.Lemmas.Manifold3.PointedHeegaardDiagram
import Canon.Lemmas.Manifold3.PointedDiagramCongr
import Canon.Lemmas.Manifold3.PointedClifford
import Canon.Lemmas.Manifold3.PointedEquator
import Canon.Lemmas.Manifold3.EquatorDiagram
import Canon.Lemmas.Manifold3.PointedSphereCircle
import Canon.Lemmas.Manifold3.AttachingCircles
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Models.Manifold3.CliffordGrid

/-!
# Tests for `Manifold3.IsNicePointedHeegaardDiagram`

* The notion written out: a pointed Heegaard diagram such that every region (connected component
  of the Heegaard surface without all the circles) that contains none of the basepoints is an
  open disc with two corners or an open disc with four corners; and its link with the predicates
  `Manifold3.IsPointedHeegaardDiagram` and `Manifold3.IsNiceDiagram` of the library.
* The 3-sphere: the two hemispheres with one basepoint and no circle; the standard diagram of
  genus one on the Clifford torus, whose one region is a square holding the basepoint; the
  diagram of genus zero with two basepoints cut out by two great circles of the equator
  two-sphere, whose four regions are bigons, two of them without basepoint; the grid diagram of
  genus one with two basepoints on the Clifford torus, all of whose regions are squares and not
  bigons, with a region that holds no basepoint.
* Not nice: the pointed Heegaard diagram of the product of the two-sphere and the circle given
  by two parallel equators, where an annulus holds no basepoint; a family with a basepoint on a
  circle; a family without basepoints.
* Properties: a region without basepoint is an open disc, is not compact, and has two or four
  corners whenever it is a polygon; if the lower circles miss the upper circles, every region
  holds a basepoint; if every region holds a basepoint, a pointed Heegaard diagram is nice, and
  so is every pointed Heegaard diagram of genus zero with one basepoint; only the images of the
  circles matter.
-/

namespace Manifold3

open Set Topology Metric
open scoped RealInnerProductSpace

/-! ### The notion written out, and general properties -/

section General

variable {M : Type*} [TopologicalSpace M] [T2Space M] {g k : ℕ} {H₁ H₂ : Set M}
  {α β : Fin (g + k - 1) → Circle → M} {w : Fin k → M}

/-- Link. A nice pointed Heegaard diagram is a pointed Heegaard diagram which is a nice diagram,
in the sense of the library, on its Heegaard surface with respect to the set of its
basepoints. -/
theorem isNicePointedHeegaardDiagram_iff :
    IsNicePointedHeegaardDiagram g k H₁ H₂ α β w ↔
      IsPointedHeegaardDiagram g k H₁ H₂ α β w ∧ IsNiceDiagram (H₁ ∩ H₂) α β (range w) :=
  Iff.rfl

/-- The notion written out. The circles and basepoints form a nice pointed Heegaard diagram
exactly when they form a pointed Heegaard diagram and, for every point `y` of the Heegaard
surface off the circles whose region contains none of the basepoints `w i`, that region is a
polygon with two corners (a bigon) or a polygon with four corners (a square). -/
theorem isNicePointedHeegaardDiagram_iff_forall_region :
    IsNicePointedHeegaardDiagram g k H₁ H₂ α β w ↔
      IsPointedHeegaardDiagram g k H₁ H₂ α β w ∧
        ∀ y ∈ (H₁ ∩ H₂) \ (circleSet α ∪ circleSet β),
          (∀ i, w i ∉ connectedComponentIn ((H₁ ∩ H₂) \ (circleSet α ∪ circleSet β)) y) →
            IsPolygonRegion (H₁ ∩ H₂) (circleSet α) (circleSet β) 2
                (connectedComponentIn ((H₁ ∩ H₂) \ (circleSet α ∪ circleSet β)) y) ∨
              IsPolygonRegion (H₁ ∩ H₂) (circleSet α) (circleSet β) 4
                (connectedComponentIn ((H₁ ∩ H₂) \ (circleSet α ∪ circleSet β)) y) := by
  refine and_congr_right fun _ => ⟨fun h y hy hw => h y hy ?_, fun h y hy hd => h y hy ?_⟩
  · refine disjoint_right.2 ?_
    rintro _ ⟨i, rfl⟩
    exact hw i
  · exact fun i hi => disjoint_right.1 hd (mem_range_self i) hi

/-- Property. A nice pointed Heegaard diagram is a pointed Heegaard diagram; in particular it
has at least one basepoint. -/
theorem IsNicePointedHeegaardDiagram.basepoint_pos
    (h : IsNicePointedHeegaardDiagram g k H₁ H₂ α β w) : 0 < k :=
  h.1.basepoint_pos

/-- Property. In a nice pointed Heegaard diagram, a region that contains no basepoint is
homeomorphic to the open unit disc. -/
theorem IsNicePointedHeegaardDiagram.nonempty_homeomorph_ball
    (h : IsNicePointedHeegaardDiagram g k H₁ H₂ α β w) {y : M}
    (hy : y ∈ (H₁ ∩ H₂) \ (circleSet α ∪ circleSet β))
    (hw : ∀ i, w i ∉ connectedComponentIn ((H₁ ∩ H₂) \ (circleSet α ∪ circleSet β)) y) :
    Nonempty (connectedComponentIn ((H₁ ∩ H₂) \ (circleSet α ∪ circleSet β)) y ≃ₜ
      ball (0 : ℂ) 1) := by
  rcases (isNicePointedHeegaardDiagram_iff_forall_region.1 h).2 y hy hw with h2 | h4
  · exact h2.2.1
  · exact h4.2.1

/-- Property. In a nice pointed Heegaard diagram, a region that contains no basepoint is not
compact; in particular it is not the whole closed surface. -/
theorem IsNicePointedHeegaardDiagram.not_isCompact_region
    (h : IsNicePointedHeegaardDiagram g k H₁ H₂ α β w) {y : M}
    (hy : y ∈ (H₁ ∩ H₂) \ (circleSet α ∪ circleSet β))
    (hw : ∀ i, w i ∉ connectedComponentIn ((H₁ ∩ H₂) \ (circleSet α ∪ circleSet β)) y) :
    ¬ IsCompact (connectedComponentIn ((H₁ ∩ H₂) \ (circleSet α ∪ circleSet β)) y) := by
  rcases (isNicePointedHeegaardDiagram_iff_forall_region.1 h).2 y hy hw with h2 | h4
  · exact h2.not_isCompact
  · exact h4.not_isCompact

/-- Property (no hexagons, no regions without corners). In a nice pointed Heegaard diagram, a
region without basepoint that is a polygon with `m` corners has `m = 2` or `m = 4`. -/
theorem IsNicePointedHeegaardDiagram.eq_two_or_eq_four
    (h : IsNicePointedHeegaardDiagram g k H₁ H₂ α β w) {m : ℕ} {R : Set M}
    (hR : IsPolygonRegion (H₁ ∩ H₂) (circleSet α) (circleSet β) m R)
    (hw : ∀ i, w i ∉ R) : m = 2 ∨ m = 4 := by
  refine h.2.eq_two_or_eq_four hR (disjoint_right.2 ?_)
  rintro _ ⟨i, rfl⟩
  exact hw i

/-- Property. In a nice pointed Heegaard diagram whose lower circles do not meet the upper
circles, every region contains a basepoint: a region without basepoint would be a bigon or a
square, and there are no crossing points to give it a corner. -/
theorem IsNicePointedHeegaardDiagram.exists_basepoint_mem_region
    (h : IsNicePointedHeegaardDiagram g k H₁ H₂ α β w)
    (hαβ : Disjoint (circleSet α) (circleSet β)) {y : M}
    (hy : y ∈ (H₁ ∩ H₂) \ (circleSet α ∪ circleSet β)) :
    ∃ i, w i ∈ connectedComponentIn ((H₁ ∩ H₂) \ (circleSet α ∪ circleSet β)) y := by
  by_contra hne
  rw [not_exists] at hne
  refine h.2.not_disjoint_of_inter_eq_empty hαβ.inter_eq hy (disjoint_right.2 ?_)
  rintro _ ⟨i, rfl⟩
  exact hne i

/-- Property. A pointed Heegaard diagram all of whose regions contain a basepoint is nice: the
condition is on the regions without basepoint only. -/
theorem isNicePointedHeegaardDiagram_of_forall_exists_basepoint
    (h : IsPointedHeegaardDiagram g k H₁ H₂ α β w)
    (hw : ∀ y ∈ (H₁ ∩ H₂) \ (circleSet α ∪ circleSet β),
      ∃ i, w i ∈ connectedComponentIn ((H₁ ∩ H₂) \ (circleSet α ∪ circleSet β)) y) :
    IsNicePointedHeegaardDiagram g k H₁ H₂ α β w := by
  refine isNicePointedHeegaardDiagram_iff_forall_region.2 ⟨h, fun y hy hne => ?_⟩
  obtain ⟨i, hi⟩ := hw y hy
  exact absurd hi (hne i)

/-- Property. Only the images of the circles matter: simple closed curves with the same images
as the circles of a nice pointed Heegaard diagram form a nice pointed Heegaard diagram with the
same basepoints. -/
theorem IsNicePointedHeegaardDiagram.of_range_eq {α' β' : Fin (g + k - 1) → Circle → M}
    (h : IsNicePointedHeegaardDiagram g k H₁ H₂ α β w) (hα : ∀ i, IsEmbedding (α' i))
    (hβ : ∀ i, IsEmbedding (β' i)) (eα : ∀ i, range (α' i) = range (α i))
    (eβ : ∀ i, range (β' i) = range (β i)) :
    IsNicePointedHeegaardDiagram g k H₁ H₂ α' β' w := by
  have cα : circleSet α' = circleSet α := by simp only [circleSet, eα]
  have cβ : circleSet β' = circleSet β := by simp only [circleSet, eβ]
  refine ⟨h.1.congr hα hβ eα eβ, ?_⟩
  have h2 := h.2
  unfold IsNiceDiagram at h2 ⊢
  rw [cα, cβ]
  exact h2

/-- Failing example. A family with a basepoint on a lower circle is not a nice pointed Heegaard
diagram, whatever its regions are. -/
theorem not_isNicePointedHeegaardDiagram_of_basepoint_mem_lower (i : Fin k)
    (j : Fin (g + k - 1)) (u : Circle) (hw : w i = α j u) :
    ¬ IsNicePointedHeegaardDiagram g k H₁ H₂ α β w :=
  fun h => (h.1.basepoint_mem i).2 (Or.inl (mem_circleSet.2 ⟨j, u, hw.symm⟩))

/-- Failing example. Without basepoints nothing is a nice pointed Heegaard diagram. -/
theorem not_isNicePointedHeegaardDiagram_no_basepoint {α β : Fin (g + 0 - 1) → Circle → M}
    {w : Fin 0 → M} : ¬ IsNicePointedHeegaardDiagram g 0 H₁ H₂ α β w :=
  fun h => not_isPointedHeegaardDiagram_zero h.1

/-- Example (genus zero, one basepoint). Without circles and with one basepoint, every pointed
Heegaard diagram is nice: the Heegaard sphere is the one region, and it holds the basepoint. So
a nice pointed Heegaard diagram of genus zero with one basepoint is a splitting of the space
into two balls with a point on the splitting sphere. -/
theorem isNicePointedHeegaardDiagram_zero_one_iff {α β : Fin 0 → Circle → M} {w : Fin 1 → M} :
    IsNicePointedHeegaardDiagram 0 1 H₁ H₂ α β w ↔
      IsHeegaardSplitting 0 H₁ H₂ ∧ w 0 ∈ H₁ ∩ H₂ := by
  constructor
  · intro h
    obtain ⟨hD, -, hw⟩ := isPointedHeegaardDiagram_one_iff.1 h.1
    exact ⟨hD.isHeegaardSplitting, hw.1⟩
  · rintro ⟨hs, hw⟩
    have hp : IsPointedHeegaardDiagram 0 1 H₁ H₂ α β w := by
      refine isPointedHeegaardDiagram_one_iff.2 ⟨isHeegaardDiagram_zero_iff.2 hs, fun p hp => ?_,
        hw, ?_⟩
      · rw [circleSet_of_isEmpty] at hp
        exact absurd hp.1 (notMem_empty p)
      · rw [circleSet_of_isEmpty, circleSet_of_isEmpty]
        simp
    have hα0 : circleSet α = ∅ := circleSet_of_isEmpty α
    have hβ0 : circleSet β = ∅ := circleSet_of_isEmpty β
    refine isNicePointedHeegaardDiagram_of_forall_exists_basepoint hp fun y hy => ?_
    change y ∈ (H₁ ∩ H₂) \ (circleSet α ∪ circleSet β) at hy
    change ∃ i, w i ∈ connectedComponentIn ((H₁ ∩ H₂) \ (circleSet α ∪ circleSet β)) y
    rw [hβ0, union_empty] at hy ⊢
    obtain ⟨i, hi, -⟩ := hp.lower_component y hy
    exact ⟨i, hi⟩

end General

/-! ### The 3-sphere -/

/-- Example (the 3-sphere, genus zero, one basepoint). The two closed hemispheres of the
3-sphere, no circles, and a point of the equator two-sphere form a nice pointed Heegaard
diagram. -/
theorem isNicePointedHeegaardDiagram_hemispheres
    (α β : Fin 0 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (w : Fin 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hw : ⟪(w 0 : EuclideanSpace ℝ (Fin 4)), EuclideanSpace.single 0 1⟫ = 0) :
    IsNicePointedHeegaardDiagram 0 1
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        0 ≤ ⟪(x : EuclideanSpace ℝ (Fin 4)), EuclideanSpace.single 0 1⟫}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        ⟪(x : EuclideanSpace ℝ (Fin 4)), EuclideanSpace.single 0 1⟫ ≤ 0} α β w :=
  isNicePointedHeegaardDiagram_zero_one_iff.2
    ⟨isHeegaardSplitting_hemispheres (E := EuclideanSpace ℝ (Fin 4)) (by simp)
      (EuclideanSpace.single 0 1) (by simp), hw.ge, hw.le⟩

/-- Example (the 3-sphere, genus zero, two basepoints; regions without basepoint). The
hyperplane `x 3 = 0` cuts the unit sphere of `EuclideanSpace ℝ (Fin 4)` into two hemispheres
that meet in the equator two-sphere. The great circle `u ↦ (Re u, 0, Im u, 0)` as the one lower
circle, the great circle `u ↦ (0, Re u, Im u, 0)` as the one upper circle, a basepoint with
`0 < x 0`, `0 < x 1` and a basepoint with `x 0 < 0`, `x 1 < 0` on the equator two-sphere form a
nice pointed Heegaard diagram: the circles cross at two points and cut the two-sphere into four
bigons, of which two hold a basepoint and two hold none. -/
theorem isNicePointedHeegaardDiagram_equator_two
    {α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {w : Fin 2 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hα : ∀ i u, (α i u : EuclideanSpace ℝ (Fin 4)) = !₂[(u : ℂ).re, 0, (u : ℂ).im, 0])
    (hβ : ∀ j u, (β j u : EuclideanSpace ℝ (Fin 4)) = !₂[0, (u : ℂ).re, (u : ℂ).im, 0])
    (hw0 : (w 0 : EuclideanSpace ℝ (Fin 4)) 3 = 0 ∧
      0 < (w 0 : EuclideanSpace ℝ (Fin 4)) 0 ∧ 0 < (w 0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hw1 : (w 1 : EuclideanSpace ℝ (Fin 4)) 3 = 0 ∧
      (w 1 : EuclideanSpace ℝ (Fin 4)) 0 < 0 ∧ (w 1 : EuclideanSpace ℝ (Fin 4)) 1 < 0) :
    IsNicePointedHeegaardDiagram 0 2
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        0 ≤ ⟪(x : EuclideanSpace ℝ (Fin 4)), EuclideanSpace.single 3 1⟫}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        ⟪(x : EuclideanSpace ℝ (Fin 4)), EuclideanSpace.single 3 1⟫ ≤ 0} α β w :=
  ⟨isPointedHeegaardDiagram_greatCircles hα hβ hw0 hw1, isNiceDiagram_greatCircles hα hβ _⟩

/-- Example (existence, two basepoints). The 3-sphere has a nice pointed Heegaard diagram of
genus zero with two basepoints: the two great circles above with the basepoints
`(3 / 5, 4 / 5, 0, 0)` and `(-3 / 5, -4 / 5, 0, 0)`. -/
theorem exists_isNicePointedHeegaardDiagram_equator_two :
    ∃ (α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (w : Fin 2 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (∀ i u, (α i u : EuclideanSpace ℝ (Fin 4)) = !₂[(u : ℂ).re, 0, (u : ℂ).im, 0]) ∧
      (∀ j u, (β j u : EuclideanSpace ℝ (Fin 4)) = !₂[0, (u : ℂ).re, (u : ℂ).im, 0]) ∧
      (w 0 : EuclideanSpace ℝ (Fin 4)) = !₂[3 / 5, 4 / 5, 0, 0] ∧
      (w 1 : EuclideanSpace ℝ (Fin 4)) = !₂[-3 / 5, -4 / 5, 0, 0] ∧
      IsNicePointedHeegaardDiagram 0 2
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          0 ≤ ⟪(x : EuclideanSpace ℝ (Fin 4)), EuclideanSpace.single 3 1⟫}
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          ⟪(x : EuclideanSpace ℝ (Fin 4)), EuclideanSpace.single 3 1⟫ ≤ 0} α β w := by
  obtain ⟨α, β, w, hα, hβ, hw0, hw1, h⟩ := exists_isPointedHeegaardDiagram_greatCircles
  exact ⟨α, β, w, hα, hβ, hw0, hw1, h, isNiceDiagram_greatCircles hα hβ _⟩

section Clifford

variable {α β : Fin 1 → Circle → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}}

/-- Example (the 3-sphere, genus one, one basepoint). The Clifford torus cuts the unit sphere of
`ℂ × ℂ` into the solid tori `‖p.1‖ ≤ ‖p.2‖` and `‖p.2‖ ≤ ‖p.1‖`. The lower circle
`u ↦ (u, 1) / √2`, the upper circle `u ↦ (1, u) / √2` and any point of the torus off the two
circles form a nice pointed Heegaard diagram of genus one with one basepoint: the two circles
cross once, and the one region is a square, which holds the basepoint. -/
theorem isNicePointedHeegaardDiagram_clifford_torus
    (hα : ∀ i u, (α i u : ℂ × ℂ) = ((u : ℂ) / √2, ((1 : Circle) : ℂ) / √2))
    (hβ : ∀ j u, (β j u : ℂ × ℂ) = (((1 : Circle) : ℂ) / √2, (u : ℂ) / √2))
    {w : Fin 1 → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}}
    (hw : w 0 ∈
      ({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}) \
        (circleSet α ∪ circleSet β)) :
    IsNicePointedHeegaardDiagram 1 1
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖}
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖} α β w :=
  ⟨isPointedHeegaardDiagram_clifford hα hβ hw, isNiceDiagram_clifford hα hβ _⟩

/-- Example (existence, genus one). Such circles and such a basepoint exist: the 3-sphere has a
nice pointed Heegaard diagram of genus one with one basepoint. -/
theorem exists_isNicePointedHeegaardDiagram_clifford_torus :
    ∃ (α β : Fin 1 → Circle → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1})
      (w : Fin 1 → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}),
      (∀ i u, (α i u : ℂ × ℂ) = ((u : ℂ) / √2, ((1 : Circle) : ℂ) / √2)) ∧
      (∀ j u, (β j u : ℂ × ℂ) = (((1 : Circle) : ℂ) / √2, (u : ℂ) / √2)) ∧
      IsNicePointedHeegaardDiagram 1 1
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖}
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}
        α β w := by
  obtain ⟨α, hα⟩ := exists_clifford_circle 1
  obtain ⟨β, hβ⟩ := exists_clifford_circle_swap 1
  exact ⟨α, β, fun _ => _, hα, hβ, isPointedHeegaardDiagram_clifford hα hβ
    (cliffordPoint_mem_diff hα hβ (pi_add_two_arctan_mem 0) (pi_add_two_arctan_mem 0)),
    isNiceDiagram_clifford hα hβ _⟩

end Clifford

section Grid

variable {α β : Fin 2 → Circle → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}}

/-- Example (the 3-sphere, genus one, two basepoints: the grid diagram; a square without
basepoint). On the Clifford torus take the two lower circles `u ↦ (u, e ^ (± i / 4)) / √2` and
the two upper circles `u ↦ (e ^ (± i / 4), u) / √2`; the angles `1 / 4` and `-1 / 4` are
`gridAngle 0` and `gridAngle 1`. The four circles cut the torus into the four regions
`gridRegion s t`, on which `√2 re p.1 - cos (1 / 4)` has the sign `s` and
`√2 re p.2 - cos (1 / 4)` has the sign `t`. With one basepoint in the region of the signs
`(1, -1)` and one in the region of the signs `(-1, 1)`, they form a nice pointed Heegaard
diagram of genus one with two basepoints; the region of the signs `(1, 1)` holds no basepoint,
and it is a square. -/
theorem isNicePointedHeegaardDiagram_clifford_grid
    (hα : ∀ i u, (α i u : ℂ × ℂ) = ((u : ℂ) / √2, (Circle.exp (gridAngle i) : ℂ) / √2))
    (hβ : ∀ j u, (β j u : ℂ × ℂ) = ((Circle.exp (gridAngle j) : ℂ) / √2, (u : ℂ) / √2))
    {w : Fin 2 → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}}
    (hw₀ : w 0 ∈ gridRegion 1 (-1)) (hw₁ : w 1 ∈ gridRegion (-1) 1) :
    IsNicePointedHeegaardDiagram 1 2
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖}
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}
        α β w ∧
      (∀ i, w i ∉ gridRegion 1 1) ∧
      IsPolygonRegion gridTorus (circleSet α) (circleSet β) 4 (gridRegion 1 1) :=
  ⟨⟨isPointedHeegaardDiagram_grid hα hβ hw₀ hw₁, isNiceDiagram_grid hα hβ _⟩,
    notMem_gridRegion_one_one hw₀ hw₁,
    (isPolygonRegion_gridRegion_iff hα hβ (Or.inl rfl) (Or.inl rfl)).2 rfl⟩

/-- Example (existence; a region without basepoint that is a square). The 3-sphere has a nice
pointed Heegaard diagram of genus one with two basepoints in which some region holds no
basepoint and is a square, a polygon with four corners: the grid diagram. -/
theorem exists_isNicePointedHeegaardDiagram_square_region :
    ∃ (α β : Fin 2 → Circle → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1})
      (w : Fin 2 → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1})
      (R : Set {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}),
      IsNicePointedHeegaardDiagram 1 2
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖}
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}
        α β w ∧
      (∀ i, w i ∉ R) ∧
      IsPolygonRegion
        ({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
          {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖})
        (circleSet α) (circleSet β) 4 R := by
  obtain ⟨α, β, w, hα, hβ, hw₀, hw₁⟩ := exists_grid_circles_basepoints
  exact ⟨α, β, w, gridRegion 1 1, isNicePointedHeegaardDiagram_clifford_grid hα hβ hw₀ hw₁⟩

end Grid

/-! ### The product of the two-sphere and the circle -/

section SphereCircle

variable {α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}

/-- Failing example (a pointed Heegaard diagram that is not nice). The equator of the
two-sphere cuts the product of the two-sphere and the circle into the two solid tori over the
closed hemispheres. The equator over the point `1` of the circle as lower circle, the equator
over the point `-1` as upper circle and a basepoint of the Heegaard torus over the open upper
half of the circle form a pointed Heegaard diagram of genus one, and it is not nice: the
annulus of the torus over the lower half of the circle is a region without basepoint, and it
has no corner, as the two circles do not meet. -/
theorem isPointedHeegaardDiagram_and_not_isNicePointedHeegaardDiagram_sphere_times_circle
    (hα : ∀ i u, ((α i u).1 : EuclideanSpace ℝ (Fin 3)) = !₂[(u : ℂ).re, (u : ℂ).im, 0] ∧
      (α i u).2 = 1)
    (hβ : ∀ j u, ((β j u).1 : EuclideanSpace ℝ (Fin 3)) = !₂[(u : ℂ).re, (u : ℂ).im, 0] ∧
      (β j u).2 = -1)
    {w : Fin 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
    (hw : ((w 0).1 : EuclideanSpace ℝ (Fin 3)) 2 = 0 ∧ 0 < ((w 0).2 : ℂ).im) :
    IsPointedHeegaardDiagram 1 1
        {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle |
          (p.1 : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0}
        {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle |
          0 ≤ (p.1 : EuclideanSpace ℝ (Fin 3)) 2} α β w ∧
      ¬ IsNicePointedHeegaardDiagram 1 1
        {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle |
          (p.1 : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0}
        {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle |
          0 ≤ (p.1 : EuclideanSpace ℝ (Fin 3)) 2} α β w := by
  have h1 : (w 0).2 ≠ 1 := fun h => by
    rw [h] at hw
    simp at hw
  have h2 : (w 0).2 ≠ -1 := fun h => by
    rw [h] at hw
    simp at hw
  have hne : (1 : Circle) ≠ -1 := fun h => by
    have := congrArg (fun u : Circle => (u : ℂ).re) h
    norm_num at this
  have hα₁ := fun i u => (hα i u).1
  have hα₂ := fun i u => (hα i u).2
  have hβ₁ := fun j u => (hβ j u).1
  have hβ₂ := fun j u => (hβ j u).2
  refine ⟨isPointedHeegaardDiagram_sphereCircle hne hα₁ hα₂ hβ₁ hβ₂ ⟨hw.1, h1, h2⟩, fun h => ?_⟩
  refine not_isNiceDiagram_sphereCircle hα₁ hα₂ hβ₁ hβ₂ ?_ h.2
  rintro _ ⟨i, rfl⟩
  fin_cases i
  exact hw.2

/-- Failing example (existence). The product of the two-sphere and the circle has a pointed
Heegaard diagram of genus one with one basepoint that is not nice: the two parallel equators
above. -/
theorem exists_isPointedHeegaardDiagram_and_not_isNicePointedHeegaardDiagram :
    ∃ (α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)
      (w : Fin 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle),
      IsPointedHeegaardDiagram 1 1
          {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle |
            (p.1 : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0}
          {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle |
            0 ≤ (p.1 : EuclideanSpace ℝ (Fin 3)) 2} α β w ∧
        ¬ IsNicePointedHeegaardDiagram 1 1
          {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle |
            (p.1 : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0}
          {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle |
            0 ≤ (p.1 : EuclideanSpace ℝ (Fin 3)) 2} α β w := by
  obtain ⟨α, β, w, hp, hn, -⟩ := exists_isPointedHeegaardDiagram_sphereCircle
  exact ⟨α, β, w, hp, fun h => hn h.2⟩

end SphereCircle

end Manifold3
