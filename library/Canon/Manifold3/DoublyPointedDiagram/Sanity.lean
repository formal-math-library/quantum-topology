/-
Tests for doubly-pointed Heegaard diagrams.
-/
import Canon.Manifold3.DoublyPointedDiagram
import Canon.Manifold3.KnotDiagram
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.Manifold3.HeegaardManifold
import Canon.Lemmas.Manifold3.HeegaardDiagram
import Canon.Lemmas.Manifold3.HeegaardSphereCircle
import Canon.Lemmas.Manifold3.PointedHeegaardDiagram
import Canon.Lemmas.Manifold3.AttachingCircles
import Canon.Lemmas.Manifold3.CliffordTorusPoints
import Canon.Lemmas.Manifold3.CliffordKnotDiagram
import Canon.Lemmas.Manifold3.TrefoilDiagram.Diagram
import Canon.Knot.Torus.Witnesses.Trefoil

/-!
# Tests for `Manifold3.IsDoublyPointedHeegaardDiagram`

* The notion written out point by point; its links with the library: two pointed Heegaard
  diagrams with one basepoint each on the same circles, with different basepoints, give a
  doubly-pointed diagram, and conversely when the circles cross transversally; a Heegaard
  diagram compatible with a knot, with one basepoint of each kind, is a doubly-pointed diagram.
* The space and the surface: a space with a doubly-pointed Heegaard diagram is a closed
  connected three-manifold, and the Heegaard surface is a closed surface of genus `g`.
* Symmetries: the two basepoints may be exchanged; the two handlebodies may be exchanged
  together with the two families of circles; homeomorphisms carry diagrams to diagrams.
* The 3-sphere: two points of the equator two-sphere (genus zero); the standard diagram of
  genus one on the Clifford torus, where the doubly-pointed diagrams are described completely;
  the diagram of genus one of the trefoil, whose circles meet in three points.
* The product of the two-sphere and the circle: two parallel equators, which do not meet.
* Not diagrams: equal basepoints; a basepoint on a circle or off the surface; the circles of
  the standard diagram of genus one exchanged.
-/

namespace Manifold3

open Set Topology Metric
open scoped RealInnerProductSpace Manifold

/-! ### The notion written out, links and general properties -/

section General

variable {M : Type*} [TopologicalSpace M] [T2Space M] {g : ℕ} {H₁ H₂ : Set M}
  {α β : Fin g → Circle → M} {w z : M}

/-- The notion written out. The circles and the two points form a doubly-pointed Heegaard
diagram exactly when the circles form a Heegaard diagram, each of the two points lies in both
handlebodies, no circle passes through either point, and the two points are different. -/
theorem isDoublyPointedHeegaardDiagram_iff :
    IsDoublyPointedHeegaardDiagram g H₁ H₂ α β w z ↔
      IsHeegaardDiagram g H₁ H₂ α β ∧ (w ∈ H₁ ∧ w ∈ H₂) ∧ (z ∈ H₁ ∧ z ∈ H₂) ∧
        (∀ i u, α i u ≠ w) ∧ (∀ j u, β j u ≠ w) ∧ (∀ i u, α i u ≠ z) ∧ (∀ j u, β j u ≠ z) ∧
          w ≠ z := by
  have key : ∀ p : M, p ∈ (H₁ ∩ H₂) \ ((⋃ i, range (α i)) ∪ ⋃ j, range (β j)) ↔
      (p ∈ H₁ ∧ p ∈ H₂) ∧ (∀ i u, α i u ≠ p) ∧ ∀ j u, β j u ≠ p := by
    intro p
    simp only [mem_sdiff, mem_inter_iff, mem_union, mem_iUnion, mem_range, not_or, not_exists]
  unfold IsDoublyPointedHeegaardDiagram
  rw [key w, key z]
  tauto

/-- Link (pointed Heegaard diagrams). If the circles form a pointed Heegaard diagram with the
one basepoint `w`, and also with the one basepoint `z`, and the two basepoints are different,
then the circles and the two points form a doubly-pointed Heegaard diagram. -/
theorem isDoublyPointedHeegaardDiagram_of_isPointedHeegaardDiagram {w z : Fin 1 → M}
    (hw : IsPointedHeegaardDiagram g 1 H₁ H₂ α β w)
    (hz : IsPointedHeegaardDiagram g 1 H₁ H₂ α β z) (hne : w 0 ≠ z 0) :
    IsDoublyPointedHeegaardDiagram g H₁ H₂ α β (w 0) (z 0) :=
  ⟨hw.isHeegaardDiagram, (isPointedHeegaardDiagram_one_iff.1 hw).2.2,
    (isPointedHeegaardDiagram_one_iff.1 hz).2.2, hne⟩

/-- Link (pointed Heegaard diagrams, both directions). When a lower circle crosses an upper
circle transversally wherever they meet, the circles and the points `w`, `z` form a
doubly-pointed Heegaard diagram exactly when the circles form a pointed Heegaard diagram with
the basepoint `w`, and one with the basepoint `z`, and `w` is not `z`. -/
theorem isDoublyPointedHeegaardDiagram_iff_isPointedHeegaardDiagram
    (ht : ∀ p ∈ circleSet α ∩ circleSet β,
      ∃ c, IsCrossingChart (H₁ ∩ H₂) (circleSet α) (circleSet β) p c) :
    IsDoublyPointedHeegaardDiagram g H₁ H₂ α β w z ↔
      IsPointedHeegaardDiagram g 1 H₁ H₂ α β ![w] ∧
        IsPointedHeegaardDiagram g 1 H₁ H₂ α β ![z] ∧ w ≠ z := by
  constructor
  · rintro ⟨hD, hw, hz, hne⟩
    exact ⟨isPointedHeegaardDiagram_one_iff.2 ⟨hD, ht, hw⟩,
      isPointedHeegaardDiagram_one_iff.2 ⟨hD, ht, hz⟩, hne⟩
  · rintro ⟨hw, hz, hne⟩
    exact isDoublyPointedHeegaardDiagram_of_isPointedHeegaardDiagram hw hz hne

/-- Link (diagrams of knots). A Heegaard diagram compatible with a knot, with one basepoint of
each kind, is a doubly-pointed Heegaard diagram: forget the knot. -/
theorem IsKnotDiagram.isDoublyPointedHeegaardDiagram {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [ChartedSpace H M] {w z : Fin 1 → M} {K : Knot.Link I M 1}
    (h : IsKnotDiagram g 1 H₁ H₂ α β w z K) :
    IsDoublyPointedHeegaardDiagram g H₁ H₂ α β (w 0) (z 0) :=
  isDoublyPointedHeegaardDiagram_of_isPointedHeegaardDiagram h.isPointed.1 h.isPointed.2
    fun e => disjoint_left.1 h.disjoint_basepoints (mem_range_self 0) (e ▸ mem_range_self 0)

/-- Property (the space). A space with a doubly-pointed Heegaard diagram is a closed connected
three-manifold: it is compact and connected, it has a countable basis of open sets, and each of
its points has a neighbourhood homeomorphic to an open subset of `ℝ³`. -/
theorem IsDoublyPointedHeegaardDiagram.closed_manifold
    (h : IsDoublyPointedHeegaardDiagram g H₁ H₂ α β w z) :
    CompactSpace M ∧ ConnectedSpace M ∧ SecondCountableTopology M ∧
      ∀ x : M, ∃ Ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)), x ∈ Ψ.source :=
  ⟨h.1.isHeegaardSplitting.compactSpace, h.1.isHeegaardSplitting.connectedSpace,
    h.1.isHeegaardSplitting.secondCountableTopology, h.1.isHeegaardSplitting.exists_chart⟩

/-- Property (the surface). The Heegaard surface of a doubly-pointed Heegaard diagram of genus
`g` is a closed surface of genus `g`: it is homeomorphic to the standard closed orientable
surface of genus `g`. -/
theorem IsDoublyPointedHeegaardDiagram.nonempty_homeomorph_surface
    (h : IsDoublyPointedHeegaardDiagram g H₁ H₂ α β w z) :
    Nonempty ((H₁ ∩ H₂ : Set M) ≃ₜ Surface.standard g) :=
  h.1.isHeegaardSplitting.nonempty_homeomorph_inter_standard

/-- Property (the two basepoints may be exchanged). Exchanging the two basepoints of a
doubly-pointed Heegaard diagram gives a doubly-pointed Heegaard diagram; doing so twice gives
the first diagram back. -/
theorem isDoublyPointedHeegaardDiagram_swap :
    IsDoublyPointedHeegaardDiagram g H₁ H₂ α β w z ↔
      IsDoublyPointedHeegaardDiagram g H₁ H₂ α β z w :=
  ⟨fun h => ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.symm⟩, fun h => ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.symm⟩⟩

/-- Property (the two handlebodies may be exchanged). Exchanging the two handlebodies together
with the two families of circles gives a doubly-pointed Heegaard diagram with the same
basepoints. -/
theorem isDoublyPointedHeegaardDiagram_comm :
    IsDoublyPointedHeegaardDiagram g H₁ H₂ α β w z ↔
      IsDoublyPointedHeegaardDiagram g H₂ H₁ β α w z := by
  unfold IsDoublyPointedHeegaardDiagram
  rw [inter_comm H₁ H₂, union_comm (⋃ i, range (α i))]
  exact and_congr_left fun _ => ⟨fun h => h.symm, fun h => h.symm⟩

/-- Property (homeomorphisms). A homeomorphism of the ambient space carries a doubly-pointed
Heegaard diagram to a doubly-pointed Heegaard diagram. -/
theorem IsDoublyPointedHeegaardDiagram.image {N : Type*} [TopologicalSpace N] [T2Space N]
    (h : IsDoublyPointedHeegaardDiagram g H₁ H₂ α β w z) (e : M ≃ₜ N) :
    IsDoublyPointedHeegaardDiagram g (e '' H₁) (e '' H₂) (fun i => e ∘ α i) (fun j => e ∘ β j)
      (e w) (e z) := by
  obtain ⟨hD, ⟨hw1, hw2⟩, ⟨hz1, hz2⟩, hwα, hwβ, hzα, hzβ, hne⟩ :=
    isDoublyPointedHeegaardDiagram_iff.1 h
  exact isDoublyPointedHeegaardDiagram_iff.2 ⟨hD.image e,
    ⟨mem_image_of_mem e hw1, mem_image_of_mem e hw2⟩,
    ⟨mem_image_of_mem e hz1, mem_image_of_mem e hz2⟩,
    fun i u hu => hwα i u (e.injective hu), fun j u hu => hwβ j u (e.injective hu),
    fun i u hu => hzα i u (e.injective hu), fun j u hu => hzβ j u (e.injective hu),
    fun hu => hne (e.injective hu)⟩

/-- Failing example. The two basepoints of a doubly-pointed Heegaard diagram are different: no
point taken twice serves. -/
theorem not_isDoublyPointedHeegaardDiagram_self :
    ¬ IsDoublyPointedHeegaardDiagram g H₁ H₂ α β w w :=
  fun h => h.2.2.2 rfl

/-- Failing example. A point of a lower circle is not the first basepoint of a doubly-pointed
Heegaard diagram. -/
theorem not_isDoublyPointedHeegaardDiagram_of_fst_mem_lower (i : Fin g) (u : Circle) :
    ¬ IsDoublyPointedHeegaardDiagram g H₁ H₂ α β (α i u) z :=
  fun h => (isDoublyPointedHeegaardDiagram_iff.1 h).2.2.2.1 i u rfl

/-- Failing example. A point of an upper circle is not the first basepoint of a doubly-pointed
Heegaard diagram. -/
theorem not_isDoublyPointedHeegaardDiagram_of_fst_mem_upper (j : Fin g) (u : Circle) :
    ¬ IsDoublyPointedHeegaardDiagram g H₁ H₂ α β (β j u) z :=
  fun h => (isDoublyPointedHeegaardDiagram_iff.1 h).2.2.2.2.1 j u rfl

/-- Failing example. A point of a lower circle is not the second basepoint of a doubly-pointed
Heegaard diagram. -/
theorem not_isDoublyPointedHeegaardDiagram_of_snd_mem_lower (i : Fin g) (u : Circle) :
    ¬ IsDoublyPointedHeegaardDiagram g H₁ H₂ α β w (α i u) :=
  fun h => (isDoublyPointedHeegaardDiagram_iff.1 h).2.2.2.2.2.1 i u rfl

/-- Failing example. A point of an upper circle is not the second basepoint of a doubly-pointed
Heegaard diagram. -/
theorem not_isDoublyPointedHeegaardDiagram_of_snd_mem_upper (j : Fin g) (u : Circle) :
    ¬ IsDoublyPointedHeegaardDiagram g H₁ H₂ α β w (β j u) :=
  fun h => (isDoublyPointedHeegaardDiagram_iff.1 h).2.2.2.2.2.2.1 j u rfl

/-- Failing example. A point off the Heegaard surface, in the interior of one of the two
handlebodies, is not a basepoint of a doubly-pointed Heegaard diagram. -/
theorem not_isDoublyPointedHeegaardDiagram_of_notMem_surface
    (h : w ∉ H₁ ∩ H₂ ∨ z ∉ H₁ ∩ H₂) : ¬ IsDoublyPointedHeegaardDiagram g H₁ H₂ α β w z :=
  fun hD => h.elim (fun hw => hw hD.2.1.1) fun hz => hz hD.2.2.1.1

/-- Value (genus zero). A diagram of genus zero has no circles: it is a doubly-pointed Heegaard
diagram exactly when the two pieces form a Heegaard splitting of genus zero, so that the space
is a 3-sphere split into two balls, and the basepoints are two different points of the
splitting sphere. -/
theorem isDoublyPointedHeegaardDiagram_zero_iff {α β : Fin 0 → Circle → M} :
    IsDoublyPointedHeegaardDiagram 0 H₁ H₂ α β w z ↔
      IsHeegaardSplitting 0 H₁ H₂ ∧ w ∈ H₁ ∩ H₂ ∧ z ∈ H₁ ∩ H₂ ∧ w ≠ z := by
  unfold IsDoublyPointedHeegaardDiagram
  rw [isHeegaardDiagram_zero_iff, iUnion_of_empty, iUnion_of_empty, union_empty, sdiff_empty]

end General

/-! ### The 3-sphere -/

/-- Example (the 3-sphere, genus zero). The two closed hemispheres of the 3-sphere, no circles,
and two different points of the equator two-sphere form a doubly-pointed Heegaard diagram. -/
theorem isDoublyPointedHeegaardDiagram_hemispheres
    (α β : Fin 0 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    {w z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hw : ⟪(w : EuclideanSpace ℝ (Fin 4)), EuclideanSpace.single 0 1⟫ = 0)
    (hz : ⟪(z : EuclideanSpace ℝ (Fin 4)), EuclideanSpace.single 0 1⟫ = 0) (hne : w ≠ z) :
    IsDoublyPointedHeegaardDiagram 0
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        0 ≤ ⟪(x : EuclideanSpace ℝ (Fin 4)), EuclideanSpace.single 0 1⟫}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        ⟪(x : EuclideanSpace ℝ (Fin 4)), EuclideanSpace.single 0 1⟫ ≤ 0} α β w z :=
  isDoublyPointedHeegaardDiagram_zero_iff.2
    ⟨isHeegaardSplitting_hemispheres (E := EuclideanSpace ℝ (Fin 4)) (by simp)
      (EuclideanSpace.single 0 1) (by simp), ⟨hw.ge, hw.le⟩, ⟨hz.ge, hz.le⟩, hne⟩

section Clifford

variable {α β : Fin 1 → Circle → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}}

/-- Value (the 3-sphere, genus one: all basepoints of the standard diagram). The Clifford torus
cuts the unit sphere of `ℂ × ℂ` into the solid tori `‖p.1‖ ≤ ‖p.2‖` and `‖p.2‖ ≤ ‖p.1‖`. Take
the lower circle `u ↦ (u, 1) / √2` and the upper circle `u ↦ (1, u) / √2`, which cross once.
The points `(a, b) / √2` and `(c, d) / √2` of the torus, with `a`, `b`, `c`, `d` of modulus
one, make this diagram doubly-pointed exactly when none of `a`, `b`, `c`, `d` is `1` and the
two points are different. -/
theorem isDoublyPointedHeegaardDiagram_clifford_torus_iff
    (hα : ∀ i u, (α i u : ℂ × ℂ) = ((u : ℂ) / √2, ((1 : Circle) : ℂ) / √2))
    (hβ : ∀ j u, (β j u : ℂ × ℂ) = (((1 : Circle) : ℂ) / √2, (u : ℂ) / √2))
    {a b c d : Circle} {w z : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}}
    (hw : (w : ℂ × ℂ) = ((a : ℂ) / √2, (b : ℂ) / √2))
    (hz : (z : ℂ × ℂ) = ((c : ℂ) / √2, (d : ℂ) / √2)) :
    IsDoublyPointedHeegaardDiagram 1
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖}
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}
        α β w z ↔
      a ≠ 1 ∧ b ≠ 1 ∧ c ≠ 1 ∧ d ≠ 1 ∧ (a ≠ c ∨ b ≠ d) := by
  unfold IsDoublyPointedHeegaardDiagram
  have hne : w ≠ z ↔ a ≠ c ∨ b ≠ d := by
    rw [Ne, cliffordTorus_eq_iff hw hz, not_and_or]
  rw [cliffordTorus_mem_sdiff_iff hα hβ hw, cliffordTorus_mem_sdiff_iff hα hβ hz, hne]
  constructor
  · rintro ⟨-, ⟨ha, hb⟩, ⟨hc, hd⟩, h⟩
    exact ⟨ha, hb, hc, hd, h⟩
  · rintro ⟨ha, hb, hc, hd, h⟩
    exact ⟨isHeegaardDiagram_clifford 1 1 hα hβ, ⟨ha, hb⟩, ⟨hc, hd⟩, h⟩

/-- Example (existence, genus one, one crossing). The standard diagram of genus one of the
3-sphere with the basepoints `(-1, -1) / √2` and `(-1, i) / √2` is a doubly-pointed Heegaard
diagram; its two circles meet in exactly one point. -/
theorem exists_isDoublyPointedHeegaardDiagram_clifford_torus :
    ∃ (α β : Fin 1 → Circle → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1})
      (w z : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}),
      (∀ i u, (α i u : ℂ × ℂ) = ((u : ℂ) / √2, ((1 : Circle) : ℂ) / √2)) ∧
      (∀ j u, (β j u : ℂ × ℂ) = (((1 : Circle) : ℂ) / √2, (u : ℂ) / √2)) ∧
      (w : ℂ × ℂ) = (((-1 : Circle) : ℂ) / √2, ((-1 : Circle) : ℂ) / √2) ∧
      (z : ℂ × ℂ) = (((-1 : Circle) : ℂ) / √2, ((Circle.exp (Real.pi / 2) : Circle) : ℂ) / √2) ∧
      IsDoublyPointedHeegaardDiagram 1
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖}
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}
        α β w z ∧
      ∃! p, p ∈ range (α 0) ∩ range (β 0) := by
  obtain ⟨α, hα⟩ := exists_clifford_circle 1
  obtain ⟨β, hβ⟩ := exists_clifford_circle_swap 1
  obtain ⟨γ, hγ⟩ := exists_clifford_circle (-1)
  obtain ⟨δ, hδ⟩ := exists_clifford_circle (Circle.exp (Real.pi / 2))
  have hne : (-1 : Circle) ≠ 1 := fun h => by
    have := congrArg (fun u : Circle => (u : ℂ).re) h
    norm_num at this
  have hI : ((Circle.exp (Real.pi / 2) : Circle) : ℂ) = Complex.I := by
    rw [Circle.coe_exp]
    simp [Complex.exp_mul_I]
  have hne' : Circle.exp (Real.pi / 2) ≠ 1 := fun h => by
    have := congrArg (fun u : Circle => (u : ℂ).re) h
    simp only [hI] at this
    norm_num at this
  have hne'' : (-1 : Circle) ≠ Circle.exp (Real.pi / 2) := fun h => by
    have := congrArg (fun u : Circle => (u : ℂ).re) h
    simp only [hI] at this
    norm_num at this
  refine ⟨α, β, γ 0 (-1), δ 0 (-1), hα, hβ, hγ 0 (-1), hδ 0 (-1),
    (isDoublyPointedHeegaardDiagram_clifford_torus_iff hα hβ (hγ 0 (-1)) (hδ 0 (-1))).2
      ⟨hne, hne, hne, hne', Or.inr hne''⟩, α 0 1, ⟨mem_range_self 1, 1, ?_⟩, ?_⟩
  · exact ((clifford_lower_eq_upper_iff 1 1 hα hβ 0 0 1 1).2 ⟨rfl, rfl⟩).symm
  · rintro _ ⟨⟨u, rfl⟩, v, hv⟩
    rw [((clifford_lower_eq_upper_iff 1 1 hα hβ 0 0 u v).1 hv.symm).1]

/-- Failing example (the circles exchanged). The two circles of the standard diagram of genus
one cannot be exchanged: the circle `u ↦ (u, 1) / √2` bounds a disc in the solid torus
`‖p.1‖ ≤ ‖p.2‖`, and runs once around the other one. So with the circle `u ↦ (1, u) / √2` as
lower circle and the circle `u ↦ (u, 1) / √2` as upper circle, no two points give a
doubly-pointed Heegaard diagram. -/
theorem not_isDoublyPointedHeegaardDiagram_clifford_torus_exchanged
    (hα : ∀ i u, (α i u : ℂ × ℂ) = ((u : ℂ) / √2, ((1 : Circle) : ℂ) / √2))
    (w z : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) :
    ¬ IsDoublyPointedHeegaardDiagram 1
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖}
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}
      β α w z :=
  fun h => not_isHeegaardDiagram_clifford_meridians 1 hα h.1

end Clifford

/-- Example (the source's first example: the trefoil, genus one, three crossings). The 3-sphere
has a doubly-pointed Heegaard diagram of genus one, on the Clifford torus, whose lower circle
meets its upper circle in exactly three points, and which is compatible with a knot isotopic to
the torus knot `T(3, 2)`, the trefoil: the knot passes through the two basepoints. -/
theorem exists_isDoublyPointedHeegaardDiagram_trefoil :
    ∃ (α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (w z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsDoublyPointedHeegaardDiagram 1
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
            (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
            (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}
        α β w z ∧
      (range (α 0) ∩ range (β 0)).ncard = 3 ∧
      ∃ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        (Knot.torusKnot 3 2 (by decide)).IsotopicB K ∧
        IsKnotDiagram 1 1
          {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
            (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
              (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
          {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
            (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
              (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}
          α β ![w] ![z] K :=
  ⟨fun _ => TrefoilDiagram.lowerCircle, fun _ => TrefoilDiagram.upperCircle, _, _,
    TrefoilDiagram.isKnotDiagram.isDoublyPointedHeegaardDiagram,
    TrefoilDiagram.ncard_range_lowerCircle_inter_range_upperCircle, TrefoilDiagram.knot,
    TrefoilDiagram.isotopic_torusKnot_knot, TrefoilDiagram.isKnotDiagram⟩

/-! ### The product of the two-sphere and the circle -/

/-- Example (another three-manifold; circles that do not meet). The equator of the two-sphere
cuts the product of the two-sphere and the circle into the two solid tori over the closed
hemispheres. The equator over a point `a` of the circle as lower circle, the equator over a
point `b` as upper circle, and two different points of the Heegaard torus that lie over
neither `a` nor `b` form a doubly-pointed Heegaard diagram of genus one. For `a ≠ b` the two
circles do not meet, and for `a = b` they coincide. -/
theorem isDoublyPointedHeegaardDiagram_sphere_times_circle (a b : Circle)
    {α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
    (hα₁ : ∀ i u, ((α i u).1 : EuclideanSpace ℝ (Fin 3)) = !₂[(u : ℂ).re, (u : ℂ).im, 0])
    (hα₂ : ∀ i u, (α i u).2 = a)
    (hβ₁ : ∀ j u, ((β j u).1 : EuclideanSpace ℝ (Fin 3)) = !₂[(u : ℂ).re, (u : ℂ).im, 0])
    (hβ₂ : ∀ j u, (β j u).2 = b)
    {w z : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
    (hw : (w.1 : EuclideanSpace ℝ (Fin 3)) 2 = 0) (hz : (z.1 : EuclideanSpace ℝ (Fin 3)) 2 = 0)
    (hwa : w.2 ≠ a) (hwb : w.2 ≠ b) (hza : z.2 ≠ a) (hzb : z.2 ≠ b) (hne : w ≠ z) :
    IsDoublyPointedHeegaardDiagram 1
      {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle |
        (p.1 : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0}
      {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle |
        0 ≤ (p.1 : EuclideanSpace ℝ (Fin 3)) 2} α β w z :=
  isDoublyPointedHeegaardDiagram_iff.2 ⟨isHeegaardDiagram_sphereCircle a b hα₁ hα₂ hβ₁ hβ₂,
    ⟨hw.le, hw.ge⟩, ⟨hz.le, hz.ge⟩, fun i u e => hwa (e ▸ hα₂ i u), fun j u e => hwb (e ▸ hβ₂ j u),
    fun i u e => hza (e ▸ hα₂ i u), fun j u e => hzb (e ▸ hβ₂ j u), hne⟩

end Manifold3
