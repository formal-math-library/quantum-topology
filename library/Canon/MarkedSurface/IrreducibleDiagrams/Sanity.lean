/-
Tests for the set of the irreducible diagrams on a marked surface.
-/
import Canon.MarkedSurface.IrreducibleDiagrams
import Canon.MarkedSurface.Skein.Sanity

/-!
# Tests for the irreducible diagrams on a marked surface

* the members of `MarkedSurface.irreducibleDiagrams M` are the subsets with
  `MarkedSurface.IsIrreducible`; in the form of the source: the curve diagrams without crossings
  to which none of the reductions (U), (P), (M) applies;
* examples: the empty diagram; the straight arc between two marked points of the plane; an arc
  between two marked points of the sphere; the unit circle of the plane around two marked
  points, and around any set of marked points of which at least two lie inside;
* diagrams that are not irreducible, one for each number of the complexity and each reduction:
  two great circles that cross; a loop that bounds a disc without marked points (U); a loop
  around a single marked point (P); a loop through a single marked point (M);
* an irreducible diagram is a curve diagram without crossings, a finite union of simple loops
  and of simple arcs between marked points; a disc bounded by an irreducible loop contains at
  least two marked points;
* a homeomorphism carries irreducible diagrams to irreducible diagrams;
* the classes of the irreducible diagrams generate the skein algebra as a ring, and the class of
  every diagram is an integer combination of them.
-/

namespace MarkedSurface.IrreducibleDiagramsSanity

open scoped OnePoint

variable {S : Type*} [TopologicalSpace S]

/-! ### The notion unfolded -/

/-- The irreducible diagrams are the subsets with `MarkedSurface.IsIrreducible`. -/
theorem mem_irreducibleDiagrams_iff (M K : Set S) :
    K ∈ irreducibleDiagrams M ↔ IsIrreducible M K :=
  Iff.rfl

/-- **The form of the source.**  A subset is an irreducible diagram exactly when it is a curve
diagram of complexity `(0, 0)`: it has no crossing, and it has no reducible component, that is,
no loop of it bounds a disc with at most one marked point, none on the loop, that misses the
rest of the diagram, and it has no monogon at a marked point. -/
theorem mem_irreducibleDiagrams_iff_complexity (M K : Set S) :
    K ∈ irreducibleDiagrams M ↔ IsCurveDiagram M K ∧ (∀ p, ¬ IsCrossing M K p) ∧
      (∀ K' P : Set S, P.Subsingleton → ¬ IsLoopRemoval M K K' P) ∧ ¬ HasMonogon M K :=
  isIrreducible_iff_forall_not_isCrossing

/-! ### Examples -/

/-- The empty diagram is irreducible. -/
theorem empty_mem_irreducibleDiagrams (M : Set S) : (∅ : Set S) ∈ irreducibleDiagrams M :=
  isIrreducible_empty M

/-- The straight arc between the two marked points `0` and `1` of the plane is irreducible. -/
theorem segment_mem_irreducibleDiagrams :
    segment ℝ (0 : ℂ) 1 ∈ irreducibleDiagrams ({0, 1} : Set ℂ) :=
  isIrreducible_segment zero_ne_one (by simp) (by simp) fun _ hm _ => hm

/-- On the sphere with the marked points `0` and `∞`, the arc along the positive real half-line
is irreducible. -/
theorem sphere_ray_mem_irreducibleDiagrams :
    ((↑) '' {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} ∪ {∞} : Set (OnePoint ℂ)) ∈
      irreducibleDiagrams ({((0 : ℂ) : OnePoint ℂ), ∞} : Set (OnePoint ℂ)) :=
  isIrreducible_sphere_ray

/-- In the plane with the two marked points `1/2` and `-1/2`, the unit circle is irreducible: the
disc that it bounds contains both marked points. -/
theorem plane_circle_mem_irreducibleDiagrams :
    Metric.sphere (0 : ℂ) 1 ∈ irreducibleDiagrams ({1 / 2, -1 / 2} : Set ℂ) :=
  isIrreducible_plane_circle

/-- The unit circle of the plane, with no marked point on it, is irreducible exactly when at
least two marked points lie in the unit disc. -/
theorem plane_circle_mem_irreducibleDiagrams_iff {M : Set ℂ}
    (hM : M ∩ Metric.sphere (0 : ℂ) 1 = ∅) :
    Metric.sphere (0 : ℂ) 1 ∈ irreducibleDiagrams M ↔
      (Metric.closedBall (0 : ℂ) 1 ∩ M).Nontrivial :=
  isIrreducible_plane_circle_iff hM

/-! ### Diagrams that are not irreducible -/

/-- Two great circles of the sphere that cross: the number of crossings is not `0`. -/
theorem sphere_cross_notMem_irreducibleDiagrams :
    ((↑) '' cross ∪ {∞} : Set (OnePoint ℂ)) ∉ irreducibleDiagrams (∅ : Set (OnePoint ℂ)) :=
  not_isIrreducible_sphere_cross

/-- The unit circle of the plane without marked points bounds a disc without marked points:
reduction (U) applies. -/
theorem plane_circle_notMem_irreducibleDiagrams :
    Metric.sphere (0 : ℂ) 1 ∉ irreducibleDiagrams (∅ : Set ℂ) :=
  not_isIrreducible_plane_circle.1

/-- The unit circle of the plane around the single marked point `0`: reduction (P) applies. -/
theorem plane_circle_punctured_notMem_irreducibleDiagrams :
    Metric.sphere (0 : ℂ) 1 ∉ irreducibleDiagrams ({0} : Set ℂ) :=
  not_isIrreducible_plane_circle_punctured.1

/-- A great circle of the sphere through the single marked point `0` bounds a monogon: reduction
(M) applies. -/
theorem sphere_line_marked_notMem_irreducibleDiagrams :
    ((↑) '' {z : ℂ | z.im = 0} ∪ {∞} : Set (OnePoint ℂ)) ∉
      irreducibleDiagrams ({((0 : ℂ) : OnePoint ℂ)} : Set (OnePoint ℂ)) :=
  not_isIrreducible_sphere_line_marked

/-! ### Properties -/

/-- An irreducible diagram is a curve diagram without crossings. -/
theorem isCurveDiagram_of_mem_irreducibleDiagrams {M K : Set S}
    (h : K ∈ irreducibleDiagrams M) : IsCurveDiagram M K ∧ ∀ p, ¬ IsCrossing M K p :=
  ⟨IsIrreducible.isCurveDiagram h, IsIrreducible.not_isCrossing h⟩

/-- An irreducible diagram is a finite union of simple closed curves that avoid the marked points
and of simple arcs between marked points, any two of which meet at most in marked points. -/
theorem exists_finite_simple_curves_of_mem_irreducibleDiagrams [T2Space S] {M K : Set S}
    (h : K ∈ irreducibleDiagrams M) :
    ∃ 𝒞 : Set (Set S), 𝒞.Finite ∧ ⋃₀ 𝒞 = K ∧
      (∀ C ∈ 𝒞, ∀ C' ∈ 𝒞, C ≠ C' → C ∩ C' ⊆ M) ∧
      ∀ C ∈ 𝒞, (C ∩ M = ∅ ∧ ∃ γ : Circle → S, Topology.IsEmbedding γ ∧ Set.range γ = C) ∨
        ∃ γ : unitInterval → S, Continuous γ ∧ Set.range γ = C ∧ γ 0 ∈ M ∧ γ 1 ∈ M ∧
          (∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ M) ∧
          ∀ s t, γ s = γ t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) :=
  IsIrreducible.exists_finite_simple_curves h

/-- If an irreducible diagram is the boundary circle of a closed disc, the disc contains at least
two marked points. -/
theorem nontrivial_of_isDisk_of_mem_irreducibleDiagrams {M K B : Set S}
    (h : K ∈ irreducibleDiagrams M) (hB : IsDisk B K) : (B ∩ M).Nontrivial :=
  IsIrreducible.nontrivial_of_isDisk h hB

/-- A homeomorphism carries the irreducible diagrams of `(S, M)` to the irreducible diagrams of
the image marked surface. -/
theorem image_mem_irreducibleDiagrams {T : Type*} [TopologicalSpace T] (h : S ≃ₜ T) {M K : Set S}
    (hK : K ∈ irreducibleDiagrams M) : h '' K ∈ irreducibleDiagrams (h '' M) :=
  IsIrreducible.image h hK

/-- The class of every curve diagram is an integer combination of classes of irreducible
diagrams, on a Hausdorff space with a closed set of marked points. -/
theorem mk_mem_span_irreducibleDiagrams [T2Space S] {M K : Set S} (hM : IsClosed M)
    (hK : IsCurveDiagram M K) :
    SkeinAlgebra.mk M K ∈ Submodule.span ℤ (SkeinAlgebra.mk M '' irreducibleDiagrams M) :=
  hK.mk_mem_span_isIrreducible hM

/-- The classes of the irreducible diagrams generate the skein algebra as a ring, on a Hausdorff
space with a closed set of marked points. -/
theorem closure_image_mk_irreducibleDiagrams [T2Space S] {M : Set S} (hM : IsClosed M) :
    Subring.closure (SkeinAlgebra.mk M '' irreducibleDiagrams M) = ⊤ :=
  closure_image_mk_isIrreducible hM

end MarkedSurface.IrreducibleDiagramsSanity
