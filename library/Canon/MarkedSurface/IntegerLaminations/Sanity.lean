/-
Tests for the set of the integer laminations of a marked surface.
-/
import Canon.MarkedSurface.IntegerLaminations
import Canon.MarkedSurface.Lamination.Sanity

/-!
# Tests for the integer laminations of a marked surface

* the members of `MarkedSurface.integerLaminations M` are the weighted collections with
  `MarkedSurface.IsIntegerLamination`; in terms of the pairs `(a, C)` of the collection: every
  curve is an irreducible diagram in one piece, and two different curves meet only in marked
  points and are not ambient isotopic;
* examples: the empty collection; the arc from the marked point `0` to the marked point `1` of
  the plane with the weight `2`; two arcs with a common marked end point, with the weights `2`
  and `3`; a loop of the torus that bounds no disc, with any positive weight;
* collections that are no integer laminations: two arcs that cross, two isotopic arcs, two
  parallel loops of the torus, two arcs with a common end point taken as one curve, a loop that
  bounds a disc with no or with one marked point, a monogon, the empty set as a curve;
* the weights are free: a collection with one curve is an integer lamination whatever its
  positive weight, and leaving out curves or changing weights of an integer lamination gives an
  integer lamination;
* every curve of an integer lamination is a simple loop, the image of an embedding of the circle,
  or a simple arc between marked points; a loop of the lamination is disjoint from its other
  curves;
* a homeomorphism of the surface carries integer laminations to integer laminations.
-/

namespace MarkedSurface.IntegerLaminationsSanity

variable {S : Type*} [TopologicalSpace S]

/-! ### The notion unfolded -/

/-- The integer laminations are the weighted collections of curves with
`MarkedSurface.IsIntegerLamination`. -/
theorem mem_integerLaminations_iff (M : Set S) (μ : Set S →₀ ℕ) :
    μ ∈ integerLaminations M ↔ IsIntegerLamination M μ :=
  Iff.rfl

/-- **The form of the source.**  A collection of pairs `(a, C)`, where `C` runs over the curves
with a positive weight `a = μ C`, is an integer lamination exactly when every curve is an
irreducible diagram that is in one piece away from the marked points, and any two different
curves have only marked points in common and are not ambient isotopic. -/
theorem mem_integerLaminations_iff_pairs (M : Set S) (μ : Set S →₀ ℕ) :
    μ ∈ integerLaminations M ↔
      (∀ C, 0 < μ C → IsIrreducible M C ∧ IsConnected (C \ M)) ∧
        ∀ C C', 0 < μ C → 0 < μ C' → C ≠ C' →
          (∀ p, p ∈ C → p ∈ C' → p ∈ M) ∧ ¬ AmbientIsotopic M C C' := by
  have hs : ∀ C, C ∈ μ.support ↔ 0 < μ C := fun C => by
    rw [Finsupp.mem_support_iff, Nat.pos_iff_ne_zero]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun C hC => h1 C ((hs C).2 hC), fun C C' hC hC' hne => ?_⟩
    obtain ⟨h3, h4⟩ := h2 C ((hs C).2 hC) C' ((hs C').2 hC') hne
    exact ⟨fun p hp hp' => h3 ⟨hp, hp'⟩, h4⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun C hC => h1 C ((hs C).1 hC), fun C hC C' hC' hne => ?_⟩
    obtain ⟨h3, h4⟩ := h2 C C' ((hs C).1 hC) ((hs C').1 hC') hne
    exact ⟨fun p hp => h3 p hp.1 hp.2, h4⟩

/-! ### Examples -/

/-- The empty collection is an integer lamination. -/
theorem zero_mem_integerLaminations (M : Set S) : (0 : Set S →₀ ℕ) ∈ integerLaminations M :=
  LaminationSanity.isIntegerLamination_zero M

/-- The example of the source: the straight arc from the marked point `0` to the marked point `1`
of the plane, with the weight `2`. -/
theorem single_segment_mem_integerLaminations :
    Finsupp.single (segment ℝ (0 : ℂ) 1) 2 ∈ integerLaminations ({0, 1} : Set ℂ) := by
  refine LaminationSanity.IsIntegerLamination.of_support_subset
    LaminationSanity.isIntegerLamination_segment ?_
  rw [Finsupp.support_single _ (by norm_num), Finsupp.support_single _ (by norm_num)]

/-- Two straight arcs from the marked point `0` to the marked points `1` and `i`, with the weights
`2` and `3`: the arcs of an integer lamination may share a marked end point. -/
theorem two_segments_mem_integerLaminations :
    Finsupp.single (segment ℝ (0 : ℂ) 1) 2 + Finsupp.single (segment ℝ (0 : ℂ) Complex.I) 3 ∈
      integerLaminations ({0, 1, Complex.I} : Set ℂ) :=
  LaminationSanity.isIntegerLamination_two_segments

/-- On the torus without marked points the loop `Circle × {1}`, which bounds no disc, with any
positive weight is an integer lamination. -/
theorem torus_loop_mem_integerLaminations {n : ℕ} (hn : n ≠ 0) :
    Finsupp.single {q : Circle × Circle | q.2 = 1} n ∈
      integerLaminations (∅ : Set (Circle × Circle)) :=
  LaminationSanity.isIntegerLamination_torus_loop hn

/-! ### Collections that are no integer laminations -/

/-- Two straight arcs that cross at a point which is not marked. -/
theorem crossing_segments_notMem_integerLaminations :
    Finsupp.single (segment ℝ (-1 : ℂ) 1) 1 + Finsupp.single (segment ℝ (-Complex.I) Complex.I) 1 ∉
      integerLaminations ({1, -1, Complex.I, -Complex.I} : Set ℂ) :=
  LaminationSanity.not_isIntegerLamination_crossing_segments

/-- The straight arc from `0` to `1` and an arc of a parabola between the same marked points do
not meet away from their end points, but they are ambient isotopic: the collection of the two is
no integer lamination, parallel copies of a curve being recorded by its weight. -/
theorem isotopic_arcs_notMem_integerLaminations :
    Finsupp.single (segment ℝ (0 : ℂ) 1) 1 +
        Finsupp.single {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 ∧ z.im = z.re * (1 - z.re)} 1 ∉
      integerLaminations ({0, 1} : Set ℂ) :=
  LaminationSanity.not_isIntegerLamination_isotopic_arcs

/-- Two parallel loops of the torus are disjoint and ambient isotopic: no integer lamination. -/
theorem parallel_loops_notMem_integerLaminations :
    Finsupp.single {q : Circle × Circle | q.2 = 1} 1 +
        Finsupp.single {q : Circle × Circle | q.2 = -1} 1 ∉
      integerLaminations (∅ : Set (Circle × Circle)) :=
  LaminationSanity.not_isIntegerLamination_parallel_loops

/-- Two arcs with a common marked end point, taken together as one curve, are no integer
lamination: a curve of a lamination has one component. -/
theorem union_two_segments_notMem_integerLaminations :
    Finsupp.single (segment ℝ (0 : ℂ) 1 ∪ segment ℝ (0 : ℂ) Complex.I) 1 ∉
      integerLaminations ({0, 1, Complex.I} : Set ℂ) :=
  LaminationSanity.not_isIntegerLamination_union_two_segments

/-- A circle that bounds a disc without marked points, a circle around a single marked point and
a circle through a single marked point are not irreducible: none of them is a curve of an
integer lamination. -/
theorem circle_notMem_integerLaminations :
    Finsupp.single (Metric.sphere (0 : ℂ) 1) 1 ∉ integerLaminations (∅ : Set ℂ) ∧
      Finsupp.single (Metric.sphere (0 : ℂ) 1) 1 ∉ integerLaminations ({0} : Set ℂ) ∧
      Finsupp.single (Metric.sphere (0 : ℂ) 1) 1 ∉ integerLaminations ({1} : Set ℂ) :=
  ⟨LaminationSanity.not_isIntegerLamination_trivial_loop,
    LaminationSanity.not_isIntegerLamination_puncture_loop,
    LaminationSanity.not_isIntegerLamination_monogon⟩

/-- The empty set is not a curve of an integer lamination: the empty lamination is the collection
without curves. -/
theorem single_empty_notMem_integerLaminations (M : Set S) {n : ℕ} (hn : n ≠ 0) :
    Finsupp.single (∅ : Set S) n ∉ integerLaminations M :=
  LaminationSanity.not_isIntegerLamination_single_empty M hn

/-! ### Properties -/

/-- A collection with one curve is an integer lamination exactly when the curve is an irreducible
diagram in one piece, whatever its positive weight. -/
theorem single_mem_integerLaminations_iff {M C : Set S} {n : ℕ} (hn : n ≠ 0) :
    Finsupp.single C n ∈ integerLaminations M ↔ IsIrreducible M C ∧ IsConnected (C \ M) :=
  LaminationSanity.isIntegerLamination_single_iff hn

/-- Leaving out curves of an integer lamination, or changing its positive weights, gives an
integer lamination. -/
theorem mem_integerLaminations_of_support_subset {M : Set S} {μ ν : Set S →₀ ℕ}
    (hμ : μ ∈ integerLaminations M) (h : ν.support ⊆ μ.support) : ν ∈ integerLaminations M :=
  LaminationSanity.IsIntegerLamination.of_support_subset hμ h

/-- The curves of an integer lamination are simple loops and simple arcs: a curve through no
marked point is the image of an embedding of the circle, and a curve through marked points is the
image of a path that starts and ends at marked points, avoids the marked points in between and
is injective except that its two end points may agree. -/
theorem exists_circle_or_path_of_mem_integerLaminations [T2Space S] {M : Set S} {μ : Set S →₀ ℕ}
    (hμ : μ ∈ integerLaminations M) {C : Set S} (hC : μ C ≠ 0) :
    (C ∩ M = ∅ ∧ ∃ γ : Circle → S, Topology.IsEmbedding γ ∧ Set.range γ = C) ∨
      ((C ∩ M).Nonempty ∧ ∃ γ : unitInterval → S, Continuous γ ∧ Set.range γ = C ∧
        γ 0 ∈ M ∧ γ 1 ∈ M ∧ (∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ M) ∧
        ∀ s t, γ s = γ t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) :=
  LaminationSanity.IsIntegerLamination.exists_circle_or_path hμ hC

/-- A loop of an integer lamination, a curve through no marked point, is disjoint from every
other curve of the lamination. -/
theorem disjoint_of_loop_of_mem_integerLaminations {M : Set S} {μ : Set S →₀ ℕ}
    (hμ : μ ∈ integerLaminations M) {C C' : Set S} (hC : μ C ≠ 0) (hC' : μ C' ≠ 0) (hne : C ≠ C')
    (hloop : C ∩ M = ∅) : Disjoint C C' :=
  LaminationSanity.IsIntegerLamination.disjoint_of_loop hμ hC hC' hne hloop

/-- A homeomorphism `h` of the surface carries the integer laminations of `(S, M)` to the integer
laminations of `(S, h '' M)`: every curve is moved by `h` and keeps its weight. -/
theorem mapDomain_image_mem_integerLaminations (h : S ≃ₜ S) {M : Set S} {μ : Set S →₀ ℕ}
    (hμ : μ ∈ integerLaminations M) :
    Finsupp.mapDomain (fun C => h '' C) μ ∈ integerLaminations (h '' M) :=
  LaminationSanity.IsIntegerLamination.mapDomain_image h hμ

end MarkedSurface.IntegerLaminationsSanity
