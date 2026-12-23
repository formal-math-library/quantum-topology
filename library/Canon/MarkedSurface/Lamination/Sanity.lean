/-
Tests for marked surfaces, integer laminations, bangles, bands and bracelets.
-/
import Canon.MarkedSurface.Lamination
import Canon.Lemmas.MarkedSurface.IrreducibleDiagrams
import Canon.Lemmas.MarkedSurface.StarRigidity
import Canon.Lemmas.MarkedSurface.CircleDiagram
import Canon.Lemmas.FurtherNotions.Band.Class
import Canon.Lemmas.FurtherNotions.Bracelet.Class
import Canon.Lemmas.FurtherNotions.Lamination.SeparatedLoops
import Canon.Lemmas.Checks.MarkedSurface.HalfPlaneCharts
import Canon.Lemmas.Checks.MarkedSurface.IrreducibleDiagram
import Canon.Lemmas.Checks.MarkedSurface.LaminationDiagram
import Canon.Lemmas.Checks.MarkedSurface.TorusPositivity
import Canon.MarkedSurface.Skein.Sanity
import Canon.Surface.MappingClassGroup
import Canon.Skein.MarkedSurface
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tests for marked surfaces, integer laminations, bangles, bands and bracelets

Integer laminations: the empty lamination, laminations with one and with two curves, the
freedom in the weights; examples (a loop on the torus that bounds no disc, straight arcs between
marked points of the plane: one arc, two arcs with a common end point) and non-examples (two
parallel loops of the torus, two arcs with a common end point taken as one curve, two arcs that
cross, two isotopic arcs, a loop that bounds a disc with no or with one marked point inside, a
monogon, the empty set as a curve); homeomorphisms carry laminations to laminations; every
curve of a lamination is a simple loop, the image of an embedding of the circle, or a simple arc
between marked points.

Bangles, bands and bracelets: the value `1` on the empty lamination, the values on one loop and
on one arc with a weight, the values on a set that is not a curve diagram (its class is `0`),
the first Chebyshev values, the product rules of the Chebyshev polynomials read on bracelets and
bands of one loop, and multiplicativity over disjoint collections.

Then: the unit circle around two marked points of the plane is an integer lamination; in
the closed disc with four marked points on its boundary, a compact surface with boundary, each
diagonal is an integer lamination and the two diagonals together are not; each pair of
opposite sides of the quadrilateral is an integer lamination, and the product of the bracelets
of the two diagonals is the sum of the bracelets of the two pairs of opposite sides (the Ptolemy
relation).

Bangles, bands and bracelets as diagrams: the bangle of two disjoint curves is the class of
their union (two opposite sides of the quadrilateral in the disc; two parallel copies of a loop
on the torus), the bracelet of weight `2` of a loop is the class of the loop that runs twice
around it, twice the band of weight `2` is the sum of the two ways of joining two strands (both
with no hypothesis for the loop `Circle × {1}` of the torus), and the recursion of the bracelets
read on diagrams.  In general the bracelet of weight `k` of a loop is the class of the curve that
goes `k` times around the loop in an annular neighbourhood and crosses itself `k - 1` times
(Proposition 4.4 of the source), and on an oriented surface every simple loop has such a curve.
On a compact oriented surface it is also the class of every taut loop that is freely homotopic to
the loop run through `k` times (`FurtherNotions.Bracelet.mk_eq_bracelet_of_isTaut`).
The band of weight `k` of a loop is the average of the classes of the diagrams that join the ends of
`k` parallel copies of the loop, cut at a gap, by the `k!` permutations (Proposition 4.8); on an
oriented surface every simple loop has such an average.

Naturality: a homeomorphism that maps the marked points onto themselves induces an automorphism
of the skein algebra that permutes the bracelets, the bands and the bangles of the integer
laminations, and the mapping class group acts in this way (the naturality clause of Theorem 1
of the source).

Marked surfaces, at the end: the plane, the sphere, the torus, the closed annulus and the closed
square with finitely many marked points; infinitely many marked points, a line and three-space
are excluded; every point has a neighbourhood as in the closed half-plane; a marked
surface may have no marked point, or punctures and marked points on the boundary together;
the marked points are isolated; the source assumes that the surface is connected, which is not
asked here: each connected component of a marked surface is open and is a connected marked
surface with the marked points that lie in it, the surfaces of the examples are connected, and
the plane without a line is a marked surface that is not connected; the comparison with the
marked surfaces of Przytycki, Sikora and Muller, whose marked points all lie on the boundary.
-/

namespace LaminationSanity

open MarkedSurface Polynomial

variable {S : Type*} [TopologicalSpace S]

/-! ### Integer laminations -/

/-- The empty collection is an integer lamination. -/
theorem isIntegerLamination_zero (M : Set S) : IsIntegerLamination M 0 := by
  constructor <;> simp

/-- A single curve with a positive weight is an integer lamination exactly when the curve is an
irreducible diagram that is connected away from the marked points; the weight plays no role. -/
theorem isIntegerLamination_single_iff {M C : Set S} {n : ℕ} (hn : n ≠ 0) :
    IsIntegerLamination M (Finsupp.single C n) ↔ IsIrreducible M C ∧ IsConnected (C \ M) := by
  rw [IsIntegerLamination, Finsupp.support_single _ hn]
  constructor
  · intro h
    exact h.1 C (Finset.mem_singleton_self C)
  · intro h
    refine ⟨fun C' hC' => ?_, fun C₁ h₁ C₂ h₂ hne => ?_⟩
    · rw [Finset.mem_singleton.1 hC']
      exact h
    · exact absurd ((Finset.mem_singleton.1 h₁).trans (Finset.mem_singleton.1 h₂).symm) hne

omit [TopologicalSpace S] in
/-- The curves of two different weighted curves. -/
theorem support_single_add_single {C C' : Set S} (h : C ≠ C') {a b : ℕ} (ha : a ≠ 0)
    (hb : b ≠ 0) : (Finsupp.single C a + Finsupp.single C' b).support = {C, C'} := by
  classical
  rw [Finsupp.support_add_eq, Finsupp.support_single _ ha,
    Finsupp.support_single _ hb]
  · rfl
  · rw [Finsupp.support_single _ ha, Finsupp.support_single _ hb]
    exact Finset.disjoint_singleton.2 h

/-- Two different curves with positive weights form an integer lamination exactly when each of
them is a connected irreducible diagram, they meet at most in marked points, and they are not
ambient isotopic. -/
theorem isIntegerLamination_pair_iff {M C C' : Set S} (h : C ≠ C') {a b : ℕ} (ha : a ≠ 0)
    (hb : b ≠ 0) :
    IsIntegerLamination M (Finsupp.single C a + Finsupp.single C' b) ↔
      (IsIrreducible M C ∧ IsConnected (C \ M)) ∧ (IsIrreducible M C' ∧ IsConnected (C' \ M)) ∧
        C ∩ C' ⊆ M ∧ ¬ AmbientIsotopic M C C' := by
  classical
  rw [IsIntegerLamination, support_single_add_single h ha hb]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1 C (by simp), h1 C' (by simp), h2 C (by simp) C' (by simp) h⟩
  · rintro ⟨h1, h2, h3, h4⟩
    have hmem : ∀ D ∈ ({C, C'} : Finset (Set S)), D = C ∨ D = C' := fun D hD => by
      simpa using hD
    refine ⟨fun D hD => ?_, fun D hD D' hD' hne => ?_⟩
    · rcases hmem D hD with rfl | rfl
      · exact h1
      · exact h2
    · rcases hmem D hD with rfl | rfl <;> rcases hmem D' hD' with rfl | rfl
      · exact absurd rfl hne
      · exact ⟨h3, h4⟩
      · exact ⟨Set.inter_comm D' D ▸ h3, fun hiso => h4 (exists_isotopy_symm hiso)⟩
      · exact absurd rfl hne

/-- Being an integer lamination depends only on the set of curves: the weights may be changed
and curves may be left out. -/
theorem IsIntegerLamination.of_support_subset {M : Set S} {μ ν : Set S →₀ ℕ}
    (hμ : IsIntegerLamination M μ) (h : ν.support ⊆ μ.support) : IsIntegerLamination M ν :=
  ⟨fun C hC => hμ.1 C (h hC), fun C hC C' hC' hne => hμ.2 C (h hC) C' (h hC') hne⟩

/-- Every curve of an integer lamination is a curve diagram without crossings. -/
theorem IsIntegerLamination.isCurveDiagram {M : Set S} {μ : Set S →₀ ℕ}
    (hμ : IsIntegerLamination M μ) {C : Set S} (hC : μ C ≠ 0) :
    IsCurveDiagram M C ∧ ∀ p, ¬ IsCrossing M C p := by
  have h := (hμ.1 C (Finsupp.mem_support_iff.2 hC)).1
  refine ⟨h.1, fun p hp => ?_⟩
  obtain ⟨e₁, h₁, h₁0, h₁K⟩ := h.2.1 p hp.1 hp.2.1
  obtain ⟨e₂, h₂, h₂0, h₂K⟩ := hp.2.2
  exact not_line_and_cross e₁ e₂ h₁ h₁0 h₁K h₂ h₂0 h₂K

/-- A loop of an integer lamination, that is a curve through no marked point, is disjoint from
every other curve of the lamination. -/
theorem IsIntegerLamination.disjoint_of_loop {M : Set S} {μ : Set S →₀ ℕ}
    (hμ : IsIntegerLamination M μ) {C C' : Set S} (hC : μ C ≠ 0) (hC' : μ C' ≠ 0) (hne : C ≠ C')
    (hloop : C ∩ M = ∅) : Disjoint C C' := by
  rw [Set.disjoint_iff_inter_eq_empty]
  have h := (hμ.2 C (Finsupp.mem_support_iff.2 hC) C' (Finsupp.mem_support_iff.2 hC') hne).1
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  have : x ∈ C ∩ M := ⟨hx.1, h hx⟩
  rw [hloop] at this
  exact this

/-- The curves of an integer lamination are nonempty. -/
theorem IsIntegerLamination.nonempty {M : Set S} {μ : Set S →₀ ℕ}
    (hμ : IsIntegerLamination M μ) {C : Set S} (hC : μ C ≠ 0) : C.Nonempty :=
  ((hμ.1 C (Finsupp.mem_support_iff.2 hC)).2.nonempty).mono Set.sdiff_subset

/-- The curves of an integer lamination are simple loops and simple arcs: a curve of the
lamination through no marked point is the image of an embedding of the circle, and a curve
through marked points is the image of a path that starts and ends at marked points, avoids the
marked points in between and is injective except that its two end points may agree. -/
theorem IsIntegerLamination.exists_circle_or_path [T2Space S] {M : Set S} {μ : Set S →₀ ℕ}
    (hμ : IsIntegerLamination M μ) {C : Set S} (hC : μ C ≠ 0) :
    (C ∩ M = ∅ ∧ ∃ γ : Circle → S, Topology.IsEmbedding γ ∧ Set.range γ = C) ∨
      ((C ∩ M).Nonempty ∧ ∃ γ : unitInterval → S, Continuous γ ∧ Set.range γ = C ∧
        γ 0 ∈ M ∧ γ 1 ∈ M ∧ (∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ M) ∧
        ∀ s t, γ s = γ t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) := by
  obtain ⟨hdiag, hc⟩ := IsIntegerLamination.isCurveDiagram hμ hC
  have hconn := (hμ.1 C (Finsupp.mem_support_iff.2 hC)).2
  rcases Set.eq_empty_or_nonempty (C ∩ M) with hM | hM
  · refine Or.inl ⟨hM, hdiag.exists_isEmbedding_circle hc hM ?_⟩
    have hCM : C \ M = C := by
      ext x
      exact ⟨fun hx => hx.1, fun hx => ⟨hx, fun hxM =>
        (Set.eq_empty_iff_forall_notMem.1 hM) x ⟨hx, hxM⟩⟩⟩
    rwa [hCM] at hconn
  · exact Or.inr ⟨hM, hdiag.exists_path_range_eq hc hM hconn⟩

/-! ### A loop on the torus -/

/-- On the torus without marked points, the loop `Circle × {1}`, a simple loop that bounds no
disc, with any positive weight is an integer lamination. -/
theorem isIntegerLamination_torus_loop {n : ℕ} (hn : n ≠ 0) :
    IsIntegerLamination (∅ : Set (Circle × Circle))
      (Finsupp.single {q : Circle × Circle | q.2 = 1} n) :=
  (isIntegerLamination_single_iff hn).2 ⟨isIrreducible_torus_loop, isConnected_torus_loop⟩

/-- The two parallel loops `Circle × {1}` and `Circle × {-1}` of the torus are disjoint but
ambient isotopic, so together they are not an integer lamination: parallel copies of a loop are
recorded by its weight. -/
theorem not_isIntegerLamination_parallel_loops :
    ¬ IsIntegerLamination (∅ : Set (Circle × Circle))
      (Finsupp.single {q : Circle × Circle | q.2 = 1} 1 +
        Finsupp.single {q : Circle × Circle | q.2 = -1} 1) := by
  have hne : {q : Circle × Circle | q.2 = 1} ≠ {q : Circle × Circle | q.2 = -1} := by
    intro h
    have h1 : ((1, 1) : Circle × Circle) ∈ {q : Circle × Circle | q.2 = -1} := h ▸ rfl
    have h2 : ((1 : Circle) : ℂ) = ((-1 : Circle) : ℂ) := congrArg (fun z : Circle => (z : ℂ)) h1
    norm_num at h2
  exact fun h => ((isIntegerLamination_pair_iff hne one_ne_zero one_ne_zero).1 h).2.2.2
    ambientIsotopic_torus_loops

/-- With the marked points `(1, i)` and `(1, -i)`, one on either side, the same two loops are two
curves of an integer lamination: they are not isotopic any more.  A homeomorphism that fixes the
marked points still carries one to the other (`FurtherNotions.exists_homeomorph_separated_loops`). -/
theorem isIntegerLamination_separated_loops :
    IsIntegerLamination FurtherNotions.separatingPoints
      (Finsupp.single {q : Circle × Circle | q.2 = 1} 1 +
        Finsupp.single {q : Circle × Circle | q.2 = -1} 1) := by
  refine (isIntegerLamination_pair_iff (fun h => ?_) one_ne_zero one_ne_zero).2
    FurtherNotions.isIrreducible_separated_loops
  have h1 := FurtherNotions.isIrreducible_separated_loops.2.2.2
  rw [h] at h1
  exact h1 (exists_isotopy_refl _ _)

/-- On the torus with the one marked point `(1, 1)` the loop `Circle × {1}` is an arc from the
marked point to itself, and an integer lamination. -/
theorem isIntegerLamination_arc_to_itself {n : ℕ} (hn : n ≠ 0) :
    IsIntegerLamination {((1, 1) : Circle × Circle)}
      (Finsupp.single {q : Circle × Circle | q.2 = 1} n) :=
  have h : ({q : Circle × Circle | q.2 = 1} ∩ {(1, 1)}).Subsingleton :=
    Set.subsingleton_singleton.anti Set.inter_subset_right
  (isIntegerLamination_single_iff hn).2 ⟨FurtherNotions.isIrreducible_torus_loop_of_finite h.finite,
    FurtherNotions.isConnected_torus_loop_diff h⟩

/-! ### Examples and non-examples in the plane -/

/-- The points of the segment from `0` to `1`. -/
theorem mem_segment_zero_one {z : ℂ} :
    z ∈ segment ℝ (0 : ℂ) 1 ↔ z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ 1 := by
  rw [mem_segment_iff_coord zero_ne_one]
  simp

/-- The points of the segment from `0` to `i`. -/
theorem mem_segment_zero_I {z : ℂ} :
    z ∈ segment ℝ (0 : ℂ) Complex.I ↔ z.re = 0 ∧ 0 ≤ z.im ∧ z.im ≤ 1 := by
  rw [mem_segment_iff_coord (by simp [Complex.ext_iff])]
  simp

/-- One straight arc between two marked points of the plane, with weight `5`, is an integer
lamination. -/
theorem isIntegerLamination_segment :
    IsIntegerLamination ({0, 1} : Set ℂ) (Finsupp.single (segment ℝ (0 : ℂ) 1) 5) := by
  have hM : ∀ m ∈ ({0, 1} : Set ℂ), m ∈ segment ℝ (0 : ℂ) 1 → m = 0 ∨ m = 1 := fun m hm _ => hm
  exact (isIntegerLamination_single_iff (by norm_num)).2
    ⟨isIrreducible_segment zero_ne_one (by simp) (by simp) hM,
      isConnected_segment_diff zero_ne_one hM (by simp) (by simp)⟩

/-- Two straight arcs from the marked point `0` to the marked points `1` and `i`, with weights
`2` and `3`, form an integer lamination: arcs of a lamination may share a marked end point. -/
theorem isIntegerLamination_two_segments :
    IsIntegerLamination ({0, 1, Complex.I} : Set ℂ)
      (Finsupp.single (segment ℝ (0 : ℂ) 1) 2 +
        Finsupp.single (segment ℝ (0 : ℂ) Complex.I) 3) := by
  have h0I : (0 : ℂ) ≠ Complex.I := by simp [Complex.ext_iff]
  have h1 : (1 : ℂ) ∉ segment ℝ (0 : ℂ) Complex.I := by
    rw [mem_segment_zero_I]
    simp
  have hI : Complex.I ∉ segment ℝ (0 : ℂ) 1 := by
    rw [mem_segment_zero_one]
    simp
  have hne : segment ℝ (0 : ℂ) 1 ≠ segment ℝ (0 : ℂ) Complex.I := fun h =>
    h1 (h ▸ right_mem_segment ℝ (0 : ℂ) 1)
  have hM : ∀ m ∈ ({0, 1, Complex.I} : Set ℂ), m ∈ segment ℝ (0 : ℂ) 1 → m = 0 ∨ m = 1 := by
    rintro m (rfl | rfl | rfl) hm
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hm hI
  have hM' : ∀ m ∈ ({0, 1, Complex.I} : Set ℂ), m ∈ segment ℝ (0 : ℂ) Complex.I →
      m = 0 ∨ m = Complex.I := by
    rintro m (rfl | rfl | rfl) hm
    · exact Or.inl rfl
    · exact absurd hm h1
    · exact Or.inr rfl
  refine (isIntegerLamination_pair_iff hne (by norm_num) (by norm_num)).2
    ⟨⟨isIrreducible_segment zero_ne_one (by simp) (by simp) hM,
      isConnected_segment_diff zero_ne_one hM (by simp) (by simp)⟩,
    ⟨isIrreducible_segment h0I (by simp) (by simp) hM',
      isConnected_segment_diff h0I hM' (by simp) (by simp)⟩, ?_, ?_⟩
  · rintro z ⟨hz, hz'⟩
    rw [mem_segment_zero_one] at hz
    rw [mem_segment_zero_I] at hz'
    exact Or.inl (Complex.ext hz'.1 hz.1)
  · intro hiso
    have h := hiso.inter_marked_eq
    have : (1 : ℂ) ∈ segment ℝ (0 : ℂ) Complex.I ∩ {0, 1, Complex.I} :=
      h ▸ ⟨right_mem_segment ℝ (0 : ℂ) 1, by simp⟩
    exact h1 this.1

/-- The two straight arcs from the marked point `0` to the marked points `1` and `i`, taken
together as one set with a weight, are not an integer lamination: without the marked points the
set falls into two pieces, so it is two curves and not one.  The same two arcs, each with its
own weight, form the lamination of `isIntegerLamination_two_segments`. -/
theorem not_isIntegerLamination_union_two_segments :
    ¬ IsIntegerLamination ({0, 1, Complex.I} : Set ℂ)
      (Finsupp.single (segment ℝ (0 : ℂ) 1 ∪ segment ℝ (0 : ℂ) Complex.I) 1) := by
  intro h
  have hconn := (((isIntegerLamination_single_iff one_ne_zero).1 h).2).isPreconnected
  have hf : ContinuousOn (fun z : ℂ => z.re - z.im)
      ((segment ℝ (0 : ℂ) 1 ∪ segment ℝ (0 : ℂ) Complex.I) \ {0, 1, Complex.I}) :=
    (Complex.continuous_re.sub Complex.continuous_im).continuousOn
  have ha : (1 / 2 * Complex.I : ℂ) ∈
      (segment ℝ (0 : ℂ) 1 ∪ segment ℝ (0 : ℂ) Complex.I) \ {0, 1, Complex.I} := by
    refine ⟨Or.inr (mem_segment_zero_I.2 (by norm_num)), ?_⟩
    simp [Complex.ext_iff]
  have hb : (1 / 2 : ℂ) ∈
      (segment ℝ (0 : ℂ) 1 ∪ segment ℝ (0 : ℂ) Complex.I) \ {0, 1, Complex.I} := by
    refine ⟨Or.inl (mem_segment_zero_one.2 (by norm_num)), ?_⟩
    simp [Complex.ext_iff]
  obtain ⟨z, ⟨hz, hzM⟩, hz0⟩ := hconn.intermediate_value ha hb hf
    (show (0 : ℝ) ∈ Set.Icc ((1 / 2 * Complex.I : ℂ).re - (1 / 2 * Complex.I : ℂ).im)
      ((1 / 2 : ℂ).re - (1 / 2 : ℂ).im) by norm_num)
  have hz0' : z.re = z.im := sub_eq_zero.1 hz0
  apply hzM
  left
  rcases hz with hz | hz
  · have := mem_segment_zero_one.1 hz
    exact Complex.ext (by rw [hz0', this.1]; simp) (by simpa using this.1)
  · have := mem_segment_zero_I.1 hz
    exact Complex.ext (by simpa using this.1) (by rw [← hz0', this.1]; simp)

/-- Two straight arcs that cross at a point which is not marked do not form an integer
lamination. -/
theorem not_isIntegerLamination_crossing_segments :
    ¬ IsIntegerLamination ({1, -1, Complex.I, -Complex.I} : Set ℂ)
      (Finsupp.single (segment ℝ (-1 : ℂ) 1) 1 +
        Finsupp.single (segment ℝ (-Complex.I) Complex.I) 1) := by
  have h0 : (0 : ℂ) ∈ segment ℝ (-1 : ℂ) 1 :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp⟩
  have h0' : (0 : ℂ) ∈ segment ℝ (-Complex.I) Complex.I :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp⟩
  have h1 : (1 : ℂ) ∉ segment ℝ (-Complex.I) Complex.I := by
    rw [mem_segment_iff_coord (by norm_num [Complex.ext_iff])]
    norm_num
  have hne : segment ℝ (-1 : ℂ) 1 ≠ segment ℝ (-Complex.I) Complex.I := fun h =>
    h1 (h ▸ right_mem_segment ℝ (-1 : ℂ) 1)
  intro h
  have h2 := ((isIntegerLamination_pair_iff hne one_ne_zero one_ne_zero).1 h).2.2.1 ⟨h0, h0'⟩
  norm_num [Complex.ext_iff] at h2

/-- The straight arc from `0` to `1` and the arc of the parabola `y = x (1 - x)` between the
same marked points are disjoint away from their end points, but they are ambient isotopic, so
together they are not an integer lamination: this collection is the straight arc with weight
`2`, written with two different representatives. -/
theorem not_isIntegerLamination_isotopic_arcs :
    ¬ IsIntegerLamination ({0, 1} : Set ℂ)
      (Finsupp.single (segment ℝ (0 : ℂ) 1) 1 +
        Finsupp.single {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 ∧ z.im = z.re * (1 - z.re)} 1) := fun h =>
  ((isIntegerLamination_pair_iff segment_ne_parabola one_ne_zero one_ne_zero).1 h).2.2.2
    ambientIsotopic_segment_parabola

/-- Each of the two isotopic arcs alone, with any positive weight, is an integer lamination. -/
theorem isIntegerLamination_parabola {n : ℕ} (hn : n ≠ 0) :
    IsIntegerLamination ({0, 1} : Set ℂ)
      (Finsupp.single {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 ∧ z.im = z.re * (1 - z.re)} n) :=
  (isIntegerLamination_single_iff hn).2 ⟨isIrreducible_parabola, isConnected_parabola_diff⟩

/-- A homeomorphism `h` of `S` carries the integer laminations of `(S, M)` to the integer
laminations of `(S, h '' M)`: move every curve by `h` and keep its weight. -/
theorem IsIntegerLamination.mapDomain_image (h : S ≃ₜ S) {M : Set S} {μ : Set S →₀ ℕ}
    (hμ : IsIntegerLamination M μ) :
    IsIntegerLamination (h '' M) (Finsupp.mapDomain (fun C => h '' C) μ) := by
  classical
  have hinj : Function.Injective fun C : Set S => h '' C := Set.image_injective.2 h.injective
  have hsupp : ∀ D ∈ (Finsupp.mapDomain (fun C => h '' C) μ).support,
      ∃ C ∈ μ.support, h '' C = D := by
    intro D hD
    rw [Finsupp.mapDomain_support_of_injective hinj] at hD
    simpa using hD
  have hM : h.symm '' (h '' M) = M := by
    rw [← Set.image_comp]
    simp
  refine ⟨fun D hD => ?_, fun D hD D' hD' hne => ?_⟩
  · obtain ⟨C, hC, rfl⟩ := hsupp D hD
    refine ⟨(hμ.1 C hC).1.image h, ?_⟩
    rw [← Set.image_sdiff h.injective]
    exact (hμ.1 C hC).2.image h h.continuous.continuousOn
  · obtain ⟨C, hC, rfl⟩ := hsupp D hD
    obtain ⟨C', hC', rfl⟩ := hsupp D' hD'
    have h2 := hμ.2 C hC C' hC' fun hCC => hne (by rw [hCC])
    refine ⟨?_, fun hiso => h2.2 ?_⟩
    · rw [← Set.image_inter h.injective]
      exact Set.image_mono h2.1
    · have h3 := hiso.image h.symm
      rw [hM] at h3
      have e : ∀ K : Set S, h.symm '' (h '' K) = K := fun K => by
        rw [← Set.image_comp]
        simp
      rwa [e, e] at h3

/-- The closed unit disc of the plane is a closed disc bounded by the unit circle. -/
theorem isDisk_closedBall : IsDisk (Metric.closedBall (0 : ℂ) 1) (Metric.sphere (0 : ℂ) 1) := by
  refine ⟨Subtype.val, Topology.IsEmbedding.subtypeVal, Subtype.range_coe, ?_⟩
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact mem_sphere_zero_iff_norm.2 hw
  · intro hz
    have hz' : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
    exact ⟨⟨z, mem_closedBall_zero_iff.2 hz'.le⟩, hz', rfl⟩

/-- A circle that bounds a disc without marked points is not an integer lamination. -/
theorem not_isIntegerLamination_trivial_loop :
    ¬ IsIntegerLamination (∅ : Set ℂ) (Finsupp.single (Metric.sphere (0 : ℂ) 1) 1) := by
  intro h
  refine ((isIntegerLamination_single_iff one_ne_zero).1 h).1.2.2.1 ∅ ?_
  exact ⟨_, _, isDisk_closedBall, by simp, by simp, by simp, by simp⟩

/-- A circle around a single marked point, which bounds a disc with that marked point alone,
is not an integer lamination. -/
theorem not_isIntegerLamination_puncture_loop :
    ¬ IsIntegerLamination ({0} : Set ℂ) (Finsupp.single (Metric.sphere (0 : ℂ) 1) 1) := by
  intro h
  refine ((isIntegerLamination_single_iff one_ne_zero).1 h).1.2.2.2.1 ∅ 0 ?_
  exact ⟨_, _, isDisk_closedBall, by simp, by simp, by simp, by simp⟩

/-- A circle through a single marked point, which bounds a disc with no other marked point (a
monogon), is not an integer lamination. -/
theorem not_isIntegerLamination_monogon :
    ¬ IsIntegerLamination ({1} : Set ℂ) (Finsupp.single (Metric.sphere (0 : ℂ) 1) 1) := by
  intro h
  refine ((isIntegerLamination_single_iff one_ne_zero).1 h).1.2.2.2.2 ?_
  exact ⟨_, _, ∅, 1, isDisk_closedBall, isClosed_empty, by simp, by simp, by simp, by simp⟩

/-- The empty diagram is not a curve of an integer lamination: the empty lamination is the
collection without curves, not the collection with the empty curve. -/
theorem not_isIntegerLamination_single_empty (M : Set S) {n : ℕ} (hn : n ≠ 0) :
    ¬ IsIntegerLamination M (Finsupp.single (∅ : Set S) n) := fun h =>
  Set.not_nonempty_empty (IsIntegerLamination.nonempty h (C := ∅) (by simpa using hn))

/-! ### Bangles, bands and bracelets -/

/-- The bangle of the empty lamination is `1`. -/
theorem bangle_zero (M : Set S) : bangle M 0 = 1 := Finsupp.prod_zero_index

/-- The band of the empty lamination is `1`. -/
theorem band_zero (M : Set S) : band M 0 = 1 := Finsupp.prod_zero_index

/-- The bracelet of the empty lamination is `1`. -/
theorem bracelet_zero (M : Set S) : bracelet M 0 = 1 := Finsupp.prod_zero_index

/-- The bangle of one curve with weight `n` is the `n`-th power of its class. -/
theorem bangle_single (M C : Set S) (n : ℕ) :
    bangle M (Finsupp.single C n) = SkeinAlgebra.mk M C ^ n :=
  Finsupp.prod_single_index (pow_zero _)

/-- The band of one loop with weight `n` is the Chebyshev polynomial `U_n` of its class
(Proposition 4.8 of the source). -/
theorem band_single_of_loop {M C : Set S} (h : C ∩ M = ∅) (n : ℕ) :
    band M (Finsupp.single C n) = aeval (SkeinAlgebra.mk M C) (Chebyshev.S ℤ n) := by
  rw [band, Finsupp.prod_single_index (by simp), if_pos h]

/-- The bracelet of one loop with weight `n > 0` is the Chebyshev polynomial `T_n` of its class
(Proposition 4.4 of the source). -/
theorem bracelet_single_of_loop {M C : Set S} (h : C ∩ M = ∅) {n : ℕ} (hn : n ≠ 0) :
    bracelet M (Finsupp.single C n) = aeval (SkeinAlgebra.mk M C) (Chebyshev.C ℤ n) := by
  classical
  rw [bracelet, Finsupp.prod, Finsupp.support_single _ hn, Finset.prod_singleton,
    Finsupp.single_eq_same, if_pos h]

/-- The band of one arc with weight `n` is the `n`-th power of its class. -/
theorem band_single_of_arc {M C : Set S} (h : (C ∩ M).Nonempty) (n : ℕ) :
    band M (Finsupp.single C n) = SkeinAlgebra.mk M C ^ n := by
  rw [band, Finsupp.prod_single_index (by simp), if_neg h.ne_empty]

/-- The bracelet of one arc with weight `n` is the `n`-th power of its class. -/
theorem bracelet_single_of_arc {M C : Set S} (h : (C ∩ M).Nonempty) (n : ℕ) :
    bracelet M (Finsupp.single C n) = SkeinAlgebra.mk M C ^ n := by
  rw [bracelet, Finsupp.prod_single_index (by simp [h.ne_empty]), if_neg h.ne_empty]

/-- The value outside the laminations of the source: a set that is not a curve diagram has the
class `0`, so its bangle with a weight `n > 0` is `0`. -/
theorem bangle_single_of_not_isCurveDiagram {M C : Set S} (h : ¬ IsCurveDiagram M C) {n : ℕ}
    (hn : n ≠ 0) : bangle M (Finsupp.single C n) = 0 := by
  rw [bangle_single, SkeinAlgebra.mk_of_not_isCurveDiagram h, zero_pow hn]

/-- With weight `1` the bangle, the band and the bracelet of a curve are its class. -/
theorem bangle_band_bracelet_single_one (M C : Set S) :
    bangle M (Finsupp.single C 1) = SkeinAlgebra.mk M C ∧
      band M (Finsupp.single C 1) = SkeinAlgebra.mk M C ∧
      bracelet M (Finsupp.single C 1) = SkeinAlgebra.mk M C := by
  refine ⟨by simp [bangle_single], ?_, ?_⟩
  · by_cases h : C ∩ M = ∅
    · simp [band_single_of_loop h]
    · simp [band_single_of_arc (Set.nonempty_iff_ne_empty.2 h)]
  · by_cases h : C ∩ M = ∅
    · simp [bracelet_single_of_loop h one_ne_zero]
    · simp [bracelet_single_of_arc (Set.nonempty_iff_ne_empty.2 h)]

/-- Example 4.2 of the source: for a loop `L`, `Band_2(L) = ⟨L⟩² - 1`. -/
theorem band_loop_two {M C : Set S} (h : C ∩ M = ∅) :
    band M (Finsupp.single C 2) = SkeinAlgebra.mk M C ^ 2 - 1 := by
  simp [band_single_of_loop h, Chebyshev.S_two]

/-- Example 4.2 of the source: for a loop `L`, `Brac_2(L) = ⟨L⟩² - 2`. -/
theorem bracelet_loop_two {M C : Set S} (h : C ∩ M = ∅) :
    bracelet M (Finsupp.single C 2) = SkeinAlgebra.mk M C ^ 2 - 2 := by
  simp [bracelet_single_of_loop h, Chebyshev.C_two, map_ofNat]

/-- The values outside the laminations of the source, on a set that is not a curve diagram and
contains no marked point: a single point of the plane, with the weight `2`.  The same products
are taken with the class `0`: the bangle is `0 ^ 2 = 0`, the band is `U_2(0) = -1` and the
bracelet is `T_2(0) = -2`. -/
theorem bangle_band_bracelet_plane_point :
    bangle (∅ : Set ℂ) (Finsupp.single {0} 2) = 0 ∧
      band (∅ : Set ℂ) (Finsupp.single {0} 2) = -1 ∧
      bracelet (∅ : Set ℂ) (Finsupp.single {0} 2) = -2 := by
  have h0 : SkeinAlgebra.mk (∅ : Set ℂ) {0} = 0 :=
    SkeinAlgebra.mk_of_not_isCurveDiagram not_isCurveDiagram_plane_point
  refine ⟨bangle_single_of_not_isCurveDiagram not_isCurveDiagram_plane_point two_ne_zero, ?_, ?_⟩
  · rw [band_loop_two (Set.inter_empty _), h0]
    norm_num
  · rw [bracelet_loop_two (Set.inter_empty _), h0]
    norm_num

/-- For a loop, the bracelet of weight `2` is the band of weight `2` minus `1` and the bangle
of weight `2` minus `2`. -/
theorem bracelet_loop_two_eq {M C : Set S} (h : C ∩ M = ∅) :
    bracelet M (Finsupp.single C 2) = band M (Finsupp.single C 2) - 1 ∧
      bracelet M (Finsupp.single C 2) = bangle M (Finsupp.single C 2) - 2 := by
  rw [bracelet_loop_two h, band_loop_two h, bangle_single]
  exact ⟨by ring, rfl⟩

/-- For a loop `L`, `Band_3(L) = ⟨L⟩³ - 2⟨L⟩` and `Brac_3(L) = ⟨L⟩³ - 3⟨L⟩`. -/
theorem band_bracelet_loop_three {M C : Set S} (h : C ∩ M = ∅) :
    band M (Finsupp.single C 3) = SkeinAlgebra.mk M C ^ 3 - 2 * SkeinAlgebra.mk M C ∧
      bracelet M (Finsupp.single C 3) = SkeinAlgebra.mk M C ^ 3 - 3 * SkeinAlgebra.mk M C := by
  constructor
  · rw [band_single_of_loop h]
    have : Chebyshev.S ℤ ((3 : ℕ) : ℤ) = X ^ 3 - 2 * X := by
      have h3 := Chebyshev.S_add_two ℤ 1
      norm_num [Chebyshev.S_two, Chebyshev.S_one] at h3
      rw [show ((3 : ℕ) : ℤ) = 3 by norm_num, h3]
      ring
    rw [this]
    simp [map_ofNat]
  · rw [bracelet_single_of_loop h (by norm_num)]
    have : Chebyshev.C ℤ ((3 : ℕ) : ℤ) = X ^ 3 - 3 * X := by
      have h3 := Chebyshev.C_add_two ℤ 1
      norm_num [Chebyshev.C_two, Chebyshev.C_one] at h3
      rw [show ((3 : ℕ) : ℤ) = 3 by norm_num, h3]
      ring
    rw [this]
    simp [map_ofNat]

/-- Equation 7 of the source for bracelets of one loop: for `k > l > 0`,
`Brac_k(L) Brac_l(L) = Brac_(k+l)(L) + Brac_(k-l)(L)`. -/
theorem bracelet_loop_mul {M C : Set S} (h : C ∩ M = ∅) {k l : ℕ} (hl : l ≠ 0) (hkl : l < k) :
    bracelet M (Finsupp.single C k) * bracelet M (Finsupp.single C l) =
      bracelet M (Finsupp.single C (k + l)) + bracelet M (Finsupp.single C (k - l)) := by
  rw [bracelet_single_of_loop h (by omega), bracelet_single_of_loop h hl,
    bracelet_single_of_loop h (by omega), bracelet_single_of_loop h (by omega), ← map_mul,
    ← map_add]
  congr 1
  rw [Chebyshev.C_mul_C]
  push_cast [Nat.cast_sub hkl.le]
  rfl

/-- Equation 7 of the source for equal weights: `Brac_k(L)² = Brac_(2k)(L) + 2`. -/
theorem bracelet_loop_sq {M C : Set S} (h : C ∩ M = ∅) {k : ℕ} (hk : k ≠ 0) :
    bracelet M (Finsupp.single C k) ^ 2 = bracelet M (Finsupp.single C (2 * k)) + 2 := by
  rw [bracelet_single_of_loop h hk, bracelet_single_of_loop h (by omega), sq, ← map_mul,
    Chebyshev.C_mul_C, sub_self, Chebyshev.C_zero, map_add, map_ofNat]
  congr 3
  push_cast
  ring

/-- The recurrence of the Chebyshev polynomials `U_n` (Equation 11 of the source, the case
`l = 1` of Equation 12) for bands of one loop:
`Band_k(L) ⟨L⟩ = Band_(k+1)(L) + Band_(k-1)(L)` for `k > 0`. -/
theorem band_loop_mul {M C : Set S} (h : C ∩ M = ∅) {k : ℕ} (hk : k ≠ 0) :
    band M (Finsupp.single C k) * SkeinAlgebra.mk M C =
      band M (Finsupp.single C (k + 1)) + band M (Finsupp.single C (k - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [band_single_of_loop h, band_single_of_loop h, band_single_of_loop h]
  have h2 := Chebyshev.S_add_two ℤ (m : ℤ)
  have e1 : (((m + 1 + 1 : ℕ) : ℤ)) = (m : ℤ) + 2 := by push_cast; ring
  have e2 : (((m + 1 - 1 : ℕ) : ℤ)) = (m : ℤ) := by simp
  rw [Nat.succ_eq_add_one, e1, e2, h2]
  simp only [map_sub, map_mul, aeval_X]
  push_cast
  ring

/-- The bangle is multiplicative: the bangle of a sum of weighted collections is the product of
their bangles. -/
theorem bangle_add (M : Set S) (μ ν : Set S →₀ ℕ) :
    bangle M (μ + ν) = bangle M μ * bangle M ν :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _

/-- The band of the union of two collections without common curves is the product of their
bands. -/
theorem band_add {M : Set S} {μ ν : Set S →₀ ℕ} (h : Disjoint μ.support ν.support) :
    band M (μ + ν) = band M μ * band M ν := by
  classical
  exact Finsupp.prod_add_index_of_disjoint h _

/-- The bracelet of the union of two collections without common curves is the product of their
bracelets. -/
theorem bracelet_add {M : Set S} {μ ν : Set S →₀ ℕ} (h : Disjoint μ.support ν.support) :
    bracelet M (μ + ν) = bracelet M μ * bracelet M ν := by
  classical
  exact Finsupp.prod_add_index_of_disjoint h _

/-- On a collection of arcs, that is of curves each through some marked point, the band and the
bracelet are the bangle. -/
theorem band_bracelet_eq_bangle_of_arcs {M : Set S} {μ : Set S →₀ ℕ}
    (h : ∀ C, μ C ≠ 0 → (C ∩ M).Nonempty) : band M μ = bangle M μ ∧ bracelet M μ = bangle M μ := by
  constructor <;>
  · refine Finset.prod_congr rfl fun C hC => ?_
    dsimp only
    rw [if_neg (h C (Finsupp.mem_support_iff.1 hC)).ne_empty]

/-- The three elements labelled by the loop `Circle × {1}` of the torus with weight `2`: its
square, its square minus `1` and its square minus `2`. -/
theorem bangle_band_bracelet_torus_loop :
    bangle (∅ : Set (Circle × Circle)) (Finsupp.single {q : Circle × Circle | q.2 = 1} 2) =
        SkeinAlgebra.mk ∅ {q : Circle × Circle | q.2 = 1} ^ 2 ∧
      band (∅ : Set (Circle × Circle)) (Finsupp.single {q : Circle × Circle | q.2 = 1} 2) =
        SkeinAlgebra.mk ∅ {q : Circle × Circle | q.2 = 1} ^ 2 - 1 ∧
      bracelet (∅ : Set (Circle × Circle)) (Finsupp.single {q : Circle × Circle | q.2 = 1} 2) =
        SkeinAlgebra.mk ∅ {q : Circle × Circle | q.2 = 1} ^ 2 - 2 :=
  ⟨bangle_single _ _ _, band_loop_two (Set.inter_empty _), bracelet_loop_two (Set.inter_empty _)⟩

/-- The three elements labelled by the lamination of the plane made of the arcs from `0` to `1`
and from `0` to `i` with weights `2` and `3`. -/
theorem bangle_band_bracelet_two_segments :
    bangle ({0, 1, Complex.I} : Set ℂ)
        (Finsupp.single (segment ℝ (0 : ℂ) 1) 2 + Finsupp.single (segment ℝ (0 : ℂ) Complex.I) 3) =
      SkeinAlgebra.mk {0, 1, Complex.I} (segment ℝ (0 : ℂ) 1) ^ 2 *
        SkeinAlgebra.mk {0, 1, Complex.I} (segment ℝ (0 : ℂ) Complex.I) ^ 3 ∧
    band ({0, 1, Complex.I} : Set ℂ)
        (Finsupp.single (segment ℝ (0 : ℂ) 1) 2 + Finsupp.single (segment ℝ (0 : ℂ) Complex.I) 3) =
      SkeinAlgebra.mk {0, 1, Complex.I} (segment ℝ (0 : ℂ) 1) ^ 2 *
        SkeinAlgebra.mk {0, 1, Complex.I} (segment ℝ (0 : ℂ) Complex.I) ^ 3 ∧
    bracelet ({0, 1, Complex.I} : Set ℂ)
        (Finsupp.single (segment ℝ (0 : ℂ) 1) 2 + Finsupp.single (segment ℝ (0 : ℂ) Complex.I) 3) =
      SkeinAlgebra.mk {0, 1, Complex.I} (segment ℝ (0 : ℂ) 1) ^ 2 *
        SkeinAlgebra.mk {0, 1, Complex.I} (segment ℝ (0 : ℂ) Complex.I) ^ 3 := by
  have hb : bangle ({0, 1, Complex.I} : Set ℂ)
        (Finsupp.single (segment ℝ (0 : ℂ) 1) 2 + Finsupp.single (segment ℝ (0 : ℂ) Complex.I) 3) =
      SkeinAlgebra.mk {0, 1, Complex.I} (segment ℝ (0 : ℂ) 1) ^ 2 *
        SkeinAlgebra.mk {0, 1, Complex.I} (segment ℝ (0 : ℂ) Complex.I) ^ 3 := by
    rw [bangle_add, bangle_single, bangle_single]
  have harcs := band_bracelet_eq_bangle_of_arcs (M := ({0, 1, Complex.I} : Set ℂ))
    (μ := Finsupp.single (segment ℝ (0 : ℂ) 1) 2 + Finsupp.single (segment ℝ (0 : ℂ) Complex.I) 3)
    fun C hC => by
      have hC' : C = segment ℝ (0 : ℂ) 1 ∨ C = segment ℝ (0 : ℂ) Complex.I := by
        by_contra hne
        rw [not_or] at hne
        exact hC (by simp [hne.1, hne.2])
      rcases hC' with rfl | rfl
      · exact ⟨0, left_mem_segment ℝ _ _, by simp⟩
      · exact ⟨0, left_mem_segment ℝ _ _, by simp⟩
  exact ⟨hb, harcs.1.trans hb, harcs.2.trans hb⟩

/-! ### A loop around two marked points -/

/-- In the plane with the two marked points `1/2` and `-1/2`, the unit circle, a simple loop
around both, with any positive weight is an integer lamination: the disc that it bounds
contains two marked points. -/
theorem isIntegerLamination_plane_circle {n : ℕ} (hn : n ≠ 0) :
    IsIntegerLamination ({1 / 2, -1 / 2} : Set ℂ)
      (Finsupp.single (Metric.sphere (0 : ℂ) 1) n) := by
  have hM : ({1 / 2, -1 / 2} : Set ℂ) ∩ Metric.sphere (0 : ℂ) 1 = ∅ := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      mem_sphere_zero_iff_norm, Set.mem_empty_iff_false, iff_false, not_and]
    rintro (rfl | rfl) <;> norm_num
  refine (isIntegerLamination_single_iff hn).2
    ⟨isIrreducible_unit_circle hM (a := 1 / 2) (b := -1 / 2) (by norm_num) ?_ ?_,
      isConnected_unit_circle_diff hM⟩
  · exact ⟨by simp [Metric.mem_closedBall]; norm_num, by simp⟩
  · exact ⟨by simp [Metric.mem_closedBall]; norm_num, by simp⟩

/-! ### The closed disc with four marked points on its boundary -/

/-- The four marked points `1`, `i`, `-1`, `-i` on the boundary of the closed unit disc. -/
def discMarked : Set (Metric.closedBall (0 : ℂ) 1) :=
  {x | (x : ℂ) = 1 ∨ (x : ℂ) = Complex.I ∨ (x : ℂ) = -1 ∨ (x : ℂ) = -Complex.I}

/-- The broken line in the closed unit disc from `a` through `a / 2` and `b / 2` to `b`.  For
`a` among `1`, `-1` and `b` among `i`, `-i` it is a simple arc between two neighbouring marked
points, isotopic to a side of the quadrilateral with the four marked points as vertices. -/
def discSide (a b : ℂ) : Set (Metric.closedBall (0 : ℂ) 1) :=
  {x | (x : ℂ) ∈ segment ℝ a (a / 2) ∪ segment ℝ (a / 2) (b / 2) ∪ segment ℝ (b / 2) b}

/-- In the closed unit disc with the four marked points `1`, `i`, `-1`, `-i` on its boundary,
the diagonal from `-1` to `1` with any positive weight is an integer lamination: a simple arc
between two marked points of the boundary. -/
theorem isIntegerLamination_disc_diagonal {n : ℕ} (hn : n ≠ 0) :
    IsIntegerLamination discMarked
      (Finsupp.single {x : Metric.closedBall (0 : ℂ) 1 | (x : ℂ).im = 0} n) := by
  unfold discMarked
  have hM : ∀ x : Metric.closedBall (0 : ℂ) 1, (∃ s : ℝ, (x : ℂ) = s * 1) →
      (x ∈ {x : Metric.closedBall (0 : ℂ) 1 |
        (x : ℂ) = 1 ∨ (x : ℂ) = Complex.I ∨ (x : ℂ) = -1 ∨ (x : ℂ) = -Complex.I} ↔
        (x : ℂ) = 1 ∨ (x : ℂ) = -1) := by
    rintro x ⟨s, hs⟩
    constructor
    · rintro (h | h | h | h)
      · exact Or.inl h
      · rw [hs] at h
        simp [Complex.ext_iff] at h
      · exact Or.inr h
      · rw [hs] at h
        simp [Complex.ext_iff] at h
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
  rw [← diameter_one]
  exact (isIntegerLamination_single_iff hn).2
    ⟨isIrreducible_diameter (by simp) hM, isConnected_diameter_diff (by simp) hM⟩

/-- In the same marked disc the other diagonal, from `-i` to `i`, is an integer lamination as
well. -/
theorem isIntegerLamination_disc_antidiagonal {n : ℕ} (hn : n ≠ 0) :
    IsIntegerLamination discMarked
      (Finsupp.single {x : Metric.closedBall (0 : ℂ) 1 | (x : ℂ).re = 0} n) := by
  unfold discMarked
  have hM : ∀ x : Metric.closedBall (0 : ℂ) 1, (∃ s : ℝ, (x : ℂ) = s * Complex.I) →
      (x ∈ {x : Metric.closedBall (0 : ℂ) 1 |
        (x : ℂ) = 1 ∨ (x : ℂ) = Complex.I ∨ (x : ℂ) = -1 ∨ (x : ℂ) = -Complex.I} ↔
        (x : ℂ) = Complex.I ∨ (x : ℂ) = -Complex.I) := by
    rintro x ⟨s, hs⟩
    constructor
    · rintro (h | h | h | h)
      · rw [hs] at h
        simp [Complex.ext_iff] at h
      · exact Or.inl h
      · rw [hs] at h
        simp [Complex.ext_iff] at h
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
  rw [← diameter_I]
  exact (isIntegerLamination_single_iff hn).2
    ⟨isIrreducible_diameter (by simp) hM, isConnected_diameter_diff (by simp) hM⟩

/-- The two diagonals of the marked disc cross at the centre, which is not marked, so together
they do not form an integer lamination. -/
theorem not_isIntegerLamination_disc_diagonals :
    ¬ IsIntegerLamination discMarked
      (Finsupp.single {x : Metric.closedBall (0 : ℂ) 1 | (x : ℂ).im = 0} 1 +
        Finsupp.single {x : Metric.closedBall (0 : ℂ) 1 | (x : ℂ).re = 0} 1) := by
  unfold discMarked
  have h1mem : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  have h0mem : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  have hne : {x : Metric.closedBall (0 : ℂ) 1 | (x : ℂ).im = 0} ≠
      {x : Metric.closedBall (0 : ℂ) 1 | (x : ℂ).re = 0} := by
    intro h
    have h1 : (⟨1, h1mem⟩ : Metric.closedBall (0 : ℂ) 1) ∈
        {x : Metric.closedBall (0 : ℂ) 1 | (x : ℂ).im = 0} := by
      change (1 : ℂ).im = 0
      simp
    rw [h] at h1
    change (1 : ℂ).re = 0 at h1
    simp at h1
  intro h
  have h2 := ((isIntegerLamination_pair_iff hne one_ne_zero one_ne_zero).1 h).2.2.1
    (show (⟨0, h0mem⟩ : Metric.closedBall (0 : ℂ) 1) ∈ _ from ⟨by simp, by simp⟩)
  change (0 : ℂ) = 1 ∨ (0 : ℂ) = Complex.I ∨ (0 : ℂ) = -1 ∨ (0 : ℂ) = -Complex.I at h2
  simp [Complex.ext_iff] at h2

/-! ### The Ptolemy relation in the marked disc -/

/-- The four marked points `1`, `i`, `-1`, `-i` of the closed unit disc lie on the unit
circle. -/
theorem norm_eq_one_of_mem_disc_four (x : Metric.closedBall (0 : ℂ) 1)
    (hx : x ∈ {x : Metric.closedBall (0 : ℂ) 1 |
      (x : ℂ) = 1 ∨ (x : ℂ) = Complex.I ∨ (x : ℂ) = -1 ∨ (x : ℂ) = -Complex.I}) :
    ‖(x : ℂ)‖ = 1 := by
  rcases hx with h | h | h | h <;> simp [h]

/-- In the closed unit disc, the broken line from the sign `σ` through `σ / 2` and `τ i / 2` to
`τ i` does not meet the opposite broken line, from `-σ` through `-σ / 2` and `-τ i / 2` to
`-τ i`. -/
theorem disc_brokenLine_disjoint_neg {σ τ : ℝ} (hσ : σ ^ 2 = 1) (hτ : τ ^ 2 = 1)
    (x : Metric.closedBall (0 : ℂ) 1)
    (hx : (x : ℂ) ∈ segment ℝ (σ : ℂ) ((σ : ℂ) / 2) ∪
      segment ℝ ((σ : ℂ) / 2) ((τ : ℂ) * Complex.I / 2) ∪
      segment ℝ ((τ : ℂ) * Complex.I / 2) ((τ : ℂ) * Complex.I)) :
    (x : ℂ) ∉ segment ℝ ((-σ : ℝ) : ℂ) (((-σ : ℝ) : ℂ) / 2) ∪
      segment ℝ (((-σ : ℝ) : ℂ) / 2) (((-τ : ℝ) : ℂ) * Complex.I / 2) ∪
      segment ℝ (((-τ : ℝ) : ℂ) * Complex.I / 2) (((-τ : ℝ) : ℂ) * Complex.I) := by
  intro hx'
  have h1 := half_le_of_mem_brokenLine hσ hτ hx
  have h2 := half_le_of_mem_brokenLine (σ := -σ) (τ := -τ) (by rw [neg_sq, hσ])
    (by rw [neg_sq, hτ]) hx'
  linarith

/-- The end point `σ` of the broken line from the sign `σ` to `τ i` is a point of the closed
unit disc. -/
theorem ofReal_mem_closedBall_of_sq_eq_one {σ : ℝ} (hσ : σ ^ 2 = 1) :
    (σ : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
  rcases sq_eq_one_iff.1 hσ with rfl | rfl <;> simp

/-- Two opposite broken lines in the closed unit disc are different sets. -/
theorem disc_brokenLine_ne_neg {σ τ : ℝ} (hσ : σ ^ 2 = 1) (hτ : τ ^ 2 = 1) :
    {x : Metric.closedBall (0 : ℂ) 1 | (x : ℂ) ∈
        segment ℝ (σ : ℂ) ((σ : ℂ) / 2) ∪
          segment ℝ ((σ : ℂ) / 2) ((τ : ℂ) * Complex.I / 2) ∪
          segment ℝ ((τ : ℂ) * Complex.I / 2) ((τ : ℂ) * Complex.I)} ≠
      {x : Metric.closedBall (0 : ℂ) 1 | (x : ℂ) ∈
        segment ℝ ((-σ : ℝ) : ℂ) (((-σ : ℝ) : ℂ) / 2) ∪
          segment ℝ (((-σ : ℝ) : ℂ) / 2) (((-τ : ℝ) : ℂ) * Complex.I / 2) ∪
          segment ℝ (((-τ : ℝ) : ℂ) * Complex.I / 2) (((-τ : ℝ) : ℂ) * Complex.I)} := by
  intro h
  have hσC : (⟨(σ : ℂ), ofReal_mem_closedBall_of_sq_eq_one hσ⟩ : Metric.closedBall (0 : ℂ) 1) ∈
      {x : Metric.closedBall (0 : ℂ) 1 | (x : ℂ) ∈ segment ℝ (σ : ℂ) ((σ : ℂ) / 2) ∪
        segment ℝ ((σ : ℂ) / 2) ((τ : ℂ) * Complex.I / 2) ∪
        segment ℝ ((τ : ℂ) * Complex.I / 2) ((τ : ℂ) * Complex.I)} :=
    Or.inl (Or.inl (left_mem_segment ℝ _ _))
  have hσC' := hσC
  rw [h] at hσC'
  exact disc_brokenLine_disjoint_neg hσ hτ _ hσC hσC'

/-- In the closed unit disc with the four marked points `1`, `i`, `-1`, `-i`, two opposite sides
of the quadrilateral with any positive weights form an integer lamination: the broken line
from the sign `σ` through `σ / 2` and `τ i / 2` to `τ i` and the broken line from `-σ` through
`-σ / 2` and `-τ i / 2` to `-τ i` are disjoint simple arcs with different end points. -/
theorem isIntegerLamination_disc_opposite_sides {σ τ : ℝ} (hσ : σ ^ 2 = 1) (hτ : τ ^ 2 = 1)
    {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsIntegerLamination discMarked
      (Finsupp.single (discSide (σ : ℂ) ((τ : ℂ) * Complex.I)) a +
        Finsupp.single (discSide ((-σ : ℝ) : ℂ) (((-τ : ℝ) : ℂ) * Complex.I)) b) := by
  unfold discMarked discSide
  have hσ' : (-σ) ^ 2 = 1 := by rw [neg_sq, hσ]
  have hτ' : (-τ) ^ 2 = 1 := by rw [neg_sq, hτ]
  have h4 : ∀ x : Metric.closedBall (0 : ℂ) 1,
      (x : ℂ) = 1 ∨ (x : ℂ) = Complex.I ∨ (x : ℂ) = -1 ∨ (x : ℂ) = -Complex.I →
      x ∈ {x : Metric.closedBall (0 : ℂ) 1 |
        (x : ℂ) = 1 ∨ (x : ℂ) = Complex.I ∨ (x : ℂ) = -1 ∨ (x : ℂ) = -Complex.I} :=
    fun x h => h
  have hσmem := ofReal_mem_closedBall_of_sq_eq_one hσ
  have hσM : (⟨(σ : ℂ), hσmem⟩ : Metric.closedBall (0 : ℂ) 1) ∈
      {x : Metric.closedBall (0 : ℂ) 1 |
        (x : ℂ) = 1 ∨ (x : ℂ) = Complex.I ∨ (x : ℂ) = -1 ∨ (x : ℂ) = -Complex.I} := by
    rcases sq_eq_one_iff.1 hσ with rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inr (Or.inl (by simp)))
  have hσC : (⟨(σ : ℂ), hσmem⟩ : Metric.closedBall (0 : ℂ) 1) ∈
      {x : Metric.closedBall (0 : ℂ) 1 | (x : ℂ) ∈ segment ℝ (σ : ℂ) ((σ : ℂ) / 2) ∪
        segment ℝ ((σ : ℂ) / 2) ((τ : ℂ) * Complex.I / 2) ∪
        segment ℝ ((τ : ℂ) * Complex.I / 2) ((τ : ℂ) * Complex.I)} :=
    Or.inl (Or.inl (left_mem_segment ℝ _ _))
  refine (isIntegerLamination_pair_iff (disc_brokenLine_ne_neg hσ hτ) ha hb).2
    ⟨⟨isIrreducible_disc_brokenLine norm_eq_one_of_mem_disc_four h4 hσ hτ,
        isConnected_disc_brokenLine_diff norm_eq_one_of_mem_disc_four hσ hτ⟩,
      ⟨isIrreducible_disc_brokenLine norm_eq_one_of_mem_disc_four h4 hσ' hτ',
        isConnected_disc_brokenLine_diff norm_eq_one_of_mem_disc_four hσ' hτ'⟩,
      fun x hx => absurd hx.2 (disc_brokenLine_disjoint_neg hσ hτ x hx.1), fun hiso => ?_⟩
  have h1 := (Set.ext_iff.1 hiso.inter_marked_eq ⟨(σ : ℂ), hσmem⟩).1 ⟨hσC, hσM⟩
  exact disc_brokenLine_disjoint_neg hσ hτ _ hσC h1.1

/-- The two pairs of opposite sides of the quadrilateral in the marked disc, each curve with
weight `1`: the pair of broken lines from `1` to `i` and from `-1` to `-i`, and the pair from
`1` to `-i` and from `-1` to `i`, are integer laminations. -/
theorem isIntegerLamination_disc_sides :
    IsIntegerLamination discMarked
        (Finsupp.single (discSide 1 Complex.I) 1 +
          Finsupp.single (discSide (-1) (-Complex.I)) 1) ∧
      IsIntegerLamination discMarked
        (Finsupp.single (discSide 1 (-Complex.I)) 1 +
          Finsupp.single (discSide (-1) Complex.I) 1) := by
  unfold discMarked discSide
  have h1 := isIntegerLamination_disc_opposite_sides (σ := 1) (τ := 1) (by norm_num)
    (by norm_num) (a := 1) (b := 1) one_ne_zero one_ne_zero
  have h2 := isIntegerLamination_disc_opposite_sides (σ := 1) (τ := -1) (by norm_num)
    (by norm_num) (a := 1) (b := 1) one_ne_zero one_ne_zero
  simp only [Complex.ofReal_one, Complex.ofReal_neg, one_mul, neg_mul, neg_neg] at h1 h2
  exact ⟨h1, h2⟩

/-- **The Ptolemy relation for bracelets** in the closed unit disc with the four marked points
`1`, `i`, `-1`, `-i`: the product of the bracelets of the two diagonals is the sum of the
bracelets of the two pairs of opposite sides of the quadrilateral.  All five weighted
collections are integer laminations except the product, whose two diagonals cross; the product
of two elements of the bracelets family is thus a combination of bracelets with the
coefficients `1` and `1`. -/
theorem bracelet_disc_diagonals_mul :
    bracelet discMarked
        (Finsupp.single {x : Metric.closedBall (0 : ℂ) 1 | (x : ℂ).im = 0} 1) *
      bracelet discMarked
        (Finsupp.single {x : Metric.closedBall (0 : ℂ) 1 | (x : ℂ).re = 0} 1) =
    bracelet discMarked
        (Finsupp.single (discSide 1 Complex.I) 1 +
          Finsupp.single (discSide (-1) (-Complex.I)) 1) +
      bracelet discMarked
        (Finsupp.single (discSide 1 (-Complex.I)) 1 +
          Finsupp.single (discSide (-1) Complex.I) 1) := by
  unfold discMarked discSide
  classical
  have h4 : ∀ x : Metric.closedBall (0 : ℂ) 1,
      (x : ℂ) = 1 ∨ (x : ℂ) = Complex.I ∨ (x : ℂ) = -1 ∨ (x : ℂ) = -Complex.I →
      x ∈ {x : Metric.closedBall (0 : ℂ) 1 |
        (x : ℂ) = 1 ∨ (x : ℂ) = Complex.I ∨ (x : ℂ) = -1 ∨ (x : ℂ) = -Complex.I} :=
    fun x h => h
  have hne1 := disc_brokenLine_ne_neg (σ := 1) (τ := 1) (by norm_num) (by norm_num)
  have hne2 := disc_brokenLine_ne_neg (σ := 1) (τ := -1) (by norm_num) (by norm_num)
  simp only [Complex.ofReal_one, Complex.ofReal_neg, one_mul, neg_mul, neg_neg] at hne1 hne2
  have hsupp : ∀ {C C' : Set (Metric.closedBall (0 : ℂ) 1)}, C ≠ C' →
      Disjoint (Finsupp.single C 1).support (Finsupp.single C' 1).support := by
    intro C C' hne
    rw [Finsupp.support_single _ one_ne_zero, Finsupp.support_single _ one_ne_zero]
    exact Finset.disjoint_singleton.2 hne
  have hb : ∀ C : Set (Metric.closedBall (0 : ℂ) 1),
      bracelet
        {x : Metric.closedBall (0 : ℂ) 1 |
          (x : ℂ) = 1 ∨ (x : ℂ) = Complex.I ∨ (x : ℂ) = -1 ∨ (x : ℂ) = -Complex.I}
        (Finsupp.single C 1) = SkeinAlgebra.mk _ C :=
    fun C => (bangle_band_bracelet_single_one _ C).2.2
  rw [bracelet_add (hsupp hne1), bracelet_add (hsupp hne2), hb, hb, hb, hb, hb, hb]
  exact SkeinAlgebra.mk_disc_diameters_mul_eq norm_eq_one_of_mem_disc_four h4

/-! ### Bangles, bands and bracelets as diagrams -/

/-- The set `K` consists of parallel copies of the curves of `μ`: of `μ C` copies of each curve `C`,
all isotopic to `C`, no two of which meet outside the marked points. -/
def IsMadeOfCopies (M : Set S) (μ : Set S →₀ ℕ) (K : Set S) : Prop :=
  ∃ P : Set S → ℕ → Set S, K = ⋃ C ∈ μ.support, ⋃ i ∈ Finset.range (μ C), P C i ∧
    ∀ C ∈ μ.support, ∀ i, AmbientIsotopic M C (P C i) ∧
      ∀ C' ∈ μ.support, ∀ i', (C ≠ C' ∨ i ≠ i') → P C i ∩ P C' i' ⊆ M

open scoped Manifold ContDiff in
/-- **Integer laminations parameterise the irreducible diagrams** (Definition 4.9 of the source), on
a compact oriented marked surface no component of which is a sphere with exactly one marked point.
Parallel copies turn each integer lamination `μ` into an irreducible diagram `K μ` whose class is
the bangle of `μ`: two laminations are isotopic exactly when their diagrams are, and every
irreducible diagram is isotopic to the diagram of some lamination. -/
theorem exists_diagram_of_isIntegerLamination {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [T2Space S]
    [SecondCountableTopology S] [CompactSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S}
    (o : Manifold.Orientation I S) (hSM : IsMarkedSurface I S M)
    (hS : ∀ x : S,
      Nonempty (connectedComponent x ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
        (connectedComponent x ∩ M).ncard ≠ 1) :
    ∃ K : (Set S →₀ ℕ) → Set S,
      (∀ μ, IsIntegerLamination M μ → IsMadeOfCopies M μ (K μ) ∧ IsIrreducible M (K μ) ∧
        SkeinAlgebra.mk M (K μ) = bangle M μ) ∧
      (∀ μ ν, IsIntegerLamination M μ → IsIntegerLamination M ν →
        (LaminationIsotopic M μ ν ↔ AmbientIsotopic M (K μ) (K ν))) ∧
      ∀ D, IsIrreducible M D → ∃ μ, IsIntegerLamination M μ ∧ AmbientIsotopic M D (K μ) :=
  have ⟨P, h, h', h''⟩ := Checks.MarkedSurface.exists_copiesDiagram o hSM hS
  ⟨fun μ => copiesDiagram μ (P μ), fun μ hμ => ⟨⟨P μ, rfl, fun _ hC i =>
    ⟨(h μ hμ).1.ambientIsotopic hC i, fun _ hC' i' => (h μ hμ).1.inter_subset _ hC _ hC' i i'⟩⟩,
      (h μ hμ).2⟩, h', h''⟩

/-- The bangle of two disjoint curves with weights `1` is the class of their union: the bangles
are the classes of the diagrams made of the curves of a lamination (Definition 4.9 of the
source). -/
theorem bangle_pair_eq_mk_union [T2Space S] {M C C' : Set S} (hC : IsCurveDiagram M C)
    (hC' : IsCurveDiagram M C') (hd : Disjoint C C') :
    bangle M (Finsupp.single C 1 + Finsupp.single C' 1) = SkeinAlgebra.mk M (C ∪ C') := by
  rw [bangle_add, bangle_single, bangle_single, pow_one, pow_one, mk_union_of_disjoint hC hC' hd]

/-- In the closed unit disc with the four marked points `1`, `i`, `-1`, `-i`, the bangle of two
opposite sides of the quadrilateral, with weights `1`, is the class of the diagram made of the
two sides. -/
theorem bangle_disc_opposite_sides_eq_mk {σ τ : ℝ} (hσ : σ ^ 2 = 1) (hτ : τ ^ 2 = 1) :
    bangle discMarked
        (Finsupp.single (discSide (σ : ℂ) ((τ : ℂ) * Complex.I)) 1 +
          Finsupp.single (discSide ((-σ : ℝ) : ℂ) (((-τ : ℝ) : ℂ) * Complex.I)) 1) =
      SkeinAlgebra.mk discMarked
        (discSide (σ : ℂ) ((τ : ℂ) * Complex.I) ∪
          discSide ((-σ : ℝ) : ℂ) (((-τ : ℝ) : ℂ) * Complex.I)) := by
  unfold discMarked discSide
  have h := isIntegerLamination_disc_opposite_sides hσ hτ one_ne_zero one_ne_zero
  have hne := disc_brokenLine_ne_neg hσ hτ
  have hmem : ∀ {C C' : Set (Metric.closedBall (0 : ℂ) 1)}, C ≠ C' →
      C ∈ (Finsupp.single C 1 + Finsupp.single C' 1).support ∧
        C' ∈ (Finsupp.single C 1 + Finsupp.single C' 1).support := by
    intro C C' hCC'
    simp [hCC', Ne.symm hCC']
  refine bangle_pair_eq_mk_union (h.1 _ (hmem hne).1).1.1 (h.1 _ (hmem hne).2).1.1 ?_
  rw [Set.disjoint_left]
  exact fun x hx hx' => disc_brokenLine_disjoint_neg hσ hτ x hx hx'

/-- On the torus without marked points the bangle of the loop `Circle × {1}` with weight `2` is
the class of two parallel copies of the loop, the diagram made of `Circle × {1}` and
`Circle × {-1}`. -/
theorem bangle_torus_loop_two_eq_mk :
    bangle (∅ : Set (Circle × Circle)) (Finsupp.single {q : Circle × Circle | q.2 = 1} 2) =
      SkeinAlgebra.mk (∅ : Set (Circle × Circle))
        ({q : Circle × Circle | q.2 = 1} ∪ {q : Circle × Circle | q.2 = -1}) := by
  rw [bangle_single, mk_union_parallel_eq_sq isIrreducible_torus_loop.1
    ambientIsotopic_torus_loops]
  rw [Set.disjoint_left]
  intro q hq hq'
  have h2 : ((1 : Circle) : ℂ) = ((-1 : Circle) : ℂ) :=
    congrArg (fun z : Circle => (z : ℂ)) (hq.symm.trans hq')
  norm_num at h2

/-- The bracelet of weight `2` as a diagram (Definition 4.1 and Example 4.2 of the source): let
`K` be a diagram with one crossing `p` whose resolutions are two parallel copies `L`, `L'` of a
loop `L` and a loop that bounds a disc without marked points, as for the loop that runs twice
around `L`.  Then the class of `K` is the bracelet of `L` with weight `2`. -/
theorem bracelet_loop_two_eq_mk [T2Space S] {M K L L' K₂ : Set S} {p : S}
    (hK : IsCurveDiagram M K) (hp : IsResolution M K p (L ∪ L') K₂) (hL : IsCurveDiagram M L)
    (hLM : L ∩ M = ∅) (hiso : AmbientIsotopic M L L') (hd : Disjoint L L')
    (h₂ : IsLoopRemoval M K₂ ∅ ∅) :
    bracelet M (Finsupp.single L 2) = SkeinAlgebra.mk M K := by
  rw [bracelet_loop_two hLM, mk_eq_sq_sub_two_of_isResolution hK hp hL hiso hd h₂]

/-- The band of weight `2` as an average of diagrams (Definition 4.1 of the source): with `K`
the loop that runs twice around `L` as above, twice the band of `L` with weight `2` is the sum
of the class of two parallel copies of `L` and of the class of `K`, the two ways of joining two
strands. -/
theorem two_mul_band_loop_two_eq_mk_add_mk [T2Space S] {M K L L' K₂ : Set S} {p : S}
    (hK : IsCurveDiagram M K) (hp : IsResolution M K p (L ∪ L') K₂) (hL : IsCurveDiagram M L)
    (hLM : L ∩ M = ∅) (hiso : AmbientIsotopic M L L') (hd : Disjoint L L')
    (h₂ : IsLoopRemoval M K₂ ∅ ∅) :
    2 * band M (Finsupp.single L 2) = SkeinAlgebra.mk M (L ∪ L') + SkeinAlgebra.mk M K := by
  rw [band_loop_two hLM, mk_eq_sq_sub_two_of_isResolution hK hp hL hiso hd h₂,
    mk_union_parallel_eq_sq hL hiso hd]
  ring

/-- On the torus without marked points, with no hypothesis left: the bracelet of the loop
`Circle × {1}` with weight `2` is the class of the loop `torusDouble` that runs twice around
the first factor, the bangle is the class of the two parallel loops `torusDoubleParallel`, and
twice the band is the sum of these two classes, the two ways of joining two strands. -/
theorem bangle_band_bracelet_torus_loop_two_eq_mk :
    bracelet (∅ : Set (Circle × Circle)) (Finsupp.single {q : Circle × Circle | q.2 = 1} 2) =
        SkeinAlgebra.mk (∅ : Set (Circle × Circle)) torusDouble ∧
      bangle (∅ : Set (Circle × Circle)) (Finsupp.single {q : Circle × Circle | q.2 = 1} 2) =
        SkeinAlgebra.mk (∅ : Set (Circle × Circle)) torusDoubleParallel ∧
      2 * band (∅ : Set (Circle × Circle)) (Finsupp.single {q : Circle × Circle | q.2 = 1} 2) =
        SkeinAlgebra.mk (∅ : Set (Circle × Circle)) torusDoubleParallel +
          SkeinAlgebra.mk (∅ : Set (Circle × Circle)) torusDouble := by
  rw [bracelet_loop_two (Set.inter_empty _), bangle_single, band_loop_two (Set.inter_empty _),
    mk_torusDouble, mk_torusDoubleParallel]
  exact ⟨rfl, rfl, by ring⟩

/-- The step in the proof of Proposition 4.4 of the source, on bracelets: let the diagram `B`
have a crossing `p` whose resolutions are the transverse union of the loop `L` with a diagram
`B'` whose class is the bracelet of `L` with weight `n + 1`, and a diagram `K₂` with a kink that
is removed to a diagram `K₂₂` whose class is the bracelet of `L` with weight `n`, where `n > 0`.
Then the class of `B` is the bracelet of `L` with weight `n + 2`. -/
theorem bracelet_loop_add_two_eq_mk [T2Space S] {M B L B' K₂ K₂₁ K₂₂ : Set S} {p q : S} {n : ℕ}
    (hn : n ≠ 0) (hLM : L ∩ M = ∅) (hB : IsCurveDiagram M B)
    (hp : IsResolution M B p (L ∪ B') K₂) (hL : IsCurveDiagram M L) (hB' : IsCurveDiagram M B')
    (ht : Transverse M L B') (hq : IsResolution M K₂ q K₂₁ K₂₂)
    (hl : IsLoopRemoval M K₂₁ K₂₂ ∅)
    (h₁ : SkeinAlgebra.mk M B' = bracelet M (Finsupp.single L (n + 1)))
    (h₀ : SkeinAlgebra.mk M K₂₂ = bracelet M (Finsupp.single L n)) :
    SkeinAlgebra.mk M B = bracelet M (Finsupp.single L (n + 2)) := by
  have e₂ : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
  have e₁ : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
  rw [mk_eq_mul_sub_of_isResolution hB hp hL hB' ht hq hl, h₁, h₀,
    bracelet_single_of_loop hLM (Nat.succ_ne_zero n), bracelet_single_of_loop hLM hn,
    bracelet_single_of_loop hLM (Nat.succ_ne_zero (n + 1)), e₂, e₁, Chebyshev.C_add_two]
  simp only [map_sub, map_mul, aeval_X]

/-- **Proposition 4.4 of the source.** Draw the closed curve that goes `k` times around a loop `L`
in an annular neighbourhood of `L` and crosses itself `k - 1` times.  Its class in the skein
algebra is the bracelet of `L` with the weight `k`. -/
theorem mk_eq_bracelet_of_isBracelet [T2Space S] {M L B : Set S} {k : ℕ}
    (h : IsBracelet M L k B) : SkeinAlgebra.mk M B = bracelet M (Finsupp.single L k) :=
  FurtherNotions.Bracelet.mk_eq_bracelet_single h

open scoped Manifold in
/-- On an oriented surface the curve of the proposition can be drawn for every simple loop `L` and
every `k > 0`, so the bracelet of `L` with the weight `k` is always the class of a diagram. -/
theorem exists_isBracelet_and_mk_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [T2Space S] [ChartedSpace H S]
    [IsManifold I 1 S] (o : Manifold.Orientation I S) (hE : Module.finrank ℝ E = 2) {M L : Set S}
    (hM : IsClosed M) (hL : IsSimpleLoop M L) {k : ℕ} (hk : 0 < k) :
    ∃ B, IsBracelet M L k B ∧ SkeinAlgebra.mk M B = bracelet M (Finsupp.single L k) :=
  (FurtherNotions.Bracelet.exists_isBracelet o hE hM hL hk).imp fun _ hB =>
    ⟨hB, mk_eq_bracelet_of_isBracelet hB⟩

open Classical in
/-- The bracelet of a weighted collection of curves is a product of classes of diagrams: a loop `C`
of weight `k` contributes the class of a curve `B C` that goes `k` times around it, an arc of
weight `k` the `k`-th power of its class. -/
theorem bracelet_eq_prod_of_isBracelet [T2Space S] {M : Set S} {μ : Set S →₀ ℕ} {B : Set S → Set S}
    (hB : ∀ C ∈ μ.support, C ∩ M = ∅ → IsBracelet M C (μ C) (B C)) :
    bracelet M μ = μ.prod fun C k =>
      if C ∩ M = ∅ then SkeinAlgebra.mk M (B C) else SkeinAlgebra.mk M C ^ k :=
  FurtherNotions.Bracelet.bracelet_eq_prod hB

open scoped TensorProduct in
/-- **Proposition 4.8 of the source.** Take `k` parallel copies of a loop `L` in an annular
neighbourhood, cut them at a short gap and join the ends by a permutation, in all `k!` ways.  The
average of the classes of these diagrams is the band of `L` with the weight `k`. -/
theorem eq_band_of_isBand [T2Space S] {M L : Set S} (hM : IsClosed M) {k : ℕ}
    {x : SkeinAlgebra M ⊗[ℤ] ℚ} (h : IsBand M L k x) :
    x = band M (Finsupp.single L k) ⊗ₜ[ℤ] (1 : ℚ) :=
  FurtherNotions.eq_band_single_of_isBand hM h

open scoped TensorProduct Manifold in
/-- On an oriented surface the parallel copies of the proposition can be drawn for every simple loop
`L` and every `k`, so there is exactly one such average, the band of `L` with the weight `k`. -/
theorem isBand_iff_eq_band {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [T2Space S] [ChartedSpace H S]
    [IsManifold I 1 S] (o : Manifold.Orientation I S) (hE : Module.finrank ℝ E = 2) {M L : Set S}
    (hM : IsClosed M) (hL : IsSimpleLoop M L) {k : ℕ} {x : SkeinAlgebra M ⊗[ℤ] ℚ} :
    IsBand M L k x ↔ x = band M (Finsupp.single L k) ⊗ₜ[ℤ] (1 : ℚ) :=
  FurtherNotions.isBand_iff o hE hM hL

open scoped TensorProduct in
open Classical in
/-- The band of a weighted collection of curves is a product of averages of diagrams: a loop `C` of
weight `k` contributes the average `x C` over the `k!` ways to join `k` parallel copies of it, an
arc of weight `k` the `k`-th power of its class. -/
theorem band_eq_prod_of_isBand [T2Space S] {M : Set S} (hM : IsClosed M) {μ : Set S →₀ ℕ}
    {x : Set S → SkeinAlgebra M ⊗[ℤ] ℚ}
    (hx : ∀ C ∈ μ.support, C ∩ M = ∅ → IsBand M C (μ C) (x C)) :
    band M μ ⊗ₜ[ℤ] (1 : ℚ) = μ.prod fun C k =>
      if C ∩ M = ∅ then x C else (SkeinAlgebra.mk M C ⊗ₜ[ℤ] (1 : ℚ)) ^ k :=
  FurtherNotions.band_tmul_one_eq_prod hM hx

/-! ### Naturality -/

/-- A homeomorphism of the surface that maps the set of marked points onto itself carries
integer laminations to integer laminations: the curves are replaced by their images, with the
same weights. -/
theorem isIntegerLamination_mapDomain_image {M : Set S} (f : S ≃ₜ S) (hf : f '' M = M)
    {μ : Set S →₀ ℕ} (hμ : IsIntegerLamination M μ) :
    IsIntegerLamination M (μ.mapDomain fun C => f '' C) := by
  have hg : Function.Injective fun C : Set S => f '' C := f.injective.image_injective
  have hsupp : (μ.mapDomain fun C => f '' C).support = μ.support.image fun C => f '' C :=
    Finsupp.mapDomain_support_of_injective hg μ
  have hback : ∀ K : Set S, f.symm '' (f '' K) = K := by
    intro K
    rw [← Set.image_comp]
    simp
  have hsymm : f.symm '' M = M := by
    conv_lhs => rw [← hf]
    exact hback M
  obtain ⟨h1, h2⟩ := hμ
  constructor
  · intro D hD
    rw [hsupp, Finset.mem_image] at hD
    obtain ⟨C, hC, rfl⟩ := hD
    obtain ⟨hirr, hconn⟩ := h1 C hC
    refine ⟨?_, ?_⟩
    · have h3 := hirr.image f
      rwa [hf] at h3
    · have h3 : f '' C \ M = f '' (C \ M) := by
        conv_lhs => rw [← hf]
        exact (Set.image_sdiff f.injective C M).symm
      rw [h3]
      exact hconn.image f f.continuous.continuousOn
  · intro D hD D' hD' hne
    rw [hsupp, Finset.mem_image] at hD hD'
    obtain ⟨C, hC, rfl⟩ := hD
    obtain ⟨C', hC', rfl⟩ := hD'
    have hCC : C ≠ C' := fun h => hne (by rw [h])
    obtain ⟨hsub, hiso⟩ := h2 C hC C' hC' hCC
    refine ⟨?_, fun h => hiso ?_⟩
    · rw [← Set.image_inter f.injective]
      exact (Set.image_mono hsub).trans hf.subset
    · have h3 := h.image f.symm
      rwa [hsymm, hback, hback] at h3

/-- A ring homomorphism of the skein algebra that sends the class of each subset `K` to the
class of its image `f '' K`, for a homeomorphism `f` that maps the set of marked points onto
itself, sends the bracelet, the band and the bangle of a weighted collection of curves to those
of the collection of the image curves. -/
theorem bracelet_band_bangle_mapDomain_image {M : Set S} (f : S ≃ₜ S) (hf : f '' M = M)
    (φ : SkeinAlgebra M →+* SkeinAlgebra M)
    (hφ : ∀ K : Set S, φ (SkeinAlgebra.mk M K) = SkeinAlgebra.mk M (f '' K))
    (μ : Set S →₀ ℕ) :
    φ (bracelet M μ) = bracelet M (μ.mapDomain fun C => f '' C) ∧
      φ (band M μ) = band M (μ.mapDomain fun C => f '' C) ∧
      φ (bangle M μ) = bangle M (μ.mapDomain fun C => f '' C) := by
  have hg : Function.Injective fun C : Set S => f '' C := f.injective.image_injective
  have hint : ∀ C : Set S, f '' C ∩ M = ∅ ↔ C ∩ M = ∅ := by
    intro C
    conv_lhs => rw [← hf]
    rw [← Set.image_inter f.injective, Set.image_eq_empty]
  have haeval : ∀ (x : SkeinAlgebra M) (p : ℤ[X]), φ (aeval x p) = aeval (φ x) p := fun x p =>
    (Polynomial.aeval_algHom_apply φ.toIntAlgHom x p).symm
  refine ⟨?_, ?_, ?_⟩
  · unfold bracelet
    rw [Finsupp.prod_mapDomain_index_inj hg, map_finsuppProd]
    refine Finsupp.prod_congr fun C _ => ?_
    by_cases hC : C ∩ M = ∅
    · rw [if_pos hC, if_pos ((hint C).2 hC), haeval, hφ]
    · rw [if_neg hC, if_neg fun h => hC ((hint C).1 h), map_pow, hφ]
  · unfold band
    rw [Finsupp.prod_mapDomain_index_inj hg, map_finsuppProd]
    refine Finsupp.prod_congr fun C _ => ?_
    by_cases hC : C ∩ M = ∅
    · rw [if_pos hC, if_pos ((hint C).2 hC), haeval, hφ]
    · rw [if_neg hC, if_neg fun h => hC ((hint C).1 h), map_pow, hφ]
  · unfold bangle
    rw [Finsupp.prod_mapDomain_index_inj hg, map_finsuppProd]
    refine Finsupp.prod_congr fun C _ => ?_
    rw [map_pow, hφ]

/-- **Naturality of the bracelets** (the last clause of Theorem 1 of the source).  Every
homeomorphism `f` of the surface that maps the set of marked points onto itself induces an
algebra automorphism of the skein algebra that sends the class of each curve diagram `K` to the
class of `f '' K`, and this automorphism maps the bracelets of the integer laminations to
bracelets of integer laminations: the bracelet of `μ` goes to the bracelet of the lamination
made of the images of the curves of `μ`. -/
theorem bracelets_natural {M : Set S} (f : S ≃ₜ S) (hf : f '' M = M) :
    ∃ φ : SkeinAlgebra M ≃ₐ[ℤ] SkeinAlgebra M,
      (∀ K : Set S, IsCurveDiagram M K →
        φ (SkeinAlgebra.mk M K) = SkeinAlgebra.mk M (f '' K)) ∧
      ∀ b ∈ bracelet M '' {μ | IsIntegerLamination M μ},
        φ b ∈ bracelet M '' {μ | IsIntegerLamination M μ} := by
  obtain ⟨φ, hφ⟩ := exists_algEquiv_image f hf
  refine ⟨φ, fun K _ => hφ K, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact ⟨μ.mapDomain fun C => f '' C, isIntegerLamination_mapDomain_image f hf hμ,
    (bracelet_band_bangle_mapDomain_image f hf (φ : SkeinAlgebra M →+* SkeinAlgebra M) hφ μ).1.symm⟩

/-- The bands and the bangles are natural as well: the automorphism induced by a homeomorphism
that maps the set of marked points onto itself maps the bands of the integer laminations to
bands of integer laminations, and the bangles to bangles. -/
theorem bands_bangles_natural {M : Set S} (f : S ≃ₜ S) (hf : f '' M = M) :
    ∃ φ : SkeinAlgebra M ≃ₐ[ℤ] SkeinAlgebra M,
      (∀ K : Set S, IsCurveDiagram M K →
        φ (SkeinAlgebra.mk M K) = SkeinAlgebra.mk M (f '' K)) ∧
      (∀ b ∈ band M '' {μ | IsIntegerLamination M μ},
        φ b ∈ band M '' {μ | IsIntegerLamination M μ}) ∧
      ∀ b ∈ bangle M '' {μ | IsIntegerLamination M μ},
        φ b ∈ bangle M '' {μ | IsIntegerLamination M μ} := by
  obtain ⟨φ, hφ⟩ := exists_algEquiv_image f hf
  refine ⟨φ, fun K _ => hφ K, ?_, ?_⟩
  · rintro _ ⟨μ, hμ, rfl⟩
    exact ⟨μ.mapDomain fun C => f '' C, isIntegerLamination_mapDomain_image f hf hμ,
      (bracelet_band_bangle_mapDomain_image f hf (φ : SkeinAlgebra M →+* SkeinAlgebra M) hφ
        μ).2.1.symm⟩
  · rintro _ ⟨μ, hμ, rfl⟩
    exact ⟨μ.mapDomain fun C => f '' C, isIntegerLamination_mapDomain_image f hf hμ,
      (bracelet_band_bangle_mapDomain_image f hf (φ : SkeinAlgebra M →+* SkeinAlgebra M) hφ
        μ).2.2.symm⟩

/-- Two algebra automorphisms of the skein algebra that agree on the classes of all curve
diagrams are equal. -/
theorem algEquiv_ext_of_mk {M : Set S} {φ ψ : SkeinAlgebra M ≃ₐ[ℤ] SkeinAlgebra M}
    (h : ∀ K : Set S, IsCurveDiagram M K →
      φ (SkeinAlgebra.mk M K) = ψ (SkeinAlgebra.mk M K)) : φ = ψ := by
  have h1 : (φ : SkeinAlgebra M →+* SkeinAlgebra M) = (ψ : SkeinAlgebra M →+* SkeinAlgebra M) :=
    SkeinAlgebra.ringHom_ext h
  ext x
  exact congrArg (fun F : SkeinAlgebra M →+* SkeinAlgebra M => F x) h1

/-- A continuous family of homeomorphisms that map a finite set onto itself and whose stage at
time `1` is the identity fixes every point of the set at all times. -/
theorem apply_eq_of_continuous_of_image_eq [T2Space S] {M : Set S} (hM : M.Finite)
    {F : ℝ → S ≃ₜ S} (hc : Continuous fun p : ℝ × S => F p.1 p.2) (hF : ∀ t, F t '' M = M)
    (h1 : F 1 = 1) {m : S} (hm : m ∈ M) (t : ℝ) : F t m = m := by
  have hcm : Continuous fun t : ℝ => F t m := hc.comp (Continuous.prodMk_left m)
  have hmem : ∀ t, F t m ∈ M := fun t => by
    rw [← hF t]
    exact ⟨m, hm, rfl⟩
  have hclosed : IsClosed {t : ℝ | F t m = m} := isClosed_eq hcm continuous_const
  have hopen : IsOpen {t : ℝ | F t m = m} := by
    have h2 : {t : ℝ | F t m = m} = (fun t : ℝ => F t m) ⁻¹' (M \ {m})ᶜ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff, Set.mem_sdiff,
        Set.mem_singleton_iff, not_and, not_not]
      exact ⟨fun h _ => h, fun h => h (hmem t)⟩
    rw [h2]
    exact (hM.subset Set.sdiff_subset).isClosed.isOpen_compl.preimage hcm
  have huniv : {t : ℝ | F t m = m} = Set.univ :=
    IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨1, by
      change F 1 m = m
      rw [h1]
      rfl⟩
  have ht : t ∈ {t : ℝ | F t m = m} := by
    rw [huniv]
    exact Set.mem_univ t
  exact ht

/-- A homeomorphism joined to the identity by a smooth isotopy through homeomorphisms that map
the finite set of marked points onto itself does not change the class of a subset. -/
theorem mk_image_eq_of_smoothIsotopicThrough
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [T2Space S] [ChartedSpace H S] {M : Set S} (hM : M.Finite) {G : Subgroup (S ≃ₜ S)}
    (hG : ∀ f ∈ G, f '' M = M) {g : S ≃ₜ S} (hg : Surface.SmoothIsotopicThrough I G g 1)
    (K : Set S) : SkeinAlgebra.mk M (g '' K) = SkeinAlgebra.mk M K := by
  obtain ⟨F, hF, hs, rfl, h1⟩ := hg
  have hc : Continuous fun p : ℝ × S => F p.1 p.2 := hs.continuous
  have hfix : ∀ t, ∀ m ∈ M, F t m = m := fun t m hm =>
    apply_eq_of_continuous_of_image_eq hM hc (fun t => hG _ (hF t)) h1 hm t
  by_cases hK : IsCurveDiagram M K
  · have hK' : IsCurveDiagram M (F 0 '' K) := by
      have h2 := (isCurveDiagram_image_iff (F 0) (M := M) (K := K)).2 hK
      rwa [hG _ (hF 0)] at h2
    refine (SkeinAlgebra.mk_eq_of_ambientIsotopic hK hK' ?_).symm
    refine ⟨fun t => F (1 - (t : ℝ)), ?_, ?_, fun t m hm => hfix _ m hm, ?_⟩
    · have h3 : Continuous fun x : unitInterval × S => ((1 - (x.1 : ℝ), x.2) : ℝ × S) :=
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd
      exact hc.comp h3
    · change F (1 - ((0 : unitInterval) : ℝ)) = Homeomorph.refl S
      rw [Set.Icc.coe_zero, sub_zero, h1]
      rfl
    · change F (1 - ((1 : unitInterval) : ℝ)) '' K = F 0 '' K
      rw [Set.Icc.coe_one, sub_self]
  · have hK' : ¬ IsCurveDiagram M (F 0 '' K) := fun h => by
      have h2 := (isCurveDiagram_image_iff (F 0) (M := M) (K := K)).1
      rw [hG _ (hF 0)] at h2
      exact hK (h2 h)
    rw [SkeinAlgebra.mk_of_not_isCurveDiagram hK, SkeinAlgebra.mk_of_not_isCurveDiagram hK']

open scoped Manifold ContDiff in
/-- **The mapping class group acts on the skein algebra** (the naturality clause of Theorem 1
of the source).  For a Hausdorff oriented surface `S` with a finite set `M` of marked points,
the mapping class group of `(S, M)` acts on the skein algebra by algebra automorphisms, the
class of a diffeomorphism `f` sending the class of each curve diagram `K` to the class of
`f '' K`, and every mapping class maps the bracelets of the integer laminations to bracelets of
integer laminations. -/
theorem exists_monoidHom_mod_bracelets
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace H S] [IsManifold I ∞ S]
    (o : Manifold.Orientation I S) {M : Set S} (hM : M.Finite) :
    ∃ ρ : Surface.Mod o M →* (SkeinAlgebra M ≃ₐ[ℤ] SkeinAlgebra M),
      (∀ (f : Surface.diffeoGroup o M) (K : Set S), IsCurveDiagram M K →
        ρ (QuotientGroup.mk f) (SkeinAlgebra.mk M K) =
          SkeinAlgebra.mk M ((f : S ≃ₜ S) '' K)) ∧
      ∀ φ : Surface.Mod o M, ∀ b ∈ bracelet M '' {μ | IsIntegerLamination M μ},
        ρ φ b ∈ bracelet M '' {μ | IsIntegerLamination M μ} := by
  have hpres : ∀ f : Surface.diffeoGroup o M, (f : S ≃ₜ S) '' M = M := fun f => f.2.2
  choose φ hφ using fun f : Surface.diffeoGroup o M =>
    exists_algEquiv_image (f : S ≃ₜ S) (hpres f)
  let ρ₀ : Surface.diffeoGroup o M →* (SkeinAlgebra M ≃ₐ[ℤ] SkeinAlgebra M) :=
    { toFun := φ
      map_one' := algEquiv_ext_of_mk fun K _ => by
        rw [hφ]
        change SkeinAlgebra.mk M (id '' K) = SkeinAlgebra.mk M K
        rw [Set.image_id]
      map_mul' := fun f g => algEquiv_ext_of_mk fun K _ => by
        rw [hφ, AlgEquiv.mul_apply, hφ, hφ]
        change SkeinAlgebra.mk M (((f : S ≃ₜ S) ∘ (g : S ≃ₜ S)) '' K) = _
        rw [Set.image_comp] }
  have hker : Surface.smoothIsotopicToOne o M ≤ ρ₀.ker := fun g hg => by
    rw [MonoidHom.mem_ker]
    refine algEquiv_ext_of_mk fun K _ => ?_
    change φ g (SkeinAlgebra.mk M K) = SkeinAlgebra.mk M K
    rw [hφ]
    exact mk_image_eq_of_smoothIsotopicThrough (G := Surface.diffeoGroup o M) hM
      (fun f hf => hf.2) hg K
  refine ⟨QuotientGroup.lift (Surface.smoothIsotopicToOne o M) ρ₀ hker, fun f K _ => ?_,
    fun x b hb => ?_⟩
  · exact hφ f K
  · obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨μ, hμ, rfl⟩ := hb
    exact ⟨μ.mapDomain fun C => (f : S ≃ₜ S) '' C,
      isIntegerLamination_mapDomain_image (f : S ≃ₜ S) (hpres f) hμ,
      (bracelet_band_bangle_mapDomain_image (f : S ≃ₜ S) (hpres f)
        (φ f : SkeinAlgebra M →+* SkeinAlgebra M) (hφ f) μ).1.symm⟩

/-! ### The diagonal and the antidiagonal of the torus -/

/-- On the torus without marked points the diagonal, the antidiagonal and the loop
`{1} × Circle`, with any positive weight, are integer laminations: they are the images of the
loop `Circle × {1}` under the shear `(a, b) ↦ (a, a b)`, under its inverse and under the
exchange of the two factors. -/
theorem isIntegerLamination_torus_diagonal {n : ℕ} (hn : n ≠ 0) :
    IsIntegerLamination (∅ : Set (Circle × Circle))
        (Finsupp.single {q : Circle × Circle | q.2 = q.1} n) ∧
      IsIntegerLamination (∅ : Set (Circle × Circle))
        (Finsupp.single {q : Circle × Circle | q.2 = q.1⁻¹} n) ∧
      IsIntegerLamination (∅ : Set (Circle × Circle))
        (Finsupp.single {q : Circle × Circle | q.1 = 1} n) := by
  have key : ∀ (f : Circle × Circle ≃ₜ Circle × Circle) (C : Set (Circle × Circle)),
      f '' {q : Circle × Circle | q.2 = 1} = C →
      IsIntegerLamination (∅ : Set (Circle × Circle)) (Finsupp.single C n) := by
    rintro f _ rfl
    have h := isIntegerLamination_mapDomain_image f (Set.image_empty _)
      (isIntegerLamination_torus_loop hn)
    rwa [Finsupp.mapDomain_single] at h
  refine ⟨key (Homeomorph.shearMulRight Circle) _ image_shearMulRight_torus_loop,
    key (Homeomorph.shearMulRight Circle).symm _ image_shearMulRight_symm_torus_loop,
    key (Homeomorph.prodComm Circle Circle) _ image_prodComm_torus_loop⟩

/-- The computation in the proof of Corollary 4.16 of the source, on the torus without marked
points, for the diagonal `C₁,₁` and the antidiagonal `C₁,₋₁`, which cross twice.  The product of
their classes, which are their bracelets, bands and bangles with weight `1`, is
`Brac₂(C₁,₀) + Brac₂(C₀,₁) = Band₂(C₁,₀) + Band₂(C₀,₁) - 2 = Bang₂(C₁,₀) + Bang₂(C₀,₁) - 4`:
a sum of two bracelets, whereas the bands and the bangles come with a negative constant. -/
theorem bracelet_band_bangle_torus_diagonal_mul_antidiagonal :
    bracelet (∅ : Set (Circle × Circle)) (Finsupp.single {q : Circle × Circle | q.2 = q.1} 1) *
          bracelet (∅ : Set (Circle × Circle))
            (Finsupp.single {q : Circle × Circle | q.2 = q.1⁻¹} 1) =
        bracelet (∅ : Set (Circle × Circle)) (Finsupp.single {q : Circle × Circle | q.2 = 1} 2) +
          bracelet (∅ : Set (Circle × Circle))
            (Finsupp.single {q : Circle × Circle | q.1 = 1} 2) ∧
      band (∅ : Set (Circle × Circle)) (Finsupp.single {q : Circle × Circle | q.2 = q.1} 1) *
          band (∅ : Set (Circle × Circle))
            (Finsupp.single {q : Circle × Circle | q.2 = q.1⁻¹} 1) =
        band (∅ : Set (Circle × Circle)) (Finsupp.single {q : Circle × Circle | q.2 = 1} 2) +
          band (∅ : Set (Circle × Circle))
            (Finsupp.single {q : Circle × Circle | q.1 = 1} 2) - 2 ∧
      bangle (∅ : Set (Circle × Circle)) (Finsupp.single {q : Circle × Circle | q.2 = q.1} 1) *
          bangle (∅ : Set (Circle × Circle))
            (Finsupp.single {q : Circle × Circle | q.2 = q.1⁻¹} 1) =
        bangle (∅ : Set (Circle × Circle)) (Finsupp.single {q : Circle × Circle | q.2 = 1} 2) +
          bangle (∅ : Set (Circle × Circle))
            (Finsupp.single {q : Circle × Circle | q.1 = 1} 2) - 4 := by
  have h := mk_torusDiagonal_mul_mk_torusAntidiagonal.2
  have hD := bangle_band_bracelet_single_one (∅ : Set (Circle × Circle))
    {q : Circle × Circle | q.2 = q.1}
  have hA := bangle_band_bracelet_single_one (∅ : Set (Circle × Circle))
    {q : Circle × Circle | q.2 = q.1⁻¹}
  rw [hD.1, hD.2.1, hD.2.2, hA.1, hA.2.1, hA.2.2, h, bracelet_loop_two (Set.inter_empty _),
    bracelet_loop_two (Set.inter_empty _), band_loop_two (Set.inter_empty _),
    band_loop_two (Set.inter_empty _), bangle_single, bangle_single]
  exact ⟨rfl, by ring, by ring⟩

/-- Corollary 4.16 of the source: on the torus without marked points neither the bangles nor the
bands of the integer laminations are a positive basis of the skein algebra. -/
theorem not_isPositiveBasis_torus :
    (¬ Algebra.IsPositiveBasis ℤ
      fun b : ↥(bangle (∅ : Set (Circle × Circle)) '' {μ | IsIntegerLamination ∅ μ}) =>
        (b : SkeinAlgebra (∅ : Set (Circle × Circle)))) ∧
    ¬ Algebra.IsPositiveBasis ℤ
      fun b : ↥(band (∅ : Set (Circle × Circle)) '' {μ | IsIntegerLamination ∅ μ}) =>
        (b : SkeinAlgebra (∅ : Set (Circle × Circle))) :=
  ⟨Checks.MarkedSurface.not_isPositiveBasis_bangle_torus,
    Checks.MarkedSurface.not_isPositiveBasis_band_torus⟩

/-! ### The two factor loops of the torus -/

/-- The multiplication rule [22] of Proposition 4.15 of the source in bracelets, on the torus
without marked points: the product of the bracelets of the loops `Circle × {1}` and
`{1} × Circle` is the sum of the bracelets of the diagonal and of the antidiagonal, all four
with weight `1`; these four are integer laminations (`isIntegerLamination_torus_loop`,
`isIntegerLamination_torus_diagonal`), and the coefficients are nonnegative. -/
theorem bracelet_torus_loop_mul_bracelet_torus_loop_swap :
    bracelet (∅ : Set (Circle × Circle)) (Finsupp.single {q : Circle × Circle | q.2 = 1} 1) *
        bracelet (∅ : Set (Circle × Circle))
          (Finsupp.single {q : Circle × Circle | q.1 = 1} 1) =
      bracelet (∅ : Set (Circle × Circle)) (Finsupp.single {q : Circle × Circle | q.2 = q.1} 1) +
        bracelet (∅ : Set (Circle × Circle))
          (Finsupp.single {q : Circle × Circle | q.2 = q.1⁻¹} 1) := by
  rw [(bangle_band_bracelet_single_one _ _).2.2, (bangle_band_bracelet_single_one _ _).2.2,
    (bangle_band_bracelet_single_one _ _).2.2, (bangle_band_bracelet_single_one _ _).2.2,
    mk_torus_loop_mul_mk_torus_loop_swap]

/-! ### The curves of slope `(1, n)` of the torus -/

/-- On the torus without marked points the curve `b = a ^ n` of slope `(1, n)`, with any
positive weight, is an integer lamination, for every integer `n`: it is the image of the loop
`Circle × {1}` under the `n`-th power of the shear `(a, b) ↦ (a, a b)`. -/
theorem isIntegerLamination_torus_slope (n : ℤ) {k : ℕ} (hk : k ≠ 0) :
    IsIntegerLamination (∅ : Set (Circle × Circle))
      (Finsupp.single {q : Circle × Circle | q.2 = q.1 ^ n} k) := by
  induction n using Int.induction_on with
  | zero =>
    have h := isIntegerLamination_torus_loop hk
    simpa using h
  | succ n ih =>
    have h := isIntegerLamination_mapDomain_image (Homeomorph.shearMulRight Circle)
      (Set.image_empty _) ih
    rwa [Finsupp.mapDomain_single, image_shearMulRight_torus_slope] at h
  | pred n ih =>
    have h := isIntegerLamination_mapDomain_image (Homeomorph.shearMulRight Circle).symm
      (Set.image_empty _) ih
    rwa [Finsupp.mapDomain_single, image_shearMulRight_symm_torus_slope] at h

/-- The multiplication rule [22] of Proposition 4.15 of the source in bracelets, on the torus
without marked points, for the slopes `(1, n)` and `(0, 1)`: for every integer `n` the product
of the bracelets of the curve `b = a ^ n` and of the loop `{1} × Circle` is the sum of the
bracelets of the curves `b = a ^ (n + 1)` and `b = a ^ (n - 1)`, all with weight `1`; these are
integer laminations (`isIntegerLamination_torus_slope`, `isIntegerLamination_torus_diagonal`),
and the coefficients are nonnegative. -/
theorem bracelet_torus_slope_mul_bracelet_torus_loop_swap (n : ℤ) :
    bracelet (∅ : Set (Circle × Circle))
          (Finsupp.single {q : Circle × Circle | q.2 = q.1 ^ n} 1) *
        bracelet (∅ : Set (Circle × Circle))
          (Finsupp.single {q : Circle × Circle | q.1 = 1} 1) =
      bracelet (∅ : Set (Circle × Circle))
          (Finsupp.single {q : Circle × Circle | q.2 = q.1 ^ (n + 1)} 1) +
        bracelet (∅ : Set (Circle × Circle))
          (Finsupp.single {q : Circle × Circle | q.2 = q.1 ^ (n - 1)} 1) := by
  rw [(bangle_band_bracelet_single_one _ _).2.2, (bangle_band_bracelet_single_one _ _).2.2,
    (bangle_band_bracelet_single_one _ _).2.2, (bangle_band_bracelet_single_one _ _).2.2,
    mk_torus_slope_mul_mk_torus_loop_swap]

/-! ### Marked surfaces -/

section MarkedSurfaces

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [T2Space X]
  [SecondCountableTopology X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- The plane with a set of marked points is a marked surface exactly when the set is finite. -/
theorem isMarkedSurface_plane_iff (M : Set ℂ) : IsMarkedSurface 𝓘(ℝ, ℂ) ℂ M ↔ M.Finite :=
  ⟨fun h => h.finite, fun h => ⟨Complex.finrank_real_complex, h⟩⟩

/-- The plane with the two punctures `1/2` and `-1/2` is a marked surface. -/
theorem isMarkedSurface_plane_pair : IsMarkedSurface 𝓘(ℝ, ℂ) ℂ {1 / 2, -1 / 2} :=
  ⟨Complex.finrank_real_complex, Set.toFinite _⟩

/-- The plane without marked points is a marked surface: surfaces with no marked point are not
excluded. -/
theorem isMarkedSurface_plane_empty : IsMarkedSurface 𝓘(ℝ, ℂ) ℂ ∅ :=
  ⟨Complex.finrank_real_complex, Set.finite_empty⟩

/-- The plane marked at all the integers is not a marked surface. -/
theorem not_isMarkedSurface_plane_int :
    ¬ IsMarkedSurface 𝓘(ℝ, ℂ) ℂ (Set.range ((↑) : ℤ → ℂ)) := fun h =>
  Set.infinite_range_of_injective (fun a b hab => by exact_mod_cast hab) h.finite

/-- The plane with every point marked is not a marked surface. -/
theorem not_isMarkedSurface_plane_univ : ¬ IsMarkedSurface 𝓘(ℝ, ℂ) ℂ Set.univ := fun h =>
  Set.infinite_univ h.finite

/-- The real line is not a surface. -/
theorem not_isMarkedSurface_real (M : Set ℝ) : ¬ IsMarkedSurface 𝓘(ℝ, ℝ) ℝ M := fun h => by
  have := h.finrank_eq_two
  simp at this

/-- Euclidean three-space is not a surface. -/
theorem not_isMarkedSurface_space (M : Set (EuclideanSpace ℝ (Fin 3))) :
    ¬ IsMarkedSurface (𝓡 3) (EuclideanSpace ℝ (Fin 3)) M := fun h => by
  have := h.finrank_eq_two
  simp at this

/-- The closed annulus `Circle × [0, 1]`, a compact connected surface with boundary, is a marked
surface with any finite set of marked points, and with no other. -/
theorem isMarkedSurface_annulus_iff (M : Set (Circle × Set.Icc (0 : ℝ) 1)) :
    IsMarkedSurface ((𝓡 1).prod (𝓡∂ 1)) (Circle × Set.Icc (0 : ℝ) 1) M ↔ M.Finite :=
  ⟨fun h => h.finite, fun h => ⟨by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin], h⟩⟩

/-- A marked surface may have a marked point on its boundary and a puncture at the same time:
the closed annulus with one marked point on a boundary circle and one in the interior. -/
theorem exists_isMarkedSurface_annulus_boundary_puncture :
    ∃ M : Set (Circle × Set.Icc (0 : ℝ) 1),
      IsMarkedSurface ((𝓡 1).prod (𝓡∂ 1)) (Circle × Set.Icc (0 : ℝ) 1) M ∧
        (M ∩ ((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Set.Icc (0 : ℝ) 1)).Nonempty ∧
        (M ∩ ((𝓡 1).prod (𝓡∂ 1)).interior (Circle × Set.Icc (0 : ℝ) 1)).Nonempty := by
  have hmid : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hb : ((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Set.Icc (0 : ℝ) 1) =
      Set.univ ×ˢ ({⊥, ⊤} : Set (Set.Icc (0 : ℝ) 1)) := by
    rw [ModelWithCorners.boundary_of_boundaryless_left, boundary_Icc]
    rfl
  refine ⟨{((1 : Circle), ⊥), ((1 : Circle), ⟨1 / 2, hmid⟩)},
    (isMarkedSurface_annulus_iff _).2 (Set.toFinite _), ⟨((1 : Circle), ⊥), by simp, ?_⟩,
    ⟨((1 : Circle), ⟨1 / 2, hmid⟩), by simp, ?_⟩⟩
  · rw [hb]
    simp
  · rw [← ModelWithCorners.compl_boundary, hb]
    simp only [Set.mem_compl_iff, Set.mem_prod, Set.mem_univ, true_and, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or]
    constructor
    · intro h
      have := congrArg Subtype.val h
      norm_num [Set.Icc.coe_bot] at this
    · intro h
      have := congrArg Subtype.val h
      norm_num [Set.Icc.coe_top] at this

/-- The sphere with a set of marked points is a marked surface exactly when the set is finite;
in particular the sphere with one puncture is a marked surface. -/
theorem isMarkedSurface_sphere_iff (M : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    IsMarkedSurface (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) M ↔ M.Finite :=
  ⟨fun h => h.finite, fun h => ⟨finrank_euclideanSpace_fin, h⟩⟩

/-- The torus with a set of marked points is a marked surface exactly when the set is finite:
the torus without marked points and the torus with one puncture are marked surfaces. -/
theorem isMarkedSurface_torus_iff (M : Set (Circle × Circle)) :
    IsMarkedSurface ((𝓡 1).prod (𝓡 1)) (Circle × Circle) M ↔ M.Finite :=
  ⟨fun h => h.finite, fun h => ⟨by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin], h⟩⟩

/-- The torus without marked points is a marked surface, and the loop `Circle × {1}` with any
positive weight is an integer lamination of it. -/
theorem isMarkedSurface_and_isIntegerLamination_torus_loop {n : ℕ} (hn : n ≠ 0) :
    IsMarkedSurface ((𝓡 1).prod (𝓡 1)) (Circle × Circle) ∅ ∧
      IsIntegerLamination (∅ : Set (Circle × Circle))
        (Finsupp.single {q : Circle × Circle | q.2 = 1} n) :=
  ⟨(isMarkedSurface_torus_iff _).2 Set.finite_empty, isIntegerLamination_torus_loop hn⟩

/-- The torus with one puncture is a marked surface. -/
theorem isMarkedSurface_torus_singleton (p : Circle × Circle) :
    IsMarkedSurface ((𝓡 1).prod (𝓡 1)) (Circle × Circle) {p} :=
  (isMarkedSurface_torus_iff _).2 (Set.finite_singleton p)

/-- The closed square `[0, 1] × [0, 1]`, a closed disc, with a set of marked points is a marked
surface exactly when the set is finite; for instance the square with its four corners marked, a
disc with four marked points on its boundary. -/
theorem isMarkedSurface_square_iff (M : Set (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)) :
    IsMarkedSurface ((𝓡∂ 1).prod (𝓡∂ 1)) (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) M ↔
      M.Finite :=
  ⟨fun h => h.finite, fun h => ⟨by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin], h⟩⟩

/-- The square with its four corners marked is a marked surface whose marked points all lie on
the boundary. -/
theorem isMarkedSurface_square_corners :
    IsMarkedSurface ((𝓡∂ 1).prod (𝓡∂ 1)) (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)
        (({⊥, ⊤} : Set (Set.Icc (0 : ℝ) 1)) ×ˢ ({⊥, ⊤} : Set (Set.Icc (0 : ℝ) 1))) ∧
      ({⊥, ⊤} : Set (Set.Icc (0 : ℝ) 1)) ×ˢ ({⊥, ⊤} : Set (Set.Icc (0 : ℝ) 1)) ⊆
        ((𝓡∂ 1).prod (𝓡∂ 1)).boundary (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) := by
  refine ⟨(isMarkedSurface_square_iff _).2 ((Set.toFinite _).prod (Set.toFinite _)), ?_⟩
  rintro ⟨x, y⟩ ⟨hx, -⟩
  rw [← ModelWithCorners.compl_interior, Set.mem_compl_iff, ModelWithCorners.interior_prod]
  rintro ⟨hx', -⟩
  have hb : x ∈ (𝓡∂ 1).boundary (Set.Icc (0 : ℝ) 1) := by
    rw [boundary_Icc]
    exact hx
  exact (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ 1)
    (M := Set.Icc (0 : ℝ) 1)).le_bot ⟨hx', hb⟩

/-- The model vector space of a marked surface is a plane. -/
theorem IsMarkedSurface.nonempty_continuousLinearEquiv {M : Set X} (h : IsMarkedSurface I X M) :
    Nonempty (E ≃L[ℝ] ℂ) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ h.finrank_eq_two
  exact FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
    (h.finrank_eq_two.trans Complex.finrank_real_complex.symm)

/-- The marked surfaces are the surfaces with boundary, with finitely many marked points: each point
has a neighbourhood homeomorphic to an open part of the closed half-plane. -/
theorem isMarkedSurface_iff_halfPlane [FiniteDimensional ℝ E] [Nonempty X] (M : Set X) :
    IsMarkedSurface I X M ↔
      (∀ x : X, ∃ e : OpenPartialHomeomorph X {z : ℂ | 0 ≤ z.im}, x ∈ e.source) ∧ M.Finite :=
  Checks.MarkedSurface.isMarkedSurface_iff

/-- On a marked surface a set is an integer lamination exactly when it is a diagram without
crossings, connected off the marked points, and no closed curve in it bounds a disc with at most one
marked point. -/
theorem isIntegerLamination_single_iff_forall_isDisk {M : Set X} (h : IsMarkedSurface I X M)
    {C : Set X} {n : ℕ} (hn : n ≠ 0) :
    IsIntegerLamination M (Finsupp.single C n) ↔
      (IsCurveDiagram M C ∧ (∀ p, ¬ IsCrossing M C p) ∧
        ∀ B L : Set X, IsDisk B L → L ⊆ C → ¬ (B ∩ M).Subsingleton) ∧ IsConnected (C \ M) := by
  rw [isIntegerLamination_single_iff hn, Checks.MarkedSurface.isIrreducible_iff_forall_isDisk h]

/-- A surface without marked points is a marked surface. -/
theorem isMarkedSurface_empty_iff :
    IsMarkedSurface I X (∅ : Set X) ↔ Module.finrank ℝ E = 2 :=
  ⟨fun h => h.finrank_eq_two, fun h => ⟨h, Set.finite_empty⟩⟩

/-- Forgetting marked points of a marked surface leaves a marked surface. -/
theorem IsMarkedSurface.subset {M N : Set X} (h : IsMarkedSurface I X M) (hN : N ⊆ M) :
    IsMarkedSurface I X N :=
  ⟨h.finrank_eq_two, h.finite.subset hN⟩

/-- Marking one more point of a marked surface gives a marked surface. -/
theorem IsMarkedSurface.insert {M : Set X} (h : IsMarkedSurface I X M) (p : X) :
    IsMarkedSurface I X (insert p M) :=
  ⟨h.finrank_eq_two, h.finite.insert p⟩

/-- A homeomorphism of the surface carries a set of marked points to a set of marked points. -/
theorem IsMarkedSurface.image {M : Set X} (h : IsMarkedSurface I X M) (f : X ≃ₜ X) :
    IsMarkedSurface I X (f '' M) :=
  ⟨h.finrank_eq_two, h.finite.image f⟩

/-- The marked points of a marked surface form a closed set: the surface without its marked
points is an open subset. -/
theorem IsMarkedSurface.isOpen_compl {M : Set X} (h : IsMarkedSurface I X M) : IsOpen Mᶜ :=
  h.finite.isClosed.isOpen_compl

/-- The marked points of a marked surface are isolated from one another: each has an open
neighbourhood that contains no other marked point. -/
theorem IsMarkedSurface.exists_isOpen_inter_eq_singleton {M : Set X} (h : IsMarkedSurface I X M)
    {p : X} (hp : p ∈ M) : ∃ U : Set X, IsOpen U ∧ U ∩ M = {p} := by
  refine ⟨(M \ {p})ᶜ, (h.finite.subset Set.sdiff_subset).isClosed.isOpen_compl, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff, not_and,
    not_not]
  constructor
  · rintro ⟨h1, h2⟩
    exact h1 h2
  · rintro rfl
    exact ⟨fun _ => rfl, hp⟩

/-- Every marked point of a marked surface is either a puncture, in the interior of the surface,
or a marked point on the boundary, and not both. -/
theorem IsMarkedSurface.interior_union_boundary {M : Set X} (_h : IsMarkedSurface I X M) :
    M = M ∩ I.interior X ∪ M ∩ I.boundary X ∧
      Disjoint (M ∩ I.interior X) (M ∩ I.boundary X) := by
  constructor
  · rw [← Set.inter_union_distrib_left, ModelWithCorners.interior_union_boundary_eq_univ,
      Set.inter_univ]
  · exact (ModelWithCorners.disjoint_interior_boundary (I := I) (M := X)).mono
      Set.inter_subset_right Set.inter_subset_right

/-- An open subset of a marked surface, with the marked points that lie in it, is a marked
surface. -/
theorem IsMarkedSurface.opens {M : Set X} (h : IsMarkedSurface I X M)
    (U : TopologicalSpace.Opens X) : IsMarkedSurface I U ((↑) ⁻¹' M : Set U) :=
  ⟨h.finrank_eq_two, h.finite.preimage Subtype.val_injective.injOn⟩

/-- The source's notion is given back on the connected components.  The source assumes, for
convenience, that the surface of a marked surface is connected; `IsMarkedSurface` does not.
Each connected component of a marked surface `(S, M)` is an open subset `U`, and `U` with the
marked points that lie in it is a connected marked surface: a marked surface in the present
sense is a disjoint union of connected marked surfaces, the marked surfaces of the source. -/
theorem IsMarkedSurface.exists_opens_eq_connectedComponent {M : Set X}
    (h : IsMarkedSurface I X M) (x : X) :
    ∃ U : TopologicalSpace.Opens X, (U : Set X) = connectedComponent x ∧ ConnectedSpace U ∧
      IsMarkedSurface I U ((↑) ⁻¹' M : Set U) := by
  have : LocallyConnectedSpace (Set.range I) :=
    have := I.convex_range.locallyPathConnectedSpace
    inferInstance
  have : LocallyConnectedSpace H :=
    I.isClosedEmbedding.isEmbedding.toHomeomorph.locallyConnectedSpace
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace H X
  exact ⟨⟨connectedComponent x, isOpen_connectedComponent⟩, rfl,
    Subtype.connectedSpace isConnected_connectedComponent, IsMarkedSurface.opens h _⟩

/-- The surfaces of the examples above are connected, as the source assumes: the plane, the
torus, the closed annulus and the closed square, with finitely many marked points, are connected
marked surfaces. -/
theorem isMarkedSurface_and_connectedSpace_examples :
    (∀ M : Set ℂ, M.Finite → IsMarkedSurface 𝓘(ℝ, ℂ) ℂ M ∧ ConnectedSpace ℂ) ∧
      (∀ M : Set (Circle × Circle), M.Finite →
        IsMarkedSurface ((𝓡 1).prod (𝓡 1)) (Circle × Circle) M ∧
          ConnectedSpace (Circle × Circle)) ∧
      (∀ M : Set (Circle × Set.Icc (0 : ℝ) 1), M.Finite →
        IsMarkedSurface ((𝓡 1).prod (𝓡∂ 1)) (Circle × Set.Icc (0 : ℝ) 1) M ∧
          ConnectedSpace (Circle × Set.Icc (0 : ℝ) 1)) ∧
      ∀ M : Set (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1), M.Finite →
        IsMarkedSurface ((𝓡∂ 1).prod (𝓡∂ 1)) (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) M ∧
          ConnectedSpace (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :=
  ⟨fun M h => ⟨(isMarkedSurface_plane_iff M).2 h, inferInstance⟩,
    fun M h => ⟨(isMarkedSurface_torus_iff M).2 h, inferInstance⟩,
    fun M h => ⟨(isMarkedSurface_annulus_iff M).2 h, inferInstance⟩,
    fun M h => ⟨(isMarkedSurface_square_iff M).2 h, inferInstance⟩⟩

/-- `IsMarkedSurface` is wider than the source's notion, which asks for a connected surface: the
plane without the imaginary axis, an open subset of the plane, with the marked points `1` and
`-1`, one in each half-plane, is a marked surface, and it is not connected. -/
theorem exists_isMarkedSurface_not_connectedSpace :
    ∃ U : TopologicalSpace.Opens ℂ,
      IsMarkedSurface 𝓘(ℝ, ℂ) U ((↑) ⁻¹' ({1, -1} : Set ℂ) : Set U) ∧ ¬ ConnectedSpace U := by
  refine ⟨⟨{z : ℂ | z.re ≠ 0}, isOpen_ne_fun Complex.continuous_re continuous_const⟩,
    IsMarkedSurface.opens ((isMarkedSurface_plane_iff _).2 (Set.toFinite _)) _, fun hU => ?_⟩
  have h1 : (1 : ℂ) ∈ {z : ℂ | z.re ≠ 0} := by simp
  have h2 : (-1 : ℂ) ∈ {z : ℂ | z.re ≠ 0} := by simp
  obtain ⟨z, hz⟩ := intermediate_value_univ (⟨-1, h2⟩ : {z : ℂ | z.re ≠ 0}) ⟨1, h1⟩
    (Complex.continuous_re.comp continuous_subtype_val)
    (show (0 : ℝ) ∈ Set.Icc _ _ by simp)
  exact z.2 hz

/-- A marked surface in the sense of Przytycki, Sikora and Muller, where the surface is oriented
and all marked points lie on the boundary, is a marked surface. -/
theorem isMarkedSurface_of_markedSurface {F : Type*} [TopologicalSpace F] [T2Space F]
    [SecondCountableTopology F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
    {B : Set F} (Y : Skein.MarkedSurface F B) : IsMarkedSurface (𝓡∂ 2) F B :=
  ⟨finrank_euclideanSpace_fin, Y.finite⟩

/-- The marked surfaces of Przytycki, Sikora and Muller are exactly the marked surfaces modelled
on the half-plane that are orientable and have all their marked points on the boundary. -/
theorem nonempty_markedSurface_iff {F : Type*} [TopologicalSpace F] [T2Space F]
    [SecondCountableTopology F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
    {B : Set F} :
    Nonempty (Skein.MarkedSurface F B) ↔
      IsMarkedSurface (𝓡∂ 2) F B ∧ Manifold.IsOrientableB (𝓡∂ 2) F ∧
        B ⊆ (𝓡∂ 2).boundary F := by
  constructor
  · rintro ⟨Y⟩
    exact ⟨isMarkedSurface_of_markedSurface Y, ⟨Y.orientation⟩, Y.subset_boundary⟩
  · rintro ⟨h, ⟨o⟩, hB⟩
    exact ⟨⟨o, h.finite, hB⟩⟩

/-- The twice punctured plane is a marked surface, and the unit circle around the two punctures,
with any positive weight, is an integer lamination of it. -/
theorem isMarkedSurface_and_isIntegerLamination_plane_circle {n : ℕ} (hn : n ≠ 0) :
    IsMarkedSurface 𝓘(ℝ, ℂ) ℂ {1 / 2, -1 / 2} ∧
      IsIntegerLamination ({1 / 2, -1 / 2} : Set ℂ)
        (Finsupp.single (Metric.sphere (0 : ℂ) 1) n) :=
  ⟨isMarkedSurface_plane_pair, isIntegerLamination_plane_circle hn⟩

end MarkedSurfaces

end LaminationSanity
