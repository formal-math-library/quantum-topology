/-
Tests for the bands basis of a marked surface.
-/
import Canon.MarkedSurface.BandsFamily
import Canon.MarkedSurface.Lamination.Sanity
import Canon.MarkedSurface.LaminationIsotopy.Sanity
import Canon.Surface.Torus
import Canon.Lemmas.MarkedSurface.Basis.Assembly
import Canon.Lemmas.MarkedSurface.Basis.Bangle
import Canon.Lemmas.MarkedSurface.DiskTangle.Main
import Canon.Lemmas.MarkedSurface.GeneralPosition.Main
import Canon.Lemmas.MarkedSurface.Moves.Invariance
import Canon.Lemmas.MarkedSurface.Parallel.Main
import Canon.Lemmas.MarkedSurface.StateSum.Exists
import Canon.Lemmas.MarkedSurface.StateSum.SimpleReduction

/-!
# Tests for the bands basis of a marked surface

* the index: two integer laminations have the same class exactly when they are isotopic, and
  every index is the class of an integer lamination; the straight arc and the arc of a parabola
  between two marked points are two laminations and one index, as are two parallel loops of the
  torus, and a loop with the weights `1` and `2` gives two indices;
* the member of `MarkedSurface.bandsFamily M` at the class of an integer lamination `μ` is
  `MarkedSurface.band M μ`: the product over the curves `C` of `μ` of `U_(μ C)(⟨C⟩)` for a
  loop and of `⟨C⟩ ^ μ C` for an arc;
* values: `1` at the empty lamination; at a loop with the weights `1`, `2`, `3` the elements
  `⟨C⟩`, `⟨C⟩² - 1`, `⟨C⟩³ - 2⟨C⟩`, with the recurrence `Band_(n+2) = ⟨C⟩ Band_(n+1) - Band_n`
  of the polynomials `U_n`; at an arc with the weight `n` the power `⟨C⟩ ^ n`;
* the band as an average of diagrams: on the torus, twice the member at a loop with the weight
  `2` is the sum of the classes of the two diagrams got by joining two parallel strands in the
  two ways;
* the member at a lamination made of arcs is its bangle, and the member at a loop with the
  weight `2` is neither the bangle nor the bracelet;
* the members are the elements `Band(μ)` of the statement that the bands are a basis;
* a basis: on a compact oriented marked surface no component of which is a sphere with exactly
  one marked point, and so on the torus, the family is injective, linearly independent over `ℤ`
  and spans the skein algebra;
* the member at the union of two laminations without a common curve is the product of their
  members;
* the family is natural under the homeomorphisms that preserve the marked points;
* a surface with at most one point has the single member `1`, and on the torus the square of the
  class of a loop, the bangle of the loop with the weight `2`, is no member.
-/

namespace MarkedSurface.BandsFamilySanity

open LaminationSanity Polynomial
open scoped Manifold ContDiff

variable {S : Type*} [TopologicalSpace S]

/-! ### The index -/

/-- Two integer laminations have the same class exactly when they are isotopic. -/
theorem mk_eq_mk_iff {M : Set S} (μ ν : {μ : Set S →₀ ℕ // IsIntegerLamination M μ}) :
    LaminationClass.mk M μ = LaminationClass.mk M ν ↔
      LaminationIsotopic M (μ : Set S →₀ ℕ) ν := by
  have he : Equivalence fun μ ν : {μ : Set S →₀ ℕ // IsIntegerLamination M μ} =>
      LaminationIsotopic M (μ : Set S →₀ ℕ) ν :=
    ⟨fun μ => laminationIsotopic_refl M μ, fun h => h.symm, fun h h' => h.trans h'⟩
  exact Quot.eq.trans he.eqvGen_iff

/-- Every index is the class of an integer lamination. -/
theorem exists_mk_eq {M : Set S} (c : LaminationClass M) :
    ∃ μ : {μ : Set S →₀ ℕ // IsIntegerLamination M μ}, LaminationClass.mk M μ = c :=
  Quot.exists_rep c

/-- Every index of the bands basis is the class of an integer lamination, and the member at the
index is the band of that lamination. -/
theorem exists_mk_eq_and_bandsFamily_eq {M : Set S} (c : LaminationClass M) :
    ∃ μ : {μ : Set S →₀ ℕ // IsIntegerLamination M μ},
      LaminationClass.mk M μ = c ∧ bandsFamily M c = band M μ := by
  obtain ⟨μ, rfl⟩ := exists_mk_eq c
  exact ⟨μ, rfl, rfl⟩

/-- The straight arc from `0` to `1` and the arc of a parabola with the same end points, with
the same weight, are isotopic integer laminations, and so they are one index. -/
theorem mk_segment_eq_mk_parabola {n : ℕ} (hn : n ≠ 0)
    (h : IsIntegerLamination ({0, 1} : Set ℂ) (Finsupp.single (segment ℝ (0 : ℂ) 1) n))
    (h' : IsIntegerLamination ({0, 1} : Set ℂ)
      (Finsupp.single {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 ∧ z.im = z.re * (1 - z.re)} n)) :
    LaminationClass.mk ({0, 1} : Set ℂ) ⟨Finsupp.single (segment ℝ (0 : ℂ) 1) n, h⟩ =
      LaminationClass.mk ({0, 1} : Set ℂ)
        ⟨Finsupp.single {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 ∧ z.im = z.re * (1 - z.re)} n, h'⟩ :=
  (mk_eq_mk_iff _ _).2 ((laminationIsotopic_single_iff hn).2
    ⟨rfl, ambientIsotopic_segment_parabola⟩)

/-- Two different integer laminations that are one index of the bands basis: the straight arc
and the arc of the parabola from `0` to `1`, each with the weight `2`.  The member at their
index is the square of the class of the straight arc. -/
theorem exists_ne_and_mk_eq_and_bandsFamily_eq :
    ∃ μ ν : {μ : Set ℂ →₀ ℕ // IsIntegerLamination ({0, 1} : Set ℂ) μ},
      μ ≠ ν ∧ LaminationClass.mk ({0, 1} : Set ℂ) μ = LaminationClass.mk ({0, 1} : Set ℂ) ν ∧
        bandsFamily ({0, 1} : Set ℂ) (LaminationClass.mk ({0, 1} : Set ℂ) ν) =
          SkeinAlgebra.mk {0, 1} (segment ℝ (0 : ℂ) 1) ^ 2 := by
  obtain ⟨h, h', hne, -⟩ := isIntegerLamination_segment_parabola_and_bracelet_eq
  have he := mk_segment_eq_mk_parabola two_ne_zero h h'
  refine ⟨⟨_, h⟩, ⟨_, h'⟩, fun e => hne (congrArg Subtype.val e), he, ?_⟩
  rw [← he]
  exact band_single_of_arc ⟨0, left_mem_segment ℝ _ _, by simp⟩ 2

/-- The loop `Circle × {1}` of the torus with the weights `1` and `2` gives two indices. -/
theorem mk_torus_loop_one_ne_two :
    LaminationClass.mk (∅ : Set (Circle × Circle))
        ⟨Finsupp.single {q : Circle × Circle | q.2 = 1} 1,
          isIntegerLamination_torus_loop one_ne_zero⟩ ≠
      LaminationClass.mk (∅ : Set (Circle × Circle))
        ⟨Finsupp.single {q : Circle × Circle | q.2 = 1} 2,
          isIntegerLamination_torus_loop two_ne_zero⟩ := fun h =>
  absurd ((laminationIsotopic_single_iff one_ne_zero).1 ((mk_eq_mk_iff _ _).1 h)).1 (by decide)

/-! ### The notion unfolded -/

/-- The member of the bands basis at the class of an integer lamination is its band. -/
theorem bandsFamily_mk (M : Set S) (μ : {μ : Set S →₀ ℕ // IsIntegerLamination M μ}) :
    bandsFamily M (LaminationClass.mk M μ) = band M μ :=
  rfl

open Classical in
/-- **The form of the source.**  The member at the class of the lamination with the pairs
`(a, C)`, where `C` runs over the curves and `a = μ C`, is the product of the factors
`Band_a(C)`: the value `U_a(⟨C⟩)` of the `a`-th band if `C` is a loop, a curve through no marked
point, and the power `⟨C⟩ ^ a` if `C` is an arc. -/
theorem bandsFamily_eq_prod (M : Set S) (μ : {μ : Set S →₀ ℕ // IsIntegerLamination M μ}) :
    bandsFamily M (LaminationClass.mk M μ) = ∏ C ∈ (μ : Set S →₀ ℕ).support,
      if C ∩ M = ∅ then aeval (SkeinAlgebra.mk M C) (Chebyshev.S ℤ ((μ : Set S →₀ ℕ) C))
      else SkeinAlgebra.mk M C ^ (μ : Set S →₀ ℕ) C :=
  rfl

/-- Isotopic integer laminations are one index, and so they have one member. -/
theorem bandsFamily_mk_eq_of_laminationIsotopic {M : Set S}
    (μ ν : {μ : Set S →₀ ℕ // IsIntegerLamination M μ})
    (h : LaminationIsotopic M (μ : Set S →₀ ℕ) ν) :
    bandsFamily M (LaminationClass.mk M μ) = bandsFamily M (LaminationClass.mk M ν) :=
  congrArg (bandsFamily M) ((mk_eq_mk_iff μ ν).2 h)

/-! ### Values -/

/-- The member at the class of the empty lamination is `1`. -/
theorem bandsFamily_zero (M : Set S) (h : IsIntegerLamination M 0) :
    bandsFamily M (LaminationClass.mk M ⟨0, h⟩) = 1 :=
  band_zero M

/-- The member at one loop `C` with the weight `n` is `U_n(⟨C⟩)`. -/
theorem bandsFamily_loop {M C : Set S} (hC : C ∩ M = ∅) {n : ℕ}
    (h : IsIntegerLamination M (Finsupp.single C n)) :
    bandsFamily M (LaminationClass.mk M ⟨Finsupp.single C n, h⟩) =
      aeval (SkeinAlgebra.mk M C) (Chebyshev.S ℤ n) :=
  band_single_of_loop hC n

/-- The member at one loop with the weight `1` is the class of the loop. -/
theorem bandsFamily_loop_one {M C : Set S} (hC : C ∩ M = ∅)
    (h : IsIntegerLamination M (Finsupp.single C 1)) :
    bandsFamily M (LaminationClass.mk M ⟨Finsupp.single C 1, h⟩) = SkeinAlgebra.mk M C := by
  rw [bandsFamily_loop hC]
  simp

/-- The member at one loop with the weight `2` is `⟨C⟩² - 1`. -/
theorem bandsFamily_loop_two {M C : Set S} (hC : C ∩ M = ∅)
    (h : IsIntegerLamination M (Finsupp.single C 2)) :
    bandsFamily M (LaminationClass.mk M ⟨Finsupp.single C 2, h⟩) = SkeinAlgebra.mk M C ^ 2 - 1 :=
  band_loop_two hC

/-- The member at one loop with the weight `3` is `⟨C⟩³ - 2⟨C⟩`. -/
theorem bandsFamily_loop_three {M C : Set S} (hC : C ∩ M = ∅)
    (h : IsIntegerLamination M (Finsupp.single C 3)) :
    bandsFamily M (LaminationClass.mk M ⟨Finsupp.single C 3, h⟩) =
      SkeinAlgebra.mk M C ^ 3 - 2 * SkeinAlgebra.mk M C :=
  (band_bracelet_loop_three hC).1

/-- The recurrence of the polynomials `U_n` for the members at one loop:
`Band_(n+2)(C) = ⟨C⟩ Band_(n+1)(C) - Band_n(C)`; for `n = 0` the last member is the member `1`
at the empty lamination. -/
theorem bandsFamily_loop_add_two {M C : Set S} (hC : C ∩ M = ∅) {n : ℕ}
    (h₀ : IsIntegerLamination M (Finsupp.single C n))
    (h₁ : IsIntegerLamination M (Finsupp.single C (n + 1)))
    (h₂ : IsIntegerLamination M (Finsupp.single C (n + 2))) :
    bandsFamily M (LaminationClass.mk M ⟨Finsupp.single C (n + 2), h₂⟩) =
      SkeinAlgebra.mk M C * bandsFamily M (LaminationClass.mk M ⟨Finsupp.single C (n + 1), h₁⟩) -
        bandsFamily M (LaminationClass.mk M ⟨Finsupp.single C n, h₀⟩) := by
  have h := band_loop_mul (M := M) hC (k := n + 1) (Nat.succ_ne_zero n)
  simp only [bandsFamily_mk]
  rw [Nat.add_sub_cancel] at h
  linear_combination -h

/-- The member at one arc `C` with the weight `n` is the `n`-th power of the class of `C`, the
class of `n` parallel copies of the arc. -/
theorem bandsFamily_arc {M C : Set S} (hC : (C ∩ M).Nonempty) {n : ℕ}
    (h : IsIntegerLamination M (Finsupp.single C n)) :
    bandsFamily M (LaminationClass.mk M ⟨Finsupp.single C n, h⟩) = SkeinAlgebra.mk M C ^ n :=
  band_single_of_arc hC n

/-- A loop of the torus that bounds no disc, with the weight `2`: the member is `⟨L⟩² - 1`. -/
theorem bandsFamily_torus_loop :
    bandsFamily (∅ : Set (Circle × Circle))
        (LaminationClass.mk (∅ : Set (Circle × Circle))
          ⟨Finsupp.single {q : Circle × Circle | q.2 = 1} 2,
            isIntegerLamination_torus_loop two_ne_zero⟩) =
      SkeinAlgebra.mk ∅ {q : Circle × Circle | q.2 = 1} ^ 2 - 1 :=
  bandsFamily_loop_two (Set.inter_empty _) _

/-- **The band as an average.**  On the torus, twice the member at the loop `Circle × {1}` with
the weight `2` is the sum of the classes of two diagrams: two parallel copies of the loop, and
the loop that runs twice around, which are the two ways of joining two parallel strands again
after a cut. -/
theorem two_mul_bandsFamily_torus_loop :
    2 * bandsFamily (∅ : Set (Circle × Circle))
        (LaminationClass.mk (∅ : Set (Circle × Circle))
          ⟨Finsupp.single {q : Circle × Circle | q.2 = 1} 2,
            isIntegerLamination_torus_loop two_ne_zero⟩) =
      SkeinAlgebra.mk (∅ : Set (Circle × Circle)) torusDoubleParallel +
        SkeinAlgebra.mk (∅ : Set (Circle × Circle)) torusDouble :=
  bangle_band_bracelet_torus_loop_two_eq_mk.2.2

/-- The arc from the marked point `0` to the marked point `1` of the plane with the weight `5`:
the member is the fifth power of the class of the arc. -/
theorem bandsFamily_segment :
    bandsFamily ({0, 1} : Set ℂ)
        (LaminationClass.mk ({0, 1} : Set ℂ)
          ⟨Finsupp.single (segment ℝ (0 : ℂ) 1) 5, isIntegerLamination_segment⟩) =
      SkeinAlgebra.mk {0, 1} (segment ℝ (0 : ℂ) 1) ^ 5 :=
  bandsFamily_arc ⟨0, left_mem_segment ℝ _ _, by simp⟩ _

/-- Two arcs from the marked point `0` to the marked points `1` and `i`, with the weights `2`
and `3`. -/
theorem bandsFamily_two_segments :
    bandsFamily ({0, 1, Complex.I} : Set ℂ)
        (LaminationClass.mk ({0, 1, Complex.I} : Set ℂ)
          ⟨Finsupp.single (segment ℝ (0 : ℂ) 1) 2 +
              Finsupp.single (segment ℝ (0 : ℂ) Complex.I) 3,
            isIntegerLamination_two_segments⟩) =
      SkeinAlgebra.mk {0, 1, Complex.I} (segment ℝ (0 : ℂ) 1) ^ 2 *
        SkeinAlgebra.mk {0, 1, Complex.I} (segment ℝ (0 : ℂ) Complex.I) ^ 3 :=
  bangle_band_bracelet_two_segments.2.1

/-! ### Bands, bangles and bracelets -/

/-- At a lamination made of arcs, curves each through some marked point, the member is the
bangle of the lamination: only the loops are replaced by bands. -/
theorem bandsFamily_eq_bangle_of_arcs {M : Set S}
    (μ : {μ : Set S →₀ ℕ // IsIntegerLamination M μ})
    (h : ∀ C, (μ : Set S →₀ ℕ) C ≠ 0 → (C ∩ M).Nonempty) :
    bandsFamily M (LaminationClass.mk M μ) = bangle M μ :=
  (band_bracelet_eq_bangle_of_arcs h).1

/-- The member at a loop with the weight `2` is not the bangle of the loop, and not its
bracelet: for the unit circle around the two marked points `1/2` and `-1/2` of the plane the
three elements are `⟨C⟩² - 1`, `⟨C⟩²` and `⟨C⟩² - 2`, and `1 ≠ 0` in the skein algebra. -/
theorem bandsFamily_plane_circle_ne :
    bandsFamily ({1 / 2, -1 / 2} : Set ℂ)
        (LaminationClass.mk ({1 / 2, -1 / 2} : Set ℂ)
          ⟨Finsupp.single (Metric.sphere (0 : ℂ) 1) 2,
            isIntegerLamination_plane_circle two_ne_zero⟩) ≠
        bangle {1 / 2, -1 / 2} (Finsupp.single (Metric.sphere (0 : ℂ) 1) 2) ∧
      bandsFamily ({1 / 2, -1 / 2} : Set ℂ)
        (LaminationClass.mk ({1 / 2, -1 / 2} : Set ℂ)
          ⟨Finsupp.single (Metric.sphere (0 : ℂ) 1) 2,
            isIntegerLamination_plane_circle two_ne_zero⟩) ≠
        bracelet {1 / 2, -1 / 2} (Finsupp.single (Metric.sphere (0 : ℂ) 1) 2) := by
  have hM : Metric.sphere (0 : ℂ) 1 ∩ ({1 / 2, -1 / 2} : Set ℂ) = ∅ := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      mem_sphere_zero_iff_norm, Set.mem_empty_iff_false, iff_false, not_and]
    rintro h (rfl | rfl) <;> norm_num at h
  have h10 := SkeinAlgebra.one_ne_zero ({1 / 2, -1 / 2} : Set ℂ)
  rw [bandsFamily_loop_two hM, bangle_single, bracelet_loop_two hM]
  exact ⟨fun h => h10 (by linear_combination -h), fun h => h10 (by linear_combination h)⟩

/-! ### The set of the members -/

/-- The members of the family are the bands of the integer laminations: the range of the family
is the image of the set of the integer laminations under `MarkedSurface.band`, the set which
the basis theorem is about. -/
theorem range_bandsFamily (M : Set S) :
    Set.range (bandsFamily M) = band M '' {μ | IsIntegerLamination M μ} := by
  ext b
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨μ, rfl⟩ := exists_mk_eq c
    exact ⟨μ, μ.2, rfl⟩
  · rintro ⟨μ, hμ, rfl⟩
    exact ⟨LaminationClass.mk M ⟨μ, hμ⟩, rfl⟩

/-! ### A basis -/

/-- Proposition 4.10 of the source for the bands, as it is stated there: on a compact oriented
marked surface no component of which is a sphere with exactly one marked point, the bands of
the integer laminations are linearly independent over `ℤ`, they span the skein algebra, and two
integer laminations have the same band exactly when they are isotopic.  The state sum of the
surface and the diagrams of parallel copies of the laminations give the three properties. -/
theorem band_basis
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [CompactSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] (o : Manifold.Orientation I S)
    {M : Set S} (hSM : IsMarkedSurface I S M)
    (hS : ∀ x : S,
      Nonempty (connectedComponent x ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
        (connectedComponent x ∩ M).ncard ≠ 1) :
    LinearIndepOn ℤ id (band M '' {μ | IsIntegerLamination M μ}) ∧
      Submodule.span ℤ (band M '' {μ | IsIntegerLamination M μ}) = ⊤ ∧
      ∀ μ ν : Set S →₀ ℕ, IsIntegerLamination M μ → IsIntegerLamination M ν →
        (band M μ = band M ν ↔ LaminationIsotopic M μ ν) := by
  obtain ⟨N, hN⟩ := exists_isStateSum hSM hS
  obtain ⟨D, hD, hDiso⟩ := exists_parallelDiagram o hSM
  have hM : M.Finite := hSM.finite
  refine hN.bangles_bands_bracelets_basis hM.isClosed
    (fun K L hK hL => ?_) (fun K L L' hK hL hLL' hKL hKL' hu hu' => ?_)
    (fun K L L' hK _ hL' hKL hu h => hN.union_loop hSM hK hL' hKL hu h)
    (fun K L L' p hK _ hL' hKL hu h => hN.union_puncture hSM hK hL' hKL hu h)
    (fun K L hK _ hKL hu h => hN.union_monogon hSM hK hKL hu h)
    (fun K hK => hK.exists_isIntegerLamination_bangle_eq hSM) hD hDiso (band M) (by simp)
  · obtain ⟨L', hLL', hKL'⟩ := exists_ambientIsotopic_inGeneralPosition hM hK hL
    exact ⟨L', hLL', hKL'.1, hKL'.2⟩
  · exact hN.union_eq_of_forall_simple hM
      (fun K L L' hK hL hLL' hKL hKL' => hN.union_eq_of_simple hM hK hL hLL' hKL hKL')
      hK hL hLL' ⟨hKL, hu⟩ ⟨hKL', hu'⟩

/-- **The bands basis is a basis** (Proposition 4.10 of the source).  On a compact oriented
marked surface no component of which is a sphere with exactly one marked point, the family of
the bands, indexed by the integer laminations up to isotopy, has no repeated member, is
linearly independent over `ℤ` and spans the skein algebra. -/
theorem injective_and_linearIndependent_and_span_bandsFamily
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [CompactSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] (o : Manifold.Orientation I S)
    {M : Set S} (hSM : IsMarkedSurface I S M)
    (hS : ∀ x : S,
      Nonempty (connectedComponent x ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
        (connectedComponent x ∩ M).ncard ≠ 1) :
    Function.Injective (bandsFamily M) ∧ LinearIndependent ℤ (bandsFamily M) ∧
      Submodule.span ℤ (Set.range (bandsFamily M)) = ⊤ := by
  obtain ⟨hli, hspan, hiso⟩ := band_basis o hSM hS
  have hinj : Function.Injective (bandsFamily M) := by
    intro c c' h
    obtain ⟨μ, rfl⟩ := exists_mk_eq c
    obtain ⟨ν, rfl⟩ := exists_mk_eq c'
    exact (mk_eq_mk_iff μ ν).2 ((hiso μ ν μ.2 ν.2).1 h)
  rw [← range_bandsFamily] at hli hspan
  exact ⟨hinj, (linearIndepOn_id_range_iff hinj).1 hli, hspan⟩

/-- On such a surface two integer laminations have the same member exactly when they are
isotopic, that is, exactly when they are one index: the index of the family is the lamination
up to isotopy, and no more. -/
theorem bandsFamily_mk_eq_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [CompactSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] (o : Manifold.Orientation I S)
    {M : Set S} (hSM : IsMarkedSurface I S M)
    (hS : ∀ x : S,
      Nonempty (connectedComponent x ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
        (connectedComponent x ∩ M).ncard ≠ 1)
    (μ ν : {μ : Set S →₀ ℕ // IsIntegerLamination M μ}) :
    bandsFamily M (LaminationClass.mk M μ) = bandsFamily M (LaminationClass.mk M ν) ↔
      LaminationIsotopic M (μ : Set S →₀ ℕ) ν :=
  (band_basis o hSM hS).2.2 μ ν μ.2 ν.2

/-- On such a surface the bands basis is the family of the vectors of a basis of the skein
algebra over `ℤ`, indexed by the integer laminations up to isotopy. -/
theorem exists_basis_eq_bandsFamily
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [CompactSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] (o : Manifold.Orientation I S)
    {M : Set S} (hSM : IsMarkedSurface I S M)
    (hS : ∀ x : S,
      Nonempty (connectedComponent x ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
        (connectedComponent x ∩ M).ncard ≠ 1) :
    ∃ b : Module.Basis (LaminationClass M) ℤ (SkeinAlgebra M), ⇑b = bandsFamily M := by
  obtain ⟨-, hli, hspan⟩ := injective_and_linearIndependent_and_span_bandsFamily o hSM hS
  exact ⟨Module.Basis.mk hli (by rw [hspan]), Module.Basis.coe_mk _ _⟩

/-- **The torus.**  The bands basis of the torus without marked points is a basis of its skein
algebra over `ℤ`: the family has no repeated member, is linearly independent and spans. -/
theorem injective_and_linearIndependent_and_span_bandsFamily_torus :
    Function.Injective (bandsFamily (∅ : Set (Circle × Circle))) ∧
      LinearIndependent ℤ (bandsFamily (∅ : Set (Circle × Circle))) ∧
      Submodule.span ℤ (Set.range (bandsFamily (∅ : Set (Circle × Circle)))) = ⊤ :=
  injective_and_linearIndependent_and_span_bandsFamily
    Surface.torusOrientation ((isMarkedSurface_torus_iff _).2 Set.finite_empty)
    fun x _ => by simp

/-- On the torus the members at the loop `Circle × {1}` with the weights `1` and `2` are two
different elements: `⟨L⟩ ≠ ⟨L⟩² - 1`. -/
theorem mk_torus_loop_ne_sq_sub_one :
    SkeinAlgebra.mk (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} ≠
      SkeinAlgebra.mk (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} ^ 2 - 1 := by
  intro h
  have h1 := bandsFamily_loop_one (M := (∅ : Set (Circle × Circle))) (Set.inter_empty _)
    (isIntegerLamination_torus_loop one_ne_zero)
  have h2 := bandsFamily_loop_two (M := (∅ : Set (Circle × Circle))) (Set.inter_empty _)
    (isIntegerLamination_torus_loop two_ne_zero)
  exact mk_torus_loop_one_ne_two
    (injective_and_linearIndependent_and_span_bandsFamily_torus.1 (h1.trans (h.trans h2.symm)))

/-- The two parallel loops `Circle × {1}` and `Circle × {-1}` of the torus, with one weight, are
one index of the bands basis. -/
theorem mk_torus_loops_eq {n : ℕ} (hn : n ≠ 0)
    (h : IsIntegerLamination (∅ : Set (Circle × Circle))
      (Finsupp.single {q : Circle × Circle | q.2 = -1} n)) :
    LaminationClass.mk (∅ : Set (Circle × Circle))
        ⟨Finsupp.single {q : Circle × Circle | q.2 = 1} n, isIntegerLamination_torus_loop hn⟩ =
      LaminationClass.mk (∅ : Set (Circle × Circle))
        ⟨Finsupp.single {q : Circle × Circle | q.2 = -1} n, h⟩ :=
  (mk_eq_mk_iff _ _).2 (laminationIsotopic_torus_loops hn)

/-- The member of the bands basis of the torus at the class of the loop `Circle × {1}` with the
weight `n` is also `U_n` of the class of the parallel loop `Circle × {-1}`: the two loops are
one index. -/
theorem bandsFamily_torus_loop_eq_aeval_parallel {n : ℕ} (hn : n ≠ 0) :
    bandsFamily (∅ : Set (Circle × Circle))
        (LaminationClass.mk (∅ : Set (Circle × Circle))
          ⟨Finsupp.single {q : Circle × Circle | q.2 = 1} n,
            isIntegerLamination_torus_loop hn⟩) =
      aeval (SkeinAlgebra.mk (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = -1})
        (Chebyshev.S ℤ n) := by
  have h := (laminationIsotopic_torus_loops hn).isIntegerLamination
    (isIntegerLamination_torus_loop hn)
  rw [mk_torus_loops_eq hn h]
  exact bandsFamily_loop (Set.inter_empty _) h

/-! ### Products and naturality -/

/-- The member at the union of two laminations without a common curve is the product of their
members. -/
theorem bandsFamily_add {M : Set S} {μ ν : Set S →₀ ℕ} (hμ : IsIntegerLamination M μ)
    (hν : IsIntegerLamination M ν) (h : IsIntegerLamination M (μ + ν))
    (hd : Disjoint μ.support ν.support) :
    bandsFamily M (LaminationClass.mk M ⟨μ + ν, h⟩) =
      bandsFamily M (LaminationClass.mk M ⟨μ, hμ⟩) * bandsFamily M (LaminationClass.mk M ⟨ν, hν⟩) :=
  band_add hd

/-- **Naturality.**  A homeomorphism `f` of the surface that maps the set of marked points onto
itself induces an automorphism of the skein algebra, which sends the class of every curve diagram
to the class of its image, and this automorphism carries the member at the class of a lamination
`μ` to the member at the class of the lamination of the images of the curves of `μ`, with the
same weights. -/
theorem bandsFamily_natural {M : Set S} (f : S ≃ₜ S) (hf : f '' M = M) :
    ∃ φ : SkeinAlgebra M ≃ₐ[ℤ] SkeinAlgebra M,
      (∀ K : Set S, IsCurveDiagram M K →
        φ (SkeinAlgebra.mk M K) = SkeinAlgebra.mk M (f '' K)) ∧
      ∀ μ : {μ : Set S →₀ ℕ // IsIntegerLamination M μ},
        φ (bandsFamily M (LaminationClass.mk M μ)) =
          bandsFamily M (LaminationClass.mk M ⟨(μ : Set S →₀ ℕ).mapDomain fun C => f '' C,
            isIntegerLamination_mapDomain_image f hf μ.2⟩) := by
  obtain ⟨φ, hφ⟩ := exists_algEquiv_image f hf
  exact ⟨φ, fun K _ => hφ K, fun μ =>
    (bracelet_band_bangle_mapDomain_image f hf (φ : SkeinAlgebra M →+* SkeinAlgebra M) hφ μ).2.1⟩

/-! ### What is no member -/

/-- A surface with at most one point has no integer lamination but the empty one, so its bands
basis has the single member `1`. -/
theorem bandsFamily_eq_one_of_subsingleton [Subsingleton S] (M : Set S)
    (c : LaminationClass M) : bandsFamily M c = 1 := by
  obtain ⟨μ, rfl⟩ := exists_mk_eq c
  have h0 : (μ : Set S →₀ ℕ) = 0 := by
    ext C
    by_contra hC
    obtain ⟨x, hx⟩ := IsIntegerLamination.nonempty μ.2 hC
    exact (IsIntegerLamination.isCurveDiagram μ.2 hC).1.ne_singleton x
      (Set.eq_singleton_iff_unique_mem.2 ⟨hx, fun y _ => Subsingleton.elim y x⟩)
  rw [bandsFamily_mk, h0, band_zero]

/-- On the torus the square `⟨L⟩²` of the class of the loop `Circle × {1}`, the bangle of the
loop with the weight `2`, is no member of the bands basis: it is the sum of the members
`⟨L⟩² - 1` and `1`, and the members are linearly independent. -/
theorem sq_mk_torus_loop_notMem_range_bandsFamily :
    SkeinAlgebra.mk (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} ^ 2 ∉
      Set.range (bandsFamily (∅ : Set (Circle × Circle))) := by
  rintro ⟨c, hc⟩
  obtain ⟨-, hli, -⟩ := injective_and_linearIndependent_and_span_bandsFamily_torus
  have h2 := bandsFamily_torus_loop
  have h0 := bandsFamily_zero (∅ : Set (Circle × Circle)) (isIntegerLamination_zero _)
  have h20 : LaminationClass.mk (∅ : Set (Circle × Circle))
      ⟨Finsupp.single {q : Circle × Circle | q.2 = 1} 2,
        isIntegerLamination_torus_loop two_ne_zero⟩ ≠
      LaminationClass.mk (∅ : Set (Circle × Circle)) ⟨0, isIntegerLamination_zero _⟩ :=
    fun h => absurd (laminationIsotopic_zero_iff.1 ((mk_eq_mk_iff _ _).1 h.symm)) (by simp)
  generalize LaminationClass.mk (∅ : Set (Circle × Circle))
      ⟨Finsupp.single {q : Circle × Circle | q.2 = 1} 2,
        isIntegerLamination_torus_loop two_ne_zero⟩ = c₂ at h2 h20
  generalize LaminationClass.mk (∅ : Set (Circle × Circle))
      ⟨0, isIntegerLamination_zero _⟩ = c₀ at h0 h20
  have hfs : Finsupp.single c (1 : ℤ) = Finsupp.single c₂ 1 + Finsupp.single c₀ 1 :=
    hli (by
      simp only [map_add, Finsupp.linearCombination_single, one_smul]
      rw [hc, h2, h0]
      ring)
  have e2 := DFunLike.congr_fun hfs c₂
  have e0 := DFunLike.congr_fun hfs c₀
  rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne h20, add_zero] at e2
  rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne' h20, zero_add] at e0
  have hcc₂ : c = c₂ := by
    by_contra hne
    rw [Finsupp.single_eq_of_ne' hne] at e2
    exact zero_ne_one e2
  have hcc₀ : c = c₀ := by
    by_contra hne
    rw [Finsupp.single_eq_of_ne' hne] at e0
    exact zero_ne_one e0
  exact h20 (hcc₂.symm.trans hcc₀)

end MarkedSurface.BandsFamilySanity
