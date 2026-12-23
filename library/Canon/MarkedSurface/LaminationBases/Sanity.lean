/-
Tests for the three lamination bases of a marked surface.
-/
import Canon.MarkedSurface.LaminationBases
import Canon.MarkedSurface.BanglesFamily.Sanity
import Canon.MarkedSurface.BandsFamily.Sanity
import Canon.MarkedSurface.BraceletsBasis.Sanity

/-!
# Tests for the three lamination bases of a marked surface

* `MarkedSurface.laminationBasis M 0`, `M 1`, `M 2` are the sets of the bangles, of the bands and
  of the bracelets of the integer laminations: the range of `MarkedSurface.banglesFamily`, the
  range of `MarkedSurface.bandsFamily` and the set `MarkedSurface.braceletsBasis`;
* the three members at one lamination: `1` at the empty one; `⟨C⟩` three times at a curve with
  the weight `1`; `⟨C⟩²`, `⟨C⟩² - 1`, `⟨C⟩² - 2` at a loop with the weight `2`; `⟨C⟩³`,
  `⟨C⟩³ - 2⟨C⟩`, `⟨C⟩³ - 3⟨C⟩` at a loop with the weight `3`; three times `⟨C⟩ ^ n` at an arc;
  the product of the members of the parts at a lamination made of two parts;
* members on the torus, in the plane with marked points and in the disc with four marked points
  on its boundary, as elements and as classes of diagrams;
* at a loop with the weight `2` the three members are different elements, and the band is a
  member of `B₁` and of neither `B₀` nor `B₂`;
* a homeomorphism that preserves the marked points maps each of the three sets into itself;
* what is no member: on a surface with at most one point each set is `{1}`; in the plane without
  marked points `0` is no bangle and no bracelet.
-/

namespace MarkedSurface.LaminationBasesSanity

open LaminationSanity Polynomial

variable {S : Type*} [TopologicalSpace S]

/-! ### The three kinds of members -/

/-- The member of the kind `0` is the bangle. -/
theorem laminationElement_zero (M : Set S) (μ : Set S →₀ ℕ) :
    laminationElement M 0 μ = bangle M μ :=
  rfl

/-- The member of the kind `1` is the band. -/
theorem laminationElement_one (M : Set S) (μ : Set S →₀ ℕ) :
    laminationElement M 1 μ = band M μ :=
  rfl

/-- The member of the kind `2` is the bracelet. -/
theorem laminationElement_two (M : Set S) (μ : Set S →₀ ℕ) :
    laminationElement M 2 μ = bracelet M μ :=
  rfl

/-- The members of `Bᵢ(Σ)` are the elements of the kind `i` of the integer laminations. -/
theorem mem_laminationBasis_iff (M : Set S) (i : Fin 3) (b : SkeinAlgebra M) :
    b ∈ laminationBasis M i ↔
      ∃ μ : Set S →₀ ℕ, IsIntegerLamination M μ ∧ laminationElement M i μ = b :=
  Iff.rfl

/-- The element of the kind `i` of an integer lamination is a member of `Bᵢ(Σ)`. -/
theorem laminationElement_mem_laminationBasis {M : Set S} (i : Fin 3) {μ : Set S →₀ ℕ}
    (hμ : IsIntegerLamination M μ) : laminationElement M i μ ∈ laminationBasis M i :=
  ⟨μ, hμ, rfl⟩

/-! ### The three sets -/

/-- `B₀(Σ)` is the set of the members of the bangles family. -/
theorem laminationBasis_zero (M : Set S) :
    laminationBasis M 0 = Set.range (banglesFamily M) :=
  (BanglesFamilySanity.range_banglesFamily M).symm

/-- `B₁(Σ)` is the set of the members of the bands family. -/
theorem laminationBasis_one (M : Set S) :
    laminationBasis M 1 = Set.range (bandsFamily M) :=
  (BandsFamilySanity.range_bandsFamily M).symm

/-- `B₂(Σ)` is the bracelets basis. -/
theorem laminationBasis_two (M : Set S) : laminationBasis M 2 = braceletsBasis M :=
  (BraceletsBasisSanity.braceletsBasis_eq_image M).symm

/-! ### The members at one lamination -/

/-- At the empty lamination the three members are `1`. -/
theorem laminationElement_apply_zero (M : Set S) (i : Fin 3) :
    laminationElement M i 0 = 1 := by
  fin_cases i
  · exact bangle_zero M
  · exact band_zero M
  · exact bracelet_zero M

/-- The element `1` is a member of each of the three sets, on every marked surface. -/
theorem one_mem_laminationBasis (M : Set S) (i : Fin 3) :
    (1 : SkeinAlgebra M) ∈ laminationBasis M i :=
  ⟨0, isIntegerLamination_zero M, laminationElement_apply_zero M i⟩

/-- At one curve `C` with the weight `n` the bangle is the `n`-th power of the class of `C`. -/
theorem laminationElement_zero_single (M C : Set S) (n : ℕ) :
    laminationElement M 0 (Finsupp.single C n) = SkeinAlgebra.mk M C ^ n :=
  bangle_single M C n

/-- At one curve with the weight `1` the three members are the class of the curve. -/
theorem laminationElement_single_one (M C : Set S) (i : Fin 3) :
    laminationElement M i (Finsupp.single C 1) = SkeinAlgebra.mk M C := by
  fin_cases i
  · exact (bangle_band_bracelet_single_one M C).1
  · exact (bangle_band_bracelet_single_one M C).2.1
  · exact (bangle_band_bracelet_single_one M C).2.2

/-- At one loop `C` with the weight `2` the band is `⟨C⟩² - 1`. -/
theorem laminationElement_one_loop_two {M C : Set S} (hC : C ∩ M = ∅) :
    laminationElement M 1 (Finsupp.single C 2) = SkeinAlgebra.mk M C ^ 2 - 1 :=
  band_loop_two hC

/-- At one loop `C` with the weight `2` the bracelet is `⟨C⟩² - 2`. -/
theorem laminationElement_two_loop_two {M C : Set S} (hC : C ∩ M = ∅) :
    laminationElement M 2 (Finsupp.single C 2) = SkeinAlgebra.mk M C ^ 2 - 2 :=
  bracelet_loop_two hC

/-- At one loop `C` with the weight `3` the band is `⟨C⟩³ - 2⟨C⟩` and the bracelet is
`⟨C⟩³ - 3⟨C⟩`. -/
theorem laminationElement_loop_three {M C : Set S} (hC : C ∩ M = ∅) :
    laminationElement M 1 (Finsupp.single C 3) =
        SkeinAlgebra.mk M C ^ 3 - 2 * SkeinAlgebra.mk M C ∧
      laminationElement M 2 (Finsupp.single C 3) =
        SkeinAlgebra.mk M C ^ 3 - 3 * SkeinAlgebra.mk M C :=
  band_bracelet_loop_three hC

/-- At one loop `C` with the weight `n > 0` the band and the bracelet are the values at `⟨C⟩`
of the polynomials `U_n` and `T_n`, which are `Polynomial.Chebyshev.S ℤ n` and
`Polynomial.Chebyshev.C ℤ n`. -/
theorem laminationElement_loop {M C : Set S} (hC : C ∩ M = ∅) {n : ℕ} (hn : n ≠ 0) :
    laminationElement M 1 (Finsupp.single C n) =
        aeval (SkeinAlgebra.mk M C) (Chebyshev.S ℤ n) ∧
      laminationElement M 2 (Finsupp.single C n) =
        aeval (SkeinAlgebra.mk M C) (Chebyshev.C ℤ n) :=
  ⟨band_single_of_loop hC n, bracelet_single_of_loop hC hn⟩

/-- At one arc `C`, a curve through a marked point, with the weight `n` the three members are
the `n`-th power of the class of `C`. -/
theorem laminationElement_arc {M C : Set S} (hC : (C ∩ M).Nonempty) (i : Fin 3) (n : ℕ) :
    laminationElement M i (Finsupp.single C n) = SkeinAlgebra.mk M C ^ n := by
  fin_cases i
  · exact bangle_single M C n
  · exact band_single_of_arc hC n
  · exact bracelet_single_of_arc hC n

/-- At a collection made of two parts without a common curve each of the three members is the
product of the members of the parts. -/
theorem laminationElement_add {M : Set S} (i : Fin 3) {μ ν : Set S →₀ ℕ}
    (hd : Disjoint μ.support ν.support) :
    laminationElement M i (μ + ν) = laminationElement M i μ * laminationElement M i ν := by
  fin_cases i
  · exact bangle_add M μ ν
  · exact band_add hd
  · exact bracelet_add hd

/-- At a collection of arcs, curves each through some marked point, the band and the bracelet
are the bangle: only loops are replaced. -/
theorem laminationElement_eq_of_arcs {M : Set S} {μ : Set S →₀ ℕ}
    (h : ∀ C, μ C ≠ 0 → (C ∩ M).Nonempty) (i : Fin 3) :
    laminationElement M i μ = laminationElement M 0 μ := by
  fin_cases i
  · rfl
  · exact (band_bracelet_eq_bangle_of_arcs h).1
  · exact (band_bracelet_eq_bangle_of_arcs h).2

/-! ### Members -/

/-- The class of a connected irreducible diagram is a member of each of the three sets. -/
theorem mk_mem_laminationBasis {M C : Set S} (hC : IsIrreducible M C)
    (hc : IsConnected (C \ M)) (i : Fin 3) : SkeinAlgebra.mk M C ∈ laminationBasis M i :=
  ⟨Finsupp.single C 1, (isIntegerLamination_single_iff one_ne_zero).2 ⟨hC, hc⟩,
    laminationElement_single_one M C i⟩

/-- On the torus, for the loop `L = Circle × {1}`, which bounds no disc: `⟨L⟩` is a member of
the three sets, and `⟨L⟩²`, `⟨L⟩² - 1`, `⟨L⟩² - 2` are members of `B₀`, `B₁`, `B₂`. -/
theorem torus_loop_mem_laminationBasis :
    (∀ i : Fin 3, SkeinAlgebra.mk ∅ {q : Circle × Circle | q.2 = 1} ∈
        laminationBasis (∅ : Set (Circle × Circle)) i) ∧
      SkeinAlgebra.mk ∅ {q : Circle × Circle | q.2 = 1} ^ 2 ∈
        laminationBasis (∅ : Set (Circle × Circle)) 0 ∧
      SkeinAlgebra.mk ∅ {q : Circle × Circle | q.2 = 1} ^ 2 - 1 ∈
        laminationBasis (∅ : Set (Circle × Circle)) 1 ∧
      SkeinAlgebra.mk ∅ {q : Circle × Circle | q.2 = 1} ^ 2 - 2 ∈
        laminationBasis (∅ : Set (Circle × Circle)) 2 :=
  ⟨fun i => ⟨_, isIntegerLamination_torus_loop one_ne_zero, laminationElement_single_one _ _ i⟩,
    ⟨_, isIntegerLamination_torus_loop two_ne_zero, laminationElement_zero_single _ _ 2⟩,
    ⟨_, isIntegerLamination_torus_loop two_ne_zero,
      laminationElement_one_loop_two (Set.inter_empty _)⟩,
    ⟨_, isIntegerLamination_torus_loop two_ne_zero,
      laminationElement_two_loop_two (Set.inter_empty _)⟩⟩

/-- **The members as diagrams.**  On the torus, at the loop `Circle × {1}` with the weight `2`:
the member of `B₀` is the class of two parallel copies of the loop, the member of `B₂` is the
class of the loop that runs twice around the first factor, and twice the member of `B₁` is the
sum of these two classes. -/
theorem laminationElement_torus_loop_two_eq_mk :
    laminationElement (∅ : Set (Circle × Circle)) 0
        (Finsupp.single {q : Circle × Circle | q.2 = 1} 2) =
        SkeinAlgebra.mk (∅ : Set (Circle × Circle)) torusDoubleParallel ∧
      laminationElement (∅ : Set (Circle × Circle)) 2
        (Finsupp.single {q : Circle × Circle | q.2 = 1} 2) =
        SkeinAlgebra.mk (∅ : Set (Circle × Circle)) torusDouble ∧
      2 * laminationElement (∅ : Set (Circle × Circle)) 1
        (Finsupp.single {q : Circle × Circle | q.2 = 1} 2) =
        SkeinAlgebra.mk (∅ : Set (Circle × Circle)) torusDoubleParallel +
          SkeinAlgebra.mk (∅ : Set (Circle × Circle)) torusDouble :=
  ⟨bangle_band_bracelet_torus_loop_two_eq_mk.2.1, bangle_band_bracelet_torus_loop_two_eq_mk.1,
    bangle_band_bracelet_torus_loop_two_eq_mk.2.2⟩

/-- In the plane with the marked points `0` and `1` the fifth power of the class of the straight
arc between them is a member of each of the three sets. -/
theorem segment_pow_mem_laminationBasis (i : Fin 3) :
    SkeinAlgebra.mk {0, 1} (segment ℝ (0 : ℂ) 1) ^ 5 ∈ laminationBasis ({0, 1} : Set ℂ) i :=
  ⟨_, isIntegerLamination_segment,
    laminationElement_arc ⟨0, left_mem_segment ℝ _ _, by simp⟩ i 5⟩

/-- With the marked points `0`, `1` and `i`, the arcs from `0` to `1` and from `0` to `i`, which
share the marked end point `0`, make up a lamination with the weights `2` and `3`; the product
`⟨C⟩² ⟨C'⟩³` of powers of their classes is a member of each of the three sets. -/
theorem two_segments_mem_laminationBasis (i : Fin 3) :
    SkeinAlgebra.mk {0, 1, Complex.I} (segment ℝ (0 : ℂ) 1) ^ 2 *
        SkeinAlgebra.mk {0, 1, Complex.I} (segment ℝ (0 : ℂ) Complex.I) ^ 3 ∈
      laminationBasis ({0, 1, Complex.I} : Set ℂ) i := by
  refine ⟨_, isIntegerLamination_two_segments, ?_⟩
  fin_cases i
  · exact bangle_band_bracelet_two_segments.1
  · exact bangle_band_bracelet_two_segments.2.1
  · exact bangle_band_bracelet_two_segments.2.2

/-- **A member of `B₀` is the class of an irreducible diagram.**  In the closed disc with four
marked points on its boundary, the member of `B₀` at two opposite sides of the quadrilateral,
each with the weight `1`, is the class of the diagram made of the two sides. -/
theorem mk_disc_sides_mem_laminationBasis :
    SkeinAlgebra.mk discMarked (discSide 1 Complex.I ∪ discSide (-1) (-Complex.I)) ∈
      laminationBasis discMarked 0 := by
  have h := bangle_disc_opposite_sides_eq_mk (σ := 1) (τ := 1) (by norm_num) (by norm_num)
  have hl := isIntegerLamination_disc_opposite_sides (σ := 1) (τ := 1) (by norm_num)
    (by norm_num) (a := 1) (b := 1) one_ne_zero one_ne_zero
  simp only [Complex.ofReal_one, Complex.ofReal_neg, one_mul, neg_mul] at h hl
  exact ⟨_, hl, h⟩

/-! ### The three members are different -/

/-- For the unit circle around the two marked points `1/2` and `-1/2` of the plane, with the
weight `2`, the bangle `⟨C⟩²`, the band `⟨C⟩² - 1` and the bracelet `⟨C⟩² - 2` are three
different elements of the skein algebra. -/
theorem laminationElement_plane_circle_ne :
    laminationElement ({1 / 2, -1 / 2} : Set ℂ) 0 (Finsupp.single (Metric.sphere (0 : ℂ) 1) 2) ≠
        laminationElement {1 / 2, -1 / 2} 1 (Finsupp.single (Metric.sphere (0 : ℂ) 1) 2) ∧
      laminationElement ({1 / 2, -1 / 2} : Set ℂ) 0 (Finsupp.single (Metric.sphere (0 : ℂ) 1) 2) ≠
        laminationElement {1 / 2, -1 / 2} 2 (Finsupp.single (Metric.sphere (0 : ℂ) 1) 2) ∧
      laminationElement ({1 / 2, -1 / 2} : Set ℂ) 1 (Finsupp.single (Metric.sphere (0 : ℂ) 1) 2) ≠
        laminationElement {1 / 2, -1 / 2} 2 (Finsupp.single (Metric.sphere (0 : ℂ) 1) 2) := by
  have hM : Metric.sphere (0 : ℂ) 1 ∩ ({1 / 2, -1 / 2} : Set ℂ) = ∅ := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      mem_sphere_zero_iff_norm, Set.mem_empty_iff_false, iff_false, not_and]
    rintro h (rfl | rfl) <;> norm_num at h
  obtain ⟨F, -, -⟩ := exists_ringHom_zmod_three_plane_marked
    (Set.toFinite ({1 / 2, -1 / 2} : Set ℂ))
  have h1 : (1 : SkeinAlgebra ({1 / 2, -1 / 2} : Set ℂ)) ≠ 0 := fun h => by
    have h2 : F 1 = 0 := by rw [h, map_zero]
    rw [map_one] at h2
    exact absurd h2 (by decide)
  have h2 : (2 : SkeinAlgebra ({1 / 2, -1 / 2} : Set ℂ)) ≠ 0 := fun h => by
    have h3 : F 2 = 0 := by rw [h, map_zero]
    rw [map_ofNat] at h3
    exact absurd h3 (by decide)
  rw [laminationElement_zero_single, laminationElement_one_loop_two hM,
    laminationElement_two_loop_two hM]
  refine ⟨fun h => h1 ?_, fun h => h2 ?_, fun h => h1 ?_⟩
  · linear_combination h
  · linear_combination h
  · linear_combination h

/-- **The three sets are different.**  In the plane with the marked points `1/2` and `-1/2`, for
the unit circle `C` around both: the band `⟨C⟩² - 1` of `C` with the weight `2` is a member of
`B₁`, and it is no member of `B₀` and no member of `B₂`.  A ring homomorphism to `ZMod 2` that
sends the class of every nonempty diagram to `0` shows that a bangle or a bracelet equal to it
would be that of the empty lamination, and a ring homomorphism to `ZMod 3` that it is not `1`. -/
theorem band_plane_circle_mem_laminationBasis_iff (i : Fin 3) :
    SkeinAlgebra.mk {1 / 2, -1 / 2} (Metric.sphere (0 : ℂ) 1) ^ 2 - 1 ∈
        laminationBasis ({1 / 2, -1 / 2} : Set ℂ) i ↔ i = 1 := by
  have hM : Metric.sphere (0 : ℂ) 1 ∩ ({1 / 2, -1 / 2} : Set ℂ) = ∅ := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      mem_sphere_zero_iff_norm, Set.mem_empty_iff_false, iff_false, not_and]
    rintro h (rfl | rfl) <;> norm_num at h
  have hne : (Metric.sphere (0 : ℂ) 1).Nonempty := ⟨1, by simp⟩
  -- the two ring homomorphisms that tell the members apart
  obtain ⟨F₂, -, hF₂⟩ := SkeinAlgebra.exists_ringHom_zmod_two ({1 / 2, -1 / 2} : Set ℂ)
  obtain ⟨F₃, -, hF₃⟩ := exists_ringHom_zmod_three_plane_marked
    (Set.toFinite ({1 / 2, -1 / 2} : Set ℂ))
  have hB : Metric.closedBall (0 : ℂ) 1 ∩ ({1 / 2, -1 / 2} : Set ℂ) = {1 / 2, -1 / 2} := by
    refine Set.inter_eq_right.2 ?_
    rintro z (rfl | rfl) <;> norm_num
  have hval := hF₃ _ _ isDisk_closedBall
    (isCurveDiagram_unit_circle (by rw [Set.inter_comm]; exact hM)) hM
  rw [hB, Set.ncard_pair (by norm_num)] at hval
  -- the band is not `1`
  have hone :
      SkeinAlgebra.mk ({1 / 2, -1 / 2} : Set ℂ) (Metric.sphere (0 : ℂ) 1) ^ 2 - 1 ≠ 1 := by
    intro h
    have h3 := congrArg F₃ h
    rw [map_sub, map_pow, hval, map_one] at h3
    exact absurd h3 (by decide)
  -- the value at `0` of each of the polynomials `T_n` is even
  have heven : ∀ n : ℕ, (Chebyshev.C (ZMod 2) n).eval 0 = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      match n with
      | 0 => rw [show ((0 : ℕ) : ℤ) = 0 from rfl, Chebyshev.C_zero]; simp; decide
      | 1 => rw [show ((1 : ℕ) : ℤ) = 1 from rfl, Chebyshev.C_one]; simp
      | n + 2 =>
        have h := ih n (by omega)
        rw [show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; ring, Chebyshev.C_add_two]
        simp [h]
  -- a bangle or bracelet that the first homomorphism does not send to `0` is that of the empty
  -- lamination
  have hzero : ∀ (i : Fin 3) (ν : Set ℂ →₀ ℕ), IsIntegerLamination {1 / 2, -1 / 2} ν → i ≠ 1 →
      F₂ (laminationElement {1 / 2, -1 / 2} i ν) ≠ 0 → ν = 0 := by
    intro i ν hν hi h
    by_contra h0
    obtain ⟨C', hC'⟩ : ∃ C', ν C' ≠ 0 := by
      by_contra hall
      exact h0 (Finsupp.ext fun C' => by simpa using fun hC' => hall ⟨C', hC'⟩)
    have hC'ne := IsIntegerLamination.nonempty hν hC'
    refine h ?_
    fin_cases i
    · change F₂ (bangle _ ν) = 0
      rw [bangle, Finsupp.prod, map_prod]
      refine Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hC') ?_
      rw [map_pow, hF₂ _ hC'ne, zero_pow hC']
    · exact absurd rfl hi
    · change F₂ (bracelet _ ν) = 0
      rw [bracelet, Finsupp.prod, map_prod]
      refine Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hC') ?_
      split_ifs
      · rw [aeval_def, hom_eval₂, hF₂ _ hC'ne, eval₂_at_zero, RingHom.comp_apply,
          eq_intCast, map_intCast]
        have h2 := heven (ν C')
        rw [← Chebyshev.map_C (Int.castRingHom (ZMod 2)), eval_zero_map] at h2
        rw [coeff_zero_eq_eval_zero]
        simpa using h2
      · rw [map_pow, hF₂ _ hC'ne, zero_pow hC']
  constructor
  · rintro ⟨ν, hν, h⟩
    by_contra hi
    have h2 : F₂ (laminationElement {1 / 2, -1 / 2} i ν) ≠ 0 := by
      rw [h, map_sub, map_pow, hF₂ _ hne, map_one]
      decide
    rw [hzero i ν hν hi h2, laminationElement_apply_zero] at h
    exact hone h.symm
  · rintro rfl
    exact ⟨_, isIntegerLamination_plane_circle two_ne_zero, laminationElement_one_loop_two hM⟩

/-! ### Naturality -/

/-- **Naturality.**  A homeomorphism `f` of the surface that maps the set of marked points onto
itself induces an automorphism of the skein algebra, which sends the class of every subset to
the class of its image; this automorphism maps each of the three sets into itself. -/
theorem laminationBasis_natural {M : Set S} (f : S ≃ₜ S) (hf : f '' M = M) :
    ∃ φ : SkeinAlgebra M ≃ₐ[ℤ] SkeinAlgebra M,
      (∀ K : Set S, φ (SkeinAlgebra.mk M K) = SkeinAlgebra.mk M (f '' K)) ∧
      ∀ i : Fin 3, ∀ b ∈ laminationBasis M i, φ b ∈ laminationBasis M i := by
  obtain ⟨φ, hφ⟩ := exists_algEquiv_image f hf
  refine ⟨φ, hφ, ?_⟩
  rintro i _ ⟨μ, hμ, rfl⟩
  have h := bracelet_band_bangle_mapDomain_image f hf
    (φ : SkeinAlgebra M →+* SkeinAlgebra M) hφ μ
  refine ⟨μ.mapDomain fun C => f '' C, isIntegerLamination_mapDomain_image f hf hμ, ?_⟩
  fin_cases i
  · exact h.2.2.symm
  · exact h.2.1.symm
  · exact h.1.symm

/-! ### What is no member -/

/-- A surface with at most one point has no integer lamination but the empty one, so each of its
three sets is `{1}`. -/
theorem laminationBasis_of_subsingleton [Subsingleton S] (M : Set S) (i : Fin 3) :
    laminationBasis M i = {1} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨one_mem_laminationBasis M i, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  have h0 : μ = 0 := by
    ext C
    by_contra hC
    obtain ⟨x, hx⟩ := IsIntegerLamination.nonempty hμ hC
    exact (IsIntegerLamination.isCurveDiagram hμ hC).1.ne_singleton x
      (Set.eq_singleton_iff_unique_mem.2 ⟨hx, fun y _ => Subsingleton.elim y x⟩)
  rw [h0, laminationElement_apply_zero]

/-- In the plane without marked points `0` is no member of `B₀` and no member of `B₂`. -/
theorem zero_notMem_laminationBasis_plane :
    (0 : SkeinAlgebra (∅ : Set ℂ)) ∉ laminationBasis (∅ : Set ℂ) 0 ∧
      (0 : SkeinAlgebra (∅ : Set ℂ)) ∉ laminationBasis (∅ : Set ℂ) 2 := by
  rw [laminationBasis_zero, laminationBasis_two]
  exact ⟨BanglesFamilySanity.zero_notMem_range_banglesFamily_plane.1,
    BraceletsBasisSanity.zero_notMem_braceletsBasis_plane⟩

/-- Two parallel loops of the torus, each with the weight `1`, are no lamination: the two copies
are one curve with the weight `2`, and it is there that the band and the bracelet replace the two
copies. -/
theorem not_isIntegerLamination_parallel_loops_torus :
    ¬ IsIntegerLamination (∅ : Set (Circle × Circle))
      (Finsupp.single {q : Circle × Circle | q.2 = 1} 1 +
        Finsupp.single {q : Circle × Circle | q.2 = -1} 1) :=
  not_isIntegerLamination_parallel_loops

end MarkedSurface.LaminationBasesSanity
