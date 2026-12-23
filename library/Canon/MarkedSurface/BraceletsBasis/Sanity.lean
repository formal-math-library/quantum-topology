/-
Tests for the bracelets basis of a marked surface.
-/
import Canon.MarkedSurface.BraceletsBasis
import Canon.MarkedSurface.Lamination.Sanity

/-!
# Tests for the bracelets basis of a marked surface

* the members of `MarkedSurface.braceletsBasis M` are the elements `MarkedSurface.bracelet M μ`
  of the integer laminations `μ`: the set is the image of the set of the integer laminations,
  the set that the theorem on positivity and naturality is about;
* the member of a lamination is the product over its curves `C` of `T_(μ C)(⟨C⟩)` for a loop
  and of `⟨C⟩ ^ μ C` for an arc: `1` for the empty lamination; for a loop with the weights `1`,
  `2`, `3` the elements `⟨C⟩`, `⟨C⟩² - 2`, `⟨C⟩³ - 3⟨C⟩`, with the recurrence
  `Brac_(n+2) = ⟨C⟩ Brac_(n+1) - Brac_n` of the polynomials `T_n`; for an arc with the weight
  `n` the power `⟨C⟩ ^ n`;
* the bracelet as a diagram: on the torus the member of a loop with the weight `2` is the class
  of the loop that runs twice around it;
* members: `1`, the classes of a loop of the torus and of an arc of the plane, and their
  bracelets of higher weights;
* the member of a loop with the weight `2` is neither its bangle nor its band, and for
  laminations made of arcs the member is the bangle;
* positivity in examples: a product of two members is a sum of members, for two bracelets of
  one loop, for the diagonal and the antidiagonal of the torus, and for the two diagonals of a
  quadrilateral (the Ptolemy relation);
* the set is natural: the automorphism of the skein algebra induced by a homeomorphism that
  preserves the marked points maps it into itself;
* what is no member: `0` in the plane without marked points; a surface with at most one point
  has the single member `1`.
-/

namespace MarkedSurface.BraceletsBasisSanity

open LaminationSanity Polynomial

variable {S : Type*} [TopologicalSpace S]

/-! ### The notion unfolded -/

/-- The members of the bracelets basis are the bracelets of the integer laminations. -/
theorem mem_braceletsBasis_iff (M : Set S) (b : SkeinAlgebra M) :
    b ∈ braceletsBasis M ↔ ∃ μ : Set S →₀ ℕ, IsIntegerLamination M μ ∧ bracelet M μ = b :=
  ⟨fun ⟨μ, h⟩ => ⟨μ, μ.2, h⟩, fun ⟨μ, hμ, h⟩ => ⟨⟨μ, hμ⟩, h⟩⟩

/-- The bracelets basis is the image of the set of the integer laminations under
`MarkedSurface.bracelet`, the set of the theorem on positivity and naturality. -/
theorem braceletsBasis_eq_image (M : Set S) :
    braceletsBasis M = bracelet M '' {μ | IsIntegerLamination M μ} :=
  Set.ext fun b => mem_braceletsBasis_iff M b

/-- The bracelet of an integer lamination is a member of the bracelets basis. -/
theorem bracelet_mem_braceletsBasis {M : Set S} {μ : Set S →₀ ℕ} (hμ : IsIntegerLamination M μ) :
    bracelet M μ ∈ braceletsBasis M :=
  (mem_braceletsBasis_iff M _).2 ⟨μ, hμ, rfl⟩

/-- The member at an integer lamination is its bracelet. -/
theorem member_apply (M : Set S) (μ : {μ : Set S →₀ ℕ // IsIntegerLamination M μ}) :
    braceletsBasis.member M μ = bracelet M μ :=
  rfl

open Classical in
/-- **The form of the source.**  The member at the lamination with the pairs `(a, C)`, where `C`
runs over the curves and `a = μ C`, is the product of the factors `Brac_a(C)`: the value
`T_a(⟨C⟩)` of the `a`-th bracelet if `C` is a loop, a curve through no marked point, and the
power `⟨C⟩ ^ a` if `C` is an arc. -/
theorem member_eq_prod (M : Set S) (μ : {μ : Set S →₀ ℕ // IsIntegerLamination M μ}) :
    braceletsBasis.member M μ = ∏ C ∈ (μ : Set S →₀ ℕ).support,
      if C ∩ M = ∅ then aeval (SkeinAlgebra.mk M C) (Chebyshev.C ℤ ((μ : Set S →₀ ℕ) C))
      else SkeinAlgebra.mk M C ^ (μ : Set S →₀ ℕ) C :=
  rfl

/-! ### The member of a lamination -/

/-- The member at the empty lamination is `1`. -/
theorem member_zero (M : Set S) (h : IsIntegerLamination M 0) :
    braceletsBasis.member M ⟨0, h⟩ = 1 :=
  bracelet_zero M

/-- The member at one loop `C` with the weight `n > 0` is `T_n(⟨C⟩)`. -/
theorem member_loop {M C : Set S} (hC : C ∩ M = ∅) {n : ℕ} (hn : n ≠ 0)
    (h : IsIntegerLamination M (Finsupp.single C n)) :
    braceletsBasis.member M ⟨Finsupp.single C n, h⟩ =
      aeval (SkeinAlgebra.mk M C) (Chebyshev.C ℤ n) :=
  bracelet_single_of_loop hC hn

/-- The member at one loop with the weight `1` is the class of the loop. -/
theorem member_loop_one {M C : Set S} (hC : C ∩ M = ∅)
    (h : IsIntegerLamination M (Finsupp.single C 1)) :
    braceletsBasis.member M ⟨Finsupp.single C 1, h⟩ = SkeinAlgebra.mk M C := by
  rw [member_loop hC one_ne_zero]
  simp

/-- The member at one loop with the weight `2` is `⟨C⟩² - 2`. -/
theorem member_loop_two {M C : Set S} (hC : C ∩ M = ∅)
    (h : IsIntegerLamination M (Finsupp.single C 2)) :
    braceletsBasis.member M ⟨Finsupp.single C 2, h⟩ = SkeinAlgebra.mk M C ^ 2 - 2 :=
  bracelet_loop_two hC

/-- The member at one loop with the weight `3` is `⟨C⟩³ - 3⟨C⟩`. -/
theorem member_loop_three {M C : Set S} (hC : C ∩ M = ∅)
    (h : IsIntegerLamination M (Finsupp.single C 3)) :
    braceletsBasis.member M ⟨Finsupp.single C 3, h⟩ =
      SkeinAlgebra.mk M C ^ 3 - 3 * SkeinAlgebra.mk M C :=
  (band_bracelet_loop_three hC).2

/-- The recurrence of the polynomials `T_n` for the members at one loop, for `n > 0`:
`Brac_(n+2)(C) = ⟨C⟩ Brac_(n+1)(C) - Brac_n(C)`.  For `n = 0` the recurrence needs `T_0 = 2`,
which is no member: `Brac_2(C) = ⟨C⟩² - 2`. -/
theorem member_loop_add_two {M C : Set S} (hC : C ∩ M = ∅) {n : ℕ} (hn : n ≠ 0)
    (h₀ : IsIntegerLamination M (Finsupp.single C n))
    (h₁ : IsIntegerLamination M (Finsupp.single C (n + 1)))
    (h₂ : IsIntegerLamination M (Finsupp.single C (n + 2))) :
    braceletsBasis.member M ⟨Finsupp.single C (n + 2), h₂⟩ =
      SkeinAlgebra.mk M C * braceletsBasis.member M ⟨Finsupp.single C (n + 1), h₁⟩ -
        braceletsBasis.member M ⟨Finsupp.single C n, h₀⟩ := by
  have h := bracelet_loop_mul (M := M) hC (k := n + 1) one_ne_zero (by omega)
  have h1 := (bangle_band_bracelet_single_one M C).2.2
  simp only [member_apply]
  rw [Nat.add_sub_cancel, h1] at h
  linear_combination -h

/-- The member at one arc `C` with the weight `n` is the `n`-th power of the class of `C`, the
class of `n` parallel copies of the arc. -/
theorem member_arc {M C : Set S} (hC : (C ∩ M).Nonempty) {n : ℕ}
    (h : IsIntegerLamination M (Finsupp.single C n)) :
    braceletsBasis.member M ⟨Finsupp.single C n, h⟩ = SkeinAlgebra.mk M C ^ n :=
  bracelet_single_of_arc hC n

/-- The member at the union of two laminations without a common curve is the product of their
members. -/
theorem member_add {M : Set S} {μ ν : Set S →₀ ℕ} (hμ : IsIntegerLamination M μ)
    (hν : IsIntegerLamination M ν) (h : IsIntegerLamination M (μ + ν))
    (hd : Disjoint μ.support ν.support) :
    braceletsBasis.member M ⟨μ + ν, h⟩ =
      braceletsBasis.member M ⟨μ, hμ⟩ * braceletsBasis.member M ⟨ν, hν⟩ :=
  bracelet_add hd

/-- At a lamination made of arcs, curves each through some marked point, the member is the
bangle of the lamination: only the loops are replaced by bracelets. -/
theorem member_eq_bangle_of_arcs {M : Set S}
    (μ : {μ : Set S →₀ ℕ // IsIntegerLamination M μ})
    (h : ∀ C, (μ : Set S →₀ ℕ) C ≠ 0 → (C ∩ M).Nonempty) :
    braceletsBasis.member M μ = bangle M μ :=
  (band_bracelet_eq_bangle_of_arcs h).2

/-- **The bracelet as a diagram.**  On the torus the member at the loop `Circle × {1}` with the
weight `2` is the class of the loop that runs twice around the first factor. -/
theorem member_torus_loop_two :
    braceletsBasis.member (∅ : Set (Circle × Circle))
        ⟨Finsupp.single {q : Circle × Circle | q.2 = 1} 2,
          isIntegerLamination_torus_loop two_ne_zero⟩ =
      SkeinAlgebra.mk (∅ : Set (Circle × Circle)) torusDouble :=
  bangle_band_bracelet_torus_loop_two_eq_mk.1

/-- The member at a loop with the weight `2` is not the bangle of the loop, and not its band:
for the unit circle around the two marked points `1/2` and `-1/2` of the plane the three elements
are `⟨C⟩² - 2`, `⟨C⟩²` and `⟨C⟩² - 1`, and `2 ≠ 0`, `1 ≠ 0` in the skein algebra. -/
theorem member_plane_circle_ne :
    braceletsBasis.member ({1 / 2, -1 / 2} : Set ℂ)
        ⟨Finsupp.single (Metric.sphere (0 : ℂ) 1) 2, isIntegerLamination_plane_circle two_ne_zero⟩ ≠
        bangle {1 / 2, -1 / 2} (Finsupp.single (Metric.sphere (0 : ℂ) 1) 2) ∧
      braceletsBasis.member ({1 / 2, -1 / 2} : Set ℂ)
        ⟨Finsupp.single (Metric.sphere (0 : ℂ) 1) 2, isIntegerLamination_plane_circle two_ne_zero⟩ ≠
        band {1 / 2, -1 / 2} (Finsupp.single (Metric.sphere (0 : ℂ) 1) 2) := by
  have hM : Metric.sphere (0 : ℂ) 1 ∩ ({1 / 2, -1 / 2} : Set ℂ) = ∅ := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      mem_sphere_zero_iff_norm, Set.mem_empty_iff_false, iff_false, not_and]
    rintro h (rfl | rfl) <;> norm_num at h
  obtain ⟨F, -, -⟩ := exists_ringHom_zmod_three_plane_marked
    (Set.toFinite ({1 / 2, -1 / 2} : Set ℂ))
  rw [member_loop_two hM, bangle_single, band_loop_two hM]
  constructor
  · intro h
    have h1 : (2 : SkeinAlgebra ({1 / 2, -1 / 2} : Set ℂ)) = 0 := by linear_combination -h
    have h2 : F 2 = 0 := by rw [h1, map_zero]
    rw [map_ofNat] at h2
    exact absurd h2 (by decide)
  · intro h
    have h1 : (1 : SkeinAlgebra ({1 / 2, -1 / 2} : Set ℂ)) = 0 := by linear_combination -h
    have h2 : F 1 = 0 := by rw [h1, map_zero]
    rw [map_one] at h2
    exact absurd h2 (by decide)

/-! ### Members -/

/-- The element `1`, the bracelet of the empty lamination, is a member of the bracelets basis of
every marked surface. -/
theorem one_mem_braceletsBasis (M : Set S) : (1 : SkeinAlgebra M) ∈ braceletsBasis M :=
  ⟨⟨0, isIntegerLamination_zero M⟩, bracelet_zero M⟩

/-- On the torus the class of the loop `Circle × {1}`, which bounds no disc, and the elements
`⟨L⟩² - 2` and `⟨L⟩³ - 3⟨L⟩` are members of the bracelets basis. -/
theorem torus_loop_mem_braceletsBasis :
    SkeinAlgebra.mk ∅ {q : Circle × Circle | q.2 = 1} ∈
        braceletsBasis (∅ : Set (Circle × Circle)) ∧
      SkeinAlgebra.mk ∅ {q : Circle × Circle | q.2 = 1} ^ 2 - 2 ∈
        braceletsBasis (∅ : Set (Circle × Circle)) ∧
      SkeinAlgebra.mk ∅ {q : Circle × Circle | q.2 = 1} ^ 3 -
          3 * SkeinAlgebra.mk ∅ {q : Circle × Circle | q.2 = 1} ∈
        braceletsBasis (∅ : Set (Circle × Circle)) :=
  ⟨⟨⟨_, isIntegerLamination_torus_loop one_ne_zero⟩,
      member_loop_one (Set.inter_empty _) _⟩,
    ⟨⟨_, isIntegerLamination_torus_loop two_ne_zero⟩,
      member_loop_two (Set.inter_empty _) _⟩,
    ⟨⟨_, isIntegerLamination_torus_loop three_ne_zero⟩,
      member_loop_three (Set.inter_empty _) _⟩⟩

/-- In the plane with the marked points `0` and `1` the fifth power of the class of the straight
arc between them is a member of the bracelets basis. -/
theorem segment_pow_mem_braceletsBasis :
    SkeinAlgebra.mk {0, 1} (segment ℝ (0 : ℂ) 1) ^ 5 ∈ braceletsBasis ({0, 1} : Set ℂ) :=
  ⟨⟨_, isIntegerLamination_segment⟩,
    member_arc ⟨0, left_mem_segment ℝ _ _, by simp⟩ _⟩

/-- With the marked points `0`, `1` and `i`, the product `⟨C⟩² ⟨C'⟩³` of powers of the classes
of the arcs from `0` to `1` and from `0` to `i` is a member of the bracelets basis. -/
theorem two_segments_mem_braceletsBasis :
    SkeinAlgebra.mk {0, 1, Complex.I} (segment ℝ (0 : ℂ) 1) ^ 2 *
        SkeinAlgebra.mk {0, 1, Complex.I} (segment ℝ (0 : ℂ) Complex.I) ^ 3 ∈
      braceletsBasis ({0, 1, Complex.I} : Set ℂ) :=
  ⟨⟨_, isIntegerLamination_two_segments⟩, bangle_band_bracelet_two_segments.2.2⟩

/-! ### Positivity in examples -/

/-- For a loop `C` that is an integer lamination with every positive weight, the product of two
members is a sum of two members: `Brac_k(C) Brac_l(C) = Brac_(k+l)(C) + Brac_(k-l)(C)` for
`k > l > 0`. -/
theorem braceletsBasis_loop_mul {M C : Set S} (hC : C ∩ M = ∅)
    (h : ∀ n : ℕ, n ≠ 0 → IsIntegerLamination M (Finsupp.single C n)) {k l : ℕ} (hl : l ≠ 0)
    (hkl : l < k) :
    bracelet M (Finsupp.single C k) ∈ braceletsBasis M ∧
      bracelet M (Finsupp.single C l) ∈ braceletsBasis M ∧
      ∃ b₁ ∈ braceletsBasis M, ∃ b₂ ∈ braceletsBasis M,
        bracelet M (Finsupp.single C k) * bracelet M (Finsupp.single C l) = b₁ + b₂ :=
  ⟨bracelet_mem_braceletsBasis (h k (by omega)), bracelet_mem_braceletsBasis (h l hl),
    _, bracelet_mem_braceletsBasis (h (k + l) (by omega)),
    _, bracelet_mem_braceletsBasis (h (k - l) (by omega)), bracelet_loop_mul hC hl hkl⟩

/-- On the torus the classes of the diagonal and of the antidiagonal are members of the
bracelets basis, and their product is the sum of two members, the bracelets with the weight `2`
of the loops `Circle × {1}` and `{1} × Circle`. -/
theorem braceletsBasis_torus_diagonal_mul :
    SkeinAlgebra.mk ∅ {q : Circle × Circle | q.2 = q.1} ∈
        braceletsBasis (∅ : Set (Circle × Circle)) ∧
      SkeinAlgebra.mk ∅ {q : Circle × Circle | q.2 = q.1⁻¹} ∈
        braceletsBasis (∅ : Set (Circle × Circle)) ∧
      ∃ b₁ ∈ braceletsBasis (∅ : Set (Circle × Circle)),
        ∃ b₂ ∈ braceletsBasis (∅ : Set (Circle × Circle)),
          SkeinAlgebra.mk ∅ {q : Circle × Circle | q.2 = q.1} *
            SkeinAlgebra.mk ∅ {q : Circle × Circle | q.2 = q.1⁻¹} = b₁ + b₂ := by
  have hD := (bangle_band_bracelet_single_one (∅ : Set (Circle × Circle))
    {q : Circle × Circle | q.2 = q.1}).2.2
  have hA := (bangle_band_bracelet_single_one (∅ : Set (Circle × Circle))
    {q : Circle × Circle | q.2 = q.1⁻¹}).2.2
  have h := bracelet_band_bangle_torus_diagonal_mul_antidiagonal.1
  rw [hD, hA] at h
  exact ⟨hD ▸ bracelet_mem_braceletsBasis (isIntegerLamination_torus_diagonal one_ne_zero).1,
    hA ▸ bracelet_mem_braceletsBasis (isIntegerLamination_torus_diagonal one_ne_zero).2.1,
    _, bracelet_mem_braceletsBasis (isIntegerLamination_torus_loop two_ne_zero),
    _, bracelet_mem_braceletsBasis (isIntegerLamination_torus_diagonal two_ne_zero).2.2, h⟩

/-- **The Ptolemy relation.**  In the closed disc with four marked points on its boundary, the
two diagonals of the quadrilateral give members of the bracelets basis, and their product is
the sum of two members, the bracelets of the two pairs of opposite sides. -/
theorem braceletsBasis_disc_diagonals_mul :
    bracelet discMarked
        (Finsupp.single {x : Metric.closedBall (0 : ℂ) 1 | (x : ℂ).im = 0} 1) ∈
        braceletsBasis discMarked ∧
      bracelet discMarked
        (Finsupp.single {x : Metric.closedBall (0 : ℂ) 1 | (x : ℂ).re = 0} 1) ∈
        braceletsBasis discMarked ∧
      ∃ b₁ ∈ braceletsBasis discMarked, ∃ b₂ ∈ braceletsBasis discMarked,
        bracelet discMarked
            (Finsupp.single {x : Metric.closedBall (0 : ℂ) 1 | (x : ℂ).im = 0} 1) *
          bracelet discMarked
            (Finsupp.single {x : Metric.closedBall (0 : ℂ) 1 | (x : ℂ).re = 0} 1) = b₁ + b₂ :=
  ⟨bracelet_mem_braceletsBasis (isIntegerLamination_disc_diagonal one_ne_zero),
    bracelet_mem_braceletsBasis (isIntegerLamination_disc_antidiagonal one_ne_zero),
    _, bracelet_mem_braceletsBasis isIntegerLamination_disc_sides.1,
    _, bracelet_mem_braceletsBasis isIntegerLamination_disc_sides.2, bracelet_disc_diagonals_mul⟩

/-! ### Naturality -/

/-- **Naturality.**  A homeomorphism `f` of the surface that maps the set of marked points onto
itself induces an automorphism of the skein algebra, which sends the class of every curve diagram
to the class of its image, and this automorphism maps the bracelets basis into itself. -/
theorem braceletsBasis_natural {M : Set S} (f : S ≃ₜ S) (hf : f '' M = M) :
    ∃ φ : SkeinAlgebra M ≃ₐ[ℤ] SkeinAlgebra M,
      (∀ K : Set S, IsCurveDiagram M K →
        φ (SkeinAlgebra.mk M K) = SkeinAlgebra.mk M (f '' K)) ∧
      ∀ b ∈ braceletsBasis M, φ b ∈ braceletsBasis M := by
  obtain ⟨φ, hφ, h⟩ := bracelets_natural f hf
  refine ⟨φ, hφ, fun b hb => ?_⟩
  rw [braceletsBasis_eq_image] at hb ⊢
  exact h b hb

/-! ### What is no member -/

/-- The values at `1` of the polynomials `T_n`, modulo `3`: they are `-1` and `1` in turn. -/
theorem aeval_one_chebyshev_C_zmod_three (n : ℕ) :
    aeval (1 : ZMod 3) (Chebyshev.C ℤ n) = (-1) ^ (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [Nat.cast_zero, Chebyshev.C_zero, map_ofNat]
    decide
  | one => simp [Chebyshev.C_one]
  | more n h0 h1 =>
    have e : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
    have e1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
    have h3 : (3 : ZMod 3) = 0 := by decide
    rw [e, Chebyshev.C_add_two, map_sub, map_mul, aeval_X, ← e1, h1, h0]
    linear_combination (-1 : ZMod 3) ^ n * h3

/-- In the plane without marked points, the ring homomorphism to the integers modulo `3` that
takes a diagram to the sign of its number of crossings is `1` or `-1` on every member of the
bracelets basis. -/
theorem exists_ringHom_braceletsBasis_plane :
    ∃ F : SkeinAlgebra (∅ : Set ℂ) →+* ZMod 3,
      ∀ b ∈ braceletsBasis (∅ : Set ℂ), F b = 1 ∨ F b = -1 := by
  classical
  obtain ⟨F, hF⟩ := exists_ringHom_zmod_three_plane
  have haeval : ∀ (x : SkeinAlgebra (∅ : Set ℂ)) (p : ℤ[X]), F (aeval x p) = aeval (F x) p :=
    fun x p => (Polynomial.aeval_algHom_apply F.toIntAlgHom x p).symm
  refine ⟨F, ?_⟩
  rintro _ ⟨μ, rfl⟩
  have hprod : F (braceletsBasis.member ∅ μ) =
      ∏ C ∈ (μ : Set ℂ →₀ ℕ).support, (-1 : ZMod 3) ^ ((μ : Set ℂ →₀ ℕ) C + 1) := by
    rw [member_eq_prod, map_prod]
    refine Finset.prod_congr rfl fun C hC => ?_
    obtain ⟨hdiag, hcross⟩ :=
      IsIntegerLamination.isCurveDiagram μ.2 (Finsupp.mem_support_iff.1 hC)
    have h0 : {p : ℂ | IsCrossing (∅ : Set ℂ) C p} = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 hcross
    have h1 : F (SkeinAlgebra.mk ∅ C) = 1 := by
      rw [hF C hdiag, h0, Set.ncard_empty, pow_zero]
    rw [if_pos (Set.inter_empty _), haeval, h1, aeval_one_chebyshev_C_zmod_three]
  rw [hprod, Finset.prod_pow_eq_pow_sum]
  exact neg_one_pow_eq_or (ZMod 3) _

/-- In the plane without marked points `0` is no member of the bracelets basis. -/
theorem zero_notMem_braceletsBasis_plane :
    (0 : SkeinAlgebra (∅ : Set ℂ)) ∉ braceletsBasis (∅ : Set ℂ) := by
  obtain ⟨F, hF⟩ := exists_ringHom_braceletsBasis_plane
  intro h
  have h0 := hF 0 h
  rw [map_zero] at h0
  exact absurd h0 (by decide)

/-- A surface with at most one point has no integer lamination but the empty one, so its
bracelets basis is `{1}`. -/
theorem braceletsBasis_of_subsingleton [Subsingleton S] (M : Set S) :
    braceletsBasis M = {1} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨one_mem_braceletsBasis M, ?_⟩
  rintro _ ⟨μ, rfl⟩
  have h0 : (μ : Set S →₀ ℕ) = 0 := by
    ext C
    by_contra hC
    obtain ⟨x, hx⟩ := IsIntegerLamination.nonempty μ.2 hC
    exact (IsIntegerLamination.isCurveDiagram μ.2 hC).1.ne_singleton x
      (Set.eq_singleton_iff_unique_mem.2 ⟨hx, fun y _ => Subsingleton.elim y x⟩)
  rw [member_apply, h0, bracelet_zero]

end MarkedSurface.BraceletsBasisSanity
