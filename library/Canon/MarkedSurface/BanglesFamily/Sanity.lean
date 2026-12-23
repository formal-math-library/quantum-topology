/-
Tests for the bangles family of a marked surface.
-/
import Canon.MarkedSurface.BanglesFamily
import Canon.MarkedSurface.Lamination.Sanity

/-!
# Tests for the bangles family of a marked surface

* the member of `MarkedSurface.banglesFamily M` at an integer lamination `μ` is
  `MarkedSurface.bangle M μ`, the product over the curves `C` of `μ` of the powers
  `⟨C⟩ ^ μ C`;
* values: `1` at the empty lamination, `⟨C⟩ ^ n` at one curve with the weight `n`, the product
  `⟨C⟩ ^ a * ⟨C'⟩ ^ b` at two curves; a loop of the torus, an arc of the plane, two arcs with a
  common end point; for a loop with the weight `2` the member is the square of the class, which
  is neither the band nor the bracelet of the loop;
* the family need not be injective: two isotopic arcs are different indices with the same
  member;
* the members are the elements `Bang(μ)` of the statement that the bangles are a basis: the
  range of the family is the image of the set of the integer laminations;
* the member at the union of two laminations is the product of their members;
* the family is natural: a homeomorphism that preserves the marked points carries the member at
  `μ` to the member at the image of `μ`;
* what is no member: in the plane without marked points `0` and `2` are no members, and a
  surface with at most one point has the single member `1`; two parallel loops are no index.
-/

namespace MarkedSurface.BanglesFamilySanity

open LaminationSanity

variable {S : Type*} [TopologicalSpace S]

/-! ### The notion unfolded -/

/-- The member of the bangles family at an integer lamination is its bangle. -/
theorem banglesFamily_apply (M : Set S) (μ : {μ : Set S →₀ ℕ // IsIntegerLamination M μ}) :
    banglesFamily M μ = bangle M μ :=
  rfl

/-- **The form of the source.**  The member at the lamination with the pairs `(a, C)`, where `C`
runs over the curves and `a = μ C`, is the product of the powers `⟨C⟩ ^ a`. -/
theorem banglesFamily_eq_prod (M : Set S) (μ : {μ : Set S →₀ ℕ // IsIntegerLamination M μ}) :
    banglesFamily M μ = ∏ C ∈ (μ : Set S →₀ ℕ).support, SkeinAlgebra.mk M C ^ (μ : Set S →₀ ℕ) C :=
  rfl

/-! ### Values -/

/-- The member at the empty lamination is `1`. -/
theorem banglesFamily_zero (M : Set S) (h : IsIntegerLamination M 0) :
    banglesFamily M ⟨0, h⟩ = 1 :=
  bangle_zero M

/-- The member at one curve `C` with the weight `n` is the `n`-th power of the class of `C`. -/
theorem banglesFamily_single {M C : Set S} {n : ℕ}
    (h : IsIntegerLamination M (Finsupp.single C n)) :
    banglesFamily M ⟨Finsupp.single C n, h⟩ = SkeinAlgebra.mk M C ^ n :=
  bangle_single M C n

/-- The member at one curve with the weight `1` is the class of the curve. -/
theorem banglesFamily_single_one {M C : Set S}
    (h : IsIntegerLamination M (Finsupp.single C 1)) :
    banglesFamily M ⟨Finsupp.single C 1, h⟩ = SkeinAlgebra.mk M C := by
  rw [banglesFamily_single, pow_one]

/-- The member at two curves `C`, `C'` with the weights `a`, `b` is `⟨C⟩ ^ a * ⟨C'⟩ ^ b`. -/
theorem banglesFamily_pair {M C C' : Set S} {a b : ℕ}
    (h : IsIntegerLamination M (Finsupp.single C a + Finsupp.single C' b)) :
    banglesFamily M ⟨Finsupp.single C a + Finsupp.single C' b, h⟩ =
      SkeinAlgebra.mk M C ^ a * SkeinAlgebra.mk M C' ^ b := by
  rw [banglesFamily_apply, bangle_add, bangle_single, bangle_single]

/-- A loop of the torus that bounds no disc, with the weight `n > 0`: the member is the `n`-th
power of the class of the loop. -/
theorem banglesFamily_torus_loop {n : ℕ} (hn : n ≠ 0) :
    banglesFamily (∅ : Set (Circle × Circle))
        ⟨Finsupp.single {q : Circle × Circle | q.2 = 1} n, isIntegerLamination_torus_loop hn⟩ =
      SkeinAlgebra.mk ∅ {q : Circle × Circle | q.2 = 1} ^ n :=
  banglesFamily_single _

/-- The arc from the marked point `0` to the marked point `1` of the plane with the weight `5`:
the member is the fifth power of the class of the arc. -/
theorem banglesFamily_segment :
    banglesFamily ({0, 1} : Set ℂ)
        ⟨Finsupp.single (segment ℝ (0 : ℂ) 1) 5, isIntegerLamination_segment⟩ =
      SkeinAlgebra.mk {0, 1} (segment ℝ (0 : ℂ) 1) ^ 5 :=
  banglesFamily_single _

/-- Two arcs from the marked point `0` to the marked points `1` and `i`, with the weights `2`
and `3`. -/
theorem banglesFamily_two_segments :
    banglesFamily ({0, 1, Complex.I} : Set ℂ)
        ⟨Finsupp.single (segment ℝ (0 : ℂ) 1) 2 + Finsupp.single (segment ℝ (0 : ℂ) Complex.I) 3,
          isIntegerLamination_two_segments⟩ =
      SkeinAlgebra.mk {0, 1, Complex.I} (segment ℝ (0 : ℂ) 1) ^ 2 *
        SkeinAlgebra.mk {0, 1, Complex.I} (segment ℝ (0 : ℂ) Complex.I) ^ 3 :=
  banglesFamily_pair _

/-- The member at a loop with the weight `2` is not the band of the loop, and not its bracelet:
for the unit circle around the two marked points `1/2` and `-1/2` of the plane the three elements
are `⟨C⟩²`, `⟨C⟩² - 1` and `⟨C⟩² - 2`, and `1 ≠ 0`, `2 ≠ 0` in the skein algebra. -/
theorem banglesFamily_plane_circle_ne :
    banglesFamily ({1 / 2, -1 / 2} : Set ℂ)
        ⟨Finsupp.single (Metric.sphere (0 : ℂ) 1) 2, isIntegerLamination_plane_circle two_ne_zero⟩ ≠
        band {1 / 2, -1 / 2} (Finsupp.single (Metric.sphere (0 : ℂ) 1) 2) ∧
      banglesFamily ({1 / 2, -1 / 2} : Set ℂ)
        ⟨Finsupp.single (Metric.sphere (0 : ℂ) 1) 2, isIntegerLamination_plane_circle two_ne_zero⟩ ≠
        bracelet {1 / 2, -1 / 2} (Finsupp.single (Metric.sphere (0 : ℂ) 1) 2) := by
  have hM : Metric.sphere (0 : ℂ) 1 ∩ ({1 / 2, -1 / 2} : Set ℂ) = ∅ := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      mem_sphere_zero_iff_norm, Set.mem_empty_iff_false, iff_false, not_and]
    rintro h (rfl | rfl) <;> norm_num at h
  obtain ⟨F, -, -⟩ := exists_ringHom_zmod_three_plane_marked
    (Set.toFinite ({1 / 2, -1 / 2} : Set ℂ))
  rw [banglesFamily_single, band_loop_two hM, bracelet_loop_two hM]
  constructor
  · intro h
    have h1 : (1 : SkeinAlgebra ({1 / 2, -1 / 2} : Set ℂ)) = 0 := by linear_combination h
    have h2 : F 1 = 0 := by rw [h1, map_zero]
    rw [map_one] at h2
    exact absurd h2 (by decide)
  · intro h
    have h1 : (2 : SkeinAlgebra ({1 / 2, -1 / 2} : Set ℂ)) = 0 := by linear_combination h
    have h2 : F 2 = 0 := by rw [h1, map_zero]
    rw [map_ofNat] at h2
    exact absurd h2 (by decide)

/-! ### Different indices with the same member -/

/-- The straight arc from `0` to `1` and the arc of a parabola with the same end points are two
integer laminations with the same bangle: the index of the family is the lamination itself, and
isotopic laminations give the same member. -/
theorem banglesFamily_segment_eq_parabola {n : ℕ} (hn : n ≠ 0)
    (h : IsIntegerLamination ({0, 1} : Set ℂ) (Finsupp.single (segment ℝ (0 : ℂ) 1) n)) :
    banglesFamily ({0, 1} : Set ℂ) ⟨Finsupp.single (segment ℝ (0 : ℂ) 1) n, h⟩ =
      banglesFamily ({0, 1} : Set ℂ)
        ⟨Finsupp.single {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 ∧ z.im = z.re * (1 - z.re)} n,
          isIntegerLamination_parabola hn⟩ := by
  rw [banglesFamily_single, banglesFamily_single,
    SkeinAlgebra.mk_eq_of_ambientIsotopic ((isIntegerLamination_single_iff hn).1 h).1.1
      isIrreducible_parabola.1 ambientIsotopic_segment_parabola]

/-- The bangles family of the plane with the marked points `0` and `1` is not injective. -/
theorem not_injective_banglesFamily :
    ¬ Function.Injective (banglesFamily ({0, 1} : Set ℂ)) := by
  have hM : ∀ m ∈ ({0, 1} : Set ℂ), m ∈ segment ℝ (0 : ℂ) 1 → m = 0 ∨ m = 1 := fun m hm _ => hm
  have hseg : IsIntegerLamination ({0, 1} : Set ℂ) (Finsupp.single (segment ℝ (0 : ℂ) 1) 1) :=
    (isIntegerLamination_single_iff one_ne_zero).2
      ⟨isIrreducible_segment zero_ne_one (by simp) (by simp) hM,
        isConnected_segment_diff zero_ne_one hM (by simp) (by simp)⟩
  intro hinj
  have h := congrArg Subtype.val (hinj (banglesFamily_segment_eq_parabola one_ne_zero hseg))
  exact segment_ne_parabola (Finsupp.single_left_injective one_ne_zero h)

/-! ### The set of the members -/

/-- The members of the family are the bangles of the integer laminations: the range of the
family is the image of the set of the integer laminations under `MarkedSurface.bangle`, the set
which the basis theorem is about. -/
theorem range_banglesFamily (M : Set S) :
    Set.range (banglesFamily M) = bangle M '' {μ | IsIntegerLamination M μ} := by
  ext b
  constructor
  · rintro ⟨μ, rfl⟩
    exact ⟨μ, μ.2, rfl⟩
  · rintro ⟨μ, hμ, rfl⟩
    exact ⟨⟨μ, hμ⟩, rfl⟩

/-! ### Products and naturality -/

/-- The member at the union of two laminations is the product of their members. -/
theorem banglesFamily_add {M : Set S} {μ ν : Set S →₀ ℕ} (hμ : IsIntegerLamination M μ)
    (hν : IsIntegerLamination M ν) (h : IsIntegerLamination M (μ + ν)) :
    banglesFamily M ⟨μ + ν, h⟩ = banglesFamily M ⟨μ, hμ⟩ * banglesFamily M ⟨ν, hν⟩ :=
  bangle_add M μ ν

/-- **Naturality.**  A homeomorphism `f` of the surface that maps the set of marked points onto
itself induces an automorphism of the skein algebra, which sends the class of every curve diagram
to the class of its image, and this automorphism carries the member at a lamination `μ` to the
member at the lamination of the images of the curves of `μ`, with the same weights. -/
theorem banglesFamily_natural {M : Set S} (f : S ≃ₜ S) (hf : f '' M = M) :
    ∃ φ : SkeinAlgebra M ≃ₐ[ℤ] SkeinAlgebra M,
      (∀ K : Set S, IsCurveDiagram M K →
        φ (SkeinAlgebra.mk M K) = SkeinAlgebra.mk M (f '' K)) ∧
      ∀ μ : {μ : Set S →₀ ℕ // IsIntegerLamination M μ},
        φ (banglesFamily M μ) =
          banglesFamily M ⟨(μ : Set S →₀ ℕ).mapDomain fun C => f '' C,
            isIntegerLamination_mapDomain_image f hf μ.2⟩ := by
  obtain ⟨φ, hφ⟩ := exists_algEquiv_image f hf
  exact ⟨φ, fun K _ => hφ K, fun μ =>
    (bracelet_band_bangle_mapDomain_image f hf (φ : SkeinAlgebra M →+* SkeinAlgebra M) hφ μ).2.2⟩

/-! ### What is no member -/

/-- In the plane without marked points, the ring homomorphism to the integers modulo `3` that
takes a diagram to the sign of its number of crossings is `1` on every member of the family. -/
theorem exists_ringHom_banglesFamily_plane :
    ∃ F : SkeinAlgebra (∅ : Set ℂ) →+* ZMod 3,
      ∀ μ : {μ : Set ℂ →₀ ℕ // IsIntegerLamination (∅ : Set ℂ) μ},
        F (banglesFamily ∅ μ) = 1 := by
  obtain ⟨F, hF⟩ := exists_ringHom_zmod_three_plane
  refine ⟨F, fun μ => ?_⟩
  rw [banglesFamily_eq_prod, map_prod]
  refine Finset.prod_eq_one fun C hC => ?_
  obtain ⟨hdiag, hcross⟩ :=
    IsIntegerLamination.isCurveDiagram μ.2 (Finsupp.mem_support_iff.1 hC)
  have h0 : {p : ℂ | IsCrossing (∅ : Set ℂ) C p} = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 hcross
  rw [map_pow, hF C hdiag, h0, Set.ncard_empty, pow_zero, one_pow]

/-- In the plane without marked points neither `0` nor `2` is a member of the bangles family. -/
theorem zero_notMem_range_banglesFamily_plane :
    (0 : SkeinAlgebra (∅ : Set ℂ)) ∉ Set.range (banglesFamily (∅ : Set ℂ)) ∧
      (2 : SkeinAlgebra (∅ : Set ℂ)) ∉ Set.range (banglesFamily (∅ : Set ℂ)) := by
  obtain ⟨F, hF⟩ := exists_ringHom_banglesFamily_plane
  constructor
  · rintro ⟨μ, hμ⟩
    have h := hF μ
    rw [hμ, map_zero] at h
    exact absurd h (by decide)
  · rintro ⟨μ, hμ⟩
    have h := hF μ
    rw [hμ, map_ofNat] at h
    exact absurd h (by decide)

/-- A surface with at most one point has no integer lamination but the empty one, so its bangles
family has the single member `1`. -/
theorem banglesFamily_eq_one_of_subsingleton [Subsingleton S] (M : Set S)
    (μ : {μ : Set S →₀ ℕ // IsIntegerLamination M μ}) : banglesFamily M μ = 1 := by
  have h0 : (μ : Set S →₀ ℕ) = 0 := by
    ext C
    by_contra hC
    obtain ⟨x, hx⟩ := IsIntegerLamination.nonempty μ.2 hC
    exact (IsIntegerLamination.isCurveDiagram μ.2 hC).1.ne_singleton x
      (Set.eq_singleton_iff_unique_mem.2 ⟨hx, fun y _ => Subsingleton.elim y x⟩)
  rw [banglesFamily_apply, h0, bangle_zero]

/-- Two parallel loops of the torus, each with the weight `1`, are no index of the family: the
two copies are one curve with the weight `2`. -/
theorem not_exists_index_parallel_loops :
    ¬ ∃ μ : {μ : Set (Circle × Circle) →₀ ℕ // IsIntegerLamination (∅ : Set (Circle × Circle)) μ},
      (μ : Set (Circle × Circle) →₀ ℕ) = Finsupp.single {q : Circle × Circle | q.2 = 1} 1 +
        Finsupp.single {q : Circle × Circle | q.2 = -1} 1 := by
  rintro ⟨μ, hμ⟩
  exact not_isIntegerLamination_parallel_loops (hμ ▸ μ.2)

end MarkedSurface.BanglesFamilySanity
