/-
Basic API of the skein algebra of a marked surface at `q = 1`: the defining relations as
equations, the universal property, and a ring homomorphism to `ZMod 2`.
-/
import Mathlib.Data.ZMod.Basic
import Canon.MarkedSurface.Skein
import Canon.Lemmas.MarkedSurface.SphereDiagrams
import Canon.Lemmas.MarkedSurface.CayleyDisk

/-!
# Basic lemmas on `MarkedSurface.SkeinAlgebra`

* the defining relations, as equations between classes `SkeinAlgebra.mk M K`;
* `SkeinAlgebra.exists_lift`: the universal property of the presentation;
* `SkeinAlgebra.ringHom_ext`: ring homomorphisms are determined on the classes of diagrams;
* `SkeinAlgebra.exists_ringHom_zmod_two`: the ring homomorphism to `ZMod 2` that sends the empty
  diagram to `1` and every other diagram to `0`; hence the skein algebra is never the zero ring;
* `SkeinAlgebra.four_eq_zero_sphere_once_punctured`: on the sphere with a single puncture
  relations (U) and (P) apply to the same loop, and `4 = 0`.
-/

open Topology MvPolynomial

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

namespace SkeinAlgebra

/-- The quotient map from the polynomial ring on the curve diagrams onto the skein algebra. -/
noncomputable def ofPolynomial (M : Set S) : MvPolynomial (Diagram M) ℤ →+* SkeinAlgebra M :=
  Ideal.Quotient.mk (Ideal.span (skeinRelators M))

/-- The quotient map from the polynomial ring onto the skein algebra is surjective. -/
theorem ofPolynomial_surjective (M : Set S) : Function.Surjective (ofPolynomial M) :=
  Ideal.Quotient.mk_surjective

/-- The class of a curve diagram is the image of the corresponding generator. -/
theorem mk_of_isCurveDiagram {K : Set S} (h : IsCurveDiagram M K) :
    mk M K = ofPolynomial M (X ⟨K, h⟩) :=
  dif_pos h

/-- The class of a subset that is not a curve diagram is zero. -/
theorem mk_of_not_isCurveDiagram {K : Set S} (h : ¬ IsCurveDiagram M K) : mk M K = 0 :=
  dif_neg h

/-- A defining relator vanishes in the skein algebra. -/
theorem ofPolynomial_eq_zero {f : MvPolynomial (Diagram M) ℤ} (hf : f ∈ skeinRelators M) :
    ofPolynomial M f = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span hf)

/-- A ring homomorphism from the polynomial ring that kills the defining relators factors
through the skein algebra. -/
theorem exists_lift_ofPolynomial {R : Type*} [CommRing R] (g : MvPolynomial (Diagram M) ℤ →+* R)
    (hg : ∀ f ∈ skeinRelators M, g f = 0) :
    ∃ F : SkeinAlgebra M →+* R, ∀ f, F (ofPolynomial M f) = g f := by
  have hle : Ideal.span (skeinRelators M) ≤ RingHom.ker g := by
    rw [Ideal.span_le]
    intro f hf
    exact hg f hf
  exact ⟨Ideal.Quotient.lift (Ideal.span (skeinRelators M)) g fun f hf => hle hf,
    fun f => Ideal.Quotient.lift_mk _ _ _⟩

/-- Ambient isotopic diagrams have the same class. -/
theorem mk_eq_of_ambientIsotopic {K K' : Set S} (hK : IsCurveDiagram M K)
    (hK' : IsCurveDiagram M K') (h : AmbientIsotopic M K K') : mk M K = mk M K' := by
  rw [mk_of_isCurveDiagram hK, mk_of_isCurveDiagram hK', ← sub_eq_zero, ← map_sub]
  refine ofPolynomial_eq_zero ?_
  exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl ⟨⟨K, hK⟩, ⟨K', hK'⟩, h, rfl⟩

/-- Relation (C): the class of a diagram is the sum of the classes of the two resolutions of a
crossing. -/
theorem mk_eq_add_of_isResolution {K K₁ K₂ : Set S} {p : S} (hK : IsCurveDiagram M K)
    (hK₁ : IsCurveDiagram M K₁) (hK₂ : IsCurveDiagram M K₂) (h : IsResolution M K p K₁ K₂) :
    mk M K = mk M K₁ + mk M K₂ := by
  rw [mk_of_isCurveDiagram hK, mk_of_isCurveDiagram hK₁, mk_of_isCurveDiagram hK₂,
    ← sub_eq_zero, ← map_add, ← map_sub]
  refine ofPolynomial_eq_zero ?_
  exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr
    ⟨⟨K, hK⟩, ⟨K₁, hK₁⟩, ⟨K₂, hK₂⟩, p, h, by ring⟩

/-- Relation (U): removing a loop that bounds a disc without marked points multiplies the class
by `-2`. -/
theorem mk_eq_neg_two_mul_of_isLoopRemoval {K K' : Set S} (hK : IsCurveDiagram M K)
    (hK' : IsCurveDiagram M K') (h : IsLoopRemoval M K K' ∅) : mk M K = -2 * mk M K' := by
  rw [mk_of_isCurveDiagram hK, mk_of_isCurveDiagram hK', ← sub_eq_zero]
  have : ofPolynomial M (X (⟨K, hK⟩ : Diagram M) + 2 * X (⟨K', hK'⟩ : Diagram M)) = 0 := by
    refine ofPolynomial_eq_zero ?_
    exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨⟨K, hK⟩, ⟨K', hK'⟩, h, rfl⟩
  rw [map_add, map_mul, map_ofNat] at this
  linear_combination this

/-- Relation (P): removing a loop that bounds a disc with exactly one marked point in its
interior multiplies the class by `2`. -/
theorem mk_eq_two_mul_of_isLoopRemoval {K K' : Set S} {p : S} (hK : IsCurveDiagram M K)
    (hK' : IsCurveDiagram M K') (h : IsLoopRemoval M K K' {p}) : mk M K = 2 * mk M K' := by
  rw [mk_of_isCurveDiagram hK, mk_of_isCurveDiagram hK', ← sub_eq_zero]
  have : ofPolynomial M (X (⟨K, hK⟩ : Diagram M) - 2 * X (⟨K', hK'⟩ : Diagram M)) = 0 := by
    refine ofPolynomial_eq_zero ?_
    exact Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨⟨K, hK⟩, ⟨K', hK'⟩, p, h, rfl⟩
  rw [map_sub, map_mul, map_ofNat] at this
  linear_combination this

/-- Relation (M): a diagram with an embedded monogon at a marked point has class zero. -/
theorem mk_eq_zero_of_hasMonogon {K : Set S} (hK : IsCurveDiagram M K) (h : HasMonogon M K) :
    mk M K = 0 := by
  rw [mk_of_isCurveDiagram hK]
  refine ofPolynomial_eq_zero ?_
  exact Or.inl <| Or.inl <| Or.inr ⟨⟨K, hK⟩, h, rfl⟩

/-- The class of a transverse union is the product of the classes. -/
theorem mk_union_of_transverse {K₁ K₂ : Set S} (hK₁ : IsCurveDiagram M K₁)
    (hK₂ : IsCurveDiagram M K₂) (hK : IsCurveDiagram M (K₁ ∪ K₂)) (h : Transverse M K₁ K₂) :
    mk M (K₁ ∪ K₂) = mk M K₁ * mk M K₂ := by
  rw [mk_of_isCurveDiagram hK, mk_of_isCurveDiagram hK₁, mk_of_isCurveDiagram hK₂,
    ← sub_eq_zero, ← map_mul, ← map_sub]
  refine ofPolynomial_eq_zero ?_
  exact Or.inl <| Or.inr ⟨⟨K₁ ∪ K₂, hK⟩, ⟨K₁, hK₁⟩, ⟨K₂, hK₂⟩, h, rfl, rfl⟩

/-- The class of the empty diagram is `1`. -/
theorem mk_empty (M : Set S) : mk M (∅ : Set S) = 1 := by
  rw [mk_of_isCurveDiagram (isCurveDiagram_empty M), ← sub_eq_zero]
  have : ofPolynomial M (X (⟨∅, isCurveDiagram_empty M⟩ : Diagram M) - 1) = 0 := by
    refine ofPolynomial_eq_zero ?_
    exact Or.inr ⟨⟨∅, isCurveDiagram_empty M⟩, rfl, rfl⟩
  simpa [map_sub] using this

/-- Two ring homomorphisms out of the skein algebra that agree on the classes of all curve
diagrams are equal. -/
theorem ringHom_ext {R : Type*} [Ring R] {F G : SkeinAlgebra M →+* R}
    (h : ∀ K : Set S, IsCurveDiagram M K → F (mk M K) = G (mk M K)) : F = G := by
  have key : F.comp (ofPolynomial M) = G.comp (ofPolynomial M) := by
    apply MvPolynomial.ringHom_ext
    · intro n
      simp only [eq_intCast, map_intCast]
    · intro K
      have := h K.1 K.2
      rw [mk_of_isCurveDiagram K.2] at this
      exact this
  ext x
  obtain ⟨f, rfl⟩ := ofPolynomial_surjective M x
  exact RingHom.congr_fun key f

/-- The universal property of the skein algebra: a function `φ` on subsets with values in a
commutative ring `R` that satisfies the defining relations on curve diagrams comes from a
unique ring homomorphism `F` with `F ⟨K⟩ = φ K`. -/
theorem exists_lift {R : Type*} [CommRing R] (φ : Set S → R)
    (hiso : ∀ K K', IsCurveDiagram M K → IsCurveDiagram M K' → AmbientIsotopic M K K' →
      φ K = φ K')
    (hC : ∀ K K₁ K₂ p, IsCurveDiagram M K → IsCurveDiagram M K₁ → IsCurveDiagram M K₂ →
      IsResolution M K p K₁ K₂ → φ K = φ K₁ + φ K₂)
    (hU : ∀ K K', IsCurveDiagram M K → IsCurveDiagram M K' → IsLoopRemoval M K K' ∅ →
      φ K = -2 * φ K')
    (hP : ∀ K K' p, IsCurveDiagram M K → IsCurveDiagram M K' → IsLoopRemoval M K K' {p} →
      φ K = 2 * φ K')
    (hM : ∀ K, IsCurveDiagram M K → HasMonogon M K → φ K = 0)
    (hmul : ∀ K₁ K₂, IsCurveDiagram M K₁ → IsCurveDiagram M K₂ → IsCurveDiagram M (K₁ ∪ K₂) →
      Transverse M K₁ K₂ → φ (K₁ ∪ K₂) = φ K₁ * φ K₂)
    (hone : φ ∅ = 1) :
    ∃ F : SkeinAlgebra M →+* R, ∀ K, IsCurveDiagram M K → F (mk M K) = φ K := by
  let g : MvPolynomial (Diagram M) ℤ →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R)
    (fun K => φ K.1)
  have hg : ∀ f ∈ skeinRelators M, g f = 0 := by
    intro f hf
    rcases hf with (((((⟨K, K', h, rfl⟩ | ⟨K, K₁, K₂, p, h, rfl⟩) | ⟨K, K', h, rfl⟩) |
      ⟨K, K', p, h, rfl⟩) | ⟨K, h, rfl⟩) | ⟨K, K₁, K₂, h, hKe, rfl⟩) | ⟨K, hKe, rfl⟩
    · simp [g, hiso K.1 K'.1 K.2 K'.2 h]
    · simp [g, hC K.1 K₁.1 K₂.1 p K.2 K₁.2 K₂.2 h]
    · simp [g, hU K.1 K'.1 K.2 K'.2 h]
    · simp [g, hP K.1 K'.1 p K.2 K'.2 h]
    · simp [g, hM K.1 K.2 h]
    · have h1 := hmul K₁.1 K₂.1 K₁.2 K₂.2 (hKe ▸ K.2) h
      simp [g, hKe, h1]
    · simp [g, hKe, hone]
  obtain ⟨F, hF⟩ := exists_lift_ofPolynomial g hg
  refine ⟨F, fun K hK => ?_⟩
  rw [mk_of_isCurveDiagram hK, hF]
  simp [g]

/-- The boundary circle of a closed disc is nonempty. -/
theorem nonempty_of_isDisk {B C : Set S} (h : IsDisk B C) : C.Nonempty := by
  obtain ⟨f, -, -, rfl⟩ := h
  exact ⟨f ⟨1, by simp⟩, ⟨1, by simp⟩, by simp, rfl⟩

/-- There is a ring homomorphism from the skein algebra to `ZMod 2` that sends the class of the
empty diagram to `1` and the class of every nonempty subset to `0`.  In particular `1 ≠ 0` in
the skein algebra of any marked surface. -/
theorem exists_ringHom_zmod_two (M : Set S) :
    ∃ F : SkeinAlgebra M →+* ZMod 2, F (mk M ∅) = 1 ∧ ∀ K : Set S, K.Nonempty → F (mk M K) = 0 := by
  classical
  have h2 : (2 : ZMod 2) = 0 := rfl
  obtain ⟨F, hF⟩ := exists_lift (M := M) (R := ZMod 2) (fun K => if K = ∅ then 1 else 0)
    (by
      rintro K K' - - ⟨h, -, -, -, rfl⟩
      simp)
    (by
      intro K K₁ K₂ p _ _ _ h
      obtain ⟨h0, h1, h2⟩ := nonempty_of_isResolution h
      simp [h0.ne_empty, h1.ne_empty, h2.ne_empty])
    (by
      rintro K K' - - ⟨B, C, hBC, rfl, -⟩
      have := (nonempty_of_isDisk hBC).mono (Set.subset_union_right (s := K'))
      rw [if_neg this.ne_empty]
      linear_combination (if K' = ∅ then (1 : ZMod 2) else 0) * h2)
    (by
      rintro K K' p - - ⟨B, C, hBC, rfl, -⟩
      have := (nonempty_of_isDisk hBC).mono (Set.subset_union_right (s := K'))
      rw [if_neg this.ne_empty]
      linear_combination (-(if K' = ∅ then (1 : ZMod 2) else 0)) * h2)
    (by
      rintro K - ⟨B, C, K', p, hBC, -, rfl, -⟩
      have := (nonempty_of_isDisk hBC).mono (Set.subset_union_right (s := K'))
      rw [if_neg this.ne_empty])
    (by
      intro K₁ K₂ _ _ _ _
      by_cases h1 : K₁ = ∅ <;> by_cases h2 : K₂ = ∅ <;> simp [h1, h2])
    (by simp)
  refine ⟨F, ?_, fun K hK => ?_⟩
  · rw [hF ∅ (isCurveDiagram_empty M)]
    simp
  · by_cases h : IsCurveDiagram M K
    · rw [hF K h, if_neg hK.ne_empty]
    · rw [mk_of_not_isCurveDiagram h, map_zero]

/-- The skein algebra of a marked surface is not the zero ring. -/
theorem one_ne_zero (M : Set S) : (1 : SkeinAlgebra M) ≠ 0 := by
  obtain ⟨F, hF, -⟩ := exists_ringHom_zmod_two M
  intro h
  have : F 1 = 0 := by rw [h, map_zero]
  rw [map_one] at this
  exact absurd this (by decide)

open OnePoint in
/-- On the sphere with the single marked point `i` the real great circle bounds the closed upper
hemisphere, a disc with one marked point, and the closed lower hemisphere, a disc without marked
points.  Relations (P) and (U) both remove it, so that `2 = -2`: in the skein algebra of the
once-punctured sphere `4 = 0`, and that algebra has no basis over `ℤ`.  This is why the results
on bases of the skein algebra exclude the sphere with a single puncture. -/
theorem four_eq_zero_sphere_once_punctured :
    (4 : SkeinAlgebra ({((Complex.I : ℂ) : OnePoint ℂ)} : Set (OnePoint ℂ))) = 0 := by
  have hK : IsCurveDiagram ({((Complex.I : ℂ) : OnePoint ℂ)} : Set (OnePoint ℂ))
      ((↑) '' {z : ℂ | z.im = 0} ∪ {∞}) := by
    refine isCurveDiagram_realCircle ?_
    rintro p hp rfl
    have : Complex.I.im = 0 := coe_mem_image_coe_union_infty.1 hp
    norm_num at this
  have hP : IsLoopRemoval ({((Complex.I : ℂ) : OnePoint ℂ)} : Set (OnePoint ℂ))
      ((↑) '' {z : ℂ | z.im = 0} ∪ {∞}) ∅ {((Complex.I : ℂ) : OnePoint ℂ)} := by
    refine ⟨_, _, ⟨cayleyDisk Complex.I, isEmbedding_cayleyDisk Complex.I_ne_zero,
      range_cayleyDisk_I, image_circle_cayleyDisk_I⟩, (Set.empty_union _).symm,
      Set.inter_empty _, ?_, ?_⟩
    · rw [Set.inter_eq_right, Set.singleton_subset_iff]
      exact coe_mem_image_coe_union_infty.2 (by simp)
    · ext x
      constructor
      · rintro ⟨rfl, hxC⟩
        have : Complex.I.im = 0 := coe_mem_image_coe_union_infty.1 hxC
        norm_num at this
      · exact fun h => h.elim
  have hU : IsLoopRemoval ({((Complex.I : ℂ) : OnePoint ℂ)} : Set (OnePoint ℂ))
      ((↑) '' {z : ℂ | z.im = 0} ∪ {∞}) ∅ ∅ := by
    refine ⟨_, _, ⟨cayleyDisk (-Complex.I), isEmbedding_cayleyDisk
      (neg_ne_zero.2 Complex.I_ne_zero), range_cayleyDisk_neg_I, image_circle_cayleyDisk_neg_I⟩,
      (Set.empty_union _).symm, Set.inter_empty _, ?_, Set.empty_inter _⟩
    ext x
    constructor
    · rintro ⟨hxB, rfl⟩
      have : Complex.I.im ≤ 0 := coe_mem_image_coe_union_infty.1 hxB
      norm_num at this
    · exact fun h => h.elim
  have h1 := mk_eq_two_mul_of_isLoopRemoval hK (isCurveDiagram_empty _) hP
  have h2 := mk_eq_neg_two_mul_of_isLoopRemoval hK (isCurveDiagram_empty _) hU
  rw [mk_empty, mul_one] at h1 h2
  linear_combination h2 - h1

end SkeinAlgebra

end MarkedSurface
