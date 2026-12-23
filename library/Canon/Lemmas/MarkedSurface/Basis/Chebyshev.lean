/-
Bands and bracelets of an integer lamination against its bangle.
-/
import Canon.Lemmas.MarkedSurface.Basis.Weight
import Canon.Lemmas.Skein.Chebyshev

/-!
# Bands and bracelets are unitriangular over bangles

The band and the bracelet of a weighted collection of curves are products, over its curves, of
monic polynomials in the classes of the curves, of degrees the multiplicities.  Expanding the
product, the band (the bracelet) is the bangle of the collection plus an integer combination of
bangles of strictly smaller collections on the same curves.  A collection below an integer
lamination is an integer lamination, of smaller total weight.

## Main results

* `MarkedSurface.prod_aeval_sub_prod_pow_mem_span`: the expansion, for monic polynomials in
  elements of any commutative ring.
* `MarkedSurface.band_sub_bangle_mem_span`, `MarkedSurface.bracelet_sub_bangle_mem_span`: the band
  and the bracelet of an integer lamination are its bangle plus a combination of bangles of
  integer laminations of smaller total weight.
-/

open Polynomial

namespace MarkedSurface

section Expansion

variable {K ι A : Type*} [CommRing K] [CommRing A] [Algebra K A]

/-- Multiplication by `c` sends the span of `s` into the span of `t` as soon as it sends `s`
there. -/
theorem mul_mem_span_of_forall_mem {c : A} {s t : Set A}
    (h : ∀ y ∈ s, c * y ∈ Submodule.span K t) {y : A} (hy : y ∈ Submodule.span K s) :
    c * y ∈ Submodule.span K t := by
  induction hy using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => simp
  | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
  | smul n y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ n hy

/-- The monomial of an exponent vector is multiplicative. -/
theorem prod_pow_add (x : ι → A) (μ ν : ι →₀ ℕ) :
    ((μ + ν).prod fun i a => x i ^ a) = (μ.prod fun i a => x i ^ a) * ν.prod fun i a => x i ^ a :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _

/-- **Unitriangular expansion.**  Let `P i a` be monic polynomials of degree `a`, for `a ≠ 0`.
The product over the support of an exponent vector `μ` of the values of `P i (μ i)` at `x i` is the
monomial `∏ x i ^ μ i` plus a combination of monomials of exponent vectors strictly below `μ`. -/
theorem prod_aeval_sub_prod_pow_mem_span (x : ι → A) (P : ι → ℕ → K[X])
    (hP : ∀ i a, a ≠ 0 → (P i a).Monic ∧ (P i a).natDegree = a) (μ : ι →₀ ℕ) :
    (μ.prod fun i a => aeval (x i) (P i a)) - (μ.prod fun i a => x i ^ a) ∈
      Submodule.span K ((fun ν : ι →₀ ℕ => ν.prod fun i a => x i ^ a) '' {ν | ν < μ}) := by
  classical
  induction μ using Finsupp.induction with
  | zero => simp
  | single_add i a f hi ha ih =>
    have hdisj : Disjoint (Finsupp.single i a).support f.support := by
      rw [Finsupp.support_single _ ha]
      exact Finset.disjoint_singleton_left.mpr hi
    have h1 : ((Finsupp.single i a + f).prod fun i a => aeval (x i) (P i a)) =
        aeval (x i) (P i a) * f.prod fun i a => aeval (x i) (P i a) := by
      rw [Finsupp.prod_add_index_of_disjoint hdisj]
      simp [Finsupp.prod, Finsupp.support_single _ ha]
    have h2 : ∀ (j : ℕ) (ν : ι →₀ ℕ), ((Finsupp.single i j + ν).prod fun i a => x i ^ a) =
        x i ^ j * ν.prod fun i a => x i ^ a := by
      intro j ν
      rw [prod_pow_add]
      simp
    -- the lower terms of `P i a`
    have h3 : aeval (x i) (P i a) - x i ^ a =
        ∑ j ∈ Finset.range a, (P i a).coeff j • x i ^ j := by
      have hc : (P i a).coeff a = 1 := by
        have := (hP i a ha).1.coeff_natDegree
        rwa [(hP i a ha).2] at this
      rw [aeval_eq_sum_range, (hP i a ha).2, Finset.sum_range_succ, hc, one_smul,
        add_sub_cancel_right]
    -- the product for `f` is a combination of monomials of vectors below `f`
    have h4 : (f.prod fun i a => aeval (x i) (P i a)) ∈
        Submodule.span K ((fun ν : ι →₀ ℕ => ν.prod fun i a => x i ^ a) '' {ν | ν ≤ f}) := by
      rw [← sub_add_cancel (f.prod fun i a => aeval (x i) (P i a)) (f.prod fun i a => x i ^ a)]
      refine add_mem (Submodule.span_mono (Set.image_mono fun ν hν => ?_) ih)
        (Submodule.subset_span ⟨f, le_refl f, rfl⟩)
      exact le_of_lt (show ν < f from hν)
    have h6 : aeval (x i) (P i a) * (f.prod fun i a => aeval (x i) (P i a)) -
          x i ^ a * (f.prod fun i a => x i ^ a) =
        (∑ j ∈ Finset.range a,
            (P i a).coeff j • (x i ^ j * f.prod fun i a => aeval (x i) (P i a))) +
          x i ^ a * ((f.prod fun i a => aeval (x i) (P i a)) - f.prod fun i a => x i ^ a) := by
      have h7 : aeval (x i) (P i a) * (f.prod fun i a => aeval (x i) (P i a)) -
            x i ^ a * (f.prod fun i a => x i ^ a) =
          (aeval (x i) (P i a) - x i ^ a) * (f.prod fun i a => aeval (x i) (P i a)) +
            x i ^ a * ((f.prod fun i a => aeval (x i) (P i a)) - f.prod fun i a => x i ^ a) := by
        ring
      rw [h7, h3, Finset.sum_mul]
      simp only [smul_mul_assoc]
    rw [h1, h2, h6]
    refine add_mem (Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_) ?_
    · refine mul_mem_span_of_forall_mem ?_ h4
      rintro _ ⟨ν, hν, rfl⟩
      refine Submodule.subset_span ⟨Finsupp.single i j + ν, ?_, h2 j ν⟩
      change Finsupp.single i j + ν < Finsupp.single i a + f
      have hja : Finsupp.single i j < Finsupp.single i a := by
        refine lt_of_le_of_ne (Finsupp.single_le_single.mpr (Finset.mem_range.mp hj).le) ?_
        intro h
        have := DFunLike.congr_fun h i
        simp only [Finsupp.single_eq_same] at this
        exact (Finset.mem_range.mp hj).ne this
      exact add_lt_add_of_lt_of_le hja hν
    · refine mul_mem_span_of_forall_mem ?_ ih
      rintro _ ⟨ν, hν, rfl⟩
      have hlt : Finsupp.single i a + ν < Finsupp.single i a + f :=
        add_lt_add_of_le_of_lt le_rfl hν
      exact Submodule.subset_span ⟨Finsupp.single i a + ν, hlt, h2 a ν⟩

end Expansion

variable {S : Type*}

/-- The total weight is additive. -/
theorem weight_add (μ ν : Set S →₀ ℕ) : weight (μ + ν) = weight μ + weight ν :=
  Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl

/-- A non-empty weighted collection has positive total weight. -/
theorem weight_pos {μ : Set S →₀ ℕ} (hμ : μ ≠ 0) : 0 < weight μ := by
  obtain ⟨C, hC⟩ := Finsupp.support_nonempty_iff.mpr hμ
  exact (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hC)).trans_le
    (Finset.single_le_sum (f := fun C => μ C) (fun _ _ => Nat.zero_le _) hC)

/-- A strictly smaller weighted collection has strictly smaller total weight. -/
theorem weight_lt_weight {μ ν : Set S →₀ ℕ} (h : ν < μ) : weight ν < weight μ := by
  have h1 : μ = ν + (μ - ν) := (add_tsub_cancel_of_le h.le).symm
  have h2 : μ - ν ≠ 0 := fun h0 => h.ne (by rw [h1, h0, add_zero])
  rw [h1, weight_add]
  exact Nat.lt_add_of_pos_right (weight_pos h2)

variable [TopologicalSpace S] {M : Set S}

/-- A weighted collection on some of the curves of an integer lamination is an integer
lamination. -/
theorem IsIntegerLamination.of_support_subset {μ ν : Set S →₀ ℕ} (hμ : IsIntegerLamination M μ)
    (h : ν.support ⊆ μ.support) : IsIntegerLamination M ν :=
  ⟨fun C hC => hμ.1 C (h hC), fun C hC C' hC' => hμ.2 C (h hC) C' (h hC')⟩

/-- The collections strictly below an integer lamination are integer laminations of smaller
total weight. -/
theorem IsIntegerLamination.image_bangle_subset {μ : Set S →₀ ℕ} (hμ : IsIntegerLamination M μ) :
    (fun ν : Set S →₀ ℕ => ν.prod fun C a => SkeinAlgebra.mk M C ^ a) '' {ν | ν < μ} ⊆
      bangle M '' {ν | IsIntegerLamination M ν ∧ weight ν < weight μ} :=
  Set.image_mono fun _ hν =>
    ⟨hμ.of_support_subset (Finsupp.support_mono (le_of_lt hν)), weight_lt_weight hν⟩

/-- The band of an integer lamination is its bangle plus a combination of bangles of integer
laminations of smaller total weight: the Chebyshev polynomial `U_a` is monic of degree `a`. -/
theorem band_sub_bangle_mem_span {μ : Set S →₀ ℕ} (hμ : IsIntegerLamination M μ) :
    band M μ - bangle M μ ∈
      Submodule.span ℤ (bangle M '' {ν | IsIntegerLamination M ν ∧ weight ν < weight μ}) := by
  classical
  have h := prod_aeval_sub_prod_pow_mem_span (fun C => SkeinAlgebra.mk M C)
    (fun C a => if C ∩ M = ∅ then Chebyshev.S ℤ a else X ^ a) (fun C a _ => by
      split_ifs
      · exact ⟨Chebyshev.monic_S_natCast ℤ a, Chebyshev.natDegree_S_natCast ℤ a⟩
      · exact ⟨monic_X_pow a, natDegree_X_pow a⟩) μ
  have h1 : band M μ = μ.prod fun C a => aeval (SkeinAlgebra.mk M C)
      (if C ∩ M = ∅ then Chebyshev.S ℤ a else X ^ a) := by
    refine Finsupp.prod_congr fun C _ => ?_
    split_ifs <;> simp
  rw [h1]
  exact Submodule.span_mono hμ.image_bangle_subset h

/-- The bracelet of an integer lamination is its bangle plus a combination of bangles of integer
laminations of smaller total weight: the Chebyshev polynomial `T_a` is monic of degree `a` for
`a ≥ 1`. -/
theorem bracelet_sub_bangle_mem_span {μ : Set S →₀ ℕ} (hμ : IsIntegerLamination M μ) :
    bracelet M μ - bangle M μ ∈
      Submodule.span ℤ (bangle M '' {ν | IsIntegerLamination M ν ∧ weight ν < weight μ}) := by
  classical
  have h := prod_aeval_sub_prod_pow_mem_span (fun C => SkeinAlgebra.mk M C)
    (fun C a => if C ∩ M = ∅ then Chebyshev.C ℤ a else X ^ a) (fun C a ha => by
      split_ifs
      · exact ⟨Chebyshev.monic_C_natCast ℤ ha, Chebyshev.natDegree_C_natCast ℤ a⟩
      · exact ⟨monic_X_pow a, natDegree_X_pow a⟩) μ
  have h1 : bracelet M μ = μ.prod fun C a => aeval (SkeinAlgebra.mk M C)
      (if C ∩ M = ∅ then Chebyshev.C ℤ a else X ^ a) := by
    refine Finsupp.prod_congr fun C _ => ?_
    split_ifs <;> simp
  rw [h1]
  exact Submodule.span_mono hμ.image_bangle_subset h

end MarkedSurface
