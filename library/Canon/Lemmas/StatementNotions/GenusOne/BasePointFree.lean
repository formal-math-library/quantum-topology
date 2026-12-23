/-
Without common zeros the forms of some degree trivialise a lattice.
-/
import Canon.Lemmas.StatementNotions.GenusOne.BaseLocus
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Nullstellensatz

/-!
# Lattices without base points

A lattice of rank one over a projective scheme spans a line bundle if the forms that trivialise it
have no common zero in the special fibre: then all forms of some degree trivialise it.

## Main results

* `StatementNotions.GenusOne.exists_pow_le_traceForms`
-/

open IsLocalRing MvPolynomial

namespace StatementNotions.GenusOne

variable {R K ι k : Type*} [CommRing R] [Field K] [Algebra R K] [Field k] [Algebra k R]
  [Algebra k K] [IsScalarTower k R K] {x : ι → K} {D : Submodule R K}

/-- The value of a homogeneous polynomial is a form. -/
theorem aeval_mem_span_pow {n : ℕ} {f : MvPolynomial ι k} (hf : f.IsHomogeneous n) :
    aeval x f ∈ Submodule.span R (Set.range x) ^ n := by
  classical
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [aeval_monomial, IsScalarTower.algebraMap_apply k R K, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  have h : d.degree = n := by
    rw [← hf (mem_support_iff.1 hd), Finsupp.degree_eq_weight_one]
    rfl
  rw [← h, Finsupp.degree_apply, Finsupp.prod]
  generalize d.support = s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, pow_zero]
    exact Submodule.one_le.1 le_rfl
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add]
    exact Submodule.mul_mem_mul (Submodule.pow_mem_pow _
      (Submodule.subset_span (Set.mem_range_self i)) _) ih

/-- Products of forms with forms that trivialise a lattice. -/
theorem span_pow_mul_traceForms_le (m n : ℕ) :
    Submodule.span R (Set.range x) ^ m * traceForms R x D n ≤ traceForms R x D (m + n) := by
  rw [traceForms, ← mul_assoc, traceForms]
  refine mul_le_mul' (Submodule.le_div_iff_mul_le.2 ?_) le_rfl
  rw [mul_assoc, pow_add]
  exact mul_le_mul' le_rfl (Submodule.le_div_iff_mul_le.1 le_rfl)

/-- **Lattices without base points**: if the forms that trivialise a lattice have no common zero in
the special fibre, then all forms of some degree trivialise it. -/
theorem exists_pow_le_traceForms [IsLocalRing R] [IsAlgClosed k] [Finite ι]
    (h : baseLocus R k x D ⊆ {0}) :
    ∃ n, Submodule.span R (Set.range x) ^ n ≤ traceForms R x D n := by
  classical
  let M := Submodule.span R (Set.range x)
  let P (n : ℕ) : Submodule R K := traceForms R x D n ⊔ maximalIdeal R • M ^ n
  have hP (m n : ℕ) : M ^ m * P n ≤ P (m + n) := by
    rw [Submodule.mul_sup]
    refine sup_le_sup (span_pow_mul_traceForms_le m n) ?_
    rw [pow_add]
    exact Submodule.mul_le.2 fun a ha b hb => by
      induction hb using Submodule.smul_induction_on' with
      | smul r hr c hc =>
        rw [mul_smul_comm]
        exact Submodule.smul_mem_smul hr (Submodule.mul_mem_mul ha hc)
      | add b _ c _ hb hc =>
        rw [mul_add]
        exact add_mem hb hc
  let J := Ideal.span {f : MvPolynomial ι k | ∃ n, f.IsHomogeneous n ∧ aeval x f ∈ P n}
  -- the homogeneous elements of the ideal
  have key {f : MvPolynomial ι k} (hf : f ∈ J) (n : ℕ) (hn : f.IsHomogeneous n) :
      aeval x f ∈ P n := by
    obtain ⟨m, a, s, rfl⟩ := Submodule.mem_span_set'.1 hf
    rw [← homogeneousComponent_eq_self hn, map_sum, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    let _ : GradedAlgebra (homogeneousSubmodule ι k) := gradedAlgebra
    obtain ⟨d, hd, hs⟩ := (s i).2
    have h1 := DirectSum.coe_decompose_mul_of_right_mem (homogeneousSubmodule ι k) n (a := a i) hd
    rw [smul_eq_mul]
    have h2 (f : MvPolynomial ι k) (n : ℕ) : (DirectSum.decompose (homogeneousSubmodule ι k) f n :
        MvPolynomial ι k) = homogeneousComponent n f := decomposition.decompose'_apply f n
    rw [h2, h2] at h1
    rw [h1]
    split_ifs with h3
    · rw [map_mul]
      have h4 := hP (n - d) d (Submodule.mul_mem_mul
        (aeval_mem_span_pow (homogeneousComponent_isHomogeneous (n - d) (a i))) hs)
      rwa [Nat.sub_add_cancel h3] at h4
    · rw [map_zero]
      exact zero_mem _
  have hJ : Ideal.span (Set.range (X : ι → MvPolynomial ι k)) ≤ J.radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := k), Ideal.span_le]
    rintro _ ⟨i, rfl⟩ v hv
    have h1 : v ∈ baseLocus R k x D := fun n f hf hP => hv f (Ideal.subset_span ⟨n, hf, hP⟩)
    rw [h h1]
    simp
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hJ
    (Submodule.fg_span (Set.finite_range _))
  refine ⟨n, Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal R)
    (Submodule.FG.pow (Submodule.fg_span (Set.finite_range x)) n)
    (IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top).ge ?_⟩
  refine (Submodule.span_pow _ _).le.trans (Submodule.span_le.2 fun a ha => ?_)
  obtain ⟨f, rfl⟩ := Set.mem_pow.1 ha
  choose i hi using fun j => (f j).2
  have h1 : aeval x (∏ j, X (i j) : MvPolynomial ι k) = ∏ j, (f j : K) := by
    simp [hi]
  rw [List.prod_ofFn, ← h1]
  refine key (hn ?_) n ?_
  · have := Ideal.prod_mem_prod (s := Finset.univ) (I := fun _ : Fin n =>
      Ideal.span (Set.range (X : ι → MvPolynomial ι k))) (x := fun j => X (i j))
      fun j _ => Ideal.subset_span ⟨i j, rfl⟩
    simpa using this
  · simpa using IsHomogeneous.prod Finset.univ (fun j => (X (i j) : MvPolynomial ι k))
      (fun _ => 1) fun j _ => isHomogeneous_X _ _

end StatementNotions.GenusOne
