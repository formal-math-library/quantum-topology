/-
Weight spaces of representations of the restricted quantum group over a commutative ring are
independent.
-/
import Canon.Lemmas.Tilting.RankOneWeights
import Canon.Lemmas.QuantumGroup.RestrictedRMatrix

/-!
# Independence of the weight spaces over a commutative ring

Let `ρ` be a representation of the restricted quantum group at a unit `ζ` of a commutative ring
`B`.  Different integer weights are separated by the scalars by which the `K_i` and the binomial
elements `[K_i; 0 choose t]` act, over every commutative ring and at every unit, roots of unity
included.  Hence:

* `QuantumGroup.eq_zero_of_zpow_smul_eq_of_qBinomialInt_smul_eq`: a vector of a module that the
  eigenvalues of two different integer weights multiply in the same way is zero;
* `QuantumGroup.RestrictedUq.weightSpace_iSupIndep`: the weight spaces are independent;
* `QuantumGroup.RestrictedUq.IsTypeOne.weightSpace_isCompl`: in a representation of type 1
  every weight space is complementary to the sum of the others, so that the weight projections
  `weightProj` are the projections of the weight decomposition
  (`IsTypeOne.weightProj_apply_of_mem`, `IsTypeOne.weightProj_apply_of_mem_of_ne`).

Over a field these are `QuantumGroup.RestrictedUq.iSupIndep_weightSpace` and
`QuantumGroup.RestrictedUq.IsTypeOne.isCompl_weightSpace`.
-/

namespace QuantumGroup

/-- Two different integer weights `a` and `b` are separated by the eigenvalues of `K` and of
the binomial elements on every module: a vector `m` with `v ^ a • m = v ^ b • m` and
`[a choose t] • m = [b choose t] • m` for all `t` is zero. -/
theorem eq_zero_of_zpow_smul_eq_of_qBinomialInt_smul_eq {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (v : Rˣ) {a b : ℤ} (hab : a ≠ b) (m : M)
    (hK : ((v ^ a : Rˣ) : R) • m = ((v ^ b : Rˣ) : R) • m)
    (h : ∀ t, qBinomialInt v a t • m = qBinomialInt v b t • m) : m = 0 := by
  have h1 : (1 : R ⧸ Ideal.torsionOf R M m) = 0 := by
    refine eq_zero_of_zpow_mul_eq_of_qBinomialInt_mul_eq
      (Units.map (Ideal.Quotient.mk (Ideal.torsionOf R M m) : R →* R ⧸ Ideal.torsionOf R M m) v)
      hab 1 ?_ fun t => ?_
    · rw [mul_one, mul_one, ← map_val_zpow, ← map_val_zpow, Ideal.Quotient.eq,
        Ideal.mem_torsionOf_iff, sub_smul, hK, sub_self]
    · rw [mul_one, mul_one, ← map_qBinomialInt, ← map_qBinomialInt, Ideal.Quotient.eq,
        Ideal.mem_torsionOf_iff, sub_smul, h t, sub_self]
  have h2 : (1 : R) ∈ Ideal.torsionOf R M m := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_one]
    exact h1
  rw [Ideal.mem_torsionOf_iff, one_smul] at h2
  exact h2

/-- Let `T j` be a family of operators on a module and let `w y` be joint eigenvectors,
`T j (w y) = χ y j • w y`, such that only the zero vector is multiplied in the same way by the
systems of eigenvalues `χ y` and `χ y'` of two different indices.  If a finite sum of the `w y`
vanishes, then each term vanishes. -/
theorem eq_zero_of_sum_eq_zero_of_separated {B V ι J : Type*} [CommRing B] [AddCommGroup V]
    [Module B V] [DecidableEq ι] (T : J → Module.End B V) (χ : ι → J → B)
    (hsep : ∀ y y', y ≠ y' → ∀ m : V, (∀ j, χ y j • m = χ y' j • m) → m = 0) (S : Finset ι) :
    ∀ w : ι → V, (∀ y ∈ S, ∀ j, T j (w y) = χ y j • w y) → ∑ y ∈ S, w y = 0 →
      ∀ y ∈ S, w y = 0 := by
  induction S using Finset.strongInduction with
  | H S ih =>
    intro w hw hsum y₀ hy₀
    by_cases h : ∃ y₁ ∈ S, y₁ ≠ y₀
    · obtain ⟨y₁, hy₁, hne⟩ := h
      refine hsep y₀ y₁ hne.symm (w y₀) fun j => ?_
      have key := ih (S.erase y₁) (Finset.erase_ssubset hy₁)
        (fun y => (χ y j - χ y₁ j) • w y) ?_ ?_ y₀ (Finset.mem_erase.2 ⟨hne.symm, hy₀⟩)
      · rw [sub_smul] at key
        exact sub_eq_zero.1 key
      · intro y hy j'
        rw [map_smul, hw y (Finset.mem_of_mem_erase hy) j', smul_comm]
      · have h1 : ∑ y ∈ S.erase y₁, (χ y j - χ y₁ j) • w y =
            T j (∑ y ∈ S, w y) - χ y₁ j • ∑ y ∈ S, w y := by
          rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib,
            ← Finset.sum_erase_add _ _ hy₁, hw y₁ hy₁ j, sub_self, add_zero]
          exact Finset.sum_congr rfl fun y hy => by
            rw [hw y (Finset.mem_of_mem_erase hy) j, sub_smul]
        rw [h1, hsum, map_zero, smul_zero, sub_zero]
    · push Not at h
      have hS : S = {y₀} := Finset.eq_singleton_iff_unique_mem.2 ⟨hy₀, h⟩
      rw [hS, Finset.sum_singleton] at hsum
      exact hsum

namespace RestrictedUq

variable {I : Type*} {C : CartanDatum I} {B : Type*} [CommRing B] {ζ : Bˣ}
  {V : Type*} [AddCommGroup V] [Module B V]
  (ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V)

/-- If a finite sum of vectors of pairwise different weights vanishes, then each of them
vanishes, over every commutative ring. -/
theorem eq_zero_of_sum_eq_zero_of_mem_weightSpace (S : Finset (I → ℤ)) (w : (I → ℤ) → V)
    (hw : ∀ y ∈ S, w y ∈ weightSpace ρ y) (hsum : ∑ y ∈ S, w y = 0) : ∀ y ∈ S, w y = 0 := by
  classical
  refine eq_zero_of_sum_eq_zero_of_separated
    (Sum.elim
      (fun i => ρ (K (RootDatum.rootLattice C) B ζ ((RootDatum.rootLattice C).root i)))
      (fun p : I × ℕ => ρ (kBinomial (RootDatum.rootLattice C) B ζ p.1 0 p.2)))
    (fun y => Sum.elim (fun i => (((ζ ^ C.d i) ^ y i : Bˣ) : B))
      (fun p : I × ℕ => qBinomialInt (ζ ^ C.d p.1) (y p.1) p.2))
    ?_ S w ?_ hsum
  · intro y y' hyy' m hm
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hyy'
    exact eq_zero_of_zpow_smul_eq_of_qBinomialInt_smul_eq (ζ ^ C.d i) hi m (hm (Sum.inl i))
      fun t => hm (Sum.inr (i, t))
  · rintro y hy (i | ⟨i, t⟩)
    · exact (hw y hy i).1
    · exact (hw y hy i).2 t

/-- Over every commutative ring the weight spaces of a representation of the restricted quantum
group are independent. -/
theorem weightSpace_iSupIndep : iSupIndep (weightSpace ρ) := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro S v hv hsum y hy
  exact eq_zero_of_sum_eq_zero_of_mem_weightSpace ρ S v hv hsum y hy

variable {ρ}

/-- For a representation of type 1 over a commutative ring every weight space is complementary
to the sum of the weight spaces of the other weights. -/
theorem IsTypeOne.weightSpace_isCompl (h : IsTypeOne ρ) (x : I → ℤ) :
    IsCompl (weightSpace ρ x) (⨆ y : {y : I → ℤ // y ≠ x}, weightSpace ρ y) := by
  refine ⟨?_, ?_⟩
  · have hi := weightSpace_iSupIndep ρ x
    rwa [iSup_subtype'] at hi
  · rw [codisjoint_iff]
    refine top_unique ?_
    rw [← h]
    refine iSup_le fun y => ?_
    by_cases hy : y = x
    · rw [hy]
      exact le_sup_left
    · exact le_sup_of_le_right (le_iSup (fun z : {z : I → ℤ // z ≠ x} => weightSpace ρ z) ⟨y, hy⟩)

/-- In a representation of type 1 the weight projection of weight `x` fixes the vectors of
weight `x`. -/
theorem IsTypeOne.weightProj_apply_of_mem (h : IsTypeOne ρ) {x : I → ℤ} {v : V}
    (hv : v ∈ weightSpace ρ x) : weightProj ρ x v = v :=
  RestrictedUq.weightProj_apply_of_mem ρ (h.weightSpace_isCompl x) hv

/-- In a representation of type 1 the weight projection of weight `y` sends a vector of weight
`x` to itself when `x = y` and to `0` otherwise. -/
theorem IsTypeOne.weightProj_apply_eq_ite [DecidableEq (I → ℤ)] (h : IsTypeOne ρ) {x : I → ℤ}
    {v : V} (hv : v ∈ weightSpace ρ x) (y : I → ℤ) :
    weightProj ρ y v = if x = y then v else 0 := by
  split_ifs with hxy
  · subst hxy
    exact h.weightProj_apply_of_mem hv
  · exact weightProj_apply_of_mem_of_ne ρ hxy hv

end RestrictedUq

end QuantumGroup
