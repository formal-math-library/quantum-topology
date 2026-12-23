/-
Multiples of the weights of the Cartan datum among the weights of a group at a root of unity.
-/
import Canon.ChainFactorization.RootOfUnityAssumption
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Multiples of the fundamental weights

Let a reductive group and a root of unity `q` satisfy the standing assumption. There is a number `N`
prime to the order of `q` such that `N` times any family of integers is the family of the values of
the simple coroots on a weight of the group
(`StatementNotions.CommutingPairs.exists_coroot_eq_mul`): on a general linear factor `N = 1`, and on a
simple factor `N` is the Cartan determinant.
-/

open QuantumGroup ChainFactorization

namespace StatementNotions.CommutingPairs

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- On a general linear factor the simple coroots take any given values. -/
theorem exists_coroot_eq_of_isGLFactor {P : Submodule ℤ Λ} {S : Set I} (h : IsGLFactor G P S)
    (μ : I → ℤ) : ∃ x ∈ P, ∀ i ∈ S, G.coroot i x = μ i := by
  obtain ⟨n, ε, e, he⟩ := h
  refine ⟨∑ a : Fin n, (∑ p : Fin (n - 1), if (a : ℕ) ≤ p then μ (e p) else 0) • (ε a : Λ),
    sum_mem fun a _ => P.smul_mem _ (ε a).2, fun i hi => ?_⟩
  obtain ⟨p, hp⟩ := e.surjective ⟨i, hi⟩
  obtain rfl : (e p : I) = i := congrArg Subtype.val hp
  simp only [map_sum, map_zsmul, (he p).2, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single p (fun p' _ hp' => ?_)
    fun h => absurd (Finset.mem_univ p) h]
  · simp
  · have hne : (p' : ℕ) ≠ p := fun h => hp' (Fin.ext h)
    by_cases h1 : (p : ℕ) ≤ p'
    · rw [if_pos h1, if_pos (by omega), sub_self]
    · rw [if_neg h1, if_neg (by omega), sub_self]

/-- On a simple factor the simple coroots take any given values that are divisible by the Cartan
determinant. -/
theorem exists_coroot_eq_mul_of_isSimpleFactor {ℓ : ℕ} (hℓ : ℓ ≠ 1) {P : Submodule ℤ Λ} {S : Set I}
    (hroot : ∀ i ∈ S, G.root i ∈ P) (h : IsSimpleFactor G ℓ P S) :
    ∃ N : ℕ, 0 < N ∧ N.Coprime ℓ ∧ ∀ μ : I → ℤ, ∃ x ∈ P, ∀ i ∈ S, G.coroot i x = N * μ i := by
  classical
  obtain ⟨-, -, -, hdet⟩ := h
  obtain ⟨T, rfl⟩ : ∃ T : Finset I, ↑T = S := ⟨S.toFinset, Set.coe_toFinset S⟩
  set A : Matrix T T ℤ := G.cartan.cartan.submatrix (↑) (↑) with hA
  have hN : ℓ.Coprime A.det.natAbs := hdet T rfl
  refine ⟨A.det.natAbs, Nat.pos_of_ne_zero fun h0 => hℓ ?_, hN.symm, fun μ => ?_⟩
  · rwa [h0, Nat.coprime_zero_right] at hN
  · refine ⟨A.det.sign • ∑ j : T, A.adjugate.mulVec (fun i => μ i) j • G.root j,
      P.smul_mem _ (sum_mem fun j _ => P.smul_mem _ (hroot j j.2)), fun i hi => ?_⟩
    have h := congrFun (show A.mulVec (A.adjugate.mulVec fun i => μ i) = A.det • fun i : T => μ i by
      rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]) ⟨i, hi⟩
    rw [map_zsmul, map_sum, ← Int.sign_mul_self_eq_natAbs, smul_eq_mul, mul_assoc]
    congr 1
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h
    rw [map_zsmul, G.coroot_root, smul_eq_mul, mul_comm]
    rfl

/-- Multiples of the fundamental weights, by a number prime to the order of `q`, lie in the weight
lattice. -/
theorem exists_coroot_eq_mul (hGq : SatisfiesRootOfUnityAssumption G q) :
    ∃ N : ℕ, 0 < N ∧ N.Coprime (orderOf q) ∧ ∀ μ : I → ℤ, ∃ x, ∀ i, G.coroot i x = N * μ i := by
  obtain ⟨m, c, P, -, hr, hc, hf⟩ := hGq.isAllowedProduct
  have h : ∀ t, ∃ N : ℕ, 0 < N ∧ N.Coprime (orderOf q) ∧
      ∀ μ : I → ℤ, ∃ x ∈ P t, ∀ i, c i = t → G.coroot i x = N * μ i := fun t =>
    (hf t).elim
      (fun h => ⟨1, one_pos, Nat.coprime_one_left _, fun μ => by
        simpa using exists_coroot_eq_of_isGLFactor h μ⟩)
      (exists_coroot_eq_mul_of_isSimpleFactor hGq.isFrobeniusOrder.one_lt.ne' fun i hi => hi ▸ hr i)
  choose N hN hℓ hx using h
  refine ⟨∏ t, N t, Finset.prod_pos fun t _ => hN t, Nat.Coprime.prod_left fun t _ => hℓ t,
    fun μ => ?_⟩
  choose M hM using fun t => Finset.dvd_prod_of_mem N (Finset.mem_univ t)
  choose x hxP hx using fun t => hx t ((M t : ℤ) • μ)
  refine ⟨∑ t, x t, fun i => ?_⟩
  rw [map_sum, Finset.sum_eq_single (c i) (fun t _ ht => hc i t ht _ (hxP t))
    fun h => absurd (Finset.mem_univ _) h, hx _ _ rfl, hM (c i)]
  push_cast
  rw [Pi.smul_apply, smul_eq_mul, mul_assoc]

end StatementNotions.CommutingPairs
