import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.Fischer
import Mathlib.LinearAlgebra.Charpoly.Basic

/-!
# The Casimir operator on polynomials in the entries of a matrix and its inverse

The Lie algebra `gl_n` acts on these polynomials by multiplication of the matrix from the right.
The elementary matrices `(i, j)` and `(j, i)` act by adjoint operators for the Fischer form.  So the
Casimir operator `∑ E i j ∘ E j i` is symmetric and positive, and kills only what `gl_n` kills.

## Main results

* `SatakeTheory.CoarseFunctor.Fibres.casimir`: the Casimir operator.
* `SatakeTheory.CoarseFunctor.Fibres.exists_polynomial_casimir`: its generalised inverse.
-/

namespace SatakeTheory.CoarseFunctor.Fibres

section Semisimple

open Polynomial

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {T : Module.End F V}

theorem apply_eq_zero_of_pow_apply_eq_zero (hT : ∀ v, T (T v) = 0 → T v = 0) :
    ∀ (e : ℕ) {v : V}, (T ^ e) v = 0 → T v = 0
  | 0, v, h => by rw [show v = 0 from h, map_zero]
  | 1, v, h => by rwa [pow_one] at h
  | e + 2, v, h => apply_eq_zero_of_pow_apply_eq_zero hT (e + 1) (by
      rw [pow_succ', Module.End.mul_apply] at h ⊢
      rw [pow_succ', Module.End.mul_apply] at h
      exact hT _ h)

/-- If the square of an operator kills nothing more than the operator does, then on a
finite-dimensional stable subspace the operator has a generalised inverse which is a polynomial in
it. -/
theorem exists_polynomial_generalisedInverse (hT : ∀ v, T (T v) = 0 → T v = 0) (W : Submodule F V)
    [FiniteDimensional F W] (hW : ∀ v ∈ W, T v ∈ W) :
    ∃ q : F[X], ∀ v ∈ W, T v = T (T (aeval T q v)) := by
  let S : Module.End F W := T.restrict hW
  have hS (p : F[X]) (v : W) : ((aeval S p v : W) : V) = aeval T p (v : V) := by
    induction p using Polynomial.induction_on generalizing v with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | monomial n a h =>
      rw [pow_succ', mul_left_comm, map_mul (aeval S), map_mul (aeval T), aeval_X, aeval_X,
        Module.End.mul_apply, Module.End.mul_apply, ← h]
      rfl
  obtain ⟨s, hs, hs'⟩ := S.charpoly.exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    S.charpoly_monic.ne_zero 0
  set e := S.charpoly.rootMultiplicity 0
  rw [C_0, sub_zero] at hs hs'
  rw [X_dvd_iff] at hs'
  refine ⟨-(C (s.coeff 0)⁻¹ * s.divX), fun v hv => ?_⟩
  have h₁ : T (aeval T s v) = 0 := apply_eq_zero_of_pow_apply_eq_zero hT e (by
    have h := hS S.charpoly ⟨v, hv⟩
    rw [S.aeval_self_charpoly, hs, map_mul, map_pow, aeval_X, Module.End.mul_apply] at h
    exact h.symm)
  rw [← s.divX_mul_X_add, mul_comm s.divX] at h₁
  simp only [map_add, map_mul, aeval_X, aeval_C, LinearMap.add_apply, Module.End.mul_apply,
    Module.algebraMap_end_apply, map_smul] at h₁
  simp only [map_neg, map_mul, aeval_C, LinearMap.neg_apply, Module.End.mul_apply,
    Module.algebraMap_end_apply, map_smul]
  rw [eq_neg_iff_add_eq_zero, ← smul_right_injective _ hs' |>.eq_iff]
  simpa [smul_smul, hs', add_comm] using h₁

end Semisimple

variable {n : Type*} [Fintype n]

/-- The Casimir operator of operators `E i j`. -/
def casimir {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (E : n → n → Module.End R V) : Module.End R V :=
  ∑ i, ∑ j, E i j * E j i

theorem casimir_apply {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (E : n → n → Module.End R V) (v : V) : casimir E v = ∑ i, ∑ j, E i j (E j i v) := by
  simp [casimir, LinearMap.sum_apply]

section Polynomials

open MvPolynomial

/-- The polynomials in the entries of a matrix (left) and of its inverse (right). -/
abbrev EntryPolynomial (n : Type*) : Type _ := MvPolynomial ((n × n) ⊕ (n × n)) ℚ

/-- The derivation that multiplies the matrix from the right with the elementary matrix
`E i j`. -/
noncomputable def entryField (i j : n) : Derivation ℚ (EntryPolynomial n) (EntryPolynomial n) :=
  ∑ k, ((X (.inl (k, i)) : EntryPolynomial n) • pderiv (.inl (k, j)) -
    (X (.inr (j, k)) : EntryPolynomial n) • pderiv (.inr (i, k)))

theorem entryField_apply (i j : n) (p : EntryPolynomial n) :
    entryField i j p = ∑ k, (X (.inl (k, i)) * pderiv (.inl (k, j)) p -
      X (.inr (j, k)) * pderiv (.inr (i, k)) p) := by
  rw [entryField, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  rfl

theorem fischer_entryField (i j : n) (p q : EntryPolynomial n) :
    fischer (entryField i j p) q = fischer p (entryField j i q) := by
  have h (s t : (n × n) ⊕ (n × n)) :
      fischer (X s * pderiv t p) q = fischer p (X t * pderiv s q) := by
    rw [fischer_X_mul, fischer_comm, ← fischer_X_mul, fischer_comm]
  simp only [entryField_apply, map_sum, map_sub, LinearMap.sum_apply, LinearMap.sub_apply, h]

theorem fischer_casimir (p q : EntryPolynomial n) :
    fischer (casimir (fun i j => (entryField i j).toLinearMap) p) q =
      ∑ i, ∑ j, fischer (entryField j i p) (entryField j i q) := by
  simp only [casimir_apply, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => fischer_entryField _ _ _ _

theorem casimir_apply_eq_zero {p : EntryPolynomial n}
    (h : casimir (fun i j => (entryField i j).toLinearMap)
      (casimir (fun i j => (entryField i j).toLinearMap) p) = 0) :
    casimir (fun i j => (entryField i j).toLinearMap) p = 0 := by
  refine eq_zero_of_fischer_self_eq_zero ?_
  rw [fischer_casimir]
  refine Eq.trans ?_ ((fischer_casimir _ p).symm.trans (by rw [h, map_zero, LinearMap.zero_apply]))
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => fischer_comm _ _

theorem entryField_eq_zero {p : EntryPolynomial n}
    (h : casimir (fun i j => (entryField i j).toLinearMap) p = 0) (i j : n) :
    entryField i j p = 0 := by
  have h₁ := fischer_casimir p p
  rw [h, map_zero, LinearMap.zero_apply, eq_comm, Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => fischer_self_nonneg _] at h₁
  have h₂ := h₁ j (Finset.mem_univ j)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => fischer_self_nonneg _] at h₂
  exact eq_zero_of_fischer_self_eq_zero (h₂ i (Finset.mem_univ i))

theorem X_mul_pderiv_mem {σ : Type*} {N : ℕ} {p : MvPolynomial σ ℚ}
    (hp : p ∈ restrictTotalDegree σ ℚ N) (s t : σ) :
    X s * pderiv t p ∈ restrictTotalDegree σ ℚ N := by
  classical
  rw [restrictTotalDegree, mem_restrictSupport_iff] at hp ⊢
  intro m hm
  rw [Finset.mem_coe, mem_support_iff, coeff_X_mul'] at hm
  split_ifs at hm with h
  swap
  · exact absurd rfl hm
  have hm' : m = (m - Finsupp.single s 1) + Finsupp.single s 1 :=
    (tsub_add_cancel_of_le (Finsupp.single_le_iff.2
      (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 h)))).symm
  rw [coeff_pderiv] at hm
  have h₁ : (m - Finsupp.single s 1 + Finsupp.single t 1).sum (fun _ e => e) ≤ N :=
    hp (Finset.mem_coe.2 (mem_support_iff.2 (left_ne_zero_of_mul hm)))
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at h₁
  change m.sum (fun _ e => e) ≤ N
  rwa [hm', Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

theorem casimir_mem {N : ℕ} {p : EntryPolynomial n}
    (hp : p ∈ restrictTotalDegree ((n × n) ⊕ (n × n)) ℚ N) :
    casimir (fun i j => (entryField i j).toLinearMap) p ∈ restrictTotalDegree _ ℚ N := by
  have h (i j : n) {p : EntryPolynomial n} (hp : p ∈ restrictTotalDegree _ ℚ N) :
      entryField i j p ∈ restrictTotalDegree _ ℚ N := by
    rw [entryField_apply]
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.sub_mem _ (X_mul_pderiv_mem hp _ _) (X_mul_pderiv_mem hp _ _)
  rw [casimir_apply]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => h _ _ (h _ _ hp)

/-- On the polynomials of bounded degree, the Casimir operator has a generalised inverse which is a
polynomial in it. -/
theorem exists_polynomial_casimir (N : ℕ) : ∃ q : Polynomial ℚ, ∀ p : EntryPolynomial n,
    p ∈ restrictTotalDegree _ ℚ N → ∀ i j, entryField i j (p -
      casimir (fun i j => (entryField i j).toLinearMap)
        (Polynomial.aeval (casimir fun i j => (entryField i j).toLinearMap) q p)) = 0 := by
  obtain ⟨q, hq⟩ := exists_polynomial_generalisedInverse
    (fun p : EntryPolynomial n => casimir_apply_eq_zero (p := p)) (restrictTotalDegree _ ℚ N)
    fun _ => casimir_mem
  exact ⟨q, fun p hp => entryField_eq_zero (by rw [map_sub, ← hq p hp, sub_self])⟩

end Polynomials

end SatakeTheory.CoarseFunctor.Fibres
