/-
The universal R-matrix of the h-adic quantum group is 1 modulo h.
-/
import Canon.QuantumGroup.UhRMatrix
import Canon.Lemmas.Hadic.Completion
import Canon.Lemmas.Hadic.ExpSeries
import Canon.Lemmas.QuantumGroup.UhTensorRep

/-!
# The universal R-matrix modulo `h`

A ring homomorphism defined on a complete algebra over `k⟦X⟧` that kills the multiples of
`h = X` sends the sum of a power series `∑ cₘ xᵐ` in a multiple `x` of `h` to the image of its
constant term.  The exponential and the `q`-exponentials of multiples of `h` therefore go to
`1`, and so do the Cartan part, the root part and the product `R̃ R̊` of the universal R-matrix
of the `h`-adic quantum group: the R-matrix is `1` modulo `h`.

* `Hadic.map_tsum_smul_pow_of_map_X_smul`: the image of the sum of `∑ cₘ xᵐ`.
* `Hadic.map_exp_X_smul`, `Hadic.map_qExp_X_smul`: exponentials and `q`-exponentials of
  multiples of `h` go to `1`.
* `QuantumGroup.UhB.map_rMatrix_cartan_eq_one`, `QuantumGroup.UhB.map_rMatrix_quasi_eq_one`,
  `QuantumGroup.UhB.map_rMatrix_eq_one`: the two factors of the universal R-matrix and the
  R-matrix itself go to `1`.
-/

open PowerSeries

namespace Hadic

variable (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] {T : Type*} [Ring T]

/-- A ring homomorphism from a complete algebra that kills the multiples of `h` sends the sum
of a power series `∑ cₘ xᵐ` in a multiple `x` of `h` to the image of its constant term `c₀`. -/
theorem map_tsum_smul_pow_of_map_X_smul (f : A →+* T) (hf : ∀ z : A, f ((X : k⟦X⟧) • z) = 0)
    (c : ℕ → k⟦X⟧) {x : A} (hx : ∃ y : A, x = (X : k⟦X⟧) • y) :
    f (tsum k fun m : ℕ => c m • x ^ m) = f (c 0 • (1 : A)) := by
  classical
  obtain ⟨F, hF⟩ := hasSum_tsum_smul_pow k c hx 1
  obtain ⟨z, hz⟩ := hF (insert 0 F) (Finset.subset_insert 0 F)
  rw [pow_one] at hz
  rw [sub_eq_iff_eq_add.1 hz, map_add, hf, zero_add, map_sum, Finset.sum_eq_single 0]
  · rw [pow_zero]
  · intro m _ hm
    obtain ⟨y, rfl⟩ := hx
    have h1 : c m • ((X : k⟦X⟧) • y) ^ m =
        (X : k⟦X⟧) • (c m • ((X : k⟦X⟧) ^ (m - 1) • y ^ m)) := by
      rw [smul_pow, smul_comm (X : k⟦X⟧), smul_smul (X : k⟦X⟧), ← pow_succ',
        Nat.sub_add_cancel (Nat.pos_of_ne_zero hm)]
    rw [h1, hf]
  · intro h
    exact absurd (Finset.mem_insert_self 0 F) h

/-- A ring homomorphism from a complete algebra that kills the multiples of `h` sends the
exponential of a multiple of `h` to `1`. -/
theorem map_exp_X_smul [Algebra ℚ k] (f : A →+* T) (hf : ∀ z : A, f ((X : k⟦X⟧) • z) = 0)
    (y : A) : f (exp k ((X : k⟦X⟧) • y)) = 1 := by
  rw [exp, map_tsum_smul_pow_of_map_X_smul k f hf
    (fun m : ℕ => (C (algebraMap ℚ k (m.factorial : ℚ)⁻¹) : k⟦X⟧)) ⟨y, rfl⟩]
  simp

/-- A ring homomorphism from a complete algebra that kills the multiples of `h` sends the
`q`-exponential of a multiple of `h`, at any base, to `1`. -/
theorem map_qExp_X_smul (f : A →+* T) (hf : ∀ z : A, f ((X : k⟦X⟧) • z) = 0) (p : k⟦X⟧)
    (y : A) : f (qExp k p ((X : k⟦X⟧) • y)) = 1 := by
  classical
  obtain ⟨F, hF⟩ := hasSum_qExp k p (x := (X : k⟦X⟧) • y) ⟨y, rfl⟩ 1
  obtain ⟨z, hz⟩ := hF (insert 0 F) (Finset.subset_insert 0 F)
  rw [pow_one] at hz
  rw [sub_eq_iff_eq_add.1 hz, map_add, hf, zero_add, map_sum, Finset.sum_eq_single 0]
  · simp [qExpTerm]
  · intro m _ hm
    have h1 : qExpTerm k p ((X : k⟦X⟧) • y) m =
        (X : k⟦X⟧) • (Ring.inverse (algebraMap k⟦X⟧ A
          (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1), p ^ l)) *
            ((X : k⟦X⟧) ^ (m - 1) • y ^ m)) := by
      rw [qExpTerm, smul_pow, mul_smul_comm, mul_smul_comm, smul_smul, ← pow_succ',
        Nat.sub_add_cancel (Nat.pos_of_ne_zero hm)]
    rw [h1, hf]
  · intro h
    exact absurd (Finset.mem_insert_self 0 F) h

end Hadic

namespace QuantumGroup

namespace UhB

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I) (t : k⟦X⟧) {T : Type*} [Ring T]

/-- A ring homomorphism on the completed tensor square of `UhB k C t` that kills the multiples
of `h` sends every Cartan part `exp (s h • ∑ d_i c_ij d_j • H_i ⊗̂ H_j)` to `1`. -/
theorem map_rMatrix_cartan_eq_one
    (f : Hadic.completedTensor k (UhB k C t) (UhB k C t) →+* T)
    (hf : ∀ z, f ((X : k⟦X⟧) • z) = 0) (s : k⟦X⟧) : f (rMatrix.cartan k C t s) = 1 := by
  rw [rMatrix.cartan, mul_smul]
  exact Hadic.map_exp_X_smul k f hf _

omit [Fintype I] in
/-- A ring homomorphism on the completed tensor square of `UhB k C t` that kills the multiples
of `h` sends the root part `R̃` of the universal R-matrix along any word to `1`: each factor is
a `q`-exponential of a multiple of `p_r - p_r⁻¹`, which is a multiple of `h`. -/
theorem map_rMatrix_quasi_eq_one
    (f : Hadic.completedTensor k (UhB k C t) (UhB k C t) →+* T)
    (hf : ∀ z, f ((X : k⟦X⟧) • z) = 0) (w : List I) : f (rMatrix.quasi k C t w) = 1 := by
  rw [rMatrix.quasi, map_list_prod, List.map_ofFn]
  refine List.prod_eq_one fun a ha => ?_
  obtain ⟨r, rfl⟩ := (List.mem_ofFn' _ _).1 ha
  obtain ⟨c, hc⟩ := exists_q_pow_sub_inv_eq k (-t) (C.d (w.get r))
  rw [Function.comp_apply, hc, mul_smul]
  exact Hadic.map_qExp_X_smul k f hf _ _

/-- A ring homomorphism on the completed tensor square of `UhB k C t` that kills the multiples
of `h` sends the universal R-matrix `R = R̃ R̊` along any word to `1`. -/
theorem map_rMatrix_eq_one
    (f : Hadic.completedTensor k (UhB k C t) (UhB k C t) →+* T)
    (hf : ∀ z, f ((X : k⟦X⟧) • z) = 0) (w : List I) :
    f (rMatrix.quasi k C t w * rMatrix.cartan k C t (-t)) = 1 := by
  rw [map_mul, map_rMatrix_quasi_eq_one k C t f hf w,
    map_rMatrix_cartan_eq_one k C t f hf (-t), mul_one]

end UhB

end QuantumGroup
