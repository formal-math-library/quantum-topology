import Canon.Lemmas.NumberTheory.RootOfUnityConjugate
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Matrices with a scalar power

A square matrix `M` has finite order modulo scalars when some positive power `M ^ m` is a scalar
matrix.  This file collects what such a relation forces, in the form needed to exhibit elements
of infinite order in projective representations:

* `Matrix.pow_eq_of_isRoot_charpoly`: the eigenvalues `μ` of `M` satisfy `μ ^ m = s`.
* `Matrix.exists_multiset_trace_eq_sum_of_pow_eq_smul_one`: over `ℂ` and for `det M = 1`, the
  trace of `M` is a sum of roots of unity.
* `Matrix.norm_aeval_pow_le_of_pow_eq_smul_one`, `Matrix.pow_ne_smul_one_of_lt_norm_aeval_pow`:
  the Galois criterion: if the trace is a value `G(ζ)` of a rational polynomial at a root of
  unity, all conjugates `G(ζ ^ k)` are bounded by the size of the matrix.
* `Matrix.exists_trace_sq_eq_of_pow_eq_smul_one`, `Matrix.pow_ne_smul_one_of_two_lt_norm_aeval_pow`:
  the two-by-two case in terms of `(tr M) ^ 2 / det M`, with no condition on the determinant.
* `Matrix.submatrix_pow_of_invariant`: restriction to an invariant coordinate block commutes
  with powers.
-/

open Polynomial

namespace Matrix

section Eigenvalues

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- If a power `M ^ m` of a square matrix over a field is the scalar matrix `s`, then every root
`μ` of the characteristic polynomial of `M` satisfies `μ ^ m = s`. -/
theorem pow_eq_of_isRoot_charpoly {K : Type*} [Field K] (M : Matrix d d K) {m : ℕ} {s : K}
    (hM : M ^ m = s • (1 : Matrix d d K)) {μ : K} (hμ : M.charpoly.IsRoot μ) : μ ^ m = s := by
  have hdet : (scalar d μ - M).det = 0 := by
    rw [← eval_charpoly]
    exact hμ
  obtain ⟨v, hv, hMv⟩ := (exists_mulVec_eq_zero_iff (M := scalar d μ - M)).mpr hdet
  have h1 : M *ᵥ v = μ • v := by
    rw [sub_mulVec, sub_eq_zero] at hMv
    rw [← hMv]
    ext i
    simp [scalar_apply, mulVec, dotProduct, diagonal_apply]
  have h2 : ∀ e : ℕ, (M ^ e) *ᵥ v = μ ^ e • v := by
    intro e
    induction e with
    | zero => simp
    | succ e ih => rw [pow_succ, ← mulVec_mulVec, h1, mulVec_smul, ih, smul_smul, pow_succ']
  have h3 := h2 m
  rw [hM, smul_mulVec, one_mulVec] at h3
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    exact hv (funext fun i => not_not.mp fun hi => h ⟨i, hi⟩)
  have h4 := congrFun h3 i
  simp only [Pi.smul_apply, smul_eq_mul] at h4
  exact (mul_right_cancel₀ hi h4).symm

/-- If a power `M ^ m`, `m > 0`, of a complex square matrix `M` of determinant one is a scalar
matrix, then the trace of `M` is a sum of as many roots of unity as the size of `M`. -/
theorem exists_multiset_trace_eq_sum_of_pow_eq_smul_one (M : Matrix d d ℂ) {m : ℕ} (hm : 0 < m)
    {s : ℂ} (hM : M ^ m = s • (1 : Matrix d d ℂ)) (hdet : M.det = 1) :
    ∃ (u : Multiset ℂ) (e : ℕ), 0 < e ∧ Multiset.card u = Fintype.card d ∧
      (∀ w ∈ u, w ^ e = 1) ∧ M.trace = u.sum := by
  have hcard : Multiset.card M.charpoly.roots = Fintype.card d := by
    rw [← charpoly_natDegree_eq_dim M]
    exact IsAlgClosed.card_roots_eq_natDegree
  have hroot : ∀ w ∈ M.charpoly.roots, w ^ m = s := fun w hw =>
    pow_eq_of_isRoot_charpoly M hM (isRoot_of_mem_roots hw)
  have hs : s ^ Fintype.card d = 1 := by
    have h1 : (M.charpoly.roots.map (· ^ m)).prod = 1 := by
      rw [Multiset.prod_map_pow, Multiset.map_id', ← det_eq_prod_roots_charpoly, hdet, one_pow]
    rw [Multiset.map_congr rfl hroot, Multiset.map_const', Multiset.prod_replicate, hcard] at h1
    exact h1
  rcases Nat.eq_zero_or_pos (Fintype.card d) with h0 | h0
  · refine ⟨M.charpoly.roots, 1, one_pos, hcard, ?_, trace_eq_sum_roots_charpoly M⟩
    intro w hw
    rw [h0, Multiset.card_eq_zero] at hcard
    simp [hcard] at hw
  · refine ⟨M.charpoly.roots, m * Fintype.card d, Nat.mul_pos hm h0, hcard, ?_,
      trace_eq_sum_roots_charpoly M⟩
    intro w hw
    rw [pow_mul, hroot w hw, hs]

/-- Galois criterion for finite order modulo scalars.  Let `M` be a complex square matrix of
size `d` and determinant one whose trace is the value `G(ζ)` of a rational polynomial at a
primitive `n`-th root of unity.  If a positive power of `M` is a scalar matrix, then every
conjugate `G(ζ ^ k)`, `k` coprime to `n`, has absolute value at most `d`. -/
theorem norm_aeval_pow_le_of_pow_eq_smul_one (M : Matrix d d ℂ) {m : ℕ} (hm : 0 < m) {s : ℂ}
    (hM : M ^ m = s • (1 : Matrix d d ℂ)) (hdet : M.det = 1) {ζ : ℂ} {n : ℕ}
    (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) (G : ℚ[X]) (hG : M.trace = aeval ζ G) {k : ℕ}
    (hk : k.Coprime n) : ‖aeval (ζ ^ k) G‖ ≤ Fintype.card d := by
  obtain ⟨u, e, he, hcard, hu, htr⟩ :=
    exists_multiset_trace_eq_sum_of_pow_eq_smul_one M hm hM hdet
  have := hζ.norm_aeval_pow_le_card hn he hk u G hu (hG ▸ htr)
  rwa [hcard] at this

/-- Galois criterion for infinite order modulo scalars: if some conjugate `G(ζ ^ k)` of the
trace `G(ζ)` of a complex matrix `M` of determinant one has absolute value larger than the size
of `M`, then no positive power of `M` is a scalar matrix. -/
theorem pow_ne_smul_one_of_lt_norm_aeval_pow (M : Matrix d d ℂ) (hdet : M.det = 1) {ζ : ℂ}
    {n : ℕ} (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) (G : ℚ[X]) (hG : M.trace = aeval ζ G) {k : ℕ}
    (hk : k.Coprime n) (hlt : (Fintype.card d : ℝ) < ‖aeval (ζ ^ k) G‖) {m : ℕ} (hm : 0 < m)
    (s : ℂ) : M ^ m ≠ s • (1 : Matrix d d ℂ) := fun hM =>
  absurd (norm_aeval_pow_le_of_pow_eq_smul_one M hm hM hdet hζ hn G hG hk) (not_le.mpr hlt)

/-- If a positive power `M ^ m` of an invertible complex two-by-two matrix is a scalar matrix,
then `(tr M) ^ 2 = det M * (2 + w + w⁻¹)` for an `m`-th root of unity `w` (the ratio of the
eigenvalues). -/
theorem exists_trace_sq_eq_of_pow_eq_smul_one (M : Matrix (Fin 2) (Fin 2) ℂ) {m : ℕ}
    {s : ℂ} (hM : M ^ m = s • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (hdet : M.det ≠ 0) :
    ∃ w : ℂ, w ^ m = 1 ∧ M.trace ^ 2 = M.det * (2 + w + w⁻¹) := by
  have hcard : Multiset.card M.charpoly.roots = 2 := by
    rw [IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim, Fintype.card_fin]
  obtain ⟨x, y, hxy⟩ := Multiset.card_eq_two.mp hcard
  have hx : x ^ m = s := pow_eq_of_isRoot_charpoly M hM
    (isRoot_of_mem_roots (by rw [hxy]; simp))
  have hy : y ^ m = s := pow_eq_of_isRoot_charpoly M hM
    (isRoot_of_mem_roots (by rw [hxy]; simp))
  have htr : M.trace = x + y := by
    rw [trace_eq_sum_roots_charpoly, hxy]
    simp
  have hd : M.det = x * y := by
    rw [det_eq_prod_roots_charpoly, hxy]
    simp
  have hx0 : x ≠ 0 := fun h => hdet (by rw [hd, h, zero_mul])
  have hy0 : y ≠ 0 := fun h => hdet (by rw [hd, h, mul_zero])
  refine ⟨x / y, ?_, ?_⟩
  · rw [div_pow, hx, hy, div_self]
    rw [← hy]
    exact pow_ne_zero m hy0
  · rw [htr, hd]
    field_simp
    ring

/-- Galois criterion for two-by-two matrices.  Let `M` be an invertible complex two-by-two
matrix with `(tr M) ^ 2 = det M * (2 + G(ζ))` for a rational polynomial `G` and a primitive
`n`-th root of unity `ζ`.  If some conjugate `G(ζ ^ k)`, `k` coprime to `n`, has absolute value
larger than `2`, then no positive power of `M` is a scalar matrix. -/
theorem pow_ne_smul_one_of_two_lt_norm_aeval_pow (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hdet : M.det ≠ 0) {ζ : ℂ} {n : ℕ} (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) (G : ℚ[X])
    (hG : M.trace ^ 2 = M.det * (2 + aeval ζ G)) {k : ℕ} (hk : k.Coprime n)
    (hlt : 2 < ‖aeval (ζ ^ k) G‖) {m : ℕ} (hm : 0 < m) (s : ℂ) :
    M ^ m ≠ s • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro hM
  obtain ⟨w, hw, htr⟩ := exists_trace_sq_eq_of_pow_eq_smul_one M hM hdet
  have hGw : aeval ζ G = ({w, w⁻¹} : Multiset ℂ).sum := by
    have h := mul_left_cancel₀ hdet (hG.symm.trans htr)
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
    linear_combination h
  have hu : ∀ z ∈ ({w, w⁻¹} : Multiset ℂ), z ^ m = 1 := by
    intro z hz
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hw
    · rw [inv_pow, hw, inv_one]
  have := hζ.norm_aeval_pow_le_card hn hm hk _ G hu hGw
  simp only [Multiset.insert_eq_cons, Multiset.card_cons, Multiset.card_singleton] at this
  norm_num at this
  linarith

end Eigenvalues

section Block

variable {ι κ R : Type*} [Fintype ι] [Fintype κ] [CommRing R]

/-- If the columns of `N` indexed by the range of an injection `f` vanish outside that range
(the coordinate subspace of `f` is invariant under `N`), then restriction to the block of `f`
is multiplicative at `N`. -/
theorem submatrix_mul_of_invariant (M N : Matrix ι ι R) {f : κ → ι} (hf : Function.Injective f)
    (hN : ∀ i, i ∉ Set.range f → ∀ c, N i (f c) = 0) :
    (M * N).submatrix f f = M.submatrix f f * N.submatrix f f := by
  ext a b
  simp only [submatrix_apply, mul_apply]
  symm
  refine Fintype.sum_of_injective f hf _ _ (fun i hi => ?_) (fun c => rfl)
  rw [hN i hi b, mul_zero]

/-- Restriction to an invariant coordinate block commutes with powers. -/
theorem submatrix_pow_of_invariant [DecidableEq ι] [DecidableEq κ] (M : Matrix ι ι R)
    {f : κ → ι} (hf : Function.Injective f) (hM : ∀ i, i ∉ Set.range f → ∀ c, M i (f c) = 0)
    (n : ℕ) : (M ^ n).submatrix f f = M.submatrix f f ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, submatrix_one _ hf]
  | succ n ih => rw [pow_succ, pow_succ, submatrix_mul_of_invariant _ _ hf hM, ih]

end Block

end Matrix
