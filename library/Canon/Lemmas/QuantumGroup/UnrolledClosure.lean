/-
Tensor products, duals and the trivial module of weight modules of the unrolled quantum group
are weight modules: the operator identities behind the closure.
-/
import Canon.Hopf.FDRep.Dual
import Canon.Lemmas.QuantumGroup.Unrolled
import Canon.Lemmas.QuantumGroup.QBinomialTheorem
import Canon.Lemmas.QuantumGroup.Eigenbasis
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Closure of the weight modules of `U_q^H sl(2)` under tensor products and duals

For representations `ρ`, `σ` of the unrolled quantum group this file proves the facts that make
the tensor product, the dual and the trivial representation again weight modules at
`q = exp (π i / r)`:

* `H` acts diagonalisably (bases of eigenvectors are carried along);
* `K` acts as `q ^ H`;
* `E ^ r` and `F ^ r` act as zero, by the quantum binomial theorem, because the Gaussian
  binomial coefficients `[r choose s]` vanish at `q` for `0 < s < r`.

The conclusions, `isWeightModule_trivial`, `isWeightModule_tensor` and `isWeightModule_dual`,
are drawn in `Canon/QuantumGroup/UnrolledWeight.lean`, where the weight modules are defined.
-/

open Hopf TensorProduct

namespace QuantumGroup

namespace UnrolledSl2

section Generators

variable {k : Type*} [Field k] {q : kˣ} {V W : Type*} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
  (ρ : UnrolledSl2 k q →ₐ[k] Module.End k V) (σ : UnrolledSl2 k q →ₐ[k] Module.End k W)

/-- The antipode of `E ^ n` is `(-(E K⁻¹)) ^ n`. -/
theorem antipode_E_pow (n : ℕ) :
    HopfAlgebra.antipode k ((E : UnrolledSl2 k q) ^ n) = (-(E * Kinv)) ^ n := by
  rw [antipode_apply, map_pow, antipodeAlgHom_E, ← MulOpposite.op_pow, MulOpposite.unop_op]

/-- The antipode of `F ^ n` is `(-(K F)) ^ n`. -/
theorem antipode_F_pow (n : ℕ) :
    HopfAlgebra.antipode k ((F : UnrolledSl2 k q) ^ n) = (-(K * F)) ^ n := by
  rw [antipode_apply, map_pow, antipodeAlgHom_F, ← MulOpposite.op_pow, MulOpposite.unop_op]

/-- `(E K⁻¹) ^ n` is a scalar multiple of `E ^ n K⁻ⁿ`. -/
theorem E_mul_Kinv_pow (n : ℕ) : ((E * Kinv : UnrolledSl2 k q)) ^ n =
    (((q⁻¹ : kˣ) : k) ^ (n * (n - 1))) • (E ^ n * Kinv ^ n) := by
  refine mul_pow_of_qcomm q⁻¹ ?_ n
  rw [E_mul_Kinv, smul_smul, ← mul_pow, Units.inv_mul, one_pow, one_smul]

/-- `(K F) ^ n` is a scalar multiple of `K ^ n F ^ n`. -/
theorem K_mul_F_pow (n : ℕ) : ((K * F : UnrolledSl2 k q)) ^ n =
    ((q : k) ^ (n * (n - 1))) • (K ^ n * F ^ n) := by
  refine mul_pow_of_qcomm q ?_ n
  rw [K_mul_F, smul_smul, ← mul_pow, mul_inv_cancel₀ q.ne_zero, one_pow, one_smul]

/-- If `E ^ n` acts as zero, so does its antipode. -/
theorem map_antipode_E_pow_eq_zero {n : ℕ} (h : ρ E ^ n = 0) :
    ρ (HopfAlgebra.antipode k ((E : UnrolledSl2 k q) ^ n)) = 0 := by
  rw [antipode_E_pow, neg_pow, E_mul_Kinv_pow, map_mul, map_smul, map_mul, map_pow ρ E, h,
    zero_mul, smul_zero, mul_zero]

/-- If `F ^ n` acts as zero, so does its antipode. -/
theorem map_antipode_F_pow_eq_zero {n : ℕ} (h : ρ F ^ n = 0) :
    ρ (HopfAlgebra.antipode k ((F : UnrolledSl2 k q) ^ n)) = 0 := by
  rw [antipode_F_pow, neg_pow, K_mul_F_pow, map_mul, map_smul, map_mul, map_pow ρ F, h,
    mul_zero, smul_zero, mul_zero]

end Generators

section RootOfUnity

/-- For `r ≠ 0`, `q ^ (2 n) = 1` exactly when `r` divides `n`. -/
theorem rootQ_zpow_two_mul_eq_one_iff {r : ℕ} (hr : r ≠ 0) (n : ℤ) :
    rootQ r ^ (2 * n) = 1 ↔ (r : ℤ) ∣ n := by
  have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [← Units.val_inj, val_rootQ_zpow, CGP.qPow_eq_exp, Units.val_one, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have h2 : (n : ℂ) = (r : ℂ) * m := by
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      push_cast at hm
      field_simp at hm
      exact hm
    exact_mod_cast h2
  · rintro ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    push_cast
    field_simp

/-- For `r ≥ 2`, `q - q⁻¹` is not zero. -/
theorem rootQ_sub_inv_ne_zero {r : ℕ} (hr : 2 ≤ r) :
    ((rootQ r : ℂˣ) : ℂ) - ((rootQ r : ℂˣ) : ℂ)⁻¹ ≠ 0 := by
  intro h
  have h1 : rootQ r ^ (2 * (1 : ℤ)) = 1 := by
    rw [← Units.val_inj, Units.val_zpow_eq_zpow_val, Units.val_one]
    have hq : ((rootQ r : ℂˣ) : ℂ) ≠ 0 := (rootQ r).ne_zero
    have h2 : ((rootQ r : ℂˣ) : ℂ) = ((rootQ r : ℂˣ) : ℂ)⁻¹ := sub_eq_zero.1 h
    have h3 : ((rootQ r : ℂˣ) : ℂ) * ((rootQ r : ℂˣ) : ℂ) = 1 := by
      nth_rewrite 2 [h2]
      exact mul_inv_cancel₀ hq
    rw [mul_one, zpow_ofNat, pow_two, h3]
  have h4 := (rootQ_zpow_two_mul_eq_one_iff (by omega : r ≠ 0) 1).1 h1
  have h5 : (r : ℤ) ≤ 1 := Int.le_of_dvd one_pos h4
  omega

/-- For `r ≥ 2`, the quantum integer `[n]` at `q = exp (π i / r)` vanishes exactly when `r`
divides `n`. -/
theorem qInt_rootQ_eq_zero_iff {r : ℕ} (hr : 2 ≤ r) (n : ℤ) :
    qInt (rootQ r) n = 0 ↔ (r : ℤ) ∣ n := by
  rw [qInt_eq_zero_iff (rootQ r) (rootQ_sub_inv_ne_zero hr),
    rootQ_zpow_two_mul_eq_one_iff (by omega)]

/-- For `r ≥ 2` and `s < r`, the quantum factorial `[s]!` at `q = exp (π i / r)` is not zero. -/
theorem qFactorial_rootQ_ne_zero {r : ℕ} (hr : 2 ≤ r) {s : ℕ} (hs : s < r) :
    qFactorial (rootQ r) s ≠ 0 := by
  unfold qFactorial
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  rw [Finset.mem_range] at hj
  rw [Ne, qInt_rootQ_eq_zero_iff hr]
  intro hdvd
  have h1 : (r : ℤ) ≤ (j : ℤ) + 1 := Int.le_of_dvd (by omega) hdvd
  omega

/-- For `r ≥ 2`, the quantum factorial `[r]!` at `q = exp (π i / r)` vanishes. -/
theorem qFactorial_rootQ_self {r : ℕ} (hr : 2 ≤ r) : qFactorial (rootQ r) r = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  rw [qFactorial_succ]
  have h : qInt (rootQ (m + 1)) ((m : ℤ) + 1) = 0 := by
    rw [qInt_rootQ_eq_zero_iff hr]
    exact ⟨1, by push_cast; ring⟩
  rw [h]
  simp

/-- The Gaussian binomial coefficients `[r choose s]`, `0 < s < r`, vanish at
`q = exp (π i / r)`. -/
theorem qBinomial_rootQ_eq_zero {r s : ℕ} (hs : 0 < s) (hsr : s < r) :
    qBinomial (rootQ r) r s = 0 := by
  have hr : 2 ≤ r := by omega
  have h := qBinomial_mul_qFactorial (rootQ r) hsr.le
  rw [qFactorial_rootQ_self hr] at h
  rcases mul_eq_zero.1 h with h | h
  · exact h
  · rcases mul_eq_zero.1 h with h | h
    · exact absurd h (qFactorial_rootQ_ne_zero hr hsr)
    · exact absurd h (qFactorial_rootQ_ne_zero hr (by omega))

/-- At `q = exp (π i / r)`: if `y x = q² x y` and `x ^ r = 0 = y ^ r` then `(x + y) ^ r = 0`. -/
theorem add_pow_eq_zero_of_qcomm {A : Type*} [Ring A] [Algebra ℂ A] {r : ℕ} {x y : A}
    (h : y * x = (((rootQ r : ℂˣ) : ℂ) ^ 2) • (x * y)) (hx : x ^ r = 0) (hy : y ^ r = 0) :
    (x + y) ^ r = 0 := by
  rw [add_pow_of_qcomm (rootQ r) h r]
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [Finset.mem_range] at hs
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · rw [Nat.sub_zero, hy, mul_zero, smul_zero]
  · rcases Nat.lt_or_ge s r with hsr | hsr
    · rw [qBinomial_rootQ_eq_zero hs0 hsr, mul_zero, zero_smul]
    · have : s = r := by omega
      rw [this, hx, zero_mul, smul_zero]

end RootOfUnity

section Closure

open Module Module.End

universe u

variable {r : ℕ} {V W : Type u} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (ρ : UnrolledSl2 ℂ (rootQ r) →ₐ[ℂ] Module.End ℂ V)
  (σ : UnrolledSl2 ℂ (rootQ r) →ₐ[ℂ] Module.End ℂ W)

/-- A finite-dimensional representation on which `H` is diagonalisable and `K` acts as `q ^ H`
has a finite basis of weight vectors, on which `K` acts by `q` to the weight. -/
theorem exists_weightBasis [FiniteDimensional ℂ V] (hH : ⨆ μ : ℂ, eigenspace (ρ H) μ = ⊤)
    (hK : ∀ (μ : ℂ) (v : V), ρ H v = μ • v → ρ K v = CGP.qPow r μ • v) :
    ∃ (ι : Type u) (_ : Fintype ι) (b : Basis ι ℂ V) (wt : ι → ℂ),
      (∀ i, ρ H (b i) = wt i • b i) ∧ ∀ i, ρ K (b i) = CGP.qPow r (wt i) • b i := by
  obtain ⟨ι, hι, b, wt, hb⟩ := exists_basis_of_iSup_eigenspace (ρ H) hH
  exact ⟨ι, hι, b, wt, hb, fun i => hK _ _ (hb i)⟩

/-- `K⁻¹` acts on a weight vector by the inverse of the scalar of `K`. -/
theorem Kinv_apply_of_K_apply {v : V} {c : ℂ} (hc : c ≠ 0) (h : ρ K v = c • v) :
    ρ Kinv v = c⁻¹ • v := by
  have h1 : ρ Kinv (ρ K v) = v := by
    rw [← Module.End.mul_apply, ← map_mul, Kinv_mul_K, map_one, Module.End.one_apply]
  rw [h, map_smul] at h1
  rw [← h1, smul_smul, inv_mul_cancel₀ hc, one_smul, h1]

/-- On a tensor product of representations with bases of weight vectors, `H` is
diagonalisable. -/
theorem iSup_eigenspace_tensorRep {ι κ : Type*} (b : Basis ι ℂ V) (c : Basis κ ℂ W)
    (wt : ι → ℂ) (wt' : κ → ℂ) (hb : ∀ i, ρ H (b i) = wt i • b i)
    (hc : ∀ j, σ H (c j) = wt' j • c j) :
    ⨆ μ : ℂ, eigenspace (tensorRep ρ σ H) μ = ⊤ := by
  refine iSup_eigenspace_eq_top_of_basis _ (b.tensorProduct c) (fun p => wt p.1 + wt' p.2)
    fun p => ?_
  rw [tensorRep_H]
  exact map_add_map_tensorProduct_basis (ρ H) (σ H) b c wt wt' hb hc p

/-- On a tensor product of representations with bases of weight vectors on which `K` acts as
`q ^ H`, again `K` acts as `q ^ H`. -/
theorem tensorRep_K_apply {ι κ : Type*} (b : Basis ι ℂ V) (c : Basis κ ℂ W)
    (wt : ι → ℂ) (wt' : κ → ℂ) (hb : ∀ i, ρ H (b i) = wt i • b i)
    (hc : ∀ j, σ H (c j) = wt' j • c j) (hbK : ∀ i, ρ K (b i) = CGP.qPow r (wt i) • b i)
    (hcK : ∀ j, σ K (c j) = CGP.qPow r (wt' j) • c j) (μ : ℂ) (x : V ⊗[ℂ] W)
    (hx : tensorRep ρ σ H x = μ • x) : tensorRep ρ σ K x = CGP.qPow r μ • x := by
  refine apply_eq_smul_of_basis (tensorRep ρ σ H) (tensorRep ρ σ K) (b.tensorProduct c)
    (fun p => wt p.1 + wt' p.2) (CGP.qPow r) (fun p => ?_) (fun p => ?_) μ x hx
  · rw [tensorRep_H]
    exact map_add_map_tensorProduct_basis (ρ H) (σ H) b c wt wt' hb hc p
  · rw [tensorRep_K, ← CGP.qPow_mul_qPow]
    exact map_tensorProduct_basis (ρ K) (σ K) b c _ _ hbK hcK p

/-- `E ^ r` acts as zero on a tensor product of representations on which it acts as zero. -/
theorem tensorRep_E_pow (hE : ρ E ^ r = 0) (hE' : σ E ^ r = 0) : tensorRep ρ σ E ^ r = 0 := by
  rw [tensorRep_E]
  refine add_pow_eq_zero_of_qcomm ?_ ?_ ?_
  · have h1 : σ K * σ E = (((rootQ r : ℂˣ) : ℂ) ^ 2) • (σ E * σ K) := by
      rw [← map_mul, K_mul_E, map_smul, map_mul]
    rw [← TensorProduct.map_mul, ← TensorProduct.map_mul, h1, TensorProduct.map_smul_right]
    congr 2
  · rw [TensorProduct.map_pow, hE', TensorProduct.map_zero_right]
  · rw [TensorProduct.map_pow, hE, TensorProduct.map_zero_left]

/-- `F ^ r` acts as zero on a tensor product of representations on which it acts as zero. -/
theorem tensorRep_F_pow (hF : ρ F ^ r = 0) (hF' : σ F ^ r = 0) : tensorRep ρ σ F ^ r = 0 := by
  rw [tensorRep_F, add_comm]
  refine add_pow_eq_zero_of_qcomm ?_ ?_ ?_
  · have h1 : ρ Kinv * ρ F = (((rootQ r : ℂˣ) : ℂ) ^ 2) • (ρ F * ρ Kinv) := by
      rw [← map_mul, ← map_mul, F_mul_Kinv, map_smul, smul_smul, ← mul_pow,
        mul_inv_cancel₀ (rootQ r).ne_zero, one_pow, one_smul]
    rw [← TensorProduct.map_mul, ← TensorProduct.map_mul, h1, TensorProduct.map_smul_left]
    congr 2
  · rw [TensorProduct.map_pow, hF, TensorProduct.map_zero_left]
  · rw [TensorProduct.map_pow, hF', TensorProduct.map_zero_right]

/-- On the dual of a representation with a finite basis of weight vectors, `H` is
diagonalisable: the dual basis consists of weight vectors of the opposite weights. -/
theorem dualRep_H_dualBasis {ι : Type*} [Finite ι] [DecidableEq ι] (b : Basis ι ℂ V)
    (wt : ι → ℂ) (hb : ∀ i, ρ H (b i) = wt i • b i) (i : ι) :
    dualRep ρ H (b.dualBasis i) = (-wt i) • b.dualBasis i := by
  rw [dualRep_apply, antipode_H, map_neg, LinearMap.comp_neg,
    dualBasis_comp (ρ H) b wt hb i, neg_smul]

/-- On the dual basis of a basis of weight vectors, `K` acts by `q` to the opposite weight. -/
theorem dualRep_K_dualBasis {ι : Type*} [Finite ι] [DecidableEq ι] (b : Basis ι ℂ V)
    (wt : ι → ℂ) (hbK : ∀ i, ρ K (b i) = CGP.qPow r (wt i) • b i) (i : ι) :
    dualRep ρ K (b.dualBasis i) = CGP.qPow r (-wt i) • b.dualBasis i := by
  rw [dualRep_apply, antipode_K, CGP.qPow_neg_eq_inv]
  exact dualBasis_comp (ρ Kinv) b (fun j => (CGP.qPow r (wt j))⁻¹)
    (fun j => Kinv_apply_of_K_apply ρ (Complex.exp_ne_zero _) (hbK j)) i

/-- `E ^ r` acts as zero on the dual of a representation on which it acts as zero. -/
theorem dualRep_E_pow (hE : ρ E ^ r = 0) : dualRep ρ E ^ r = 0 := by
  rw [← map_pow]
  ext φ : 1
  rw [dualRep_apply, map_antipode_E_pow_eq_zero ρ hE, LinearMap.comp_zero, LinearMap.zero_apply]

/-- `F ^ r` acts as zero on the dual of a representation on which it acts as zero. -/
theorem dualRep_F_pow (hF : ρ F ^ r = 0) : dualRep ρ F ^ r = 0 := by
  rw [← map_pow]
  ext φ : 1
  rw [dualRep_apply, map_antipode_F_pow_eq_zero ρ hF, LinearMap.comp_zero, LinearMap.zero_apply]

/-- In the trivial representation `H` is diagonalisable: every vector has weight `0`. -/
theorem iSup_eigenspace_trivialRep :
    ⨆ μ : ℂ, eigenspace (trivialRep ℂ (UnrolledSl2 ℂ (rootQ r)) H) μ = ⊤ := by
  rw [eq_top_iff]
  intro v _
  refine Submodule.mem_iSup_of_mem 0 (mem_eigenspace_iff.2 ?_)
  rw [trivialRep_H, LinearMap.zero_apply, zero_smul]

/-- In the trivial representation `K` acts as `q ^ H`. -/
theorem trivialRep_K_apply (μ : ℂ) (v : ℂ)
    (hv : trivialRep ℂ (UnrolledSl2 ℂ (rootQ r)) H v = μ • v) :
    trivialRep ℂ (UnrolledSl2 ℂ (rootQ r)) K v = CGP.qPow r μ • v := by
  rw [trivialRep_K, Module.End.one_apply]
  rw [trivialRep_H, LinearMap.zero_apply] at hv
  rcases smul_eq_zero.1 hv.symm with h | h
  · rw [h, CGP.qPow_zero_eq_one, one_smul]
  · rw [h, smul_zero]

end Closure

end UnrolledSl2

end QuantumGroup
