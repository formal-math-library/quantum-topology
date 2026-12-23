/-
The quasi-R-matrix of a quantum group of finite type in the decreasing ordered monomials in the
root vectors.
-/
import Canon.QuantumGroup.VermaRMatrix
import Canon.Lemmas.QuantumGroup.QuasiRFamily.FiniteType
import Canon.Lemmas.QuantumGroup.RMatrix.OrthogonalExpansion
import Canon.Lemmas.QuantumGroup.RMatrix.ProductFormula
import Canon.Lemmas.QuantumGroup.RMatrix.QExpDivided
import Canon.Lemmas.QuantumGroup.RMatrix.Transport

/-!
# The quasi-R-matrix as a product over the positive roots

Let `w` be a longest reduced word, with root vectors `e_r` and `f_r`.  The components of the
quasi-R-matrix of the quantum group are those of the product `Θ_t ⋯ Θ_1` of the sums
`Θ_r = ∑ n, c_n f_r^n ⊗ e_r^n`.

## Main results

* `QuantumGroup.Uq.map_sigma_quasiFamily`: the quasi-R-matrix is fixed by `σ ⊗ σ`, where `σ` is
  the anti-automorphism that fixes the generators `E_i` and `F_i`.
* `QuantumGroup.VermaModuleB.quasiFamily_eq_sum`: the component of degree `ν` is the sum of the
  decreasing products of the terms of the `Θ_r` of total degree `ν`.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace Uq

section sigma

variable {I : Type*} {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}

/-- `σ ⊗ σ` reverses products with a tensor on the left. -/
theorem map_sigma_tmul_mul {Λ : Type*} [AddCommGroup Λ] {R : LatticeDatum C Λ} (a b : Uq k q R)
    (t : Uq k q R ⊗[k] Uq k q R) :
    TensorProduct.map (sigma k q R) (sigma k q R) ((a ⊗ₜ[k] b) * t) =
      TensorProduct.map (sigma k q R) (sigma k q R) t * (sigma k q R a ⊗ₜ[k] sigma k q R b) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul, sigma_mul]
  | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, add_mul]

/-- `σ ⊗ σ` reverses products with a tensor on the right. -/
theorem map_sigma_mul_tmul {Λ : Type*} [AddCommGroup Λ] {R : LatticeDatum C Λ} (a b : Uq k q R)
    (t : Uq k q R ⊗[k] Uq k q R) :
    TensorProduct.map (sigma k q R) (sigma k q R) (t * (a ⊗ₜ[k] b)) =
      (sigma k q R a ⊗ₜ[k] sigma k q R b) * TensorProduct.map (sigma k q R) (sigma k q R) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul, sigma_mul]
  | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add, mul_add]

/-- `σ` keeps the span of the monomials of a degree in elements that it fixes. -/
theorem sigma_mem_monomialSpan {x : I → Uq k q (RootDatum.rootLattice C)}
    (hx : ∀ i, sigma k q _ (x i) = x i) {ν : I →₀ ℤ} {u : Uq k q (RootDatum.rootLattice C)}
    (hu : u ∈ monomialSpan k q C x ν) : sigma k q _ u ∈ monomialSpan k q C x ν := by
  refine (Submodule.span_le (p := (monomialSpan k q C x ν).comap (sigma k q _))).2 ?_ hu
  rintro _ ⟨l, hl, rfl⟩
  refine Submodule.subset_span ⟨l.reverse, ?_, ?_⟩
  · rw [List.map_reverse, List.sum_reverse, hl]
  · rw [sigma_list_prod, List.map_map, List.map_reverse]
    exact congrArg List.prod (congrArg List.reverse (List.map_congr_left fun i _ => hx i))

/-- The image of a quasi-R-matrix under `σ ⊗ σ` is a quasi-R-matrix. -/
theorem IsQuasiRMatrix.map_sigma {Θ : (I →₀ ℤ) →
      Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C)}
    (h : IsQuasiRMatrix k q C Θ) :
    IsQuasiRMatrix k q C fun ν => TensorProduct.map (sigma k q _) (sigma k q _) (Θ ν) := by
  refine ⟨?_, fun ν => ?_, fun ν i => ?_, fun ν i => ?_⟩
  · change TensorProduct.map _ _ (Θ 0) = _
    rw [h.zero, Algebra.TensorProduct.one_def, TensorProduct.map_tmul, sigma_one]
  · refine (Submodule.span_le (p := Submodule.comap
      (TensorProduct.map (sigma k q _) (sigma k q _)) (Submodule.span k _))).2 ?_ (h.mem_span ν)
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact Submodule.subset_span ⟨_, sigma_mem_monomialSpan sigma_F hx, _,
      sigma_mem_monomialSpan sigma_E hy, TensorProduct.map_tmul _ _ _ _⟩
  · have h1 := congrArg (TensorProduct.map (sigma k q _) (sigma k q _)) (h.comul_E_mul ν i)
    simp only [map_add, map_sigma_tmul_mul, map_sigma_mul_tmul, sigma_E, sigma_K, sigma_one,
      neg_neg] at h1
    exact h1.symm
  · have h1 := congrArg (TensorProduct.map (sigma k q _) (sigma k q _)) (h.comul_F_mul ν i)
    simp only [map_add, map_sigma_tmul_mul, map_sigma_mul_tmul, sigma_F, sigma_K, sigma_one,
      neg_neg] at h1
    exact h1.symm

/-- **The quasi-R-matrix is fixed by `σ ⊗ σ`**, in finite type and for `q` not a root of unity. -/
theorem map_sigma_quasiFamily [Fintype I] [DecidableEq I] (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (ν : I →₀ ℤ) :
    TensorProduct.map (sigma k q _) (sigma k q _) (quasiFamily q C ν) = quasiFamily q C ν :=
  congrFun ((isQuasiRMatrix_quasiFamily hC hq).map_sigma.eq hC hq
    (isQuasiRMatrix_quasiFamily hC hq)) ν

end sigma

end Uq

/-- A product of multiples of tensors. -/
theorem prod_map_smul_tmul {ι k A B : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] (c : ι → k) (a : ι → A) (b : ι → B) (l : List ι) :
    (l.map fun i => c i • (a i ⊗ₜ[k] b i)).prod =
      (l.map c).prod • ((l.map a).prod ⊗ₜ[k] (l.map b).prod) := by
  induction l with
  | nil => simp [Algebra.TensorProduct.one_def]
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, ih, smul_mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul]
    simp only [List.map_cons, List.prod_cons]

namespace VermaModuleB

variable {k : Type*} [Field k]

/-- The coefficients of the quasi-R-matrix in the unbalanced numbers at `p⁻¹`. -/
theorem quasiRCoeff_eq_inv (p : kˣ) (m : ℕ) :
    quasiRCoeff p m = (((p⁻¹ : kˣ) : k) - ((p⁻¹)⁻¹ : kˣ)) ^ m *
        (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1),
          ((p⁻¹ ^ (-2 : ℤ) : kˣ) : k) ^ l)⁻¹ := by
  have h := qFactorial_eq_pow_choose_mul_prod p⁻¹ m
  rw [qFactorial_inv, Nat.choose_two_right] at h
  have h1 : (((p⁻¹ ^ (m * (m - 1) / 2) : kˣ) : k)) ≠ 0 := Units.ne_zero _
  rw [quasiRCoeff, h, zpow_neg, zpow_natCast, ← inv_pow, inv_inv, ← neg_sub (p : k), neg_pow
    ((p : k) - _), div_eq_mul_inv, mul_inv]
  field_simp

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : kˣ}

/-- The term of exponent `n` of the factor of the quasi-R-matrix at a position of a word. -/
noncomputable def quasiTerm (k : Type*) [Field k] (q : kˣ) (C : CartanDatum I) (w : List I)
    (r : Fin w.length) (n : ℕ) :
    Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C) :=
  quasiRCoeff (q ^ C.d (w.get r)) n •
    ((Uq.negRootVector k q C w r ^ n) ⊗ₜ[k] (Uq.posRootVector k q C w r ^ n))

omit [Fintype I] in
/-- A decreasing product of terms. -/
theorem prod_reverse_quasiTerm (w : List I) (m : Fin w.length → ℕ) :
    (List.ofFn fun r => quasiTerm k q C w r (m r)).reverse.prod =
      (∏ r, quasiRCoeff (q ^ C.d (w.get r)) (m r)) •
        ((List.ofFn fun r => Uq.negRootVector k q C w r ^ m r).reverse.prod ⊗ₜ[k]
          (List.ofFn fun r => Uq.posRootVector k q C w r ^ m r).reverse.prod) := by
  simp only [List.ofFn_eq_map, ← List.map_reverse]
  refine (prod_map_smul_tmul _ _ _ _).trans (congrArg (· • _) ?_)
  rw [List.map_reverse, List.prod_reverse, ← List.ofFn_eq_map, List.prod_ofFn]

/-- The Chevalley involution on the decreasing ordered monomials. -/
theorem chevalleyHom_prod_reverse_posRootVector (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (w : List I) (m : Fin w.length → ℕ) :
    Uq.chevalleyHom k q (RootDatum.rootLattice C)
        (List.ofFn fun r => Uq.posRootVector k q C w r ^ m r).reverse.prod =
      ((∏ r : Fin w.length, ((-1) ^ (Uq.height (C.wordRoot w r) - 1) *
          q ^ ((C.d (w.get r) : ℤ) - C.dHeight (C.wordRoot w r))) ^ m r : kˣ) : k) •
        (List.ofFn fun r => Uq.negRootVector k q C w r ^ m r).reverse.prod := by
  have h1 : ∀ r : Fin w.length, Uq.chevalleyHom k q (RootDatum.rootLattice C)
      (Uq.posRootVector k q C w r) = (((-1) ^ (Uq.height (C.wordRoot w r) - 1) *
          q ^ ((C.d (w.get r) : ℤ) - C.dHeight (C.wordRoot w r)) : kˣ) : k) •
        Uq.negRootVector k q C w r := fun r => by
    rw [Uq.negRootVector, Uq.rootVectorF_eq_zpow_smul_chevalleyHom_rootVectorE hC hq w r, smul_smul,
      ← Units.val_mul, mul_mul_mul_comm, ← zpow_add, ← zpow_add, sub_add_sub_cancel, sub_self,
      zpow_zero, mul_one, Even.neg_one_zpow ⟨_, rfl⟩, Units.val_one, one_smul]
    rfl
  have h := prod_map_units_smul_map (AlgHom.id k (Uq k q (RootDatum.rootLattice C)))
    (List.ofFn fun r : Fin w.length => (((-1) ^ (Uq.height (C.wordRoot w r) - 1) *
        q ^ ((C.d (w.get r) : ℤ) - C.dHeight (C.wordRoot w r))) ^ m r,
      Uq.negRootVector k q C w r ^ m r)).reverse
  rw [List.map_reverse, List.map_reverse, List.map_reverse, List.map_ofFn, List.map_ofFn,
    List.map_ofFn, List.prod_reverse (List.ofFn (Prod.fst ∘ _)), List.prod_ofFn, AlgHom.id_apply]
    at h
  rw [map_list_prod, List.map_reverse, List.map_ofFn]
  refine Eq.trans (congrArg (fun l => (List.ofFn l).reverse.prod) (funext fun r => ?_)) h
  rw [Function.comp_apply, Function.comp_apply, AlgHom.id_apply, map_pow, h1, smul_pow,
    Units.val_pow_eq_pow_val]

/-- **The quasi-R-matrix in the decreasing ordered monomials.** -/
theorem quasiFamily_eq_sum {w : List I} (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (hw : C.IsLongestWord w)
    (ν : I →₀ ℤ) :
    Uq.quasiFamily q C ν = ∑ m ∈ Uq.pbwFiber C w ν,
      (List.ofFn fun r => quasiTerm k q C w r (m r)).reverse.prod := by
  have hC := hw.isFiniteType
  by_cases hν : ∃ μ : Multiset I, Uq.multisetRoot C μ = ν
  · obtain ⟨μ, rfl⟩ := hν
    rw [← Uq.map_sigma_quasiFamily hC hq, Uq.quasiFamily_multisetRoot,
      Uq.quasiR_eq_sum_pbwFiber hC hq hw μ, map_smul, map_smul, map_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [map_smul, map_smul, Algebra.TensorProduct.comm_tmul, TensorProduct.map_tmul,
      Uq.sigma_sigma, Uq.sigma_sigma, smul_smul, prod_reverse_quasiTerm]
    refine (congrArg (fun t => _ • (t ⊗ₜ[k] _))
      (chevalleyHom_prod_reverse_posRootVector hC hq w m)).trans ?_
    rw [← TensorProduct.smul_tmul', smul_smul,
      Uq.neg_one_pow_mul_inv_pbwNorm_mul q ((Uq.mem_pbwFiber hw.1).mp hm)]
    refine congrArg (· • _) (Finset.prod_congr rfl fun r _ => ?_)
    rw [quasiRCoeff_eq_inv, inv_pow]
  · rw [Uq.quasiFamily_of_forall_ne fun m hm => hν ⟨m, hm⟩]
    refine (Finset.sum_eq_zero fun m hm => absurd ?_ hν).symm
    obtain rfl := (Uq.mem_pbwFiber hw.1).mp hm
    obtain ⟨μ, hμ⟩ := UhB.exists_multiset_count_eq (Finset.sum_nonneg fun r _ =>
      nsmul_nonneg (CartanDatum.IsReducedWord.wordRoot_nonneg C hw.1 r) (m r))
    exact ⟨μ, Finsupp.ext fun i => by rw [Uq.multisetRoot_apply, hμ]⟩

end VermaModuleB

end QuantumGroup
