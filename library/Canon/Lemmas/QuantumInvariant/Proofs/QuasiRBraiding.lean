import Canon.Lemmas.Links3.Proofs.QuantumGroup.QuasiOperator.Factors
import Canon.Lemmas.FurtherNotions.RMatrixOperator.ProductFormula
import Canon.Published3.QuantumGroup.QuasiRMatrix

/-!
# The braiding of two matrix modules through the quasi-R-matrix

Let `V` and `W` be matrix modules of a quantum group that are the sums of their weight spaces, at a
parameter `v` that is not a root of unity.  The universal R-matrix of Habiro and Lê is `R = D Θ⁻¹`,
where `Θ = ∑ F_n ⊗ E_n` is the quasi-R-matrix and `D` multiplies a tensor of vectors of weights `μ`
and `ν` by `v ^ (μ, ν)`.  The matrix `QuantumGroup.braiding` is that of the braiding for this `R`.

## Main results

* `QuantumGroup.finsum_map_quasiRMatrix`: the action of `Θ` as a product over the positive roots.
* `QuantumGroup.braiding_eq_submatrix_mul_inv`: the braiding is the flip after `D Θ⁻¹`.
-/

open scoped Kronecker TensorProduct

namespace QuantumGroup

open FurtherNotions.RMatrixOperator Published3.Links.QuasiOperator

section Series

variable {I : Type*} [DecidableEq I] {C : CartanDatum I} {K : Type*} [Field K] {q : Kˣ}
  {A B : Type*} [Ring A] [Algebra K A] [Ring B] [Algebra K B]

omit [Algebra K A] in
/-- A product of sums in the opposite order is the sum over the choices of one term in each. -/
theorem prod_reverse_ofFn_sum {l : ℕ} (s : Fin l → Finset ℕ) (f : Fin l → ℕ → A) :
    (List.ofFn fun i => ∑ n ∈ s i, f i n).reverse.prod =
      ∑ m ∈ Fintype.piFinset s, (List.ofFn fun i => f i (m i)).reverse.prod := by
  have h := congrArg MulOpposite.unop (prod_ofFn_sum s fun i n => MulOpposite.op (f i n))
  simpa [MulOpposite.unop_list_prod, List.map_ofFn, Function.comp_def] using h

/-- A product of multiples of tensors in the opposite order. -/
theorem prod_reverse_ofFn_smul_tmul : ∀ {l : ℕ} (c : Fin l → K) (a : Fin l → A) (b : Fin l → B),
    (List.ofFn fun r => c r • (a r ⊗ₜ[K] b r)).reverse.prod =
      (∏ r, c r) • ((List.ofFn a).reverse.prod ⊗ₜ[K] (List.ofFn b).reverse.prod)
  | 0, c, a, b => by simp [Algebra.TensorProduct.one_def]
  | l + 1, c, a, b => by
    simp only [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton,
      prod_reverse_ofFn_smul_tmul, Fin.prod_univ_succ, smul_mul_smul_comm,
      Algebra.TensorProduct.tmul_mul_tmul, mul_comm (c 0)]

/-- **The quasi-R-matrix acts by a product over the positive roots**, from the last position of the
word to the first, where the positive root vectors are nilpotent in the second factor. -/
theorem finsum_map_quasiRMatrix (φ : Uq K q (RootDatum.rootLattice C) →ₐ[K] A)
    {ψ : Uq K q (RootDatum.rootLattice C) →ₐ[K] B} {w : List I} (hw : C.IsReducedWord w) {N : ℕ}
    (hψ : ∀ (r : Fin w.length) (n : ℕ), N ≤ n → ψ (Uq.posRootVector K q C w r) ^ n = 0) :
    ∑ᶠ ν, Algebra.TensorProduct.map φ ψ (Published3.quasiRMatrix K q C w ν) =
      (List.ofFn fun r => ∑ n ∈ Finset.range N, rootCoeff (q ^ C.d (w.get r))⁻¹ n •
        (φ (dividedPowerB (q ^ C.d (w.get r)) (Uq.negRootVector K q C w r) n) ⊗ₜ[K]
          ψ (dividedPowerB (q ^ C.d (w.get r)) (Uq.posRootVector K q C w r) n))).reverse.prod := by
  classical
  rw [prod_reverse_ofFn_sum]
  set S := Fintype.piFinset fun _ : Fin w.length => Finset.range N
  set t : (Fin w.length → ℕ) → A ⊗[K] B := fun m =>
    (List.ofFn fun r => rootCoeff (q ^ C.d (w.get r))⁻¹ (m r) •
      (φ (dividedPowerB (q ^ C.d (w.get r)) (Uq.negRootVector K q C w r) (m r)) ⊗ₜ[K]
        ψ (dividedPowerB (q ^ C.d (w.get r)) (Uq.posRootVector K q C w r) (m r)))).reverse.prod
  have hterm (m : Fin w.length → ℕ) : Algebra.TensorProduct.map φ ψ
      ((∏ r, (-1) ^ m r * (((q ^ C.d (w.get r)) ^ (-((m r).choose 2 : ℤ)) : Kˣ) : K) *
        curlyQFactorial (q ^ C.d (w.get r)) (m r)) •
          (Uq.negDividedMonomial K q C w m ⊗ₜ[K] Uq.posDividedMonomial K q C w m)) = t m := by
    simp only [coefficient_eq, t]
    rw [prod_reverse_ofFn_smul_tmul, map_smul, Algebra.TensorProduct.map_tmul,
      Uq.negDividedMonomial, Uq.posDividedMonomial, map_list_prod, map_list_prod, List.map_reverse,
      List.map_reverse, List.map_ofFn, List.map_ofFn]
    rfl
  have h0 : ∀ m ∉ S, t m = 0 := fun m hm => by
    simp only [S, Fintype.mem_piFinset, Finset.mem_range, not_forall, not_lt] at hm
    obtain ⟨r, hr⟩ := hm
    refine List.prod_eq_zero (List.mem_reverse.2 ((List.mem_ofFn' _ _).2 ⟨r, ?_⟩))
    simp only [dividedPowerB, map_smul, map_pow, hψ r _ hr, smul_zero, TensorProduct.tmul_zero]
  have h1 (ν : I →₀ ℤ) : Algebra.TensorProduct.map φ ψ (Published3.quasiRMatrix K q C w ν) =
      ∑ m ∈ S, if ∑ r, m r • C.wordRoot w r = ν then t m else 0 := by
    simp only [Published3.quasiRMatrix, finsum_eq_if]
    refine (map_finsum _ ((hw.finite_setOf_sum_smul_wordRoot_eq C ν).subset fun m hm =>
      by_contra fun h => hm (if_neg h))).trans ?_
    simp only [apply_ite (Algebra.TensorProduct.map φ ψ), hterm, map_zero]
    exact finsum_eq_sum_of_support_subset _ fun m hm => Finset.mem_coe.2 (by_contra fun h =>
      hm ((congrArg (ite _ · 0) (h0 m h)).trans (ite_self 0)))
  rw [finsum_congr h1, finsum_sum_comm]
  · exact Finset.sum_congr rfl fun m _ => (finsum_eq_single _ _ fun ν hν => if_neg hν.symm).trans
      (if_pos rfl)
  · exact fun m _ => (Set.finite_singleton _).subset fun ν hν => by_contra fun h =>
      hν (if_neg fun h' => h h'.symm)

end Series

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {K : Type*} [Field K] {s : Kˣ}
  {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

/-- The matrix of a tensor with its two factors exchanged. -/
theorem submatrix_swap_kroneckerAlgEquiv_comm (X : Matrix ι' ι' K ⊗[K] Matrix ι ι K) :
    (Matrix.kroneckerAlgEquiv ι ι' K (Algebra.TensorProduct.comm K _ _ X)).submatrix Prod.swap id =
      (Matrix.kroneckerAlgEquiv ι' ι K X).submatrix id Prod.swap := by
  induction X with
  | zero => simp
  | add X Y hX hY =>
    rw [map_add, map_add, map_add, Matrix.submatrix_add, Matrix.submatrix_add, Pi.add_apply,
      Pi.add_apply, Pi.add_apply, Pi.add_apply, hX, hY]
  | tmul a b =>
    ext ⟨i, j⟩ ⟨i', j'⟩
    simp [Matrix.kroneckerAlgEquiv_apply, mul_comm]

variable {ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K}
  {ρ' : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι' ι' K}
  (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (hV : ⨆ μ, weightVectors C s ρ μ = ⊤)
include hq hV

/-- The positive root vectors act nilpotently. -/
theorem exists_map_braidWord_pow_eq_zero (hC : C.IsFiniteType) :
    ∃ N, ∀ (w : List I) (i : I) (n : ℕ), N ≤ n →
      ρ (Uq.braidWord K (s ^ C.index) hC hq w (Uq.E K (s ^ C.index) _ i)) ^ n = 0 := by
  obtain ⟨N, hN⟩ := exists_dividedPower_eq_zero hq hV
  refine ⟨N, fun w i n hn => ?_⟩
  have h : ρ (Uq.E K (s ^ C.index) _ i ^ n) = 0 := by
    rw [← qFactorial_smul_dividedPower _ _ (KBinomial.qFactorial_ne_zero (pow_d_pow_ne_one hq i) n),
      map_smul, (hN i n hn).1, smul_zero]
  rw [← map_pow, ← map_pow, Uq.braidWord_eq_foldr, ← braidConj_map hC hq hV, h, braidConj_zero]

/-- **The braiding `ψ (x ⊗ y) = ∑ β y ⊗ α x` of two modules for `R = ∑ α ⊗ β = D Θ⁻¹`.**  The first
factor on the right is the matrix of `D`, the second that of the action of the quasi-R-matrix
`Θ = ∑ Θ_ν`, and the exchange of the two indices of the rows is the flip. -/
theorem braiding_eq_submatrix_mul_inv (hW : ⨆ μ, weightVectors C s ρ' μ = ⊤) {w : List I}
    (hw : C.IsLongestWord w) :
    braiding C s ρ ρ' w =
      ((∑ᶠ x : (I → ℤ) × (I → ℤ), ((s ^ C.scaledWeightForm x.1 x.2 : Kˣ) : K) •
          (weightProj C s ρ x.1 ⊗ₖ weightProj C s ρ' x.2)) *
        (∑ᶠ ν, Matrix.kroneckerAlgEquiv ι ι' K (Algebra.TensorProduct.map ρ ρ'
          (Published3.quasiRMatrix K (s ^ C.index) C w ν)))⁻¹).submatrix Prod.swap id := by
  have hC := hw.isFiniteType
  obtain ⟨N, hN⟩ := exists_map_braidWord_pow_eq_zero hq hV hC
  obtain ⟨N', hN'⟩ := exists_map_braidWord_pow_eq_zero hq hW hC
  have hE (r : Fin w.length) := Uq.rootVectorE_eq_braidWord hC hq w r
  have hF (r : Fin w.length) := Uq.rootVectorF_eq_braidWord hC hq w r
  rw [braiding_of_isLongestWord hw, ← submatrix_swap_kroneckerAlgEquiv_comm, rMatrixFormula,
    map_mul, map_mul]
  congr 2
  · rw [AddEquivClass.map_finsum, AddEquivClass.map_finsum,
      ← finsum_comp_equiv (Equiv.prodComm _ _)]
    refine finsum_congr fun x => ?_
    rw [map_smul, map_smul, CartanDatum.scaledWeightForm_comm]
    rfl
  refine (Matrix.inv_eq_left_inv ?_).symm
  rw [← AddEquivClass.map_finsum, finsum_map_quasiRMatrix ρ hw.1 (N := max N N') fun r n hn => ?_,
    ← map_mul, map_list_prod, List.map_ofFn, prod_ofFn_mul_prod_reverse_ofFn _ _ fun r => ?_,
    map_one]
  · -- the two factors of one root are inverse to each other
    have hz (n : ℕ) (hn : n ∉ Finset.range (max N N')) : ρ' (dividedPowerB ((s ^ C.index) ^
        C.d (w.get r)) (Uq.braidWord K (s ^ C.index) hC hq (w.take r)
          (Uq.E K (s ^ C.index) _ (w.get r))) n) = 0 := by
      rw [dividedPowerB, map_smul, map_pow, hN' _ _ n ((le_max_right _ _).trans
        (not_lt.1 fun h => hn (Finset.mem_range.2 h))), smul_zero]
    have h := congrArg (Algebra.TensorProduct.comm K _ _) (rootSum_mul_finsum (φ := ρ') (ψ := ρ)
      hC hq w r (fun n hn => hN' _ _ n ((le_max_right N N').trans hn))
      fun n hn => hN _ _ n ((le_max_left N N').trans hn))
    rw [map_mul, map_one] at h
    rw [Function.comp_apply]
    refine Eq.trans (congrArg₂ (· * ·) (congrArg (Algebra.TensorProduct.comm K _ _) ?_) ?_) h
    · refine (finsum_congr fun n => congrArg _ (congrArg₂ (· ⊗ₜ[K] ·)
        (braidConj_map_dividedPower hC hq hW (w.take r) _ _ n)
        (braidConj_map_dividedPower hC hq hV (w.take r) _ _ n))).trans
          ((finsum_eq_sum_of_support_subset _ fun n hn => by_contra fun h => hn ?_).trans
            (Finset.sum_congr rfl fun n _ => ?_))
      · simp only [hz n h, TensorProduct.zero_tmul, smul_zero]
      · rw [Uq.quasiTerm_eq_smul_dividedPower (pow_d_pow_ne_one hq (w.get r)), map_smul]
        rfl
    · rw [finsum_eq_sum_of_support_subset (s := Finset.range (max N N')) _ fun n hn =>
        by_contra fun h => hn (by simp only [hz n h, TensorProduct.zero_tmul, smul_zero]), map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_smul, ← hE r, ← hF r]
      rfl
  · exact (congrArg (fun x => ρ' x ^ n) (hE r)).trans (hN' _ _ n ((le_max_right _ _).trans hn))

end QuantumGroup
