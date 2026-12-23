import Canon.Other.Proofs.Lemmas.KnotPolynomial.WhiteheadDouble.ClaspTrace
import Canon.Other.Proofs.Lemmas.QuantumGroup.QBinomial

/-!
# Clasps with negative crossings

A clasp with negative crossings is the transpose of a clasp with positive crossings on the dual
module at the inverse variable, the two turns exchanged. So its weight traces are the clasp traces
of the dual modules at the inverse variable, and on irreducible modules those of the modules
themselves, which are symmetric in the weight.

## Main results

* `Canon.WhiteheadDouble.IsTurnPair.dual`, `Canon.WhiteheadDouble.claspMatrix_false`
* `Canon.WhiteheadDouble.sum_coeff_chebyshev_mul_claspTrace_dual`
* `Canon.WhiteheadDouble.claspTrace_irreducible_neg`
-/

noncomputable section

open Matrix Finset

namespace Canon.WhiteheadDouble

open QHolonomicity QHolonomicity.WeightModule

variable {K : Type*} [Field K] {A : Kˣ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ]

/-- The turns of a module, exchanged, are turns of its dual at the inverse variable. -/
theorem IsTurnPair.dual {M : WeightModule K ι} {c d : Matrix ι ι K} (h : IsTurnPair A M c d) :
    IsTurnPair A⁻¹ M.dual d c := by
  set t : ι → Kˣ := fun i => (-A ^ 2) ^ M.wt i
  set T : Matrix ι ι K := diagonal fun i => (t i : K)
  set T' : Matrix ι ι K := diagonal fun i => ((t i)⁻¹ : Kˣ)
  have hd : d = T * dᵀ := by
    ext p q
    rw [diagonal_mul, transpose_apply, mul_comm]
    exact h.below_swap p q
  have hTT : T' * T = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i => by simp)
  have hc : c = cᵀ * T' := by
    have h1 : cᵀ * T' * d = 1 := by
      rw [hd, Matrix.mul_assoc, ← Matrix.mul_assoc T', hTT, Matrix.one_mul, ← transpose_mul,
        mul_eq_one_comm.1 h.mul_eq_one, transpose_one]
    calc c = cᵀ * T' * d * c := by rw [h1, Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc, mul_eq_one_comm.1 h.mul_eq_one, Matrix.mul_one]
  have hconj : ∀ X : Matrix ι ι K, d * X * c = T * (c * Xᵀ * d)ᵀ * T' := fun X => by
    conv_lhs => rw [hd, hc]
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  refine ⟨fun p q hpq => ?_, fun p q hpq => ?_, mul_eq_one_comm.1 h.mul_eq_one, fun p q => ?_,
    ?_, ?_⟩
  · have := h.wt_below p q hpq
    simp only [WeightModule.dual]
    omega
  · have := h.wt_above p q hpq
    simp only [WeightModule.dual]
    omega
  · by_cases h0 : c q p = 0
    · have := congrFun (congrFun hc p) q
      rw [mul_diagonal, transpose_apply, h0, zero_mul] at this
      rw [this, h0, zero_mul]
    · have := congrFun (congrFun hc p) q
      rw [mul_diagonal, transpose_apply] at this
      rw [this]
      refine congrArg (fun z : Kˣ => c q p * (z : K)) ?_
      have hw := h.wt_above q p h0
      simp only [t, WeightModule.dual, inv_pow]
      rw [← inv_neg, _root_.inv_zpow', neg_neg, ← _root_.zpow_neg,
        show -M.wt q = M.wt p by omega]
  · simp only [WeightModule.dual, transpose_transpose, hconj, h.raise_turn]
    ext i j
    simp only [T, T', weightPow, mul_diagonal, diagonal_mul, transpose_apply, Matrix.neg_apply]
    by_cases h0 : M.raise j i = 0
    · simp [h0]
    have hw := M.wt_raise j i h0
    have e : t i * A ^ (2 * M.wt j) * (t j)⁻¹ = A⁻¹ ^ (2 * -M.wt i) := by
      simp only [t]
      rw [hw, ← _root_.zpow_neg, mul_right_comm, ← zpow_add,
        show M.wt i + -(M.wt i + 2) = -2 by ring, Even.neg_zpow (by decide), ← zpow_natCast A 2,
        ← zpow_mul, ← zpow_add, _root_.inv_zpow']
      exact congrArg (A ^ ·) (by push_cast; ring)
    rw [← e]
    push_cast
    ring
  · simp only [WeightModule.dual, transpose_transpose, hconj, h.lower_turn]
    ext i j
    simp only [T, T', weightPow, mul_diagonal, diagonal_mul, transpose_apply, Matrix.neg_apply]
    by_cases h0 : M.lower j i = 0
    · simp [h0]
    have hw := M.wt_lower j i h0
    have e : t i * A ^ (-2 * M.wt i) * (t j)⁻¹ = A⁻¹ ^ (-2 * -M.wt j) := by
      simp only [t]
      rw [hw, ← _root_.zpow_neg, mul_right_comm, ← zpow_add,
        show M.wt i + -(M.wt i - 2) = 2 by ring, Even.neg_zpow (by decide), ← zpow_natCast A 2,
        ← zpow_mul, ← zpow_add, _root_.inv_zpow']
      exact congrArg (A ^ ·) (by push_cast; ring)
    rw [← e]
    push_cast
    ring

/-- A clasp with negative crossings is the transpose of one with positive crossings on the dual
module at the inverse variable. -/
theorem claspMatrix_false (M : WeightModule K ι) (c d : Matrix ι ι K) :
    claspMatrix A false M c d = (claspMatrix A⁻¹ true M.dual d c)ᵀ := by
  ext x y
  simp only [claspMatrix, of_apply, transpose_apply, crossingMatrix_false]
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    { toFun := fun z => (z.2.2.1, z.2.2.2, z.1, z.2.1)
      invFun := fun z => (z.2.2.1, z.2.2.2, z.1, z.2.1) } _ _
    fun z => by simp only [Equiv.coe_fn_mk]; ring

/-- Isomorphic modules have isomorphic duals. -/
theorem isomorphic_dual {M : WeightModule K ι} {N : WeightModule K κ} (h : Isomorphic M N) :
    Isomorphic N.dual M.dual := by
  obtain ⟨g, f, ⟨hw, hr, hl⟩, hgf, hfg⟩ := h
  refine ⟨gᵀ, fᵀ, ⟨fun i j hij => ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp [WeightModule.dual, hw j i hij]
  · simp only [WeightModule.dual, ← transpose_mul, hr]
  · simp only [WeightModule.dual, ← transpose_mul, hl]
  · rw [← transpose_mul, hfg, transpose_one]
  · rw [← transpose_mul, hgf, transpose_one]

theorem dual_sum {S : Type*} [DecidableEq S] {ι : S → Type*} (M : ∀ s, WeightModule K (ι s)) :
    (WeightModule.sum M).dual = WeightModule.sum fun s => (M s).dual := by
  refine WeightModule.ext rfl ?_ ?_ <;>
    simp [WeightModule.dual, WeightModule.sum, blockDiagonal'_transpose]

/-- The dual of an irreducible module is the irreducible module at the inverse variable. -/
theorem dual_irreducible (A : Kˣ) (n : ℕ) :
    (irreducible A n).dual = (irreducible A⁻¹ n).reindex Fin.revPerm := by
  refine WeightModule.ext ?_ ?_ ?_
  · funext i
    simp only [WeightModule.dual, irreducible, WeightModule.reindex, Function.comp_apply,
      Fin.revPerm_symm, Fin.revPerm_apply, Fin.val_rev]
    omega
  · ext i j
    simp only [WeightModule.dual, irreducible, WeightModule.reindex, Fin.revPerm_symm,
      transpose_apply, submatrix_apply, of_apply, Fin.revPerm_apply, Fin.val_rev, inv_pow,
      qNat_inv]
    split_ifs with h1 h2 h2 <;> try omega
    · rw [← h1, mul_comm]
      congr 2
      omega
    · rfl
  · ext i j
    simp only [WeightModule.dual, irreducible, WeightModule.reindex, Fin.revPerm_symm,
      transpose_apply, submatrix_apply, of_apply, Fin.revPerm_apply, Fin.val_rev]
    exact if_congr (by omega) rfl rfl

/-- On the duals of irreducible modules the clasp trace is the Chebyshev combination of those on
the duals of the tensor powers of the fundamental module. -/
theorem sum_coeff_chebyshev_mul_claspTrace_dual (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1)
    (L n : ℕ) (μ : ℤ) :
    (Polynomial.Chebyshev.S ℤ (n : ℤ)).sum
        (fun j c => (c : K) * claspTrace A⁻¹ L (tensorPower A j).dual μ) =
      claspTrace A⁻¹ L (irreducible A⁻¹ (n + 1)) μ := by
  rw [sum_coeff_chebyshev_mul hA (f := fun d => claspTrace A⁻¹ L (irreducible A d).dual μ)
    (by simp [claspTrace, Matrix.trace]) (fun m S _ _ d h => by
      rw [← claspTrace_eq_of_isomorphic A⁻¹ L (isomorphic_dual h) μ, dual_sum, claspTrace_sum]) n,
    dual_irreducible, claspTrace_eq_of_isomorphic A⁻¹ L (isomorphic_reindex Fin.revPerm _) μ]

/-- On an irreducible module the clasp trace is symmetric in the weight. -/
theorem claspTrace_irreducible_neg (A : Kˣ) (L n : ℕ) (μ : ℤ) :
    claspTrace A L (irreducible A n) (-μ) = claspTrace A L (irreducible A n) μ := by
  set M := irreducible A n
  have hdiag : ∀ k, M.raise ^ k * M.lower ^ k =
      diagonal fun i => (M.raise ^ k * M.lower ^ k) i i := fun k => by
    ext i j
    by_cases hij : i = j
    · rw [hij, diagonal_apply_eq]
    rw [diagonal_apply_ne _ hij]
    by_contra h0
    obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero (Matrix.mul_apply (M := M.raise ^ k)
      (N := M.lower ^ k) ▸ h0)
    have h1 := M.wt_raise_pow _ _ _ (left_ne_zero_of_mul hx)
    have h2 := M.wt_lower_pow _ _ _ (right_ne_zero_of_mul hx)
    have h3 : M.wt i = M.wt j := by omega
    simp only [M, irreducible] at h3
    exact hij (Fin.ext (by omega))
  refine sum_nbij' Prod.swap Prod.swap (fun kl h => ?_) (fun kl h => ?_) (fun _ _ => rfl)
    (fun _ _ => rfl) fun kl _ => ?_
  · simp only [mem_filter, mem_product, mem_range, Prod.fst_swap, Prod.snd_swap] at h ⊢
    omega
  · simp only [mem_filter, mem_product, mem_range, Prod.fst_swap, Prod.snd_swap] at h ⊢
    omega
  · simp only [Prod.fst_swap, Prod.snd_swap]
    refine congrArg₂ (· * ·) (mul_comm _ _) (congrArg Matrix.trace ?_)
    rw [hdiag kl.1, hdiag kl.2, diagonal_mul_diagonal, diagonal_mul_diagonal,
      diagonal_mul_diagonal, diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun i => by
      rw [show 2 * M.wt i * (M.wt i - kl.2 - kl.1) = 2 * M.wt i * (M.wt i - kl.1 - kl.2) by ring]
      ring)

end Canon.WhiteheadDouble
