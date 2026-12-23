/-
The braiding of the vector module of type `A_n` is the R-matrix of the Hecke algebra.
-/
import Canon.Lemmas.QuantumInvariant.TypeACabling.Weights
import Canon.Lemmas.QuantumInvariant.Sl3Braiding
import Canon.Lemmas.QuantumInvariant.BraidingHighestWeight
import Canon.Lemmas.QuantumInvariant.TensorGeneration
import Canon.Lemmas.QuantumInvariant.VectorModule

/-!
# The braiding of the vector module of type `A_n`

For the vector module of the quantum group of type `A_n`, with `t` the root of order `n + 1` of
the parameter `v`, the braiding is the matrix `QuantumInvariant.vectorCrossing`: it sends
`e_a ⊗ e_a` to `t ^ n e_a ⊗ e_a` and `e_a ⊗ e_b`, for `a ≠ b`, to `t⁻¹ e_b ⊗ e_a`, plus
`t⁻¹ (v - v⁻¹) e_a ⊗ e_b` when `a < b`.

## Main results

* `QuantumInvariant.isBraiding_vectorCrossing`: it has the properties of the braiding.
* `QuantumInvariant.braiding_eq_vectorCrossing`: it is the product formula.
-/

open scoped Kronecker

namespace QuantumInvariant

open QuantumGroup CartanDatum

section DiagSwapCommute

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A sum of a diagonal matrix and of a multiple of the flip commutes with
`e_PQ ⊗ k + k' ⊗ e_PQ` as soon as it does so on the basis vectors over `P` and `Q`. -/
theorem diagSwap_commute_single (D : ι × ι → K) (t : K) (k k' : ι → K) {P Q : ι} (hPQ : P ≠ Q)
    (hD : ∀ x, x ≠ P → x ≠ Q → D (P, x) = D (Q, x) ∧ D (x, P) = D (x, Q))
    (hk : ∀ x, x ≠ P → x ≠ Q → k x = k' x)
    (h1 : D (P, P) * k P = k P * D (Q, P) + k' P * t)
    (h2 : D (P, Q) * k Q + t * k' Q = k Q * D (Q, Q))
    (h3 : D (P, P) * k' P = k' P * D (P, Q) + k P * t)
    (h4 : D (Q, P) * k' Q + t * k Q = k' Q * D (Q, Q)) :
    (Matrix.of fun p q : ι × ι =>
        if p = q then D p else if p.1 = q.2 ∧ p.2 = q.1 then t else 0) *
      (Matrix.single P Q 1 ⊗ₖ Matrix.diagonal k + Matrix.diagonal k' ⊗ₖ Matrix.single P Q 1) =
    (Matrix.single P Q 1 ⊗ₖ Matrix.diagonal k + Matrix.diagonal k' ⊗ₖ Matrix.single P Q 1) *
      Matrix.of fun p q : ι × ι =>
        if p = q then D p else if p.1 = q.2 ∧ p.2 = q.1 then t else 0 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [diagSwap_mul_apply, mul_diagSwap_apply]
  simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.single_apply,
    Matrix.diagonal_apply, Prod.fst_swap, Prod.snd_swap, ite_mul, mul_ite, one_mul, mul_one,
    zero_mul, mul_zero]
  rcases eq_or_ne a P with ha | ha <;> rcases eq_or_ne b P with hb | hb <;>
    rcases eq_or_ne c Q with hc | hc <;> rcases eq_or_ne d Q with hd | hd <;>
    rcases eq_or_ne b c with hbc | hbc <;> rcases eq_or_ne b d with hbd | hbd <;> grind

/-- A sum of a diagonal matrix and of a multiple of the flip commutes with `k ⊗ k` for a diagonal
matrix `k`. -/
theorem diagSwap_commute_diagonal (D : ι × ι → K) (t : K) (k : ι → K) :
    Commute (Matrix.of fun p q : ι × ι =>
        if p = q then D p else if p.1 = q.2 ∧ p.2 = q.1 then t else 0)
      (Matrix.diagonal k ⊗ₖ Matrix.diagonal k) := by
  ext p q
  rw [Matrix.diagonal_kronecker_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Matrix.of_apply]
  split_ifs with h1 h2
  · rw [h1, mul_comm]
  · rw [h2.1, h2.2]
    ring
  · rw [zero_mul, mul_zero]

end DiagSwapCommute

variable {K : Type*} [Field K] {n : ℕ} (t : Kˣ)

/-- The crossing of two vector modules of type `A_n`, in the variable `t` with `t ^ (n + 1) = v`. -/
noncomputable def vectorCrossing :
    Matrix (Fin (n + 1) × Fin (n + 1)) (Fin (n + 1) × Fin (n + 1)) K :=
  Matrix.of fun p q =>
    if p = q then
      (if p.1 = p.2 then (t : K) ^ n else if p.1 < p.2 then
        (t : K)⁻¹ * ((t : K) ^ (n + 1) - ((t : K) ^ (n + 1))⁻¹) else 0)
    else if p.1 = q.2 ∧ p.2 = q.1 then (t : K)⁻¹ else 0

variable (ρ : Uq K (t ^ (typeA n).index) (RootDatum.rootLattice (typeA n)) →ₐ[K]
    Matrix (Fin (n + 1)) (Fin (n + 1)) K)

/-- The scalar by which `K_i` acts on the `j`-th coordinate vector of the vector module. -/
theorem vectorK_val (i : Fin n) (j : Fin (n + 1)) :
    (((t ^ (typeA n).index) ^
        (if j = i.castSucc then (1 : ℤ) else if j = i.succ then -1 else 0) : Kˣ) : K) =
      if j = i.castSucc then (t : K) ^ (n + 1) else if j = i.succ then ((t : K) ^ (n + 1))⁻¹
        else 1 := by
  rw [index_typeA, ← Nat.cast_one, ← Nat.cast_add, zpow_natCast]
  split_ifs <;> simp

/-- The generator `K_i` of the vector module in powers of `t`. -/
theorem rho_K_single
    (hK : ∀ i, ρ (Uq.K K _ _ (Finsupp.single i 1)) = Matrix.diagonal fun j =>
      (((t ^ (typeA n).index) ^
        (if j = i.castSucc then (1 : ℤ) else if j = i.succ then -1 else 0) : Kˣ) : K))
    (i : Fin n) :
    ρ (Uq.K K _ _ (Finsupp.single i 1)) = Matrix.diagonal fun j =>
      if j = i.castSucc then (t : K) ^ (n + 1) else if j = i.succ then ((t : K) ^ (n + 1))⁻¹
        else 1 := by
  rw [hK]
  exact congrArg _ (funext (vectorK_val t i))

/-- The inverse of `K_i` of the vector module in powers of `t`. -/
theorem rho_K_neg_single
    (hK : ∀ i, ρ (Uq.K K _ _ (Finsupp.single i 1)) = Matrix.diagonal fun j =>
      (((t ^ (typeA n).index) ^
        (if j = i.castSucc then (1 : ℤ) else if j = i.succ then -1 else 0) : Kˣ) : K))
    (i : Fin n) :
    ρ (Uq.K K _ _ (-Finsupp.single i 1)) = Matrix.diagonal fun j =>
      if j = i.castSucc then ((t : K) ^ (n + 1))⁻¹ else if j = i.succ then (t : K) ^ (n + 1)
        else 1 := by
  have ht : (t : K) ^ (n + 1) ≠ 0 := pow_ne_zero _ t.ne_zero
  have h := congrArg ρ (Uq.K_neg_mul_K (k := K) (q := t ^ (typeA n).index)
    (R := RootDatum.rootLattice (typeA n)) (Finsupp.single i 1))
  rw [map_mul, map_one, rho_K_single t ρ hK] at h
  refine (left_inv_eq_right_inv h ?_).trans rfl
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext j
  split_ifs <;> simp [ht]

/-- A matrix that commutes with the action of every `K_i` on the tensor square commutes with
that of every `K_γ`. -/
theorem commute_tensorK_of_forall_single
    {c : Matrix (Fin (n + 1) × Fin (n + 1)) (Fin (n + 1) × Fin (n + 1)) K}
    (hp : ∀ i, Commute c (tensorK (typeA n) t ρ (Finsupp.single i 1)))
    (hm : ∀ i, Commute c (tensorK (typeA n) t ρ (-Finsupp.single i 1))) (γ : Fin n →₀ ℤ) :
    Commute c (tensorK (typeA n) t ρ γ) := by
  have hadd : ∀ a b, tensorK (typeA n) t ρ (a + b) =
      tensorK (typeA n) t ρ a * tensorK (typeA n) t ρ b := by
    intro a b
    rw [tensorK, tensorK, tensorK, ← Uq.K_mul_K, map_mul, Matrix.mul_kronecker_mul]
  induction γ using Finsupp.induction_linear with
  | zero =>
    rw [tensorK, Uq.K_zero, map_one, Matrix.one_kronecker_one]
    exact Commute.one_right c
  | add a b ha hb => rw [hadd]; exact ha.mul_right hb
  | single j m =>
    induction m using Int.induction_on with
    | zero =>
      rw [Finsupp.single_zero, tensorK, Uq.K_zero, map_one, Matrix.one_kronecker_one]
      exact Commute.one_right c
    | succ m ih => rw [Finsupp.single_add, hadd]; exact ih.mul_right (hp j)
    | pred m ih =>
      rw [sub_eq_add_neg, Finsupp.single_add, Finsupp.single_neg j 1, hadd]
      exact ih.mul_right (hm j)

/-- **The Hecke R-matrix has the properties of the braiding of the vector module.** -/
theorem isBraiding_vectorCrossing (ht : ¬ IsOfFinOrder t)
    (hE : ∀ i, ρ (Uq.E K _ _ i) = Matrix.single i.castSucc i.succ 1)
    (hF : ∀ i, ρ (Uq.F K _ _ i) = Matrix.single i.succ i.castSucc 1)
    (hK : ∀ i, ρ (Uq.K K _ _ (Finsupp.single i 1)) = Matrix.diagonal fun j =>
      (((t ^ (typeA n).index) ^
        (if j = i.castSucc then (1 : ℤ) else if j = i.succ then -1 else 0) : Kˣ) : K)) :
    IsBraiding (typeA n) t ρ (vectorCrossing t) := by
  have ht0 : (t : K) ≠ 0 := t.ne_zero
  have hrel : (t : K) ^ n = (t : K)⁻¹ * (t : K) ^ (n + 1) := by
    rw [pow_succ', inv_mul_cancel_left₀ ht0]
  refine ⟨fun i => ?_, fun i => ?_, fun γ => ?_, ?_⟩
  · rw [tensorE, hE, rho_K_single t ρ hK, ← Matrix.diagonal_one]
    refine diagSwap_commute_single _ _ _ _ (Fin.castSucc_lt_succ).ne ?_ ?_ ?_ ?_ ?_ ?_
    · intro x h1 h2
      simp only [Ne, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at h1 h2
      simp only [Fin.ext_iff, Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
      constructor <;> split_ifs <;> first | rfl | omega
    · intro x h1 h2
      simp [h1, h2]
    all_goals
      simp only [Fin.ext_iff, Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Nat.succ_ne_self,
        Nat.lt_succ_self, if_true,
        if_false, show ((i : ℕ) = i + 1) = False by simp, show ((i : ℕ) + 1 < i) = False by simp,
        hrel]
      field_simp
      ring
  · rw [tensorF, hF, rho_K_neg_single t ρ hK, ← Matrix.diagonal_one]
    refine diagSwap_commute_single _ _ _ _ (Fin.castSucc_lt_succ).ne' ?_ ?_ ?_ ?_ ?_ ?_
    · intro x h1 h2
      simp only [Ne, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at h1 h2
      simp only [Fin.ext_iff, Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
      constructor <;> split_ifs <;> first | rfl | omega
    · intro x h1 h2
      simp [h1, h2]
    all_goals
      simp only [Fin.ext_iff, Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Nat.succ_ne_self,
        Nat.lt_succ_self, if_true,
        if_false, show ((i : ℕ) = i + 1) = False by simp, show ((i : ℕ) + 1 < i) = False by simp,
        hrel]
      field_simp
      ring
  · refine commute_tensorK_of_forall_single t ρ (fun i => ?_) (fun i => ?_) γ
    · rw [tensorK, rho_K_single t ρ hK]
      exact diagSwap_commute_diagonal _ _ _
    · rw [tensorK, rho_K_neg_single t ρ hK]
      exact diagSwap_commute_diagonal _ _ _
  · intro κ ν z y hz hy hy'
    have hy1 : ∀ i : Fin n, y i.succ = 0 := fun i => by
      have h1 := congrFun (hy' i) i.castSucc
      rw [hE, Matrix.single_mulVec, Function.update_self, one_mul] at h1
      exact h1
    have hy0 : ∀ b, b ≠ 0 → y b = 0 := fun b hb => by
      obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hb
      exact hy1 i
    have hwt : ∀ (μ : Fin n → ℤ) (u : Fin (n + 1) → K) (a : Fin (n + 1)),
        IsWeightVector (typeA n) t ρ μ u → u a ≠ 0 →
          μ = fun i => if a = i.castSucc then 1 else if a = i.succ then -1 else 0 := by
      intro μ u a hu hua
      funext i
      have h1 := congrFun (hu i) a
      rw [hK, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h1
      have h2 := Units.ext (mul_right_cancel₀ hua h1)
      have h3 := injective_zpow_iff_not_isOfFinOrder.2
        (not_isOfFinOrder_pow_index (typeA n) t (isFiniteType_typeA n) ht) h2
      have hd : ((typeA n).d i : ℤ) = 1 := rfl
      rw [hd, one_mul] at h3
      exact h3.symm
    funext ⟨a, b⟩
    rw [Pi.smul_apply, smul_eq_mul]
    have hmv : (vectorCrossing t).mulVec (fun p => z p.1 * y p.2) (a, b) =
        (if a = b then (t : K) ^ n else if a < b then
          (t : K)⁻¹ * ((t : K) ^ (n + 1) - ((t : K) ^ (n + 1))⁻¹) else 0) * (z a * y b) +
        (if a = b then 0 else (t : K)⁻¹ * (z b * y a)) := by
      have h := diagSwap_mul_apply (fun p : Fin (n + 1) × Fin (n + 1) =>
        if p.1 = p.2 then (t : K) ^ n else if p.1 < p.2 then
          (t : K)⁻¹ * ((t : K) ^ (n + 1) - ((t : K) ^ (n + 1))⁻¹) else 0) (t : K)⁻¹
        (Matrix.of fun p _ => z p.1 * y p.2) (a, b) (a, b)
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, vectorCrossing] using h
    rw [hmv]
    rcases eq_or_ne (y 0) 0 with h0 | h0
    · have hy2 : ∀ c, y c = 0 := fun c => by
        rcases eq_or_ne c 0 with rfl | hc
        exacts [h0, hy0 c hc]
      simp [hy2]
    · have hν : ν = fun i : Fin n => if (i : ℕ) = 0 then (1 : ℤ) else 0 := by
        rw [hwt ν y 0 hy h0]
        funext i
        simp [Fin.ext_iff, eq_comm (a := (0 : ℕ))]
      rcases eq_or_ne a 0 with rfl | ha
      · rcases eq_or_ne (z b) 0 with hb | hb
        · rcases eq_or_ne 0 b with rfl | hb0
          · simp [hb]
          · simp [hb, hb0, hy0 b hb0.symm]
        · rw [hν, hwt κ z b hz hb, scaledWeightForm_vectorWeight]
          rcases eq_or_ne 0 b with rfl | hb0
          · simp
            ring
          · simp [hb0, hb0.symm, hy0 b hb0.symm, mul_comm]
      · rw [hy0 a ha]
        rcases eq_or_ne a b with rfl | hab
        · simp [hy0 a ha]
        · rcases eq_or_ne b 0 with rfl | hb0
          · simp [ha]
          · simp [hy0 b hb0]

/-- **The braiding of the vector module of type `A_n`.** -/
theorem braiding_eq_vectorCrossing (ht : ¬ IsOfFinOrder t)
    (hE : ∀ i, ρ (Uq.E K _ _ i) = Matrix.single i.castSucc i.succ 1)
    (hF : ∀ i, ρ (Uq.F K _ _ i) = Matrix.single i.succ i.castSucc 1)
    (hK : ∀ i, ρ (Uq.K K _ _ (Finsupp.single i 1)) = Matrix.diagonal fun j =>
      (((t ^ (typeA n).index) ^
        (if j = i.castSucc then (1 : ℤ) else if j = i.succ then -1 else 0) : Kˣ) : K))
    (w₀ : List (Fin n)) (hw₀ : (typeA n).IsLongestWord w₀) :
    QuantumGroup.braiding (typeA n) t ρ ρ w₀ = vectorCrossing t :=
  IsBraiding.unique (typeA n) t ρ
    (fun m hm => pow_index_pow_ne_one (typeA n) t (isFiniteType_typeA n) ht m hm) _
    (isHighestWeightSum_of_chain_generators t ρ hE hF hK)
    (isBraiding_braiding (typeA n) t
      (fun m hm => pow_index_pow_ne_one (typeA n) t (isFiniteType_typeA n) ht m hm) ρ _
      (isHighestWeightSum_of_chain_generators t ρ hE hF hK) w₀ hw₀)
    (isBraiding_vectorCrossing t ρ ht hE hF hK)

end QuantumInvariant
