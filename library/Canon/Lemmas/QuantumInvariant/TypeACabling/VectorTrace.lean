/-
The quantum trace of the vector module of type `A_n` on the skein algebra of braids is the
framed HOMFLY value at `x = t⁻¹`, `v = t ^ (-(n + 1) ^ 2)`, `s = t ^ (n + 1)`.
-/
import Canon.Lemmas.QuantumInvariant.TypeACabling.VectorBraiding
import Canon.Lemmas.QuantumInvariant.TypeACabling.SkeinOperator
import Canon.Lemmas.QuantumInvariant.BraidingYangBaxter
import Canon.Lemmas.QuantumInvariant.BraidingPartialTrace
import Canon.Lemmas.QuantumInvariant.BraidingUnit
import Canon.Lemmas.QuantumInvariant.WeightProj

/-!
# The quantum trace of the vector module of type `A_n`

With `t` the root of order `n + 1` of `v` the crossing of two vector modules satisfies
`x⁻¹ c - x c⁻¹ = s - s⁻¹` for `x = t⁻¹`, `s = t ^ (n + 1)`; the trace of `K_{-2ρ}` is the value
`(v⁻¹ - v) / (s - s⁻¹)` of a circle for `v = t ^ (-(n + 1) ^ 2)` and the curl is `x v⁻¹`.  Hence
the quantum trace on tensor powers of the vector module is the framed HOMFLY value of the closed
braid at these parameters (`QuantumInvariant.skeinTrace_eq_trace_vector`).
-/

open scoped Kronecker

namespace QuantumInvariant

open QuantumGroup CartanDatum IsLinkValue

variable {K : Type*} [Field K] {n : ℕ} (t : Kˣ)

/-- The HOMFLY variable `x` of the vector module of type `A_n`. -/
abbrev hX : Kˣ := t⁻¹

/-- The HOMFLY variable `s` of the vector module of type `A_n`. -/
abbrev hS (n : ℕ) : Kˣ := t ^ (n + 1)

/-- The HOMFLY variable `v` of the vector module of type `A_n`. -/
abbrev hV (n : ℕ) : Kˣ := (t ^ ((n + 1) ^ 2))⁻¹

/-- The product of the crossing with itself. -/
theorem vectorCrossing_mul_self :
    vectorCrossing t (n := n) * vectorCrossing t =
      ((t : K)⁻¹ * ((t : K) ^ (n + 1) - ((t : K) ^ (n + 1))⁻¹)) • vectorCrossing t +
        ((t : K)⁻¹ * (t : K)⁻¹) • 1 := by
  have ht : (t : K) ≠ 0 := t.ne_zero
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [vectorCrossing, diagSwap_mul_apply]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul,
    Prod.ext_iff, Prod.fst_swap, Prod.snd_swap, pow_succ]
  rcases lt_trichotomy a b with h | rfl | h
  · simp only [h.ne, h.ne', if_false, if_pos h, if_neg h.not_gt]
    split_ifs <;> first | (exfalso; omega) | (field_simp; ring) | field_simp
  · simp only [if_true, lt_self_iff_false, if_false, add_zero]
    split_ifs <;> first | (exfalso; omega) | (field_simp; ring)
  · simp only [h.ne, h.ne', if_false, if_pos h, if_neg h.not_gt]
    split_ifs <;> first | (exfalso; omega) | (field_simp; ring)

/-- The skein relation of the crossing. -/
theorem vectorCrossing_skein :
    ((hX t : Kˣ) : K)⁻¹ • vectorCrossing t (n := n) - ((hX t : Kˣ) : K) • (vectorCrossing t)⁻¹ =
      (((hS t n : Kˣ) : K) - ((hS t n : Kˣ) : K)⁻¹) • 1 := by
  have ht : (t : K) ≠ 0 := t.ne_zero
  have hinv : (vectorCrossing t (n := n))⁻¹ = ((t : K) * t) •
      (vectorCrossing t - ((t : K)⁻¹ * ((t : K) ^ (n + 1) - ((t : K) ^ (n + 1))⁻¹)) • 1) :=
    Matrix.inv_eq_right_inv (by
      rw [mul_smul_comm, mul_sub, vectorCrossing_mul_self, mul_smul_comm, mul_one,
        add_sub_cancel_left, smul_smul,
        show (t : K) * t * ((t : K)⁻¹ * (t : K)⁻¹) = 1 by field_simp, one_smul])
  rw [hinv]
  simp only [hX, hS, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, inv_inv, smul_sub,
    smul_smul]
  rw [show (t : K)⁻¹ * ((t : K) * t) = t by field_simp,
    show (t : K)⁻¹ * ((t : K) * t * ((t : K)⁻¹ * ((t : K) ^ (n + 1) - ((t : K) ^ (n + 1))⁻¹))) =
      (t : K) ^ (n + 1) - ((t : K) ^ (n + 1))⁻¹ by field_simp, sub_sub_cancel]

/-- The pairing of the sum of the positive roots with the weight of a coordinate vector. -/
theorem form_twoRho_vectorWeight (j : Fin (n + 1)) :
    (typeA n).form (typeA n).twoRho
      (fun i => if j = i.castSucc then 1 else if j = i.succ then -1 else 0) =
        (n : ℤ) - 2 * j := by
  have hd : ∀ i, ((typeA n).d i : ℤ) = 1 := fun _ => rfl
  induction j using Fin.induction with
  | zero =>
    have h := (typeA n).scaledWeightForm_toWeight_left (typeA n).twoRho
      (fun i : Fin n => if (i : ℕ) = 0 then 1 else 0)
    rw [scaledWeightForm_typeA_fundamental, index_typeA] at h
    simp only [(isFiniteType_typeA n).toWeight_twoRho_apply] at h
    have hs : ∀ i : Fin n, ((n : ℤ) - i) * 2 = 2 * n - 2 * (i : ℤ) := fun i => by ring
    rw [Finset.sum_congr rfl fun i _ => hs i, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range
      (fun i => (i : ℤ)) n] at h
    have hg : 2 * ∑ i ∈ Finset.range n, (i : ℤ) = n * ((n : ℤ) - 1) := by
      clear h hs
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih (fun _ => rfl)]
        push_cast
        ring
    rw [hg, nsmul_eq_mul] at h
    have e : (fun i : Fin n => if (0 : Fin (n + 1)) = i.castSucc then (1 : ℤ) else
        if (0 : Fin (n + 1)) = i.succ then -1 else 0) = fun i : Fin n => if (i : ℕ) = 0 then (1 : ℤ) else 0 := by
      funext i
      simp [Fin.ext_iff, eq_comm (a := (0 : ℕ))]
    rw [e]
    refine mul_left_cancel₀ (show (n : ℤ) + 1 ≠ 0 by omega) ?_
    rw [← h]
    simp only [Fin.val_zero, Nat.cast_zero]
    ring
  | succ i ih =>
    have hroot := (isFiniteType_typeA n).form_twoRho_simpleRoot i
    have e : ∀ l : Fin n,
        (if i.succ = l.castSucc then (1 : ℤ) else if i.succ = l.succ then -1 else 0) =
          (if i.castSucc = l.castSucc then (1 : ℤ) else if i.castSucc = l.succ then -1 else 0) -
            (typeA n).simpleRoot i l := by
      intro l
      show _ = _ - (typeA n).cartan l i
      have hc : (typeA n).cartan l i =
          if l = i then 2 else if (l : ℕ) + 1 = i ∨ (i : ℕ) + 1 = l then -1 else 0 := rfl
      simp only [hc, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> omega
    simp only [form, hd, one_mul] at hroot ih ⊢
    simp only [e, mul_sub, Finset.sum_sub_distrib, ih, hroot, Fin.val_succ, Fin.val_castSucc]
    push_cast
    ring

/-- The Casimir exponent of the vector module. -/
theorem scaledCasimir_vector :
    IsKnotValue.scaledCasimir (typeA n) (fun i : Fin n => if (i : ℕ) = 0 then (1 : ℤ) else 0) =
      (n : ℤ) * (n + 2) := by
  have h := form_twoRho_vectorWeight (n := n) 0
  have e : (fun i : Fin n => if (0 : Fin (n + 1)) = i.castSucc then (1 : ℤ) else
      if (0 : Fin (n + 1)) = i.succ then -1 else 0) = fun i : Fin n => if (i : ℕ) = 0 then (1 : ℤ) else 0 := by
    funext i
    simp [Fin.ext_iff, eq_comm (a := (0 : ℕ))]
  have h1 := scaledWeightForm_vectorWeight (n := n) 0
  rw [e] at h h1
  have h2 := (typeA n).scaledWeightForm_toWeight_left (typeA n).twoRho
    (fun i : Fin n => if (i : ℕ) = 0 then 1 else 0)
  rw [h, index_typeA, (isFiniteType_typeA n).toWeight_twoRho, scaledWeightForm_comm] at h2
  rw [IsKnotValue.scaledCasimir, scaledWeightForm_add_right, h1, h2]
  simp only [if_true, Fin.val_zero, Nat.cast_zero]
  ring

variable (ρ : Uq K (t ^ (typeA n).index) (RootDatum.rootLattice (typeA n)) →ₐ[K]
    Matrix (Fin (n + 1)) (Fin (n + 1)) K)

/-- The trace of `K_{-2ρ}` on the vector module times `s - s⁻¹` is `v⁻¹ - v`. -/
theorem trace_K_neg_twoRho_mul
    (hK : ∀ i, ρ (Uq.K K _ _ (Finsupp.single i 1)) = Matrix.diagonal fun j =>
      (((t ^ (typeA n).index) ^
        (if j = i.castSucc then (1 : ℤ) else if j = i.succ then -1 else 0) : Kˣ) : K)) :
    (ρ (Uq.K K _ _ (-(typeA n).twoRho))).trace *
        (((hS t n : Kˣ) : K) - ((hS t n : Kˣ) : K)⁻¹) =
      ((hV t n : Kˣ) : K)⁻¹ - ((hV t n : Kˣ) : K) := by
  have ht : (t : K) ≠ 0 := t.ne_zero
  have hdiag : ∀ j : Fin (n + 1), ρ (Uq.K K _ _ (-(typeA n).twoRho)) j j =
      (t : K) ^ (((n : ℤ) + 1) * (2 * (j : ℤ) - n)) := by
    intro j
    let ε : Fin n → ℤ := fun i => if j = i.castSucc then 1 else if j = i.succ then -1 else 0
    have hw : IsWeightVector (typeA n) t ρ ε (Pi.single j 1) := by
      intro i
      funext l
      have hd : ((typeA n).d i : ℤ) = 1 := rfl
      rw [hK, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, hd, one_mul]
      rcases eq_or_ne l j with rfl | hl
      · rfl
      · simp [hl]
    have h := congrFun (K_mulVec_of_mem_weightVectors hw (-(typeA n).twoRho)) j
    rw [Matrix.mulVec_single_one, Matrix.col_apply, Pi.smul_apply, Pi.single_eq_same,
      smul_eq_mul, mul_one] at h
    have hf := form_twoRho_vectorWeight (n := n) j
    rw [form] at hf
    rw [h, index_typeA, ← zpow_mul, Units.val_zpow_eq_zpow_val]
    congr 1
    simp only [Finsupp.neg_apply, neg_mul, Finset.sum_neg_distrib]
    rw [hf]
    ring
  simp only [Matrix.trace, Matrix.diag_apply, hdiag, Finset.sum_mul, hS, hV,
    Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, inv_inv]
  have key : ∀ j : Fin (n + 1), (t : K) ^ (((n : ℤ) + 1) * (2 * (j : ℤ) - n)) *
      ((t : K) ^ (n + 1) - ((t : K) ^ (n + 1))⁻¹) =
      (t : K) ^ (((n : ℤ) + 1) * (2 * (((j : ℕ) + 1 : ℕ) : ℤ) - n - 1)) -
        (t : K) ^ (((n : ℤ) + 1) * (2 * ((j : ℕ) : ℤ) - n - 1)) := by
    intro j
    rw [mul_sub, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ ht, ← zpow_add₀ ht]
    push_cast
    congr 2 <;> ring
  rw [Finset.sum_congr rfl fun j _ => key j,
    Fin.sum_univ_eq_sum_range (fun j => (t : K) ^ (((n : ℤ) + 1) * (2 * ((j + 1 : ℕ) : ℤ) - n - 1))
      - (t : K) ^ (((n : ℤ) + 1) * (2 * (j : ℤ) - n - 1))) (n + 1),
    Finset.sum_range_sub (fun j => (t : K) ^ (((n : ℤ) + 1) * (2 * (j : ℤ) - n - 1))),
    ← zpow_natCast, ← zpow_neg]
  push_cast
  congr 2 <;> ring

variable (ht : ¬ IsOfFinOrder t)
  (hE : ∀ i, ρ (Uq.E K _ _ i) = Matrix.single i.castSucc i.succ 1)
  (hF : ∀ i, ρ (Uq.F K _ _ i) = Matrix.single i.succ i.castSucc 1)
  (hK : ∀ i, ρ (Uq.K K _ _ (Finsupp.single i 1)) = Matrix.diagonal fun j =>
    (((t ^ (typeA n).index) ^
      (if j = i.castSucc then (1 : ℤ) else if j = i.succ then -1 else 0) : Kˣ) : K))

include ρ ht hE hF hK in
/-- The crossing solves the Yang–Baxter equation. -/
theorem vectorCrossing_yangBaxter :
    siteOp (n := 3) 0 (vectorCrossing t (n := n)) * siteOp (n := 3) 1 (vectorCrossing t) *
        siteOp (n := 3) 0 (vectorCrossing t) =
      siteOp (n := 3) 1 (vectorCrossing t) * siteOp (n := 3) 0 (vectorCrossing t) *
        siteOp (n := 3) 1 (vectorCrossing t) :=
  IsBraiding.yangBaxter (typeA n) t ρ
    (fun m hm => pow_index_pow_ne_one (typeA n) t (isFiniteType_typeA n) ht m hm) _
    (isHighestWeightSum_of_chain_generators t ρ hE hF hK)
    (isBraiding_vectorCrossing t ρ ht hE hF hK)

/-- The crossing is invertible. -/
theorem isUnit_det_vectorCrossing : IsUnit (vectorCrossing t (n := n)).det := by
  refine Matrix.isUnit_det_of_right_inverse (B := ((t : K) * t) • (vectorCrossing t -
    ((t : K)⁻¹ * ((t : K) ^ (n + 1) - ((t : K) ^ (n + 1))⁻¹)) • 1)) ?_
  rw [mul_smul_comm, mul_sub, vectorCrossing_mul_self, mul_smul_comm, mul_one,
    add_sub_cancel_left, smul_smul,
    show (t : K) * t * ((t : K)⁻¹ * (t : K)⁻¹) = 1 by field_simp [t.ne_zero], one_smul]

/-- **The quantum trace of the vector module is the framed HOMFLY value.** -/
theorem skeinTrace_eq_trace_vector (w₀ : List (Fin n)) (hw₀ : (typeA n).IsLongestWord w₀) (m : ℕ)
    (u : Homfly.SkeinAlgebra K ((hX t : Kˣ) : K)⁻¹
      (((hS t n : Kˣ) : K) - ((hS t n : Kˣ) : K)⁻¹) m) :
    Homfly.skeinTrace (hX t) (hV t n) (hS t n) m u =
      (powOp (ρ (Uq.K K _ _ (-(typeA n).twoRho))) *
        (skeinOp (vectorCrossing t) (isUnit_det_vectorCrossing t)
          (vectorCrossing_yangBaxter t ρ ht hE hF hK) (vectorCrossing_skein t) m u).unop).trace := by
  have hq : ∀ m : ℕ, m ≠ 0 → (t ^ (typeA n).index) ^ m ≠ 1 :=
    fun m hm => pow_index_pow_ne_one (typeA n) t (isFiniteType_typeA n) ht m hm
  have hρ := isHighestWeightSum_of_chain_generators t ρ hE hF hK
  have hne : ∀ k : ℕ, k ≠ 0 → (t : K) ^ k ≠ 1 := fun k hk h =>
    ht (isOfFinOrder_iff_pow_eq_one.2 ⟨k, Nat.pos_of_ne_zero hk, Units.ext (by simpa using h)⟩)
  have hsub : ∀ k : ℕ, k ≠ 0 → (t : K) ^ k - ((t : K) ^ k)⁻¹ ≠ 0 := fun k hk h => by
    refine hne (2 * k) (by omega) ?_
    have h' := sub_eq_zero.1 h
    rw [two_mul, pow_add]
    nth_rewrite 2 [h']
    exact mul_inv_cancel₀ (pow_ne_zero k t.ne_zero)
  have hz : ((hS t n : Kˣ) : K) - ((hS t n : Kˣ) : K)⁻¹ ≠ 0 := by
    simpa [hS] using hsub (n + 1) (Nat.succ_ne_zero n)
  have htr : (ρ (Uq.K K _ _ (-(typeA n).twoRho))).trace =
      Homfly.circleValue (hV t n) (hS t n) := by
    rw [Homfly.circleValue, eq_div_iff hz]
    exact trace_K_neg_twoRho_mul t ρ hK
  refine skeinTrace_eq_trace (vectorCrossing t) (isUnit_det_vectorCrossing t)
    (vectorCrossing_yangBaxter t ρ ht hE hF hK) (vectorCrossing_skein t) _ (hV t n) ?_ ?_ htr ?_ m u
  · exact (isBraiding_vectorCrossing t ρ ht hE hF hK).2.2.1 (-(typeA n).twoRho)
  · rw [Homfly.circleValue]
    refine div_ne_zero ?_ hz
    simpa [hV] using hsub ((n + 1) ^ 2) (pow_ne_zero 2 (Nat.succ_ne_zero n))
  · intro a b
    have h := partialTrace_braiding (typeA n) t ρ hq _ hρ w₀ hw₀ a b
    rw [braiding_eq_vectorCrossing t ρ ht hE hF hK w₀ hw₀, scaledCasimir_vector] at h
    rw [h]
    congr 1
    have ht0 : (t : K) ≠ 0 := t.ne_zero
    simp only [hX, hV, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, inv_inv,
      Units.val_zpow_eq_zpow_val]
    rw [eq_inv_mul_iff_mul_eq₀ ht0, ← zpow_natCast, ← zpow_one_add₀ ht0]
    push_cast
    congr 1
    ring

end QuantumInvariant
