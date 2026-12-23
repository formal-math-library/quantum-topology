import Canon.Lemmas.QuantumGroup.Sl2Weight.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Weight representations of quantum `sl₂`: the Casimir operator and highest weight vectors

Let `E`, `F` be matrices that form a weight representation of quantum `sl₂` in the sense of
`QuantumGroup.Sl2Weight.IsRep`, for a parameter `v` that is not a root of unity.  This file proves
the facts about highest weight vectors and about the quantum Casimir operator
`C = F E + (v K + v⁻¹ K⁻¹) / (v - v⁻¹)²` that amount to the complete reducibility of the
representation.

## Main results

* `QuantumGroup.Sl2Weight.IsRep.swap`: the exchange of `E` and `F`, with the opposite weights.
* `QuantumGroup.Sl2Weight.hwSpace_eq_bot_of_neg`: a highest weight vector has a weight `≥ 0`.
* `QuantumGroup.Sl2Weight.mulVec_E_pow_mul_F_pow`: `E ^ l F ^ l = ([l]!)²` and `F ^ (l + 1) = 0`
  on highest weight vectors of weight `l`.
* `QuantumGroup.Sl2Weight.casimir_commute`: the Casimir operator commutes with `E`, `F`, `K`.
* `QuantumGroup.Sl2Weight.exists_mulVec_E_eq`, `QuantumGroup.Sl2Weight.eq_zero_of_mulVec_F_eq_zero`,
  `QuantumGroup.Sl2Weight.isCompl_hwSpace_map_F`: for `μ ≥ -1` the vectors of weight `μ` are the
  direct sum of the highest weight vectors and the image under `F` of the weight `μ + 2`.
* `QuantumGroup.Sl2Weight.iSup_eigenspace_casimir`: the Casimir operator is diagonalisable, with
  the values `(v ^ (l + 1) + v ^ (-(l + 1))) / (v - v⁻¹)²`, `l ≥ 0`.
* `QuantumGroup.Sl2Weight.mulVec_eq_smul_of_mulVec_casimir`: an operator that commutes with the
  representation and is a scalar on the highest weight vectors of weight `l` is that scalar on
  the eigenspace of the Casimir operator for the value of `l`.

## Implementation notes

The proofs go up or down the weights: `E` and `F` move a vector of weight `μ` to the weights
`μ + 2` and `μ - 2`, only finitely many weights occur, and on a vector `x` of weight `μ` the
Casimir operator is `F E x` plus its value for `μ`, and `E F x` plus its value for `-μ`.  The
statements for negative weights follow from those for positive weights by `IsRep.swap`.
-/

open QuantumGroup QuantumGroup.Sl2RMatrix

namespace QuantumGroup.Sl2Weight

variable {𝕜 : Type*} [Field 𝕜] {I : Type*} [Fintype I] [DecidableEq I]
variable {v : 𝕜ˣ} {d : 𝕜} {wt : I → ℤ} {E F : Matrix I I 𝕜}

/-! ### Weights -/

/-- `K` acts on a vector of weight `μ` by `v ^ μ`. -/
theorem mulVec_kMat_of_mem (w : 𝕜ˣ) {μ : ℤ} {x : I → 𝕜} (hx : x ∈ weightSpace 𝕜 wt μ) :
    (kMat w wt).mulVec x = ((w ^ μ : 𝕜ˣ) : 𝕜) • x := by
  funext a
  rw [kMat, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases ha : wt a = μ
  · rw [ha]
  · rw [hx a ha, mul_zero, mul_zero]

/-- For a parameter that is not a root of unity, a vector on which `K` acts by `v ^ μ` has
weight `μ`. -/
theorem mem_weightSpace_of_mulVec_kMat (hv : ∀ a : ℤ, v ^ a = 1 → a = 0) {μ : ℤ} {x : I → 𝕜}
    (hx : (kMat v wt).mulVec x = ((v ^ μ : 𝕜ˣ) : 𝕜) • x) : x ∈ weightSpace 𝕜 wt μ := by
  intro a ha
  have h1 := congrFun hx a
  rw [kMat, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h1
  by_contra h0
  have h2 : ((v ^ wt a : 𝕜ˣ) : 𝕜) = ((v ^ μ : 𝕜ˣ) : 𝕜) := mul_right_cancel₀ h0 h1
  have h3 : v ^ (wt a - μ) = 1 := by
    rw [zpow_sub, Units.ext h2, mul_inv_cancel]
  exact ha (sub_eq_zero.mp (hv _ h3))

/-- An operator that commutes with `K` preserves the weight spaces. -/
theorem mulVec_mem_weightSpace_of_commute (hv : ∀ a : ℤ, v ^ a = 1 → a = 0) {M : Matrix I I 𝕜}
    (hMK : Commute M (kMat v wt)) {μ : ℤ} {x : I → 𝕜} (hx : x ∈ weightSpace 𝕜 wt μ) :
    M.mulVec x ∈ weightSpace 𝕜 wt μ := by
  apply mem_weightSpace_of_mulVec_kMat hv
  rw [Matrix.mulVec_mulVec, ← hMK.eq, ← Matrix.mulVec_mulVec, mulVec_kMat_of_mem v hx,
    Matrix.mulVec_smul]

/-- `E` raises the weight by two. -/
theorem mulVec_E_mem (h : IsRep v d wt E F) {μ : ℤ} {x : I → 𝕜}
    (hx : x ∈ weightSpace 𝕜 wt μ) : E.mulVec x ∈ weightSpace 𝕜 wt (μ + 2) := by
  apply mem_weightSpace_of_mulVec_kMat h.generic
  rw [Matrix.mulVec_mulVec, h.rel.K_mul_E, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    mulVec_kMat_of_mem v hx, Matrix.mulVec_smul, smul_smul]
  congr 1
  rw [zpow_add, Units.val_mul, mul_comm]
  rfl

/-- `F` lowers the weight by two. -/
theorem mulVec_F_mem (h : IsRep v d wt E F) {μ : ℤ} {x : I → 𝕜}
    (hx : x ∈ weightSpace 𝕜 wt μ) : F.mulVec x ∈ weightSpace 𝕜 wt (μ - 2) := by
  apply mem_weightSpace_of_mulVec_kMat h.generic
  rw [Matrix.mulVec_mulVec, h.rel.K_mul_F, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    mulVec_kMat_of_mem v hx, Matrix.mulVec_smul, smul_smul]
  congr 1
  rw [zpow_sub, Units.val_mul, mul_comm]
  simp [zpow_ofNat]

omit [Fintype I] [DecidableEq I] in
/-- A vector of a weight that no index has is zero. -/
theorem eq_zero_of_mem_weightSpace {μ : ℤ} {x : I → 𝕜} (hx : x ∈ weightSpace 𝕜 wt μ)
    (hμ : ∀ a, wt a ≠ μ) : x = 0 :=
  funext fun a => hx a (hμ a)

/-- Powers of `E` raise the weight. -/
theorem mulVec_E_pow_mem (h : IsRep v d wt E F) (k : ℕ) {μ : ℤ} {x : I → 𝕜}
    (hx : x ∈ weightSpace 𝕜 wt μ) : (E ^ k).mulVec x ∈ weightSpace 𝕜 wt (μ + 2 * k) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    have := mulVec_E_mem h ih
    rwa [show μ + 2 * (k : ℤ) + 2 = μ + 2 * ((k + 1 : ℕ) : ℤ) by push_cast; ring] at this

/-! ### The exchange of `E` and `F` -/

omit [Fintype I] in
/-- The operator `K` of the opposite weights is `K⁻¹`. -/
theorem kMat_neg (w : 𝕜ˣ) (wt : I → ℤ) : kMat w (fun a => -wt a) = kMat w⁻¹ wt := by
  unfold kMat
  congr 1
  funext a
  rw [zpow_neg, inv_zpow]

omit [Fintype I] [DecidableEq I] in
/-- The vectors of weight `-μ` for the opposite weights are the vectors of weight `μ`. -/
theorem weightSpace_neg (wt : I → ℤ) (μ : ℤ) :
    weightSpace 𝕜 (fun a => -wt a) (-μ) = weightSpace 𝕜 wt μ := by
  ext x
  constructor
  · intro hx a ha
    exact hx a fun h' => ha (neg_injective h')
  · intro hx a ha
    exact hx a fun h' => ha (congrArg Neg.neg h')

/-- (M2a) The roles of `E` and `F` can be exchanged, with the opposite weights. -/
theorem IsRep.swap (h : IsRep v d wt E F) : IsRep v d (fun a => -wt a) F E where
  rel := by
    have := h.rel.swap
    rwa [kMat_neg, kMat_neg, inv_inv]
  generic := h.generic
  inv := h.inv

/-! ### Quantum integers -/

/-- `d (v ^ a - v ^ (-a)) = [a]`. -/
theorem IsRep.d_mul_sub (h : IsRep v d wt E F) (a : ℤ) :
    d * (((v ^ a : 𝕜ˣ) : 𝕜) - ((v ^ (-a) : 𝕜ˣ) : 𝕜)) = qInt v a := by
  rw [← sub_inv_mul_qInt, ← mul_assoc, h.inv, one_mul]

/-- The quantum integers of the non-zero integers do not vanish. -/
theorem IsRep.qInt_ne_zero (h : IsRep v d wt E F) {a : ℤ} (ha : a ≠ 0) : qInt v a ≠ 0 := by
  intro h0
  have h1 := sub_inv_mul_qInt v a
  rw [h0, mul_zero] at h1
  have h2 : v ^ a = v ^ (-a) := Units.ext (sub_eq_zero.mp h1.symm)
  have h3 : v ^ (a + a) = 1 := by
    rw [zpow_add]
    nth_rewrite 2 [h2]
    rw [← zpow_add, add_neg_cancel, zpow_zero]
  have := h.generic _ h3
  omega

/-- The quantum factorials do not vanish. -/
theorem IsRep.qFactorial_ne_zero (h : IsRep v d wt E F) (l : ℕ) : qFactorial v l ≠ 0 := by
  unfold qFactorial
  rw [Finset.prod_ne_zero_iff]
  intro k _
  exact h.qInt_ne_zero (by omega)

/-- The scalar `d` does not vanish. -/
theorem IsRep.d_ne_zero (h : IsRep v d wt E F) : d ≠ 0 := by
  intro h0
  have := h.inv
  rw [h0, zero_mul] at this
  exact zero_ne_one this

/-! ### Highest weight vectors -/

/-- The commutator of `E` and `F` on a vector of weight `μ` is `[μ]`. -/
theorem mulVec_E_mulVec_F (h : IsRep v d wt E F) {μ : ℤ} {x : I → 𝕜}
    (hx : x ∈ weightSpace 𝕜 wt μ) :
    E.mulVec (F.mulVec x) = F.mulVec (E.mulVec x) + qInt v μ • x := by
  have hc := congrArg (fun M : Matrix I I 𝕜 => M.mulVec x) h.rel.comm
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    mulVec_kMat_of_mem v hx, mulVec_kMat_of_mem v⁻¹ hx] at hc
  rw [sub_eq_iff_eq_add'] at hc
  rw [hc, ← h.d_mul_sub μ, mul_smul, sub_smul, zpow_neg, ← inv_zpow]

/-- On a highest weight vector `x` of weight `μ`: `E F ^ (k + 1) x = [k + 1] [μ - k] F ^ k x`. -/
theorem mulVec_E_mulVec_F_pow_succ (h : IsRep v d wt E F) {μ : ℤ} {x : I → 𝕜}
    (hx : x ∈ hwSpace wt E μ) (k : ℕ) :
    E.mulVec ((F ^ (k + 1)).mulVec x) =
      (qInt v ((k : ℤ) + 1) * qInt v (μ - k)) • (F ^ k).mulVec x := by
  have hE : E.mulVec x = 0 := hx.2
  have hc := congrArg (fun M : Matrix I I 𝕜 => M.mulVec x) (h.rel.E_mul_F_pow_succ k)
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    mulVec_kMat_of_mem v hx.1, mulVec_kMat_of_mem v⁻¹ hx.1, hE, Matrix.mulVec_zero, sub_zero,
    Matrix.mulVec_smul, smul_smul, ← sub_smul] at hc
  rw [hc, ← h.d_mul_sub (μ - k)]
  congr 1
  have e1 : ((v⁻¹ : 𝕜ˣ) : 𝕜) ^ k * ((v ^ μ : 𝕜ˣ) : 𝕜) = ((v ^ (μ - k) : 𝕜ˣ) : 𝕜) := by
    rw [zpow_sub, Units.val_mul, mul_comm, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
  have e2 : (v : 𝕜) ^ k * ((v⁻¹ ^ μ : 𝕜ˣ) : 𝕜) = ((v ^ (-(μ - k)) : 𝕜ˣ) : 𝕜) := by
    rw [neg_sub, zpow_sub, Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val, inv_zpow]
  rw [e1, e2]
  ring

/-- Powers of `F` lower the weight. -/
theorem mulVec_F_pow_mem (h : IsRep v d wt E F) (k : ℕ) {μ : ℤ} {x : I → 𝕜}
    (hx : x ∈ weightSpace 𝕜 wt μ) : (F ^ k).mulVec x ∈ weightSpace 𝕜 wt (μ - 2 * k) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    have := mulVec_F_mem h ih
    rwa [show μ - 2 * (k : ℤ) - 2 = μ - 2 * ((k + 1 : ℕ) : ℤ) by push_cast; ring] at this

/-- A non-zero highest weight vector has a weight `m ≥ 0`, and `F ^ (m + 1)` kills it. -/
theorem exists_eq_natCast_of_mem_hwSpace (h : IsRep v d wt E F) {μ : ℤ} {x : I → 𝕜}
    (hx : x ∈ hwSpace wt E μ) (hx0 : x ≠ 0) :
    ∃ m : ℕ, μ = m ∧ (F ^ (m + 1)).mulVec x = 0 := by
  classical
  have hex : ∃ k : ℕ, (F ^ k).mulVec x = 0 := by
    obtain ⟨b, hb⟩ := (Set.finite_range wt).bddBelow
    refine ⟨(μ - b).toNat + 1, eq_zero_of_mem_weightSpace (mulVec_F_pow_mem h _ hx.1) fun a => ?_⟩
    have := hb (Set.mem_range_self a)
    push_cast
    omega
  have hk0 : Nat.find hex ≠ 0 := by
    intro h0
    have := Nat.find_spec hex
    rw [h0, pow_zero, Matrix.one_mulVec] at this
    exact hx0 this
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have h1 : (F ^ (m + 1)).mulVec x = 0 := by
    have := Nat.find_spec hex
    rwa [hm] at this
  have h2 : (F ^ m).mulVec x ≠ 0 := Nat.find_min hex (by omega)
  have h3 := mulVec_E_mulVec_F_pow_succ h hx m
  rw [h1, Matrix.mulVec_zero] at h3
  have h4 : qInt v ((m : ℤ) + 1) * qInt v (μ - m) = 0 := by
    by_contra hne
    exact h2 ((smul_eq_zero.mp h3.symm).resolve_left hne)
  have h5 : qInt v (μ - m) = 0 :=
    (mul_eq_zero.mp h4).resolve_left (h.qInt_ne_zero (by omega))
  have h6 : μ - m = 0 := by
    by_contra hne
    exact h.qInt_ne_zero hne h5
  exact ⟨m, by omega, h1⟩

/-- (M2a) There is no highest weight vector of negative weight. -/
theorem hwSpace_eq_bot_of_neg (h : IsRep v d wt E F) {μ : ℤ} (hμ : μ < 0) :
    hwSpace wt E μ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  by_contra hx0
  obtain ⟨m, hm, -⟩ := exists_eq_natCast_of_mem_hwSpace h hx hx0
  omega

/-- (M2a) `F` is injective on the vectors of weight `μ ≥ 1`. -/
theorem eq_zero_of_mulVec_F_eq_zero (h : IsRep v d wt E F) {μ : ℤ} (hμ : 1 ≤ μ) {x : I → 𝕜}
    (hx : x ∈ weightSpace 𝕜 wt μ) (hF : F.mulVec x = 0) : x = 0 := by
  have h1 : x ∈ hwSpace (fun a => -wt a) F (-μ) :=
    ⟨by rwa [weightSpace_neg], hF⟩
  rw [hwSpace_eq_bot_of_neg h.swap (by omega)] at h1
  exact h1

/-- (M2a) On a highest weight vector of weight `l`, `E ^ l F ^ l` is the non-zero scalar
`([l]!)²`, and `F ^ (l + 1)` vanishes. -/
theorem mulVec_E_pow_mul_F_pow (h : IsRep v d wt E F) {l : ℕ} {x : I → 𝕜}
    (hx : x ∈ hwSpace wt E l) :
    (E ^ l * F ^ l).mulVec x = qFactorial v l ^ 2 • x ∧ (F ^ (l + 1)).mulVec x = 0 := by
  constructor
  · have key : ∀ j : ℕ, (E ^ j * F ^ j).mulVec x =
        (∏ k ∈ Finset.range j, qInt v ((k : ℤ) + 1) * qInt v ((l : ℤ) - k)) • x := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ E, mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          mulVec_E_mulVec_F_pow_succ h hx j, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ih,
          smul_smul, Finset.prod_range_succ, mul_comm]
    rw [key l, Finset.prod_mul_distrib, sq]
    congr 2
    rw [qFactorial, ← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    congr 1
    push_cast [Nat.sub_sub, Nat.cast_sub (show 1 + k ≤ l by omega)]
    ring
  · by_cases hx0 : x = 0
    · rw [hx0, Matrix.mulVec_zero]
    · obtain ⟨m, hm, h1⟩ := exists_eq_natCast_of_mem_hwSpace h hx hx0
      rwa [← Nat.cast_injective hm] at h1

/-! ### The Casimir operator -/

/-- The Casimir operator on a vector of weight `μ` is `F E` plus its value for `μ`. -/
theorem mulVec_casimir_of_mem {μ : ℤ} {x : I → 𝕜} (hx : x ∈ weightSpace 𝕜 wt μ) :
    (casimir v d wt E F).mulVec x = F.mulVec (E.mulVec x) + casimirValue v d μ • x := by
  have e1 : (v : 𝕜) * ((v ^ μ : 𝕜ˣ) : 𝕜) = ((v ^ (μ + 1) : 𝕜ˣ) : 𝕜) := val_mul_val_zpow v μ
  have e2 : ((v⁻¹ : 𝕜ˣ) : 𝕜) * ((v⁻¹ ^ μ : 𝕜ˣ) : 𝕜) = ((v ^ (-(μ + 1)) : 𝕜ˣ) : 𝕜) := by
    rw [← Units.val_mul, zpow_neg, ← inv_zpow, zpow_add_one, mul_comm]
  unfold casimir casimirValue
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, mulVec_kMat_of_mem v hx, mulVec_kMat_of_mem v⁻¹ hx,
    Matrix.mulVec_mulVec, smul_smul, smul_smul, ← add_smul, smul_smul, e1, e2]

/-- The Casimir operator is symmetric under the exchange of `E` and `F`. -/
theorem casimir_swap (h : IsRep v d wt E F) :
    casimir v d (fun a => -wt a) F E = casimir v d wt E F := by
  have hc := h.rel.comm
  have e : E * F = F * E + d • (kMat v wt - kMat v⁻¹ wt) := by rw [← hc]; abel
  have hd : d = d ^ 2 * ((v : 𝕜) - ((v⁻¹ : 𝕜ˣ) : 𝕜)) := by rw [pow_two, mul_assoc, h.inv, mul_one]
  unfold casimir
  rw [kMat_neg, kMat_neg, inv_inv, e]
  nth_rewrite 1 [hd]
  module

/-- The Casimir operator commutes with `E`. -/
theorem casimir_commute_E (h : IsRep v d wt E F) : Commute (casimir v d wt E F) E := by
  have e1 : E * kMat v wt = (((v⁻¹ : 𝕜ˣ) : 𝕜) ^ 2) • (kMat v wt * E) := by
    rw [h.rel.K_mul_E, smul_smul, mul_comm, Rel.sq_mul_inv_sq, one_smul]
  have e2 : E * kMat v⁻¹ wt = ((v : 𝕜) ^ 2) • (kMat v⁻¹ wt * E) := by
    rw [h.rel.Kinv_mul_E, smul_smul, Rel.sq_mul_inv_sq, one_smul]
  have e3 : E * F = F * E + d • (kMat v wt - kMat v⁻¹ wt) := by rw [← h.rel.comm]; abel
  have hd : d = d ^ 2 * ((v : 𝕜) - ((v⁻¹ : 𝕜ˣ) : 𝕜)) := by rw [pow_two, mul_assoc, h.inv, mul_one]
  have hvw : (v : 𝕜) * ((v⁻¹ : 𝕜ˣ) : 𝕜) = 1 := Units.mul_inv v
  rw [Commute, SemiconjBy]
  unfold casimir
  have l1 : E * (F * E + d ^ 2 • ((v : 𝕜) • kMat v wt + ((v⁻¹ : 𝕜ˣ) : 𝕜) • kMat v⁻¹ wt)) =
      F * E * E + d • (kMat v wt * E - kMat v⁻¹ wt * E) +
        d ^ 2 • (((v : 𝕜) * ((v⁻¹ : 𝕜ˣ) : 𝕜) ^ 2) • (kMat v wt * E) +
          (((v⁻¹ : 𝕜ˣ) : 𝕜) * (v : 𝕜) ^ 2) • (kMat v⁻¹ wt * E)) := by
    rw [mul_add, ← mul_assoc, e3, add_mul, smul_mul_assoc, sub_mul, mul_smul_comm, mul_add,
      mul_smul_comm, mul_smul_comm, e1, e2, smul_smul, smul_smul]
  rw [l1, add_mul, smul_mul_assoc, add_mul, smul_mul_assoc, smul_mul_assoc]
  have s1 : (v : 𝕜) * ((v⁻¹ : 𝕜ˣ) : 𝕜) ^ 2 = ((v⁻¹ : 𝕜ˣ) : 𝕜) := by
    rw [pow_two, ← mul_assoc, hvw, one_mul]
  have s2 : ((v⁻¹ : 𝕜ˣ) : 𝕜) * (v : 𝕜) ^ 2 = (v : 𝕜) := by
    rw [pow_two, ← mul_assoc, Units.inv_mul, one_mul]
  rw [s1, s2]
  nth_rewrite 2 [hd]
  module

/-- (M2a) The Casimir operator commutes with `E`, `F`, `K`. -/
theorem casimir_commute (h : IsRep v d wt E F) :
    Commute (casimir v d wt E F) E ∧ Commute (casimir v d wt E F) F ∧
      Commute (casimir v d wt E F) (kMat v wt) := by
  refine ⟨casimir_commute_E h, ?_, ?_⟩
  · have := casimir_commute_E h.swap
    rwa [casimir_swap h] at this
  · have hK : Commute (kMat v wt) (kMat v⁻¹ wt) := by
      rw [Commute, SemiconjBy, h.rel.K_mul_Kinv, h.rel.Kinv_mul_K]
    have hFE : Commute (F * E) (kMat v wt) := by
      rw [Commute, SemiconjBy]
      symm
      rw [← mul_assoc, h.rel.K_mul_F, smul_mul_assoc, mul_assoc, h.rel.K_mul_E, mul_smul_comm,
        smul_smul, mul_comm, Rel.sq_mul_inv_sq, one_smul, mul_assoc]
    unfold casimir
    exact hFE.add_left
      ((((Commute.refl _).smul_left _).add_left (hK.symm.smul_left _)).smul_left _)

/-- The Casimir operator on a vector of weight `μ` is `E F` plus its value for `-μ`. -/
theorem mulVec_casimir_of_mem' (h : IsRep v d wt E F) {μ : ℤ} {x : I → 𝕜}
    (hx : x ∈ weightSpace 𝕜 wt μ) :
    (casimir v d wt E F).mulVec x = E.mulVec (F.mulVec x) + casimirValue v d (-μ) • x := by
  rw [← casimir_swap h]
  exact mulVec_casimir_of_mem (by rwa [weightSpace_neg])

/-- (M2a) The Casimir operator acts on a highest weight vector of weight `μ` by
`casimirValue μ`. -/
theorem mulVec_casimir_of_mem_hwSpace (_h : IsRep v d wt E F) {μ : ℤ} {x : I → 𝕜}
    (hx : x ∈ hwSpace wt E μ) :
    (casimir v d wt E F).mulVec x = casimirValue v d μ • x := by
  have hE : E.mulVec x = 0 := hx.2
  rw [mulVec_casimir_of_mem hx.1, hE, Matrix.mulVec_zero, zero_add]

/-- The values of the Casimir operator for `a` and `b` agree only if `a = b` or
`a + b = -2`. -/
theorem IsRep.eq_or_of_casimirValue_eq (h : IsRep v d wt E F) {a b : ℤ}
    (hab : casimirValue v d a = casimirValue v d b) : a = b ∨ a + b = -2 := by
  unfold casimirValue at hab
  have h1 := mul_left_cancel₀ (pow_ne_zero 2 h.d_ne_zero) hab
  have h2 : (((v ^ (a + 1) : 𝕜ˣ) : 𝕜) - ((v ^ (b + 1) : 𝕜ˣ) : 𝕜)) *
      (((v ^ (a + 1) : 𝕜ˣ) : 𝕜) * ((v ^ (b + 1) : 𝕜ˣ) : 𝕜) - 1) = 0 := by
    have ea := val_zpow_mul_neg v (a + 1)
    have eb := val_zpow_mul_neg v (b + 1)
    linear_combination ((v ^ (a + 1) : 𝕜ˣ) : 𝕜) * ((v ^ (b + 1) : 𝕜ˣ) : 𝕜) * h1 -
      ((v ^ (b + 1) : 𝕜ˣ) : 𝕜) * ea + ((v ^ (a + 1) : 𝕜ˣ) : 𝕜) * eb
  rcases mul_eq_zero.mp h2 with h3 | h3
  · left
    have h4 : v ^ (a + 1 - (b + 1)) = 1 := by
      rw [zpow_sub, Units.ext (sub_eq_zero.mp h3), mul_inv_cancel]
    have := h.generic _ h4
    omega
  · right
    have h4 : v ^ (a + 1 + (b + 1)) = 1 := by
      rw [zpow_add]
      exact Units.ext (by rw [Units.val_mul, Units.val_one]; exact sub_eq_zero.mp h3)
    have := h.generic _ h4
    omega

/-- (M2a) An operator that commutes with `E` and `K` preserves the highest weight vectors. -/
theorem mulVec_mem_hwSpace (h : IsRep v d wt E F) {M : Matrix I I 𝕜} (hME : Commute M E)
    (hMK : Commute M (kMat v wt)) (μ : ℤ) :
    ∀ x ∈ hwSpace wt E μ, M.mulVecLin x ∈ hwSpace wt E μ := by
  intro x hx
  refine ⟨mulVec_mem_weightSpace_of_commute h.generic hMK hx.1, ?_⟩
  have hE : E.mulVec x = 0 := hx.2
  change E.mulVec (M.mulVec x) = 0
  rw [Matrix.mulVec_mulVec, ← hME.eq, ← Matrix.mulVec_mulVec, hE, Matrix.mulVec_zero]

/-- (M2a) A non-zero highest weight vector of weight `μ` on which the Casimir operator has the
value of the weight `l ≥ 0` has weight `μ = l`. -/
theorem eq_of_mem_hwSpace_of_mulVec_casimir (h : IsRep v d wt E F) {μ : ℤ} {l : ℕ} {x : I → 𝕜}
    (hx : x ∈ hwSpace wt E μ) (hx0 : x ≠ 0)
    (hC : (casimir v d wt E F).mulVec x = casimirValue v d l • x) : μ = l := by
  obtain ⟨m, hm, -⟩ := exists_eq_natCast_of_mem_hwSpace h hx hx0
  rw [mulVec_casimir_of_mem_hwSpace h hx] at hC
  have h1 : casimirValue v d μ = casimirValue v d l := by
    by_contra hne
    have h2 : (casimirValue v d μ - casimirValue v d l) • x = 0 := by rw [sub_smul, hC, sub_self]
    exact hx0 ((smul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hne))
  rcases h.eq_or_of_casimirValue_eq h1 with h2 | h2
  · exact h2
  · omega

/-- A vector of weight `ν` on which the Casimir operator has a value different from its values
for the weights `ν`, `ν + 2`, `ν + 4`, … is zero. -/
theorem eq_zero_of_mulVec_casimir (h : IsRep v d wt E F) (N : ℕ) :
    ∀ ν : ℤ, (∀ a, wt a < ν + 2 * N) → ∀ {u : I → 𝕜}, u ∈ weightSpace 𝕜 wt ν → ∀ {c : 𝕜},
      (casimir v d wt E F).mulVec u = c • u → (∀ i : ℕ, c ≠ casimirValue v d (ν + 2 * i)) →
      u = 0 := by
  induction N with
  | zero =>
    intro ν hν u hu c _ _
    exact eq_zero_of_mem_weightSpace hu fun a => by have := hν a; push_cast at this; omega
  | succ N ih =>
    intro ν hν u hu c hC hc
    have h1 : E.mulVec u = 0 := by
      refine ih (ν + 2) (fun a => by have := hν a; push_cast at this ⊢; omega) (mulVec_E_mem h hu)
        (c := c) ?_ fun i => ?_
      · rw [Matrix.mulVec_mulVec, (casimir_commute_E h).eq, ← Matrix.mulVec_mulVec, hC,
          Matrix.mulVec_smul]
      · have := hc (i + 1)
        rwa [show ν + 2 * ((i + 1 : ℕ) : ℤ) = ν + 2 + 2 * (i : ℤ) by push_cast; ring] at this
    rw [mulVec_casimir_of_mem hu, h1, Matrix.mulVec_zero, zero_add] at hC
    have h2 : (casimirValue v d ν - c) • u = 0 := by rw [sub_smul, hC, sub_self]
    have h3 := hc 0
    rw [Nat.cast_zero, mul_zero, add_zero] at h3
    exact (smul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr (Ne.symm h3))

omit [DecidableEq I] in
/-- The weights are bounded above. -/
theorem exists_forall_wt_lt (wt : I → ℤ) (ν : ℤ) : ∃ N : ℕ, ∀ a, wt a < ν + 2 * N := by
  obtain ⟨b, hb⟩ := (Set.finite_range wt).bddAbove
  refine ⟨(b - ν).toNat + 1, fun a => ?_⟩
  have := hb (Set.mem_range_self a)
  push_cast
  omega

/-- `E F` is injective on the vectors of weight `ν ≥ 1`. -/
theorem eq_zero_of_mulVec_E_mulVec_F (h : IsRep v d wt E F) {ν : ℤ} (hν : 1 ≤ ν) {u : I → 𝕜}
    (hu : u ∈ weightSpace 𝕜 wt ν) (hEF : E.mulVec (F.mulVec u) = 0) : u = 0 := by
  obtain ⟨N, hN⟩ := exists_forall_wt_lt wt ν
  have hC := mulVec_casimir_of_mem' h hu
  rw [hEF, zero_add] at hC
  refine eq_zero_of_mulVec_casimir h N ν hN hu hC fun i hi => ?_
  rcases h.eq_or_of_casimirValue_eq hi with h1 | h1 <;> omega

/-- `E F` maps the vectors of weight `ν ≥ 1` onto themselves. -/
theorem exists_mulVec_E_mulVec_F_eq (h : IsRep v d wt E F) {ν : ℤ} (hν : 1 ≤ ν) {y : I → 𝕜}
    (hy : y ∈ weightSpace 𝕜 wt ν) :
    ∃ u ∈ weightSpace 𝕜 wt ν, E.mulVec (F.mulVec u) = y := by
  have hmap : ∀ x ∈ weightSpace 𝕜 wt ν, (E * F).mulVecLin x ∈ weightSpace 𝕜 wt ν := by
    intro x hx
    have := mulVec_E_mem h (mulVec_F_mem h hx)
    rw [sub_add_cancel] at this
    rwa [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec]
  have hinj : Function.Injective ((E * F).mulVecLin.restrict hmap) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h1 := congrArg Subtype.val hx
    rw [LinearMap.coe_restrict_apply, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec] at h1
    exact Subtype.ext (eq_zero_of_mulVec_E_mulVec_F h hν x.2 h1)
  obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective.mp hinj) ⟨y, hy⟩
  have h1 := congrArg Subtype.val hu
  rw [LinearMap.coe_restrict_apply, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec] at h1
  exact ⟨u.1, u.2, h1⟩

/-- (M2a) `E` maps the vectors of weight `μ ≥ -1` onto the vectors of weight `μ + 2`. -/
theorem exists_mulVec_E_eq (h : IsRep v d wt E F) {μ : ℤ} (hμ : -1 ≤ μ) {y : I → 𝕜}
    (hy : y ∈ weightSpace 𝕜 wt (μ + 2)) : ∃ x ∈ weightSpace 𝕜 wt μ, E.mulVec x = y := by
  obtain ⟨u, hu, hEF⟩ := exists_mulVec_E_mulVec_F_eq h (by omega) hy
  have := mulVec_F_mem h hu
  rw [add_sub_cancel_right] at this
  exact ⟨F.mulVec u, this, hEF⟩

/-- (M2a) For `μ ≥ -1` the vectors of weight `μ` are the direct sum of the highest weight
vectors and the image under `F` of the vectors of weight `μ + 2`. -/
theorem isCompl_hwSpace_map_F (h : IsRep v d wt E F) {μ : ℤ} (hμ : -1 ≤ μ) :
    hwSpace wt E μ ⊓ (weightSpace 𝕜 wt (μ + 2)).map F.mulVecLin = ⊥ ∧
      hwSpace wt E μ ⊔ (weightSpace 𝕜 wt (μ + 2)).map F.mulVecLin = weightSpace 𝕜 wt μ := by
  have hF : ∀ u ∈ weightSpace 𝕜 wt (μ + 2), F.mulVec u ∈ weightSpace 𝕜 wt μ := by
    intro u hu
    have := mulVec_F_mem h hu
    rwa [add_sub_cancel_right] at this
  constructor
  · rw [Submodule.eq_bot_iff]
    rintro x ⟨hx, y, hy, rfl⟩
    have hE : E.mulVec (F.mulVec y) = 0 := hx.2
    rw [Matrix.mulVecLin_apply, eq_zero_of_mulVec_E_mulVec_F h (by omega) hy hE,
      Matrix.mulVec_zero]
  · apply le_antisymm
    · refine sup_le inf_le_left ?_
      rintro x ⟨y, hy, rfl⟩
      exact hF y hy
    · intro x hx
      obtain ⟨u, hu, hEF⟩ := exists_mulVec_E_mulVec_F_eq h (by omega) (mulVec_E_mem h hx)
      refine Submodule.mem_sup.mpr ⟨x - F.mulVec u, ⟨Submodule.sub_mem _ hx (hF u hu), ?_⟩,
        F.mulVec u, ⟨u, hu, rfl⟩, sub_add_cancel _ _⟩
      change E.mulVec (x - F.mulVec u) = 0
      rw [Matrix.mulVec_sub, hEF, sub_self]

/-! ### The eigenspaces of the Casimir operator -/

/-- `F` preserves the sum of the eigenspaces of the Casimir operator. -/
theorem mulVec_F_mem_iSup_eigenspace (h : IsRep v d wt E F) {x : I → 𝕜}
    (hx : x ∈ ⨆ l : ℕ,
      Module.End.eigenspace (casimir v d wt E F).mulVecLin (casimirValue v d l)) :
    F.mulVec x ∈ ⨆ l : ℕ,
      Module.End.eigenspace (casimir v d wt E F).mulVecLin (casimirValue v d l) := by
  refine Submodule.iSup_induction _ (motive := fun x => F.mulVec x ∈ ⨆ l : ℕ,
    Module.End.eigenspace (casimir v d wt E F).mulVecLin (casimirValue v d l)) hx ?_ ?_ ?_
  · intro l x hx
    refine Submodule.mem_iSup_of_mem l ?_
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply] at hx ⊢
    rw [Matrix.mulVec_mulVec, (casimir_commute h).2.1.eq, ← Matrix.mulVec_mulVec, hx,
      Matrix.mulVec_smul]
  · rw [Matrix.mulVec_zero]
    exact Submodule.zero_mem _
  · intro x y hx hy
    rw [Matrix.mulVec_add]
    exact Submodule.add_mem _ hx hy

/-- The vectors of weight `μ ≥ -1` are sums of eigenvectors of the Casimir operator. -/
theorem weightSpace_le_iSup_eigenspace_aux (h : IsRep v d wt E F) (N : ℕ) :
    ∀ μ : ℤ, (∀ a, wt a < μ + 2 * N) → -1 ≤ μ →
      weightSpace 𝕜 wt μ ≤ ⨆ l : ℕ,
        Module.End.eigenspace (casimir v d wt E F).mulVecLin (casimirValue v d l) := by
  induction N with
  | zero =>
    intro μ hμ _ x hx
    rw [eq_zero_of_mem_weightSpace hx fun a => by have := hμ a; push_cast at this; omega]
    exact Submodule.zero_mem _
  | succ N ih =>
    intro μ hμ hμ1 x hx
    rw [← (isCompl_hwSpace_map_F h hμ1).2] at hx
    obtain ⟨y, hy, z, ⟨u, hu, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hx
    refine Submodule.add_mem _ ?_ ?_
    · by_cases hy0 : y = 0
      · rw [hy0]
        exact Submodule.zero_mem _
      · obtain ⟨m, hm, -⟩ := exists_eq_natCast_of_mem_hwSpace h hy hy0
        refine Submodule.mem_iSup_of_mem m ?_
        rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply,
          mulVec_casimir_of_mem_hwSpace h hy, hm]
    · exact mulVec_F_mem_iSup_eigenspace h
        (ih (μ + 2) (fun a => by have := hμ a; push_cast at this ⊢; omega) (by omega) hu)

/-- The vectors of any weight are sums of eigenvectors of the Casimir operator. -/
theorem weightSpace_le_iSup_eigenspace (h : IsRep v d wt E F) (μ : ℤ) :
    weightSpace 𝕜 wt μ ≤ ⨆ l : ℕ,
      Module.End.eigenspace (casimir v d wt E F).mulVecLin (casimirValue v d l) := by
  by_cases hμ : -1 ≤ μ
  · obtain ⟨N, hN⟩ := exists_forall_wt_lt wt μ
    exact weightSpace_le_iSup_eigenspace_aux h N μ hN hμ
  · obtain ⟨N, hN⟩ := exists_forall_wt_lt (fun a => -wt a) (-μ)
    have := weightSpace_le_iSup_eigenspace_aux h.swap N (-μ) hN (by omega)
    rwa [weightSpace_neg, casimir_swap h] at this

/-- (M2a) The Casimir operator is diagonalisable, with the values of the weights `l ≥ 0`. -/
theorem iSup_eigenspace_casimir (h : IsRep v d wt E F) :
    ⨆ l : ℕ, Module.End.eigenspace (casimir v d wt E F).mulVecLin (casimirValue v d l) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [pi_eq_sum_univ x]
  refine Submodule.sum_mem _ fun a _ =>
    Submodule.smul_mem _ _ (weightSpace_le_iSup_eigenspace h (wt a) ?_)
  intro b hb
  have hab : a ≠ b := fun hab => hb (by rw [hab])
  exact if_neg hab

/-- An operator that commutes with `F` and is the scalar `t` on the highest weight vectors of
weight `l` is the scalar `t` on the vectors of a weight `μ ≥ 0` on which the Casimir operator has
the value of `l`. -/
theorem mulVec_eq_smul_aux (h : IsRep v d wt E F) {M : Matrix I I 𝕜} (hMF : Commute M F) {l : ℕ}
    {t : 𝕜} (hM : ∀ x ∈ hwSpace wt E l, M.mulVec x = t • x) (N : ℕ) :
    ∀ μ : ℤ, (∀ a, wt a < μ + 2 * N) → 0 ≤ μ → ∀ {x : I → 𝕜}, x ∈ weightSpace 𝕜 wt μ →
      (casimir v d wt E F).mulVec x = casimirValue v d l • x → M.mulVec x = t • x := by
  induction N with
  | zero =>
    intro μ hμ _ x hx _
    rw [eq_zero_of_mem_weightSpace hx fun a => by have := hμ a; push_cast at this; omega,
      Matrix.mulVec_zero, smul_zero]
  | succ N ih =>
    intro μ hμ hμ0 x hx hC
    have hFE : F.mulVec (E.mulVec x) = (casimirValue v d l - casimirValue v d μ) • x := by
      rw [mulVec_casimir_of_mem hx] at hC
      rw [sub_smul, ← hC, add_sub_cancel_right]
    by_cases hl : μ = l
    · have hE : E.mulVec x = 0 := by
        refine eq_zero_of_mulVec_F_eq_zero h (μ := μ + 2) (by omega) (mulVec_E_mem h hx) ?_
        rw [hFE, hl, sub_self, zero_smul]
      exact hM x ⟨by rwa [← hl], hE⟩
    · have hne : casimirValue v d l - casimirValue v d μ ≠ 0 := by
        rw [sub_ne_zero]
        intro hcc
        rcases h.eq_or_of_casimirValue_eq hcc with h1 | h1 <;> omega
      have hy : M.mulVec (E.mulVec x) = t • E.mulVec x := by
        refine ih (μ + 2) (fun a => by have := hμ a; push_cast at this ⊢; omega) (by omega)
          (mulVec_E_mem h hx) ?_
        rw [Matrix.mulVec_mulVec, (casimir_commute_E h).eq, ← Matrix.mulVec_mulVec, hC,
          Matrix.mulVec_smul]
      have h1 : (casimirValue v d l - casimirValue v d μ) • M.mulVec x =
          (casimirValue v d l - casimirValue v d μ) • (t • x) := by
        rw [← Matrix.mulVec_smul, ← hFE, Matrix.mulVec_mulVec, hMF.eq, ← Matrix.mulVec_mulVec, hy,
          Matrix.mulVec_smul, hFE, smul_comm]
      exact smul_right_injective _ hne h1

/-- The projection to the vectors of weight `μ`: the diagonal matrix with the entry `1` at the
indices of weight `μ` and `0` elsewhere. -/
def weightProj (𝕜 : Type*) [Field 𝕜] (wt : I → ℤ) (μ : ℤ) : Matrix I I 𝕜 :=
  Matrix.diagonal fun a => if wt a = μ then 1 else 0

/-- The projection to the vectors of weight `μ` has its values among them. -/
theorem weightProj_mulVec_mem (wt : I → ℤ) (μ : ℤ) (x : I → 𝕜) :
    (weightProj 𝕜 wt μ).mulVec x ∈ weightSpace 𝕜 wt μ := by
  intro a ha
  rw [weightProj, Matrix.mulVec_diagonal, if_neg ha, zero_mul]

/-- A vector is the sum of its projections to the weights. -/
theorem sum_weightProj_mulVec (wt : I → ℤ) (x : I → 𝕜) :
    ∑ μ ∈ Finset.univ.image wt, (weightProj 𝕜 wt μ).mulVec x = x := by
  funext a
  rw [Finset.sum_apply, Finset.sum_eq_single (wt a)]
  · rw [weightProj, Matrix.mulVec_diagonal, if_pos rfl, one_mul]
  · intro μ _ hne
    rw [weightProj, Matrix.mulVec_diagonal, if_neg (Ne.symm hne), zero_mul]
  · intro hna
    exact absurd (Finset.mem_image_of_mem wt (Finset.mem_univ a)) hna

/-- An operator that commutes with `K` commutes with the projections to the weights. -/
theorem commute_weightProj (hv : ∀ a : ℤ, v ^ a = 1 → a = 0) {M : Matrix I I 𝕜}
    (hMK : Commute M (kMat v wt)) (μ : ℤ) : Commute M (weightProj 𝕜 wt μ) := by
  ext b a
  rw [weightProj, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h0 : M b a = 0
  · rw [h0, zero_mul, mul_zero]
  · have h1 := congrFun (congrFun hMK.eq b) a
    rw [kMat, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm] at h1
    have h2 : v ^ (wt a - wt b) = 1 := by
      rw [zpow_sub, Units.ext (mul_right_cancel₀ h0 h1), mul_inv_cancel]
    rw [sub_eq_zero.mp (hv _ h2), mul_comm]

/-- (M2a) An operator that commutes with `E`, `F`, `K` and is the scalar `t` on the highest
weight vectors of weight `l` is the scalar `t` on the whole eigenspace of the Casimir operator
for the value of `l`. -/
theorem mulVec_eq_smul_of_mulVec_casimir (h : IsRep v d wt E F) {M : Matrix I I 𝕜}
    (hME : Commute M E) (hMF : Commute M F) (_hMK : Commute M (kMat v wt)) {l : ℕ} {t : 𝕜}
    (hM : ∀ x ∈ hwSpace wt E l, M.mulVec x = t • x) {x : I → 𝕜}
    (hx : (casimir v d wt E F).mulVec x = casimirValue v d l • x) : M.mulVec x = t • x := by
  have hM' : ∀ y ∈ hwSpace (fun a => -wt a) F l, M.mulVec y = t • y := by
    intro y hy
    obtain ⟨h1, h2⟩ := mulVec_E_pow_mul_F_pow h.swap hy
    have hy1 : y ∈ weightSpace 𝕜 wt (-(l : ℤ)) := by
      have := hy.1
      rwa [← neg_neg (l : ℤ), weightSpace_neg] at this
    have hz : (E ^ l).mulVec y ∈ hwSpace wt E l := by
      refine ⟨?_, ?_⟩
      · have := mulVec_E_pow_mem h l hy1
        rwa [show -(l : ℤ) + 2 * l = l by ring] at this
      · change E.mulVec ((E ^ l).mulVec y) = 0
        rw [Matrix.mulVec_mulVec, ← pow_succ']
        exact h2
    have h3 := hM _ hz
    have h4 : qFactorial v l ^ 2 • M.mulVec y = qFactorial v l ^ 2 • (t • y) := by
      rw [← Matrix.mulVec_smul, ← h1, ← Matrix.mulVec_mulVec y, Matrix.mulVec_mulVec _ M,
        (hMF.pow_right l).eq, ← Matrix.mulVec_mulVec, h3, Matrix.mulVec_smul,
        Matrix.mulVec_mulVec, h1, smul_comm]
    exact smul_right_injective _ (pow_ne_zero 2 (h.qFactorial_ne_zero l)) h4
  have hP : ∀ μ : ℤ, M.mulVec ((weightProj 𝕜 wt μ).mulVec x) =
      t • (weightProj 𝕜 wt μ).mulVec x := by
    intro μ
    have hmem := weightProj_mulVec_mem wt μ x
    have hC : (casimir v d wt E F).mulVec ((weightProj 𝕜 wt μ).mulVec x) =
        casimirValue v d l • (weightProj 𝕜 wt μ).mulVec x := by
      rw [Matrix.mulVec_mulVec, (commute_weightProj h.generic (casimir_commute h).2.2 μ).eq,
        ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_smul]
    by_cases hμ : 0 ≤ μ
    · obtain ⟨N, hN⟩ := exists_forall_wt_lt wt μ
      exact mulVec_eq_smul_aux h hMF hM N μ hN hμ hmem hC
    · obtain ⟨N, hN⟩ := exists_forall_wt_lt (fun a => -wt a) (-μ)
      refine mulVec_eq_smul_aux h.swap hME hM' N (-μ) hN (by omega) (by rwa [weightSpace_neg]) ?_
      rwa [casimir_swap h]
  calc M.mulVec x = M.mulVec (∑ μ ∈ Finset.univ.image wt, (weightProj 𝕜 wt μ).mulVec x) := by
        rw [sum_weightProj_mulVec]
    _ = ∑ μ ∈ Finset.univ.image wt, M.mulVec ((weightProj 𝕜 wt μ).mulVec x) :=
        Matrix.mulVec_sum _ _ _
    _ = ∑ μ ∈ Finset.univ.image wt, t • (weightProj 𝕜 wt μ).mulVec x :=
        Finset.sum_congr rfl fun μ _ => hP μ
    _ = t • x := by rw [← Finset.smul_sum, sum_weightProj_mulVec]

end QuantumGroup.Sl2Weight
