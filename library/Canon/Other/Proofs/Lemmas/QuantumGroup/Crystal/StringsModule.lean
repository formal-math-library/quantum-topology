import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Strings
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Regular

/-!
# Strings in a degree of `V(λ)`

A vector of degree `ν` is `∑_{m ≤ ν i} F_i^(m) u_m` with `u_m` of degree `ν - m α_i` killed by
`E_i` and of weight at least `m` at `i`. On these sums the Kashiwara operators shift `m`,
different `m` are orthogonal for the polarisation, and the norm of `F_i^(a) u` is that of `u`
times a factor congruent to one modulo `q` when `a` is at most the weight of `u`.

## Main statements

* `Canon.QuantumGroup.exists_isString`
* `Canon.QuantumGroup.IsString.polarisation_eq`
* `Canon.QuantumGroup.IsString.isSmall_polarisation_kashiwaraF_sub`: `f̃ i` and `ẽ i` are adjoint
  modulo `q`.
* `Canon.QuantumGroup.span_latticePart`: the word vectors of a degree span it.
-/

noncomputable section

open Finset
open Finsupp (single)

namespace Canon.QuantumGroup

open VermaModule StringDecomposition
open NegativeHalf (wordWeight)

variable {I : Type*} {D : CartanDatum I} {n : I → ℕ} {i : I} {k : ℤ} {ν : I →₀ ℕ}
  {x y u v : HighestWeightModule D n} {c c' : ℕ → HighestWeightModule D n}

/-! ### Strings at one index -/

lemma dividedF_zero_smul (i : I) (u : HighestWeightModule D n) :
    (dividedF i 0 : QuantumGroup D.rootLattice qVar) • u = u := by
  simp [dividedF, qFactorial_zero]

lemma dividedF_smul_mem_weightLine (hv : v ∈ weightLine D (HighestWeightModule D n) i k) (m : ℕ) :
    (dividedF i m : QuantumGroup D.rootLattice qVar) • v ∈ weightLine D (HighestWeightModule D n) i
        (k - 2 * m) := by
  rw [dividedF, smul_assoc, ← actionMap_pow]
  exact Submodule.smul_mem _ _ (pow_mem (fun j x hx => F_mem_weightLine i j hx) hv m)

lemma exists_actionMap_pow_eq_zero (i : I) (v : HighestWeightModule D n) :
    (∃ m, (actionMap (D := D) (HighestWeightModule D n) (E i) ^ m) v = 0) ∧
      ∃ m, (actionMap (D := D) (HighestWeightModule D n) (F i) ^ m) v = 0 := by
  simpa only [actionMap_pow] using (highestWeightModule_isIntegrable D n).2 i v

lemma sum_weightBracket_eq (i : I) (k : ℤ) (b : ℕ) :
    ∑ s ∈ range (b + 1), weightBracket D i (k - 2 * s) =
      qNat (qVar ^ D.d i) (b + 1) * weightBracket D i (k - b) := by
  have h := sum_weightBracket_mul (qVar ^ D.d i) k (b + 1)
  have hn := sub_inv_mul_qNat (qVar ^ D.d i) (b + 1)
  have hd := qGap_ne_zero (QuantumGroup.parameterIsGeneric_qVar (D := D) i) one_ne_zero
  rw [zpow_one, zpow_neg, zpow_one] at hd
  rw [← hn, zpow_neg_one, show k + 1 - ((b + 1 : ℕ) : ℤ) = k - b by push_cast; ring,
    mul_assoc] at h
  simp only [weightBracket, ← mul_sum]
  rw [mul_left_cancel₀ hd h]
  ring

lemma E_dividedF_succ_smul (hv : v ∈ weightLine D (HighestWeightModule D n) i k)
    (he : (E i : QuantumGroup D.rootLattice qVar) • v = 0) (b : ℕ) :
    (E i : QuantumGroup D.rootLattice qVar) • (dividedF i (b + 1) : QuantumGroup D.rootLattice qVar)
        • v =
      weightBracket D i (k - b) • (dividedF i b : QuantumGroup D.rootLattice qVar) • v := by
  have h := triple_e_pow_succ (e := actionMap (D := D) (HighestWeightModule D n) (E i))
      (f := actionMap (D := D) (HighestWeightModule D n) (F i))
    (b := weightBracket D i) (fun j x hx => F_mem_weightLine i j hx)
    (fun j x hx => E_F_weightLine i j hx) hv
    (by rw [show actionMap (D := D) (HighestWeightModule D n) (E i) v = 0 from he, map_zero]) b
  rw [actionMap_pow, actionMap_pow, sum_weightBracket_eq] at h
  rw [dividedF, dividedF, smul_assoc, smul_assoc, smul_comm (E i : QuantumGroup D.rootLattice qVar),
    show (E i : QuantumGroup D.rootLattice qVar) • F i ^ (b + 1) • v = _ from h, smul_smul,
        smul_smul, qFactorial_succ]
  congr 1
  have := NegativeHalf.qNat_qVar_pow_ne_zero (D := D) i b
  field_simp

lemma dividedF_smul_eq_zero (hv : v ∈ weightLine D (HighestWeightModule D n) i k)
    (he : (E i : QuantumGroup D.rootLattice qVar) • v = 0) {m : ℕ}
    (hm : k < m) : (dividedF i m : QuantumGroup D.rootLattice qVar) • v = 0 := by
  have h := eq_zero_or_pow_eq_zero (e := actionMap (D := D) (HighestWeightModule D n) (E i))
    (f := actionMap (D := D) (HighestWeightModule D n) (F i))
        (W := weightLine D (HighestWeightModule D n) i) (b := weightBracket D i)
    (fun j x hx => F_mem_weightLine i j hx) (fun j x hx => E_F_weightLine i j hx)
    (weightBracket_sum_eq_zero i) (fun x => (exists_actionMap_pow_eq_zero i x).2) hv
    (by rw [show actionMap (D := D) (HighestWeightModule D n) (E i) v = 0 from he, map_zero])
  rcases h with rfl | ⟨j, hj, hz⟩
  · rw [smul_zero]
  · rw [actionMap_pow] at hz
    obtain ⟨d, rfl⟩ : ∃ d, m = d + (j + 1) := ⟨m - (j + 1), by omega⟩
    rw [dividedF, smul_assoc, pow_add, mul_smul, hz, smul_zero, smul_zero]

lemma adjointF_smul_eq_zero (he : (E i : QuantumGroup D.rootLattice qVar) • u = 0) : adjointF D i •
    u = 0 := by
  have h : (((qVar ^ D.d i) ^ D.a i i : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
      (E i : QuantumGroup D.rootLattice qVar) • (Ki i : QuantumGroup D.rootLattice qVar) • u =
        0 := by
    rw [← mul_smul, ← smul_assoc, ← Ki_mul_E, mul_smul, he, smul_zero]
  rw [adjointF, smul_assoc, mul_smul, (smul_eq_zero.1 h).resolve_left (Units.ne_zero _), smul_zero]

variable (D) in
/-- The factor `∏_{j < a} (1 - q_i^(2 (k - j))) / (1 - q_i^(2 (j + 1)))` by which `F_i^(a)`
multiplies the norm of a vector of weight `k` killed by `E_i`. -/
def stringNorm (i : I) (k : ℤ) (a : ℕ) : RatFunc ℚ :=
  ∏ j ∈ range a, (1 - ((qVar ^ (2 * (D.d i : ℤ) * (k - j)) : (RatFunc ℚ)ˣ) : RatFunc ℚ)) *
    (1 - RatFunc.X ^ (2 * D.d i * (j + 1)))⁻¹

@[simp] lemma stringNorm_zero (i : I) (k : ℤ) : stringNorm D i k 0 = 1 := by simp [stringNorm]

lemma inv_qNat_mul_weightBracket (i : I) (k : ℤ) (a : ℕ) :
    (qNat (qVar ^ D.d i) (a + 1))⁻¹ *
        (((qVar ^ D.d i) ^ (1 + (k - 2 * (a + 1 : ℕ))) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
        weightBracket D i (k - a) =
      (1 - ((qVar ^ (2 * (D.d i : ℤ) * (k - a)) : (RatFunc ℚ)ˣ) : RatFunc ℚ)) *
        (1 - RatFunc.X ^ (2 * D.d i * (a + 1)))⁻¹ := by
  have hn := NegativeHalf.qNat_qVar_pow_ne_zero (D := D) i a
  have hd := qGap_ne_zero (QuantumGroup.parameterIsGeneric_qVar (D := D) i) one_ne_zero
  rw [zpow_one, zpow_neg, zpow_one] at hd
  have hs := sub_inv_mul_qNat (qVar ^ D.d i) (a + 1)
  have hg := qGap_ne_zero (QuantumGroup.parameterIsGeneric_qVar (D := D) i) (n := ((a + 1 : ℕ) : ℤ))
    (by omega)
  set t := qVar ^ D.d i with ht
  have e : ∀ z : ℤ, qVar ^ (2 * (D.d i : ℤ) * z) = t ^ (2 * z) := fun z => by
    rw [ht, ← zpow_natCast qVar (D.d i), ← zpow_mul]; ring_nf
  have eX : (RatFunc.X : RatFunc ℚ) ^ (2 * D.d i * (a + 1)) =
      ((t ^ (2 * ((a + 1 : ℕ) : ℤ)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
    rw [← coe_qVar, ← Units.val_pow_eq_pow_val, ← e]
    norm_cast
  have hu : ∀ p r : ℤ, ((t ^ p : (RatFunc ℚ)ˣ) : RatFunc ℚ) * ((t ^ r : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
      ((t ^ (p + r) : (RatFunc ℚ)ˣ) : RatFunc ℚ) := fun p r => by
    rw [← Units.val_mul, ← zpow_add]
  have hden : (1 : RatFunc ℚ) - RatFunc.X ^ (2 * D.d i * (a + 1)) ≠ 0 :=
    NegativeHalf.one_sub_qVar_pow_ne_zero (by have := D.d_pos i; positivity)
  rw [eX] at hden ⊢
  rw [weightBracket, commutatorScalar, ← ht, e, show (qNat t (a + 1))⁻¹ *
      ((t ^ (1 + (k - 2 * (a + 1 : ℕ))) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
      ((((t : (RatFunc ℚ)ˣ) : RatFunc ℚ) - ((t⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ))⁻¹ *
        (((t ^ (k - a) : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
          ((t ^ (-(k - a)) : (RatFunc ℚ)ˣ) : RatFunc ℚ))) =
      ((((t : (RatFunc ℚ)ˣ) : RatFunc ℚ) - ((t⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ)) *
        qNat t (a + 1))⁻¹ * (((t ^ (1 + (k - 2 * (a + 1 : ℕ))) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
        (((t ^ (k - a) : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
          ((t ^ (-(k - a)) : (RatFunc ℚ)ˣ) : RatFunc ℚ))) by rw [mul_inv]; ring, hs,
    inv_mul_eq_iff_eq_mul₀ hg, ← mul_assoc, eq_mul_inv_iff_mul_eq₀ hden]
  simp only [mul_sub, sub_mul, mul_one, hu]
  push_cast
  ring_nf

lemma dividedF_succ_smul (i : I) (a : ℕ) (u : HighestWeightModule D n) :
    (dividedF i (a + 1) : QuantumGroup D.rootLattice qVar) • u =
    (qNat (qVar ^ D.d i) (a + 1))⁻¹ • (F i : QuantumGroup D.rootLattice qVar) •
        (dividedF i a : QuantumGroup D.rootLattice qVar) • u := by
  rw [dividedF, dividedF, smul_assoc, smul_assoc, smul_comm (F i : QuantumGroup D.rootLattice qVar),
      smul_smul, qFactorial_succ,
    mul_inv, pow_succ', mul_smul (F i : QuantumGroup D.rootLattice qVar)
        (F i ^ a : QuantumGroup D.rootLattice qVar) u, mul_comm]

lemma polarisation_dividedF_succ_smul (i : I) (a : ℕ) (u z : HighestWeightModule D n) :
    polarisation D n ((dividedF i (a + 1) : QuantumGroup D.rootLattice qVar) • u) z =
        (qNat (qVar ^ D.d i) (a + 1))⁻¹ *
      polarisation D n ((dividedF i a : QuantumGroup D.rootLattice qVar) • u) (adjointF D i •
        z) := by
  rw [dividedF_succ_smul, map_smul, LinearMap.smul_apply, polarisation_F_smul, smul_eq_mul]

/-- Strings are orthogonal, and the norm is multiplied by `stringNorm`. -/
lemma polarisation_dividedF_smul_dividedF_smul
    (hu : (E i : QuantumGroup D.rootLattice qVar) • u = 0)
    (hv : v ∈ weightLine D (HighestWeightModule D n) i k)
        (he : (E i : QuantumGroup D.rootLattice qVar) • v = 0) (a b : ℕ) :
    polarisation D n ((dividedF i a : QuantumGroup D.rootLattice qVar) • u)
        ((dividedF i b : QuantumGroup D.rootLattice qVar) • v) =
      if a = b then stringNorm D i k a * polarisation D n u v else 0 := by
  induction a generalizing b with
  | zero =>
    rcases b with _ | b
    · simp [dividedF_zero_smul]
    · rw [dividedF_zero_smul, polarisation_comm, polarisation_dividedF_succ_smul,
        adjointF_smul_eq_zero hu, map_zero]
      simp
  | succ a ih =>
    rcases b with _ | b
    · rw [dividedF_zero_smul, polarisation_dividedF_succ_smul, adjointF_smul_eq_zero he]
      simp
    · rw [polarisation_dividedF_succ_smul,
        adjointF_smul_eq i (dividedF_smul_mem_weightLine hv (b + 1)), E_dividedF_succ_smul hv he,
        smul_smul, map_smul, smul_eq_mul, ih]
      rcases eq_or_ne a b with rfl | h
      · rw [if_pos rfl, if_pos rfl, stringNorm, stringNorm, prod_range_succ, ← stringNorm,
          ← mul_assoc, ← mul_assoc, ← mul_assoc, inv_qNat_mul_weightBracket]
        ring
      · simp [h]

lemma isSmall_stringNorm_sub_one (i : I) {k : ℤ} {a : ℕ} (h : (a : ℤ) ≤ k) :
    CrystalLattice.IsSmall (stringNorm D i k a - 1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hd := D.d_pos i
    rw [stringNorm, prod_range_succ, ← stringNorm]
    obtain ⟨j, hj⟩ : ∃ j : ℕ, k - a = j + 1 := ⟨(k - a - 1).toNat, by omega⟩
    refine CrystalLattice.isSmall_mul_sub_one (ih (by omega)) (CrystalLattice.isSmall_mul_sub_one ?_
      (CrystalLattice.isSmall_inv_one_sub_X_pow_sub_one (by positivity)))
    rw [hj, show ((qVar ^ (2 * (D.d i : ℤ) * ((j : ℤ) + 1)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
      RatFunc.X ^ (2 * D.d i * (j + 1)) by
        rw [← coe_qVar, ← Units.val_pow_eq_pow_val, ← zpow_natCast]; push_cast; rfl]
    exact CrystalLattice.isSmall_one_sub_X_pow_sub_one (by positivity)

/-! ### Strings in a degree -/

/-- The vector `x` of degree `ν` is `∑_{m ≤ ν i} F_i^(m) c m`, with `c m` of degree `ν - m α_i`
killed by `E_i` and zero unless its weight at `i` is at least `m`. -/
structure IsString (i : I) (ν : I →₀ ℕ) (x : HighestWeightModule D n)
    (c : ℕ → (HighestWeightModule D n)) : Prop where
  mem : ∀ m, c m ∈ degreeSpace D n (ν - single i m)
  killed : ∀ m, (E i : QuantumGroup D.rootLattice qVar) • c m = 0
  eq_zero : ∀ m, ν i < m → c m = 0
  le_weight : ∀ m, c m ≠ 0 → (m : ℤ) ≤ degreeWeight D n (ν - single i m) i
  sum_eq : x = ∑ m ∈ range (ν i + 1), (dividedF i m : QuantumGroup D.rootLattice qVar) • c m

lemma degreeWeight_add_two_mul {μ : I →₀ ℕ} (h : ∀ l, l ≠ i → μ l = ν l) :
    degreeWeight D n μ i + 2 * μ i = degreeWeight D n ν i + 2 * ν i := by
  classical
  have e : μ = single i (μ i) + ν.erase i := by
    ext l
    rcases eq_or_ne l i with rfl | hl
    · simp
    · simp [hl, h l hl]
  conv_lhs => rw [e]
  conv_rhs => rw [← ν.single_add_erase i]
  simp [degreeWeight_single_add_self]

private lemma exists_isString_of_string {m : ℕ} (hm : m ≤ ν i)
    (hu : u ∈ degreeSpace D n (ν - single i m))
        (he : (E i : QuantumGroup D.rootLattice qVar) • u = 0)
    (hle : (m : ℤ) ≤ degreeWeight D n (ν - single i m) i) :
    ∃ c, IsString i ν ((F i : QuantumGroup D.rootLattice qVar) ^ m • u) c := by
  classical
  refine ⟨fun l => if l = m then qFactorial (qVar ^ D.d i) m • u else 0, fun l => ?_, fun l => ?_,
    fun l hl => ?_, fun l hl => ?_, ?_⟩
  · split_ifs with h
    · subst h
      exact Submodule.smul_mem _ _ hu
    · exact zero_mem _
  · split_ifs with h
    · rw [smul_comm, he, smul_zero]
    · exact smul_zero _
  · simp [show l ≠ m by omega]
  · by_cases h : l = m
    · exact h ▸ hle
    · simp [h] at hl
  · rw [Finset.sum_eq_single_of_mem m (mem_range.2 (by omega)) fun l _ hl => by simp [hl],
      if_pos rfl, dividedF, smul_assoc, smul_comm (F i ^ m : QuantumGroup D.rootLattice qVar),
          smul_smul,
      inv_mul_cancel₀ (NegativeHalf.qFactorial_qVar_pow_ne_zero i m), one_smul]

/-- Every vector of a degree of `V(λ)` is a sum of strings. -/
theorem exists_isString (i : I) (hx : x ∈ degreeSpace D n ν) : ∃ c, IsString i ν x c := by
  classical
  let W : ℤ → Submodule (RatFunc ℚ) (HighestWeightModule D n) := fun k => ⨆ (μ : I →₀ ℕ)
    (_ : (∀ l, l ≠ i → μ l = ν l) ∧ degreeWeight D n μ i = k), degreeSpace D n μ
  have hW : ∀ {k μ}, (∀ l, l ≠ i → μ l = ν l) → degreeWeight D n μ i = k →
      degreeSpace D n μ ≤ W k := fun h1 h2 => le_iSup₂_of_le _ ⟨h1, h2⟩ le_rfl
  have hle : ∀ k, W k ≤ weightLine D (HighestWeightModule D n) i k := fun k =>
    iSup₂_le fun μ h => h.2 ▸ degreeSpace_le_weightLine D n i μ
  have hF : ∀ k, ∀ y ∈ W k, actionMap (D := D) (HighestWeightModule D n) (F i) y ∈ W (k - 2) := fun
      k y hy =>
    (iSup₂_le fun μ h z hz => hW (μ := single i 1 + μ) (fun l hl => by simp [hl, h.1 l hl])
      (by rw [degreeWeight_single_add_self, h.2]; norm_num)
      (F_smul_mem_degreeSpace i hz) :
      W k ≤ (W (k - 2)).comap (actionMap (D := D) (HighestWeightModule D n) (F i))) hy
  have hE : ∀ k, ∀ y ∈ W k, actionMap (D := D) (HighestWeightModule D n) (E i) y ∈ W (k + 2) := fun
      k y hy =>
    (iSup₂_le fun μ h z hz => by
      change (E i : QuantumGroup D.rootLattice qVar) • z ∈ W (k + 2)
      by_cases hμ : μ i = 0
      · rw [E_smul_eq_zero_of_apply_eq_zero i hμ hz]; exact zero_mem _
      · have hs : single i 1 ≤ μ := Finsupp.single_le_iff.2 (by omega)
        refine hW (μ := μ - single i 1) (fun l hl => by simp [hl, h.1 l hl]) ?_
          (E_smul_mem_degreeSpace i (by rwa [add_tsub_cancel_of_le hs]))
        have := degreeWeight_single_add_self D n i 1 (μ - single i 1)
        rw [add_tsub_cancel_of_le hs, h.2] at this
        push_cast at this
        omega :
      W k ≤ (W (k + 2)).comap (actionMap (D := D) (HighestWeightModule D n) (E i))) hy
  have h := mem_span_strings (e := actionMap (D := D) (HighestWeightModule D n) (E i))
      (f := actionMap (D := D) (HighestWeightModule D n) (F i))
    (W := W) (b := weightBracket D i) hF (fun k y hy => E_F_weightLine i k (hle k hy))
    (weightBracket_sum_eq_zero i) (fun y => (exists_actionMap_pow_eq_zero i y).2) hE
    (fun y => (exists_actionMap_pow_eq_zero i y).1) (hW (fun l _ => rfl) rfl hx)
  clear hx
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k, m, u, hu, he, hmk, hk, rfl⟩ := hy
    rw [actionMap_pow]
    by_cases hu0 : u = 0
    · subst hu0
      exact ⟨0, fun _ => zero_mem _, by simp, by simp, by simp, by simp⟩
    have hdeg : ∀ μ : I →₀ ℕ, (∀ l, l ≠ i → μ l = ν l) ∧ degreeWeight D n μ i = k →
        m ≤ ν i ∧ μ = ν - single i m := fun μ h => by
      have := degreeWeight_add_two_mul (D := D) (n := n) h.1
      rw [h.2] at this
      refine ⟨by omega, Finsupp.ext fun l => ?_⟩
      rcases eq_or_ne l i with rfl | hl
      · simp; omega
      · simp [hl, h.1 l hl]
    obtain ⟨μ, hμ⟩ : ∃ μ : I →₀ ℕ, (∀ l, l ≠ i → μ l = ν l) ∧ degreeWeight D n μ i = k := by
      by_contra hne
      push Not at hne
      exact hu0 ((Submodule.mem_bot _).1 (SetLike.le_def.1
        (iSup₂_le fun μ h => absurd h.2 (hne μ h.1) :
          W k ≤ (⊥ : Submodule (RatFunc ℚ) (HighestWeightModule D n))) hu))
    obtain ⟨hm, rfl⟩ := hdeg μ hμ
    exact exists_isString_of_string hm (SetLike.le_def.1
      (iSup₂_le fun μ h => (hdeg μ h).2 ▸ le_rfl : W k ≤ degreeSpace D n (ν - single i m)) hu)
      he (hμ.2 ▸ hmk)
  | zero => exact ⟨0, fun _ => zero_mem _, by simp, by simp, by simp, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨c', hc'⟩ := hb
    refine ⟨c + c', fun m => add_mem (hc.mem m) (hc'.mem m),
      fun m => by simp [hc.killed m, hc'.killed m],
      fun m hm => by simp [hc.eq_zero m hm, hc'.eq_zero m hm], fun m hm => ?_, ?_⟩
    · by_cases h : c m = 0
      · exact hc'.le_weight m fun h' => hm (by simp [h, h'])
      · exact hc.le_weight m h
    · simp [hc.sum_eq, hc'.sum_eq, Finset.sum_add_distrib]
  | smul r a _ ha =>
    obtain ⟨c, hc⟩ := ha
    refine ⟨r • c, fun m => Submodule.smul_mem _ r (hc.mem m), fun m => ?_,
      fun m hm => by simp [hc.eq_zero m hm], fun m hm => hc.le_weight m fun h => hm (by simp [h]),
      ?_⟩
    · rw [Pi.smul_apply, smul_comm, hc.killed, smul_zero]
    · rw [hc.sum_eq, Finset.smul_sum]
      simp [smul_comm r]

variable (n i ν c) in
/-- The strings of `f̃ i x` from those of `x`: each moves one step, and the last one drops out. -/
def shiftUp : ℕ → (HighestWeightModule D n)
  | 0 => 0
  | m + 1 => if (m : ℤ) < degreeWeight D n (ν - single i m) i then c m else 0

namespace IsString

variable (hx : IsString i ν x c)
include hx

lemma mem_weightLine (m : ℕ) :
    c m ∈ weightLine D (HighestWeightModule D n) i (degreeWeight D n (ν - single i m) i) :=
  degreeSpace_le_weightLine D n i _ (hx.mem m)

lemma mem_degreeSpace : x ∈ degreeSpace D n ν := by
  rw [hx.sum_eq]
  refine sum_mem fun m hm => ?_
  have := dividedF_smul_mem_degreeSpace i m (hx.mem m)
  rwa [add_tsub_cancel_of_le (Finsupp.single_le_iff.2 (Nat.lt_succ_iff.1 (mem_range.1 hm)))]
    at this

lemma kashiwaraF_dividedF_smul (m : ℕ) :
    (highestWeightModule_isIntegrable D n).kashiwaraF i
        ((dividedF i m : QuantumGroup D.rootLattice qVar) • c m) =
      (dividedF i (m + 1) : QuantumGroup D.rootLattice qVar) • c m := by
  by_cases h : c m = 0
  · simp [h]
  · exact IsIntegrable.kashiwaraF_dividedF_smul _ (degreeSpace_le_weightSpace D n _ (hx.mem m))
      (hx.killed m) (hx.le_weight m h)

lemma kashiwaraF : IsString i (single i 1 + ν)
    ((highestWeightModule_isIntegrable D n).kashiwaraF i x) (shiftUp n i ν c) where
  mem m := by
    rcases m with _ | m
    · exact zero_mem _
    · rw [NegativeHalf.single_add_tsub_single_succ, shiftUp]
      split_ifs
      · exact hx.mem m
      · exact zero_mem _
  killed m := by
    rcases m with _ | m
    · exact smul_zero _
    · rw [shiftUp]
      split_ifs
      · exact hx.killed m
      · exact smul_zero _
  eq_zero m hm := by
    rcases m with _ | m
    · rfl
    · simp [shiftUp, hx.eq_zero m (by simp at hm; omega)]
  le_weight m hm := by
    rcases m with _ | m
    · exact absurd rfl hm
    · rw [NegativeHalf.single_add_tsub_single_succ]
      by_contra h
      exact hm (if_neg (by omega))
  sum_eq := by
    rw [show (single i 1 + ν : I →₀ ℕ) i + 1 = ν i + 1 + 1 by simp; omega, sum_range_succ']
    conv_lhs => rw [hx.sum_eq, map_sum]
    rw [show shiftUp n i ν c 0 = 0 from rfl, smul_zero, add_zero]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hx.kashiwaraF_dividedF_smul m, shiftUp]
    split_ifs with h
    · rfl
    · rw [smul_zero, dividedF_smul_eq_zero (hx.mem_weightLine m) (hx.killed m) (by omega)]

end IsString

lemma IsString.kashiwaraE (hx : IsString i (single i 1 + ν) x c) :
    IsString i ν ((highestWeightModule_isIntegrable D n).kashiwaraE i x) (fun m => c (m + 1)) where
  mem m := NegativeHalf.single_add_tsub_single_succ i ν m ▸ hx.mem (m + 1)
  killed m := hx.killed _
  eq_zero m hm := hx.eq_zero _ (by simp; omega)
  le_weight m hm := by
    have := hx.le_weight _ hm
    rw [NegativeHalf.single_add_tsub_single_succ] at this
    omega
  sum_eq := by
    conv_lhs => rw [hx.sum_eq]
    rw [show (single i 1 + ν : I →₀ ℕ) i + 1 = ν i + 1 + 1 by simp; omega, sum_range_succ',
      map_add, map_sum]
    have h0 : (highestWeightModule_isIntegrable D n).kashiwaraE i
        ((dividedF i 0 : QuantumGroup D.rootLattice qVar) • c 0) =
        0 := by
      rw [dividedF_zero_smul]
      by_cases h : c 0 = 0
      · simp [h]
      · exact IsIntegrable.kashiwaraE_eq_zero _ (degreeSpace_le_weightSpace D n _ (hx.mem 0))
          (hx.killed 0) (hx.le_weight 0 h)
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases h : c (m + 1) = 0
    · simp [h]
    · exact IsIntegrable.kashiwaraE_dividedF_smul _
        (degreeSpace_le_weightSpace D n _ (hx.mem (m + 1))) (hx.killed _)
        (by exact_mod_cast hx.le_weight _ h)

lemma kashiwaraF_mem_degreeSpace (i : I) (hx : x ∈ degreeSpace D n ν) :
    (highestWeightModule_isIntegrable D n).kashiwaraF i x ∈ degreeSpace D n (single i 1 + ν) := by
  obtain ⟨c, hc⟩ := exists_isString i hx
  exact hc.kashiwaraF.mem_degreeSpace

lemma kashiwaraE_mem_degreeSpace (i : I) (hx : x ∈ degreeSpace D n (single i 1 + ν)) :
    (highestWeightModule_isIntegrable D n).kashiwaraE i x ∈ degreeSpace D n ν := by
  obtain ⟨c, hc⟩ := exists_isString i hx
  exact hc.kashiwaraE.mem_degreeSpace

lemma kashiwaraE_eq_zero_of_apply_eq_zero (i : I) (hν : ν i = 0) (hx : x ∈ degreeSpace D n ν) :
    (highestWeightModule_isIntegrable D n).kashiwaraE i x = 0 := by
  obtain ⟨c, hc⟩ := exists_isString i hx
  have e := hc.sum_eq
  rw [hν, zero_add, sum_range_one, dividedF_zero_smul] at e
  rw [e]
  by_cases h : c 0 = 0
  · simp [h]
  · exact IsIntegrable.kashiwaraE_eq_zero _ (degreeSpace_le_weightSpace D n _ (hc.mem 0))
      (hc.killed 0) (hc.le_weight 0 h)

namespace IsString

/-- The polarisation in the strings of one index. -/
lemma polarisation_eq (hx : IsString i ν x c) (hy : IsString i ν y c') :
    polarisation D n x y = ∑ m ∈ range (ν i + 1),
      stringNorm D i (degreeWeight D n (ν - single i m) i) m * polarisation D n (c m) (c' m) := by
  classical
  conv_lhs => rw [hx.sum_eq]
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [hy.sum_eq, map_sum, Finset.sum_eq_single_of_mem m hm fun l _ hl => by
    rw [polarisation_dividedF_smul_dividedF_smul (hx.killed m) (hy.mem_weightLine l) (hy.killed l),
      if_neg (Ne.symm hl)]]
  rw [polarisation_dividedF_smul_dividedF_smul (hx.killed m) (hy.mem_weightLine m) (hy.killed m),
    if_pos rfl]

/-- The norm of a vector in its strings, the factors being congruent to one modulo `q`. -/
lemma exists_norm_eq (hx : IsString i ν x c) : ∃ N : ℕ → RatFunc ℚ,
    (∀ m, CrystalLattice.IsSmall (N m - 1)) ∧ polarisation D n x x =
      ∑ m ∈ range (ν i + 1), N m * polarisation D n (c m) (c m) := by
  refine ⟨fun m => if (m : ℤ) ≤ degreeWeight D n (ν - single i m) i then
    stringNorm D i (degreeWeight D n (ν - single i m) i) m else 1, fun m => ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · exact isSmall_stringNorm_sub_one i h
    · simp
  · rw [hx.polarisation_eq hx]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases h : c m = 0
    · simp [h]
    · dsimp only
      rw [if_pos (hx.le_weight m h)]

lemma polarisation_kashiwaraF_sub (hx : IsString i ν x c)
    (hy : IsString i (single i 1 + ν) y c') :
    polarisation D n ((highestWeightModule_isIntegrable D n).kashiwaraF i x) y -
        polarisation D n x ((highestWeightModule_isIntegrable D n).kashiwaraE i y) =
      ∑ m ∈ range (ν i + 1), (stringNorm D i (degreeWeight D n (ν - single i m) i) (m + 1) -
        stringNorm D i (degreeWeight D n (ν - single i m) i) m) *
          polarisation D n (c m) (c' (m + 1)) := by
  rw [hx.kashiwaraF.polarisation_eq hy, hx.polarisation_eq hy.kashiwaraE,
    show (single i 1 + ν : I →₀ ℕ) i + 1 = ν i + 1 + 1 by simp; omega, sum_range_succ']
  rw [show shiftUp n i ν c 0 = 0 from rfl, LinearMap.map_zero, LinearMap.zero_apply, mul_zero,
    add_zero, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [NegativeHalf.single_add_tsub_single_succ, sub_mul, shiftUp]
  congr 1
  split_ifs with h
  · rfl
  · have : c' (m + 1) = 0 := by
      by_contra hne
      have := hy.le_weight _ hne
      rw [NegativeHalf.single_add_tsub_single_succ] at this
      omega
    simp [this]

/-- `f̃ i` and `ẽ i` are adjoint modulo `q` once the polarisations of the string tops are
regular. -/
lemma isSmall_polarisation_kashiwaraF_sub (hx : IsString i ν x c)
    (hy : IsString i (single i 1 + ν) y c')
    (h : ∀ m ≤ ν i, polarisation D n (c m) (c' (m + 1)) ∈ regularAtZero) :
    CrystalLattice.IsSmall
      (polarisation D n ((highestWeightModule_isIntegrable D n).kashiwaraF i x) y -
        polarisation D n x ((highestWeightModule_isIntegrable D n).kashiwaraE i y)) := by
  rw [hx.polarisation_kashiwaraF_sub hy]
  refine CrystalLattice.IsSmall.sum fun m hm => ?_
  by_cases hc : c' (m + 1) = 0
  · simp [hc]
  · have hle := hy.le_weight _ hc
    rw [NegativeHalf.single_add_tsub_single_succ] at hle
    refine CrystalLattice.IsSmall.mul_right ?_ (h m (Nat.lt_succ_iff.1 (mem_range.1 hm)))
    rw [← sub_sub_sub_cancel_right _ _ (1 : RatFunc ℚ)]
    exact (isSmall_stringNorm_sub_one i hle).sub
      (isSmall_stringNorm_sub_one i (by omega))

end IsString

/-! ### Spanning by word vectors -/

lemma F_smul_mem_map_kashiwaraF (i : I) (hx : x ∈ degreeSpace D n ν) :
    (F i : QuantumGroup D.rootLattice qVar) • x ∈ (degreeSpace D n ν).map
      ((highestWeightModule_isIntegrable D n).kashiwaraF i) := by
  obtain ⟨c, hc⟩ := exists_isString i hx
  rw [hc.sum_eq, smul_sum]
  refine sum_mem fun m hm => ?_
  have e : (F i : QuantumGroup D.rootLattice qVar) •
      (dividedF i m : QuantumGroup D.rootLattice qVar) • c m =
      qNat (qVar ^ D.d i) (m + 1) • (dividedF i (m + 1) : QuantumGroup D.rootLattice qVar) •
        c m := by
    rw [dividedF_succ_smul, smul_inv_smul₀ (NegativeHalf.qNat_qVar_pow_ne_zero i m)]
  rw [e, ← hc.kashiwaraF_dividedF_smul m]
  refine Submodule.smul_mem _ _ ⟨_, ?_, rfl⟩
  have := dividedF_smul_mem_degreeSpace i m (hc.mem m)
  rwa [add_tsub_cancel_of_le (Finsupp.single_le_iff.2 (Nat.lt_succ_iff.1 (mem_range.1 hm)))]
    at this

variable (D n)

lemma wordVector_mem_degreeSpace (w : List I) :
    wordVector D n w ∈ degreeSpace D n (wordWeight w) := by
  induction w with
  | nil => exact highestWeightVector_mem_degreeSpace
  | cons j w ih =>
    rw [wordVector_cons, NegativeHalf.wordWeight_cons]
    exact kashiwaraF_mem_degreeSpace j ih

lemma latticePart_le (ν : I →₀ ℕ) :
    latticePart D n ν ≤ (degreeSpace D n ν).restrictScalars regularAtZero :=
  Submodule.span_le.2 fun _ ⟨w, hw, hx⟩ => hx ▸ hw ▸ wordVector_mem_degreeSpace D n w

/-- The word vectors of degree `ν` span the degree. -/
theorem span_latticePart (ν : I →₀ ℕ) :
    Submodule.span (RatFunc ℚ) (latticePart D n ν : Set (HighestWeightModule D n)) = degreeSpace D n
        ν := by
  refine le_antisymm (Submodule.span_le.2 (latticePart_le D n ν)) ?_
  induction ν using WellFoundedLT.induction with
  | _ ν ih =>
    rw [degreeSpace, NegativeHalf.weightSpace, Submodule.map_span_le]
    rintro _ ⟨w, rfl, rfl⟩
    cases w with
    | nil =>
      rw [List.map_nil, List.prod_nil, projHighestWeight_one]
      exact Submodule.subset_span (wordVector_mem_latticePart D n [])
    | cons j w =>
      rw [List.map_cons, List.prod_cons, projHighestWeight_theta_mul]
      obtain ⟨z, hz, hz'⟩ := F_smul_mem_map_kashiwaraF (D := D) (n := n) j
        ⟨_, NegativeHalf.prod_mem_weightSpace w, rfl⟩
      have hlt : wordWeight w < wordWeight (j :: w) := by
        rw [NegativeHalf.wordWeight_cons]
        refine lt_of_le_of_ne le_add_self fun e => ?_
        simpa using DFunLike.congr_fun e j
      rw [← hz']
      have hmem := ih _ hlt hz
      clear hz hz'
      induction hmem using Submodule.span_induction with
      | mem a ha =>
        rw [NegativeHalf.wordWeight_cons]
        exact Submodule.subset_span (kashiwaraF_mem_latticePart D n j ha)
      | zero => simp
      | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
      | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

end Canon.QuantumGroup

end
