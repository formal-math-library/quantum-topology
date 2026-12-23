import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.BosonKashiwara
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Grading
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.RankOne
import Canon.Other.Proofs.Lemmas.QuantumGroup.QChoose
import Mathlib.RingTheory.Flat.Domain

/-!
# The tensor rule on the boson tensor product

For `u` in `V(λ)` killed by `E_i` with `K_i u = q_i ^ a u` and `z` in `f` killed by `e'_i`, the
tensors `F_i^(s) u ⊗ θ_i^(l) z` satisfy the hypotheses of the rank one rule, so modulo `q` the
Kashiwara operators of `V(λ) ⊗ f` move them by the tensor rule.

## Main statements

* `Canon.BosonTensor.kashiwaraF_pureString`, `Canon.BosonTensor.kashiwaraE_pureString`
-/

noncomputable section

open scoped TensorProduct

namespace Canon.BosonTensor

open NegativeHalf QuantumGroup CrystalLattice StringDecomposition

variable {I : Type*} {D : CartanDatum I} {n : I → ℕ}

/-- The tensors `F_i^(s) u ⊗ θ_i^(l) z`. -/
def pureString (i : I) (u : HighestWeightModule D n) (z : NegativeHalf D) (s l : ℕ) :
    HighestWeightModule D n ⊗[RatFunc ℚ] NegativeHalf D :=
  ((dividedF i s : QuantumGroup D.rootLattice qVar) • u) ⊗ₜ (dividedPower i l * z)

variable {i : I} {u : HighestWeightModule D n} {a : ℕ}

lemma Ki_smul_dividedF_smul (hK : (Ki i : QuantumGroup D.rootLattice qVar) • u =
    (((qVar ^ D.d i) ^ (a : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • u) (s : ℕ) :
    (Ki i : QuantumGroup D.rootLattice qVar) • (dividedF i s : QuantumGroup D.rootLattice qVar) •
        u =
      (((qVar ^ D.d i) ^ ((a : ℤ) - 2 * s) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        (dividedF i s : QuantumGroup D.rootLattice qVar) • u := by
  have key : ∀ s : ℕ, (F i : QuantumGroup D.rootLattice qVar) ^ s • u ∈
      weightLine D (HighestWeightModule D n) i ((a : ℤ) - 2 * s) := fun s => by
    induction s with
    | zero => simpa [mem_weightLine] using hK
    | succ s ih =>
      rw [pow_succ', mul_smul, show (a : ℤ) - 2 * ((s + 1 : ℕ) : ℤ) = (a : ℤ) - 2 * s - 2 by
        push_cast; ring]
      exact F_mem_weightLine i _ ih
  rw [← mem_weightLine, dividedF, smul_assoc]
  exact Submodule.smul_mem _ _ (key s)

lemma F_smul_dividedF_smul (v : HighestWeightModule D n) (s : ℕ) :
    (F i : QuantumGroup D.rootLattice qVar) • (dividedF i s : QuantumGroup D.rootLattice qVar) • v =
      (qNat (qVar ^ D.d i) (s + 1) : RatFunc ℚ) •
        (dividedF i (s + 1) : QuantumGroup D.rootLattice qVar) • v := by
  rw [← mul_smul, dividedF, mul_smul_comm, ← pow_succ', ← smul_assoc, dividedF, smul_smul,
    qFactorial_succ, mul_inv_rev, ← mul_assoc,
    mul_inv_cancel₀ (qNat_qVar_pow_succ_ne_zero (D.d_pos i) s), one_mul]

lemma E_smul_dividedF_succ_smul (hu : (E i : QuantumGroup D.rootLattice qVar) • u = 0)
    (hK : (Ki i : QuantumGroup D.rootLattice qVar) • u =
    (((qVar ^ D.d i) ^ (a : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • u) {s : ℕ} (hs : s ≤ a) :
    (E i : QuantumGroup D.rootLattice qVar) •
        (dividedF i (s + 1) : QuantumGroup D.rootLattice qVar) • u =
      (qNat (qVar ^ D.d i) (a - s) : RatFunc ℚ) •
        (dividedF i s : QuantumGroup D.rootLattice qVar) • u := by
  have hb : ∀ m : ℕ, qBinom (qVar ^ D.d i) m 1 = (qNat (qVar ^ D.d i) m : RatFunc ℚ) :=
    fun m => by simpa [qNat_one] using qNat_mul_qBinom (qVar ^ D.d i) m 0
  rw [← mul_smul, E_mul_dividedF, add_smul, mul_smul, hu, smul_zero,
    zero_add, mul_smul, kBinom_smul_of_Ki_smul hK,
    show (a : ℤ) + -(s : ℤ) = ((a - s : ℕ) : ℤ) by omega, qChoose_natCast, hb, smul_comm]

lemma dividedF_smul_eq_zero (hu : (E i : QuantumGroup D.rootLattice qVar) • u = 0)
    (hK : (Ki i : QuantumGroup D.rootLattice qVar) • u =
    (((qVar ^ D.d i) ^ (a : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • u) {s : ℕ} (hs : a < s) :
    (dividedF i s : QuantumGroup D.rootLattice qVar) • u = 0 := by
  have h0 : (dividedF i (a + 1) : QuantumGroup D.rootLattice qVar) • u = 0 := by
    by_contra hne
    obtain ⟨m, hm⟩ := ((highestWeightModule_isIntegrable D n).2 i
      ((dividedF i (a + 1) : QuantumGroup D.rootLattice qVar) • u)).2
    have hsl : IsQuantumSl2Action (qVar ^ D.d i) (VermaModule.commutatorScalar D i)
        (weightLine D (HighestWeightModule D n) i) (actionMap (D := D) _ (E i))
        (actionMap (D := D) _ (F i)) :=
      ⟨fun h => E_mem_weightLine i _ h, fun h => F_mem_weightLine i _ h,
        fun h => E_F_weightLine i _ h⟩
    have hd : VermaModule.commutatorScalar D i ≠ 0 := inv_ne_zero (by
      have := qGap_ne_zero (QuantumGroup.parameterIsGeneric_qVar (D := D) i) one_ne_zero
      rwa [zpow_one, zpow_neg, zpow_one] at this)
    have hp : ¬IsOfFinOrder (qVar ^ D.d i : (RatFunc ℚ)ˣ) :=
      injective_zpow_iff_not_isOfFinOrder.1 (qi_zpow_injective D i)
    have := hsl.nonneg_of_e_eq_zero hp hd
      ((mem_weightLine i).2 (Ki_smul_dividedF_smul hK (a + 1)))
      (by
        change (E i : QuantumGroup D.rootLattice qVar) •
          (dividedF i (a + 1) : QuantumGroup D.rootLattice qVar) • u = 0
        simp [E_smul_dividedF_succ_smul hu hK le_rfl, qNat_zero])
      hne (n := m) (by rw [actionMap_pow]; exact hm)
    omega
  obtain ⟨j, rfl⟩ : ∃ j, s = a + 1 + j := ⟨s - (a + 1), by omega⟩
  induction j with
  | zero => simpa using h0
  | succ j ih =>
    have h := F_smul_dividedF_smul (i := i) u (a + 1 + j)
    rw [ih (by omega), smul_zero] at h
    exact (smul_eq_zero.1 h.symm).resolve_left (qNat_qVar_pow_succ_ne_zero (D.d_pos i) _)

lemma dividedF_smul_ne_zero (hu : (E i : QuantumGroup D.rootLattice qVar) • u = 0)
    (hK : (Ki i : QuantumGroup D.rootLattice qVar) • u =
    (((qVar ^ D.d i) ^ (a : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • u) (h0 : u ≠ 0) :
    ∀ s ≤ a, (dividedF i s : QuantumGroup D.rootLattice qVar) • u ≠ 0
  | 0, _ => by simpa [dividedF, qFactorial_zero] using h0
  | s + 1, hs => fun h => by
    have e := E_smul_dividedF_succ_smul hu hK (s := s) (by omega)
    rw [h, smul_zero, eq_comm, smul_eq_zero] at e
    refine dividedF_smul_ne_zero hu hK h0 s (by omega) (e.resolve_left ?_)
    obtain ⟨j, hj⟩ : ∃ j, a - s = j + 1 := ⟨a - s - 1, by omega⟩
    rw [hj]
    exact qNat_qVar_pow_succ_ne_zero (D.d_pos i) j

variable {z : NegativeHalf D}

lemma linearIndependent_dividedF_smul (hu : (E i : QuantumGroup D.rootLattice qVar) • u = 0)
    (hK : (Ki i : QuantumGroup D.rootLattice qVar) • u =
    (((qVar ^ D.d i) ^ (a : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • u) (hu0 : u ≠ 0) :
    LinearIndependent (RatFunc ℚ) fun s : Fin (a + 1) =>
      (dividedF i (s : ℕ) : QuantumGroup D.rootLattice qVar) • u := by
  refine Module.End.eigenvectors_linearIndependent'
    (actionMap (D := D) (HighestWeightModule D n) (Ki i))
    (fun s : Fin (a + 1) =>
      (((qVar ^ D.d i) ^ ((a : ℤ) - 2 * (s : ℕ)) : (RatFunc ℚ)ˣ) : RatFunc ℚ)) ?_ _
    fun s => ⟨Module.End.mem_eigenspace_iff.2 (Ki_smul_dividedF_smul hK _),
      dividedF_smul_ne_zero hu hK hu0 _ (by omega)⟩
  intro s t h
  have := qi_zpow_injective D i (Units.ext h)
  simp only [Fin.ext_iff]
  omega

lemma linearIndependent_dividedPower_mul (hz : skewDerivation i z = 0) (hz0 : z ≠ 0) :
    LinearIndependent (RatFunc ℚ) fun l : ℕ => dividedPower i l * z := by
  rw [linearIndependent_iff']
  intro t g hg l hl
  have h := congrArg (fun y => (NegativeHalf.dividedPowerEquiv D i).symm y l) hg
  simp only [map_sum, map_smul, NegativeHalf.dividedPowerEquiv_symm_apply hz, map_zero,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.coe_zero, Pi.zero_apply] at h
  rw [Finset.sum_eq_single_of_mem l hl fun m _ hm => by
    rw [Finsupp.single_eq_of_ne (Ne.symm hm), smul_zero], Finsupp.single_eq_same] at h
  exact (smul_eq_zero.1 h).resolve_right fun e => hz0 (congrArg Subtype.val e)

lemma linearIndependent_pureString (hu : (E i : QuantumGroup D.rootLattice qVar) • u = 0)
    (hK : (Ki i : QuantumGroup D.rootLattice qVar) • u =
    (((qVar ^ D.d i) ^ (a : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • u) (hu0 : u ≠ 0)
    (hz : skewDerivation i z = 0) (hz0 : z ≠ 0) :
    LinearIndependent (RatFunc ℚ) fun p : Fin (a + 1) × ℕ => pureString i u z p.1 p.2 := by
  have h := LinearIndependent.tmul_of_flat_right (linearIndependent_dividedF_smul hu hK hu0)
    (linearIndependent_dividedPower_mul hz hz0)
  exact h

/-- The pure tensors of two strings satisfy the hypotheses of the rank one rule. -/
lemma isBosonString_pureString (hu : (E i : QuantumGroup D.rootLattice qVar) • u = 0)
    (hK : (Ki i : QuantumGroup D.rootLattice qVar) • u =
    (((qVar ^ D.d i) ^ (a : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • u) (hu0 : u ≠ 0)
    (hz : skewDerivation i z = 0) (hz0 : z ≠ 0) :
    IsBosonString (D.d i) a (pureString i u z) (thetaT D (HighestWeightModule D n) i)
      (eDer D (HighestWeightModule D n) i) := by
  classical
  have hc : ∀ (c : RatFunc ℚ) (m : HighestWeightModule D n) (x : NegativeHalf D),
      (c • m) ⊗ₜ[RatFunc ℚ] x = c • (m ⊗ₜ[RatFunc ℚ] x) := fun c m x =>
    (TensorProduct.smul_tmul' c m x).symm
  have hX : ∀ m : ℤ, (((qVar ^ D.d i) ^ m : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
      (RatFunc.X : RatFunc ℚ) ^ ((D.d i : ℤ) * m) := fun m => by
    rw [← zpow_natCast qVar, ← zpow_mul, Units.val_zpow_eq_zpow_val, coe_qVar]
  refine ⟨fun s l hs => ?_, fun s l => ?_, fun s l => ?_, fun x => ?_,
    linearIndependent_pureString hu hK hu0 hz hz0⟩
  · rw [pureString, dividedF_smul_eq_zero hu hK hs, TensorProduct.zero_tmul]
  · rw [pureString, thetaT_tmul, F_smul_dividedF_smul, Ki_smul_dividedF_smul hK, hX, ← mul_assoc,
      theta_mul_dividedPower, smul_mul_assoc, hc, hc, TensorProduct.tmul_smul, smul_smul]
    rfl
  · rw [pureString, eDer_tmul, mul_smul, Ki_smul_dividedF_smul hK, hX]
    congr 1
    · rcases s with _ | s
      · simp [dividedF, qFactorial_zero, hu]
      rw [if_neg (Nat.succ_ne_zero s), Nat.add_sub_cancel]
      rcases le_or_gt (s + 1) a with hs | hs
      · rw [E_smul_dividedF_succ_smul hu hK (by omega), smul_comm, Ki_smul_dividedF_smul hK, hX,
          smul_smul, hc, smul_smul]
        congr 1
        rw [stringCoeff, ← mul_assoc, show ((((qVar ^ D.d i)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
            ((qVar ^ D.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ)) * qNat (qVar ^ D.d i) (a - s) =
            -((((qVar ^ D.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
              (((qVar ^ D.d i)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ)) * qNat (qVar ^ D.d i) (a - s)) by
              ring, sub_inv_mul_qNat, hX, hX, Nat.cast_sub (by omega), neg_sub, sub_mul,
          mul_sub (RatFunc.X ^ (-((D.d i : ℤ) * s)) : RatFunc ℚ), mul_one]
        have h0 : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
        simp only [← zpow_add₀ h0]
        ring_nf
      · rw [dividedF_smul_eq_zero hu hK hs, smul_zero, smul_zero, TensorProduct.zero_tmul,
          smul_zero, pureString]
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hs) with rfl | hs'
        · simp [stringCoeff]
        · rw [dividedF_smul_eq_zero hu hK hs', TensorProduct.zero_tmul, smul_zero]
    · rcases l with _ | l
      · simp [dividedPower, qFactorial_zero, hz]
      rw [if_neg (Nat.succ_ne_zero l), Nat.add_sub_cancel, skewDerivation_dividedPower_mul hz,
        TensorProduct.tmul_smul, hc, smul_smul, hX,
        ← zpow_add₀ RatFunc.X_ne_zero]
      congr 2
      ring
  · rw [eDer_thetaT, if_pos rfl, D.dot_self, Units.val_zpow_eq_zpow_val, coe_qVar]

/-- Modulo `q` the operator `f̃_i` moves the first factor when `s + l < a`, else the second. -/
theorem kashiwaraF_pureString (hu : (E i : QuantumGroup D.rootLattice qVar) • u = 0)
    (hK : (Ki i : QuantumGroup D.rootLattice qVar) • u =
    (((qVar ^ D.d i) ^ (a : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • u) (hu0 : u ≠ 0)
    (hz : skewDerivation i z = 0) (hz0 : z ≠ 0) {s l : ℕ} (hs : s ≤ a) :
    kashiwaraF D n i (pureString i u z s l) -
        (if s + l < a then pureString i u z (s + 1) l else pureString i u z s (l + 1)) ∈
      qMul (levelSpan (pureString i u z) (s + l + 1)) :=
  (isBosonString_pureString hu hK hu0 hz hz0).raise_sub_mem (D.d_pos i) _
    (fun _ hv r => kashiwaraF_dividedTheta hv r) hs

/-- Modulo `q` the operator `ẽ_i` is inverse to `f̃_i` on the tensors, and kills the bottom of
each string. -/
theorem kashiwaraE_pureString (hu : (E i : QuantumGroup D.rootLattice qVar) • u = 0)
    (hK : (Ki i : QuantumGroup D.rootLattice qVar) • u =
    (((qVar ^ D.d i) ^ (a : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • u) (hu0 : u ≠ 0)
    (hz : skewDerivation i z = 0) (hz0 : z ≠ 0) {s l N : ℕ} (hs : s ≤ a) (hN : s + l = N + 1) :
    kashiwaraE D n i (pureString i u z s l) -
        (if s = 0 ∧ l ≤ a then 0
          else if s + l ≤ a then pureString i u z (s - 1) l else pureString i u z s (l - 1)) ∈
      qMul (levelSpan (pureString i u z) N) :=
  (isBosonString_pureString hu hK hu0 hz hz0).lower_sub_mem (D.d_pos i) _
    (fun _ hv => kashiwaraE_eq_zero hv) (fun _ hv r => kashiwaraE_dividedTheta hv r) hs hN

end Canon.BosonTensor

end
