/-
The Casimir element of the small quantum group of sl₂.
-/
import Canon.Lemmas.Hopf.QuantumTrace
import Canon.QuantumGroup.SmallSlTwo
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# The Casimir element of `u_ζ(sl₂)`

The element `C = (ζ - ζ⁻¹) F E + (ζ K + ζ⁻¹ K⁻¹) / (ζ - ζ⁻¹)` is central, acts on the module
`V_n` by the scalar `b = (ζ^(n+1) + ζ^(-n-1)) / (ζ - ζ⁻¹)`, and these scalars are distinct for
the highest weights `n = 2i`, `2i < ℓ`.  The quantum trace in `ω` of a polynomial in `C` follows.

## Main results

* `QuantumGroup.SmallSlTwo.commute_casimir`: `C` is central.
* `QuantumGroup.SmallSlTwo.simpleRep_casimir`: the scalar of `C` on `V_n`.
* `QuantumGroup.SmallSlTwo.casimirValue_injective`: these scalars separate the `V_{2i}`.
* `QuantumGroup.SmallSlTwo.omegaTrace_aeval_casimir`, `omegaTrace_idempotent`: the quantum trace
  of a polynomial in `C`, in particular of the idempotent of `V_{2j}`.
-/

noncomputable section

open Polynomial

universe u

namespace QuantumGroup

namespace SmallSlTwo

variable {k : Type u} [Field k] (ζ : kˣ) (ℓ : ℕ)

/-- The Casimir element `(ζ - ζ⁻¹) F E + (ζ K + ζ⁻¹ K⁻¹) / (ζ - ζ⁻¹)`. -/
def casimir : SmallSlTwo ζ ℓ :=
  ((ζ : k) - (ζ : k)⁻¹) • (F ζ ℓ * E ζ ℓ) +
    ((ζ : k) - (ζ : k)⁻¹)⁻¹ • ((ζ : k) • K ζ ℓ + (ζ : k)⁻¹ • K ζ ℓ ^ (ℓ - 1))

/-- The scalar `(ζ^(n+1) + ζ^(-n-1)) / (ζ - ζ⁻¹)`. -/
def casimirValue (n : ℕ) : k :=
  ((ζ : k) - (ζ : k)⁻¹)⁻¹ * ((ζ : k) ^ (n + 1) + ((ζ : k)⁻¹) ^ (n + 1))

variable [hodd : Fact (Odd ℓ)] [hζ : Fact (IsPrimitiveRoot (ζ : k) ℓ)]

/-- For `ℓ > 1` the number `ζ - ζ⁻¹` is not zero. -/
theorem sub_inv_ne_zero (hℓ : 1 < ℓ) : (ζ : k) - (ζ : k)⁻¹ ≠ 0 := fun h => by
  have h2 : (ζ : k) ^ 2 = 1 := by
    rw [pow_two]; nth_rewrite 2 [sub_eq_zero.mp h]; exact mul_inv_cancel₀ ζ.ne_zero
  exact (isPrimitiveRoot_sq ζ ℓ).ne_one hℓ h2

omit hodd hζ in
/-- The Casimir element commutes with `K`. -/
theorem commute_casimir_K : Commute (casimir ζ ℓ) (K ζ ℓ) := by
  have h : F ζ ℓ * E ζ ℓ * K ζ ℓ = K ζ ℓ * (F ζ ℓ * E ζ ℓ) := by
    rw [← mul_assoc (K ζ ℓ), K_mul_F, smul_mul_assoc, mul_assoc (F ζ ℓ) (K ζ ℓ), K_mul_E,
      mul_smul_comm, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 ζ.ne_zero), one_smul, mul_assoc]
  exact ((Commute.smul_left (show Commute (F ζ ℓ * E ζ ℓ) (K ζ ℓ) from h) _).add_left
    (((Commute.refl _).smul_left _).add_left
      (((Commute.refl (K ζ ℓ)).pow_left _).smul_left _) |>.smul_left _))

/-- The Casimir element commutes with `E`. -/
theorem commute_casimir_E (hℓ : 1 < ℓ) : Commute (casimir ζ ℓ) (E ζ ℓ) := by
  have hd := sub_inv_ne_zero ζ ℓ hℓ
  have h0 : (ζ : k) ≠ 0 := ζ.ne_zero
  have hEFE : E ζ ℓ * (F ζ ℓ * E ζ ℓ) = F ζ ℓ * E ζ ℓ * E ζ ℓ +
      ((ζ : k) - (ζ : k)⁻¹)⁻¹ • ((ζ : k) ^ 2 • (E ζ ℓ * K ζ ℓ) -
        ((ζ : k) ^ 2)⁻¹ • (E ζ ℓ * K ζ ℓ ^ (ℓ - 1))) := by
    rw [← mul_assoc, show E ζ ℓ * F ζ ℓ = F ζ ℓ * E ζ ℓ +
      (E ζ ℓ * F ζ ℓ - F ζ ℓ * E ζ ℓ) by abel, E_mul_F_sub, add_mul, smul_mul_assoc, sub_mul,
      K_mul_E, Kinv_mul_E]
  unfold Commute SemiconjBy casimir
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hEFE, K_mul_E, Kinv_mul_E]
  match_scalars <;> field_simp <;> ring

/-- The Casimir element commutes with `F`. -/
theorem commute_casimir_F (hℓ : 1 < ℓ) : Commute (casimir ζ ℓ) (F ζ ℓ) := by
  have hd := sub_inv_ne_zero ζ ℓ hℓ
  have h0 : (ζ : k) ≠ 0 := ζ.ne_zero
  have hFEF : F ζ ℓ * E ζ ℓ * F ζ ℓ = F ζ ℓ * (F ζ ℓ * E ζ ℓ) +
      ((ζ : k) - (ζ : k)⁻¹)⁻¹ • (F ζ ℓ * K ζ ℓ - F ζ ℓ * K ζ ℓ ^ (ℓ - 1)) := by
    rw [mul_assoc, show E ζ ℓ * F ζ ℓ = F ζ ℓ * E ζ ℓ +
      (E ζ ℓ * F ζ ℓ - F ζ ℓ * E ζ ℓ) by abel, E_mul_F_sub, mul_add, mul_smul_comm, mul_sub]
  unfold Commute SemiconjBy casimir
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hFEF, K_mul_F, Kinv_mul_F]
  match_scalars <;> field_simp <;> ring

/-- The Casimir element is central. -/
theorem commute_casimir (hℓ : 1 < ℓ) (x : SmallSlTwo ζ ℓ) : Commute (casimir ζ ℓ) x := by
  obtain ⟨a, rfl⟩ : ∃ a, mk ζ ℓ a = x := RingQuot.mkAlgHom_surjective k (rel ζ ℓ) x
  induction a using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_right r _
  | grade1 i =>
    fin_cases i
    · exact commute_casimir_E ζ ℓ hℓ
    · exact commute_casimir_F ζ ℓ hℓ
    · exact commute_casimir_K ζ ℓ
  | mul a b ha hb => rw [map_mul]; exact ha.mul_right hb
  | add a b ha hb => rw [map_add]; exact ha.add_right hb

/-- `C` acts on `V_n` by `(ζ^(n+1) + ζ^(-n-1)) / (ζ - ζ⁻¹)`, for `n < ℓ` and `ℓ > 1`. -/
theorem simpleRep_casimir (hℓ : 1 < ℓ) (n : ℕ) (hn : n < ℓ) :
    simpleRep ζ ℓ n hn (casimir ζ ℓ) = casimirValue ζ n • 1 := by
  have hd := sub_inv_ne_zero ζ ℓ hℓ
  have h0 : (ζ : k) ≠ 0 := ζ.ne_zero
  have hb : ∀ a : ℕ, balancedInt ζ (a : ℤ) =
      ((ζ : k) ^ a - ((ζ : k)⁻¹) ^ a) / ((ζ : k) - (ζ : k)⁻¹) := fun a => by
    rw [eq_div_iff hd, ← Units.val_inv_eq_inv_val, balancedInt_natCast_mul_sub]
  have hE : simpleRep ζ ℓ n hn (E ζ ℓ) = Matrix.toLin' (eMatrix ζ n) := by
    rw [simpleRep, AlgHom.comp_apply, lift_E]; rfl
  have hF : simpleRep ζ ℓ n hn (F ζ ℓ) = Matrix.toLin' (fMatrix n) := by
    rw [simpleRep, AlgHom.comp_apply, lift_F]; rfl
  have hK : ∀ m, simpleRep ζ ℓ n hn (K ζ ℓ ^ m) = Matrix.toLin' (kMatrix ζ n ^ m) := fun m => by
    rw [map_pow, show simpleRep ζ ℓ n hn (K ζ ℓ) = Matrix.toLin' (kMatrix ζ n) by
      rw [simpleRep, AlgHom.comp_apply, lift_K]; rfl]
    exact (map_pow Matrix.toLinAlgEquiv' (kMatrix ζ n) m).symm
  have hFE : fMatrix n * eMatrix ζ n = Matrix.diagonal fun i : Fin (n + 1) => eWeight ζ n i := by
    ext i j
    rw [Matrix.mul_apply]
    rcases Nat.eq_zero_or_pos (i : ℕ) with hi | hi
    · rw [Finset.sum_eq_zero fun l _ => by simp [fMatrix, hi]]
      rcases eq_or_ne i j with rfl | hij <;> simp [*, eWeight, balancedInt]
    · rw [Finset.sum_eq_single (⟨(i : ℕ) - 1, by omega⟩ : Fin (n + 1))]
      · rcases eq_or_ne i j with rfl | hij
        · simp [fMatrix, eMatrix, show (i : ℕ) - 1 + 1 = i by omega]
        · simp [fMatrix, eMatrix, show (i : ℕ) - 1 + 1 = i by omega, Fin.val_ne_iff.mpr hij, hij]
      · intro l _ hl
        have : (l : ℕ) + 1 ≠ i := fun h => hl (Fin.ext (by simp; omega))
        simp [fMatrix, this]
      · simp
  rw [casimir, map_add, map_smul, map_smul, map_add, map_smul, map_smul, map_mul, hF, hE,
    ← pow_one (K ζ ℓ), hK, pow_one, ← pow_mul, one_mul, hK, Module.End.mul_eq_comp,
    ← Matrix.toLin'_mul, hFE, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_smul,
    ← map_add, show (1 : Module.End k (Fin (n + 1) → k)) = Matrix.toLin' 1 from
      Matrix.toLin'_one.symm, ← map_smul, kMatrix, Matrix.diagonal_pow]
  congr 1
  simp only [← Matrix.diagonal_smul, Matrix.diagonal_add, ← Matrix.diagonal_one]
  congr 1
  funext i
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp i.isLt)
  simp only [Pi.smul_apply, Pi.pow_apply, smul_eq_mul, eWeight, hb, casimirValue, mul_one,
    show n + 1 - (i : ℕ) = j + 1 by omega]
  have hn' : (n : ℤ) = (i : ℕ) + j := by exact_mod_cast hj
  have hx : (((ζ ^ ((n : ℤ) - 2 * (i : ℕ)) : kˣ) : k)) ^ (ℓ - 1) =
      ((ζ ^ (-((n : ℤ) - 2 * (i : ℕ))) : kˣ) : k) := by
    rw [← Units.val_pow_eq_pow_val]
    congr 1
    rw [zpow_neg]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ, Nat.sub_add_cancel (order_pos ℓ), ← zpow_natCast, ← zpow_mul, mul_comm,
      zpow_mul, zpow_natCast, show ζ ^ ℓ = 1 from Units.ext (by
        rw [Units.val_pow_eq_pow_val, hζ.out.pow_eq_one, Units.val_one]), one_zpow]
  rw [hx, hn']
  simp only [show ∀ x : k, x ^ (n + 1) = x ^ (i : ℕ) * x ^ j * x from fun x => by
    rw [← pow_add, ← pow_succ]; congr 1; omega]
  simp only [Units.val_zpow_eq_zpow_val, neg_sub, two_mul, zpow_sub₀ h0,
    zpow_add₀ h0, zpow_natCast, inv_pow]
  field_simp
  ring

/-- The scalars of `C` separate the modules `V_{2i}`, `2i < ℓ`. -/
theorem casimirValue_injective (hℓ : 1 < ℓ) {i j : ℕ} (hi : 2 * i < ℓ) (hj : 2 * j < ℓ)
    (h : casimirValue ζ (2 * i) = casimirValue ζ (2 * j)) : i = j := by
  have h0 : (ζ : k) ≠ 0 := ζ.ne_zero
  have h' := mul_left_cancel₀ (inv_ne_zero (sub_inv_ne_zero ζ ℓ hℓ)) h
  set a := (ζ : k) ^ (2 * i + 1)
  set b := (ζ : k) ^ (2 * j + 1)
  have ha : a ≠ 0 := pow_ne_zero _ h0
  have hb : b ≠ 0 := pow_ne_zero _ h0
  rw [inv_pow, inv_pow] at h'
  field_simp at h'
  have hab : (a - b) * (a * b - 1) = 0 := by linear_combination h'
  rcases mul_eq_zero.mp hab with e | e
  · obtain h2 := mul_left_cancel₀ h0 (by simpa [a, b, pow_succ'] using sub_eq_zero.mp e :
      (ζ : k) * (ζ : k) ^ (2 * i) = (ζ : k) * (ζ : k) ^ (2 * j))
    exact Nat.eq_of_mul_eq_mul_left two_pos (hζ.out.pow_inj hi hj h2)
  · have h2 : (ζ : k) ^ (2 * (i + j + 1)) = 1 := by
      rw [show 2 * (i + j + 1) = 2 * i + 1 + (2 * j + 1) by ring, pow_add]
      exact sub_eq_zero.mp e
    have hdvd : ℓ ∣ i + j + 1 :=
      ((Nat.coprime_two_left.mpr hodd.out).symm).dvd_of_dvd_mul_left
        ((hζ.out.pow_eq_one_iff_dvd _).mp h2)
    have := Nat.le_of_dvd (by omega) hdvd
    omega

/-- `tr_q^ω(p(C)) = ∑ [2i + 1]² p(bᵢ)`. -/
theorem omegaTrace_aeval_casimir (hℓ : 1 < ℓ) (p : k[X]) :
    omegaTrace ζ ℓ (aeval (casimir ζ ℓ) p) =
      ∑ i ∈ Finset.range ((ℓ - 1) / 2),
        p.eval (casimirValue ζ (2 * i)) * balancedInt ζ (2 * (i : ℤ) + 1) ^ 2 := by
  simp only [omegaTrace, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : 2 * (i : ℕ) < ℓ := by omega
  have hρ : simpleRep ζ ℓ (2 * (i : ℕ)) hi (aeval (casimir ζ ℓ) p) =
      p.eval (casimirValue ζ (2 * i)) • 1 := by
    rw [← aeval_algHom_apply, simpleRep_casimir ζ ℓ hℓ, ← Algebra.algebraMap_eq_smul_one,
      aeval_algebraMap_apply, ← Algebra.algebraMap_eq_smul_one]
    rfl
  rw [Hopf.quantumCharacter_apply', map_mul, hρ, mul_smul_comm, mul_one, map_smul,
    show simpleRep ζ ℓ (2 * (i : ℕ)) hi (K ζ ℓ) = Matrix.toLin' (kMatrix ζ (2 * i)) by
      rw [simpleRep, AlgHom.comp_apply, lift_K]; rfl, Matrix.trace_toLin'_eq, kMatrix,
    Matrix.trace_diagonal, smul_eq_mul, smul_eq_mul,
    show (2 * ((i : ℕ) : ℤ) + 1) = ((2 * (i : ℕ) + 1 : ℕ) : ℤ) by push_cast; ring,
    balancedInt, Int.sign_eq_one_of_pos (by omega), Int.cast_one, one_mul, Int.natAbs_natCast,
    Finset.sum_range, pow_two]
  simp only [← mul_assoc]
  rw [mul_comm _ (p.eval _), mul_assoc, mul_assoc]
  congr 2
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 2
  push_cast
  ring

/-- If a polynomial `p` is `1` at `bⱼ` and `0` at the other `bᵢ`, as is the one of the central
idempotent `Pⱼ`, then `tr_q^ω(p(C)) = [2j + 1]²`. -/
theorem omegaTrace_idempotent (hℓ : 1 < ℓ) {j : ℕ} (hj : j < (ℓ - 1) / 2) (p : k[X])
    (hp : p.eval (casimirValue ζ (2 * j)) = 1)
    (hp' : ∀ i < (ℓ - 1) / 2, i ≠ j → p.eval (casimirValue ζ (2 * i)) = 0) :
    omegaTrace ζ ℓ (aeval (casimir ζ ℓ) p) = balancedInt ζ (2 * (j : ℤ) + 1) ^ 2 := by
  rw [omegaTrace_aeval_casimir ζ ℓ hℓ, Finset.sum_eq_single j
    (fun i hi hne => by rw [hp' i (Finset.mem_range.mp hi) hne, zero_mul])
    (fun h => absurd (Finset.mem_range.mpr hj) h), hp, one_mul]

end SmallSlTwo

end QuantumGroup

end
