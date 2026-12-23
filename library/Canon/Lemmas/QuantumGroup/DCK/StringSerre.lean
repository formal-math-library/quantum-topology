/-
Serre relations for the tops of strings, at parameters that may be roots of unity.
-/
import Canon.Lemmas.QuantumGroup.DCK.StringProduct
import Canon.Lemmas.QuantumGroup.PBW.Strings
import Canon.Lemmas.QuantumGroup.SerreTwisted

/-!
# Serre relations for the tops of strings

Let `x`, `f`, `K`, `K'` be a quantum `sl₂`-triple in an algebra over a field, with `K x = v² x K`,
and let `z`, `w` be elements whose strings under `x` stop after `r`, `s` steps.  The twisted
derivation `D y = x y - (K y K') x` shows that a quantum Serre relation

* between `z` and `w` passes to the normalised tops of their strings, if `[n r + s]! ≠ 0`;
* between `z` and `x` passes to the normalised top of the string of `z` and to `f K`, if
  `[n r - 2]! ≠ 0` and `v ≠ v⁻¹`.

No hypothesis on `v` other than these is made, so the results apply at roots of unity.

* `IsString.isTwistedDer`, `IsString.isStringTop`: the derivation and the strings.
* `IsStringTop.qSerre_top_eq_zero`, `IsStringTop.qSerre_top_lowering_eq_zero`: the two relations.
* `twAd_one_one`, `sum_neg_one_pow_qBinomial_zpow`: evaluation of a quantum Serre element at
  scalars.
-/

namespace QuantumGroup

open Finset

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A]

/-- An iterated twisted commutator of scalars is the product of the factors `1 - t`. -/
theorem twAd_one_one (ts : List k) : twAd (1 : k) ts (1 : k) = (ts.map fun t => 1 - t).prod := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [twAd_cons, ih, List.map_cons, List.prod_cons, one_mul, mul_one, smul_eq_mul]
    ring

/-- The alternating sum of Gaussian binomial coefficients with weights `v^(l e)` vanishes for
`e = n - 1` and for `e = 1 - n`. -/
theorem sum_neg_one_pow_qBinomial_zpow (v : kˣ) {n : ℕ} (hn : n ≠ 0) {e : ℤ}
    (he : e = (n : ℤ) - 1 ∨ e = 1 - (n : ℤ)) :
    ∑ l ∈ Finset.range (n + 1), (-1 : k) ^ l * qBinomial v n l *
      ((v ^ ((l : ℤ) * e) : kˣ) : k) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.one_le_iff_ne_zero.mpr hn)
  have h := twAd_serreTwists_eq_sum v (e + 1 - ((1 + m : ℕ) : ℤ)) (1 : k) (1 : k) (1 + m)
  have h2 : ∀ l : ℕ, (l : ℤ) * (((1 + m : ℕ) : ℤ) - 1 + (e + 1 - ((1 + m : ℕ) : ℤ))) =
      (l : ℤ) * e := fun l => by ring
  simp only [h2, one_pow, mul_one, smul_eq_mul] at h
  have h3 : ∑ l ∈ Finset.range (1 + m + 1), (-1 : k) ^ l * qBinomial v (1 + m) l *
      ((v ^ ((l : ℤ) * e) : kˣ) : k) = twAd (1 : k) (serreTwists
        ((v ^ (e + 1 - ((1 + m : ℕ) : ℤ)) : kˣ) : k) ((v ^ (2 : ℤ) : kˣ) : k) (1 + m)) 1 := by
    rw [h]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [h3, twAd_one_one, List.prod_eq_zero]
  rw [List.mem_map]
  refine ⟨1, ?_, sub_self _⟩
  -- the twist `1` is the first one for `e = n - 1` and the last one for `e = 1 - n`
  rw [show 1 + m = m + 1 from Nat.add_comm _ _]
  rcases he with rfl | rfl
  · have h4 : ∀ (c p : k) (j : ℕ), c ∈ serreTwists c p (j + 1) := by
      intro c p j
      induction j with
      | zero => simp [serreTwists_succ]
      | succ j ih => rw [serreTwists_succ]; exact List.mem_cons_of_mem _ ih
    convert h4 _ _ m
    rw [show ((1 + m : ℕ) : ℤ) - 1 + 1 - ((m + 1 : ℕ) : ℤ) = 0 by push_cast; ring, zpow_zero,
      Units.val_one]
  · rw [serreTwists_succ]
    convert List.mem_cons_self
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_mul, ← zpow_add,
      show 1 - ((1 + m : ℕ) : ℤ) + 1 - ((m + 1 : ℕ) : ℤ) + 2 * (m : ℤ) = 0 by push_cast; ring,
      zpow_zero, Units.val_one]

namespace IsString

variable {v : kˣ} {p' ρ ρ' c : k} {x f K K' z : A} {D : A →ₗ[k] A} {σ : A →ₐ[k] A}

/-- The twisted adjoint action `D y = x y - (K y K') x` of the raising element is a twisted
derivation for the conjugation `σ` by `K`. -/
theorem isTwistedDer (h : IsString ((v : k) ^ 2) p' ρ ρ' c x f K K' z)
    (hσ : ∀ y, σ y = K * y * K') (hD : ∀ y, D y = x * y - σ y * x) : IsTwistedDer v D σ where
  leibniz a b := by
    rw [hD, hD, hD, map_mul]
    noncomm_ring
  σ_D a := by
    have hx : σ x = (v : k) ^ 2 • x := by
      rw [hσ, h.K_x, smul_mul_assoc, mul_assoc, h.K_mul, mul_one]
    rw [hD, hD, map_sub, map_mul, map_mul, hx, smul_sub, smul_mul_assoc, mul_smul_comm]

/-- The powers of the twisted adjoint action give the string. -/
theorem pow_apply_self (h : IsString ((v : k) ^ 2) p' ρ ρ' c x f K K' z)
    (hσ : ∀ y, σ y = K * y * K') (hD : ∀ y, D y = x * y - σ y * x) (m : ℕ) :
    (D ^ m) z = qString ρ ((v : k) ^ 2) x z m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, ih, hD, qString_succ, hσ, h.K_mul_qString,
      smul_mul_assoc, mul_assoc (qString _ _ _ _ _), h.K_mul, mul_one, smul_mul_assoc]

/-- An element whose string stops after `r` steps is a string of length `r` for the twisted
adjoint action, with the normalised top and the normalised element below the top. -/
theorem isStringTop {r : ℕ} (h : IsString ((v : k) ^ 2) p' ρ ρ' c x f K K' z)
    (hσ : ∀ y, σ y = K * y * K') (hD : ∀ y, D y = x * y - σ y * x)
    (hρ : ρ = ((v⁻¹ : kˣ) : k) ^ r) (hfac : qFactorial v r ≠ 0)
    (hend : qString ρ ((v : k) ^ 2) x z (r + 1) = 0) :
    IsStringTop v D σ r z ((qFactorial v r)⁻¹ • qString ρ ((v : k) ^ 2) x z r)
      (if r = 0 then 0 else (qFactorial v (r - 1))⁻¹ • qString ρ ((v : k) ^ 2) x z (r - 1)) where
  weight := by rw [hσ, h.K_z, smul_mul_assoc, mul_assoc, h.K_mul, mul_one, hρ]
  vanish := by rw [h.pow_apply_self hσ hD, hend]
  top := by rw [h.pow_apply_self hσ hD, smul_smul, mul_inv_cancel₀ hfac, one_smul]
  sub m hm := by
    have h0 : qFactorial v m ≠ 0 := by
      rw [hm, qFactorial_succ] at hfac
      exact left_ne_zero_of_mul hfac
    rw [h.pow_apply_self hσ hD, if_neg (by omega), smul_smul, show r - 1 = m by omega,
      mul_inv_cancel₀ h0, one_smul]
  sub_zero hr := if_pos hr

end IsString

namespace IsStringTop

variable {v : kˣ} {r s : ℕ} {x z Z Z' w W W' G : A} {D : A →ₗ[k] A} {σ : A →ₐ[k] A}

/-- **A quantum Serre relation between two elements passes to the tops of their strings.** -/
theorem qSerre_top_eq_zero (h : IsTwistedDer v D σ) (hz : IsStringTop v D σ r z Z Z')
    (hw : IsStringTop v D σ s w W W') (u : kˣ) (n : ℕ) (hfac : qFactorial v (n * r + s) ≠ 0)
    (h0 : qSerre k u n z w = 0) : qSerre k u n Z W = 0 :=
  (smul_eq_zero.mp (hz.sum_top_eq_zero h hw (fun l => (-1 : k) ^ l * qBinomial u n l) n
    h0)).resolve_left hfac

/-- **A quantum Serre relation between `z` and the raising element passes to the top of the
string of `z` and an element `G` that lowers this top**, like `f K`. -/
theorem qSerre_top_lowering_eq_zero (h : IsTwistedDer v D σ)
    (hD : ∀ y, D y = x * y - σ y * x) (hz : IsStringTop v D σ r z Z Z')
    (hv : (v : k) - ((v⁻¹ : kˣ) : k) ≠ 0) (u : kˣ) {n : ℕ} (hn : n ≠ 0) (hnr : 2 ≤ n * r)
    (hu : u ^ (1 - (n : ℤ)) = v ^ (-(r : ℤ))) (hfac : qFactorial v (n * r - 2) ≠ 0)
    (h0 : qSerre k u n z x = 0) {a : k}
    (hG : Z * G = ((v⁻¹ : kˣ) : k) ^ r • (G * Z) + a • Z') :
    qSerre k u n Z G = 0 := by
  set ρ : k := ((v⁻¹ : kˣ) : k) ^ r with hρdef
  have hρl : ∀ l : ℕ, ρ ^ l = ((u ^ ((l : ℤ) * (1 - (n : ℤ))) : kˣ) : k) := fun l => by
    rw [mul_comm, zpow_mul, hu, hρdef, zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow,
      Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
  have hρl' : ∀ l : ℕ, ((v : k) ^ r) ^ l = ((u ^ ((l : ℤ) * ((n : ℤ) - 1)) : kˣ) : k) := fun l => by
    have e : u ^ ((n : ℤ) - 1) = v ^ r := by
      rw [show (n : ℤ) - 1 = -(1 - (n : ℤ)) by ring, zpow_neg, hu, zpow_neg, inv_inv,
        zpow_natCast]
    rw [mul_comm, zpow_mul, e, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
  set c : ℕ → k := fun l => (-1 : k) ^ l * qBinomial u n l with hc
  have hs : ∑ l ∈ Finset.range (n + 1), c l * ρ ^ l = 0 := by
    simp only [hρl, hc]
    exact sum_neg_one_pow_qBinomial_zpow u hn (Or.inr rfl)
  have hs' : ∑ l ∈ Finset.range (n + 1), c l * ((v : k) ^ r) ^ l = 0 := by
    simp only [hρl', hc]
    exact sum_neg_one_pow_qBinomial_zpow u hn (Or.inl rfl)
  -- move `x` to the right
  have h1 : ∑ l ∈ Finset.range (n + 1), c l • (z ^ (n - l) * D (z ^ l)) = 0 := by
    have e : ∀ l ∈ Finset.range (n + 1), c l • (z ^ (n - l) * x * z ^ l) =
        c l • (z ^ (n - l) * D (z ^ l)) + (c l * ρ ^ l) • (z ^ n * x) := by
      intro l hl
      have hl' : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      have hx : x * z ^ l = D (z ^ l) + ρ ^ l • (z ^ l * x) := by
        rw [hD, map_pow, hz.weight, smul_pow, smul_mul_assoc, sub_add_cancel]
      rw [mul_assoc, hx, mul_add, smul_add, mul_smul_comm, ← mul_assoc (z ^ (n - l)), ← pow_add,
        Nat.sub_add_cancel hl', smul_smul]
    have h0' := h0
    rw [qSerre, Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.sum_smul, hs, zero_smul,
      add_zero] at h0'
    exact h0'
  -- apply `D` up to one step below the top
  have h2 : qFactorial v (n * r - 2) • ∑ l ∈ Finset.range (n + 1),
      c l • (powSubtop v r Z Z' (n - l) * Z ^ l +
        qInt v (((l * r : ℕ) : ℤ) - 1) • powSubtop v r Z Z' n) = 0 := by
    have h3 := congrArg (D ^ (n * r - 2)) h1
    rw [map_sum, map_zero] at h3
    rw [Finset.smul_sum, ← h3]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have e : (n - l) * r + l * r = n * r - 2 + 2 := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hl']
      omega
    have h4 := powSubtop_add v r Z Z' (n - l) l
    rw [Nat.sub_add_cancel hl'] at h4
    rw [map_smul, h.pow_mul_map (hz.pow h (n - l)) (hz.pow h l) e, ← h4, smul_comm,
      add_comm (powSubtop v r Z Z' (n - l) * Z ^ l)]
  have h5 : ∑ l ∈ Finset.range (n + 1), c l * qInt v (((l * r : ℕ) : ℤ) - 1) = 0 := by
    apply mul_left_cancel₀ hv
    rw [mul_zero, Finset.mul_sum]
    have e : ∀ l : ℕ, ((v : k) - ((v⁻¹ : kˣ) : k)) * (c l * qInt v (((l * r : ℕ) : ℤ) - 1)) =
        ((v⁻¹ : kˣ) : k) * (c l * ((v : k) ^ r) ^ l) - (v : k) * (c l * ρ ^ l) := by
      intro l
      have h6 := sub_inv_mul_qInt v (((l * r : ℕ) : ℤ) - 1)
      have e1 : ((v ^ (((l * r : ℕ) : ℤ) - 1) : kˣ) : k) =
          ((v : k) ^ r) ^ l * ((v⁻¹ : kˣ) : k) := by
        rw [zpow_sub_one, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val, mul_comm l r,
          pow_mul]
      have e2 : ((v ^ (-(((l * r : ℕ) : ℤ) - 1)) : kˣ) : k) = ρ ^ l * (v : k) := by
        rw [show -(((l * r : ℕ) : ℤ) - 1) = -((l * r : ℕ) : ℤ) + 1 by ring, zpow_add_one,
          zpow_neg, zpow_natCast, ← inv_pow, Units.val_mul, Units.val_pow_eq_pow_val, hρdef,
          mul_comm l r, pow_mul]
      rw [e1, e2] at h6
      linear_combination (c l) * h6
    rw [Finset.sum_congr rfl fun l _ => e l, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hs, hs', mul_zero, mul_zero, _root_.sub_zero]
  have h7 : ∑ l ∈ Finset.range (n + 1), c l • (powSubtop v r Z Z' (n - l) * Z ^ l) = 0 := by
    have h8 := (smul_eq_zero.mp h2).resolve_left hfac
    simp only [smul_add, smul_smul, Finset.sum_add_distrib] at h8
    rwa [← Finset.sum_smul, h5, zero_smul, add_zero] at h8
  -- the target
  have e : ∀ l ∈ Finset.range (n + 1), ((-1 : k) ^ l * qBinomial u n l) • (Z ^ (n - l) * G * Z ^ l) =
      (ρ ^ n * (c l * ((v : k) ^ r) ^ l)) • (G * Z ^ n) +
        a • (c l • (powSubtop v r Z Z' (n - l) * Z ^ l)) := by
    intro l hl
    have hl' : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have e1 : ρ ^ n * ((v : k) ^ r) ^ l = ((v⁻¹ : kˣ) : k) ^ ((n - l) * r) := by
      have e2 : ρ ^ l * ((v : k) ^ r) ^ l = 1 := by
        rw [hρdef, ← mul_pow, ← mul_pow, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_pow,
          one_pow]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hl'
      rw [Nat.add_sub_cancel_left, pow_add, mul_right_comm, e2, one_mul, hρdef, ← pow_mul,
        mul_comm]
    rw [show ρ ^ n * (c l * ((v : k) ^ r) ^ l) = c l * (ρ ^ n * ((v : k) ^ r) ^ l) by ring, e1,
      pow_mul_eq_powSubtop v hG (n - l), add_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc G,
      ← pow_add, Nat.sub_add_cancel hl', smul_add, smul_smul, smul_comm]
  rw [qSerre, Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.smul_sum,
    h7, smul_zero, add_zero, ← Finset.mul_sum, hs', mul_zero, zero_smul]

end IsStringTop

end QuantumGroup
