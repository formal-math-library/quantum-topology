/-
The quantum Serre relation as a consequence of the relations of quantum sl(2).
-/
import Canon.Lemmas.QuantumGroup.SerreTwisted
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# The quantum Serre relation in a finite-dimensional algebra

Let `E`, `F`, `K` satisfy the relations of quantum `sl(2)` at a parameter `v` of infinite order in
an algebra `A` of finite dimension, and let `Y` commute with `F` and have weight `a ≤ 0` under
conjugation by `K`.  The iterated twisted commutators `Y_m` of `E` on `Y` have the pairwise
different weights `a + 2m`, so they vanish for large `m`.  As the commutator with `F` maps `Y_m`
to a multiple of `Y_(m-1) K⁻¹` that is nonzero for `m > 1 - a`, already `Y_(1-a)` vanishes: the
quantum Serre relation holds (`QuantumGroup.GTL.qSerre_eq_zero`).
-/

namespace QuantumGroup.GTL

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

/-- The product of a power of a unit and a power of its square. -/
theorem val_zpow_mul_pow (v : kˣ) (a : ℤ) (m : ℕ) :
    ((v ^ a : kˣ) : k) * ((v ^ (2 : ℤ) : kˣ) : k) ^ m = ((v ^ (a + 2 * m) : kˣ) : k) := by
  rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_mul, ← zpow_add]

/-- If `K W = s W K` and `K'` inverts `K` on both sides, then `K' W = t W K'` for `t s = 1`. -/
theorem inverse_mul_eq {K K' W : A} (hK : K * K' = 1) (hK' : K' * K = 1) {s t : k}
    (hst : t * s = 1) (h : K * W = s • (W * K)) : K' * W = t • (W * K') := by
  have h' := congrArg (fun x => t • (K' * x * K')) h
  simp only [mul_smul_comm, smul_mul_assoc, smul_smul, hst, one_smul] at h'
  calc K' * W = K' * (W * K) * K' := by rw [mul_assoc, mul_assoc, hK, mul_one]
    _ = t • (K' * (K * W) * K') := h'.symm
    _ = t • (W * K') := by rw [← mul_assoc K' K W, hK', one_mul]

/-- The commutator of `F` with one further twisted commutator with `E`. -/
theorem mul_twComm_eq {E F K K' W V : A} {c s t p α : k} (hFE : F * E = E * F - c • (K - K'))
    (hKW : K * W = s • (W * K)) (hK'W : K' * W = t • (W * K')) (hK'E : K' * E = p • (E * K'))
    (hFW : F * W = W * F + α • (V * K')) :
    F * twComm E s W = twComm E s W * F +
      (α • (twComm E (s * p) V * K') + (c * (t - s)) • (W * K')) := by
  have e1 : ∀ Z, F * (E * Z) = E * (F * Z) - c • (K * Z - K' * Z) := fun Z => by
    rw [← mul_assoc, hFE, sub_mul, smul_mul_assoc, sub_mul, mul_assoc]
  have e2 : F * (W * E) = W * (F * E) + α • (V * (K' * E)) := by
    rw [← mul_assoc, hFW, add_mul, smul_mul_assoc, mul_assoc, mul_assoc]
  simp only [twComm, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, e1, e2, hFE, hFW, hKW,
    hK'W, hK'E, mul_add, mul_assoc, smul_add, smul_sub, smul_smul]
  module

/-- The scalar by which the commutator with `F` takes the `m`-th twisted commutator to the one
before it, multiplied by `v - v⁻¹`. -/
theorem sum_weights (v : kˣ) (n : ℤ) (m : ℕ) :
    ((v : k) - ((v⁻¹ : kˣ) : k)) * ∑ j ∈ Finset.range m,
        (((v ^ (-(1 - n + 2 * j)) : kˣ) : k) - ((v ^ (1 - n + 2 * j) : kˣ) : k)) =
      (((v ^ (2 * (m : ℤ)) : kˣ) : k) - 1) *
        (((v ^ (n - 2 * m) : kˣ) : k) - ((v ^ (-n) : kˣ) : k)) := by
  have hv := v.ne_zero
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    simp only [neg_add_rev, neg_sub,
      mul_add, zpow_add₀ hv, zpow_sub₀ hv, zpow_neg, mul_one, zpow_ofNat]
    field_simp
    ring

/-- The weights `a + 2m` give pairwise different scalars. -/
theorem zpow_weight_injective (v : kˣ) (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) (a : ℤ) :
    Function.Injective fun m : ℕ => ((v ^ (a + 2 * m) : kˣ) : k) := by
  intro i j h
  by_contra hij
  refine hv (a + 2 * i - (a + 2 * j)) (by omega) ?_
  rw [zpow_sub, show v ^ (a + 2 * (i : ℤ)) = v ^ (a + 2 * (j : ℤ)) from Units.ext h, mul_inv_cancel]

/-- The iterated twisted commutator with twists `v^a, v^(a+2), …` has the weight `a + 2m`. -/
theorem mul_twAd_serreTwists (v : kˣ) (a : ℤ) {E K Y : A}
    (hE : K * E = ((v ^ (2 : ℤ) : kˣ) : k) • (E * K))
    (hY : K * Y = ((v ^ a : kˣ) : k) • (Y * K)) (m : ℕ) :
    K * twAd E (serreTwists ((v ^ a : kˣ) : k) ((v ^ (2 : ℤ) : kˣ) : k) m) Y =
      ((v ^ (a + 2 * m) : kˣ) : k) •
        (twAd E (serreTwists ((v ^ a : kˣ) : k) ((v ^ (2 : ℤ) : kˣ) : k) m) Y * K) := by
  induction m with
  | zero => simpa using hY
  | succ m ih =>
    have h3 : ((v ^ (a + 2 * ((m + 1 : ℕ) : ℤ)) : kˣ) : k) =
        ((v ^ (a + 2 * m) : kˣ) : k) * ((v ^ (2 : ℤ) : kˣ) : k) := by
      rw [← Units.val_mul, ← zpow_add, show a + 2 * ((m + 1 : ℕ) : ℤ) = a + 2 * m + 2 by
        push_cast; ring]
    rw [serreTwists_succ, twAd_cons, val_zpow_mul_pow, h3]
    generalize twAd E (serreTwists ((v ^ a : kˣ) : k) ((v ^ (2 : ℤ) : kˣ) : k) m) Y = W at ih ⊢
    have e1 : ∀ Z, K * (E * Z) = ((v ^ (2 : ℤ) : kˣ) : k) • (E * (K * Z)) := fun Z => by
      rw [← mul_assoc, hE, smul_mul_assoc, mul_assoc]
    have e2 : ∀ Z, K * (W * Z) = ((v ^ (a + 2 * m) : kˣ) : k) • (W * (K * Z)) := fun Z => by
      rw [← mul_assoc, ih, smul_mul_assoc, mul_assoc]
    generalize ((v ^ (a + 2 * m) : kˣ) : k) = s, ((v ^ (2 : ℤ) : kˣ) : k) = q at *
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, e1, e2, ih, hE, mul_assoc,
      smul_sub, smul_smul]
    module

variable [FiniteDimensional k A]

/-- **The quantum Serre relation from the relations of quantum `sl(2)`.**  In an algebra of
finite dimension, at a parameter of infinite order, an element `Y` that commutes with `F` and has
weight `a ≤ 0` satisfies the quantum Serre relation of exponent `1 - a` with `E`. -/
theorem qSerre_eq_zero (v : kˣ) (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) {E F K K' Y : A}
    (hK : K * K' = 1) (hK' : K' * K = 1) (a : ℤ) (ha : a ≤ 0)
    (hE : K * E = ((v ^ (2 : ℤ) : kˣ) : k) • (E * K))
    (hY : K * Y = ((v ^ a : kˣ) : k) • (Y * K))
    (hEF : E * F - F * E = ((v : k) - ((v⁻¹ : kˣ) : k))⁻¹ • (K - K'))
    (hFY : F * Y = Y * F) :
    ∑ t ∈ Finset.range ((1 - a).toNat + 1),
      ((-1 : k) ^ t * qBinomial v (1 - a).toNat t) •
        (E ^ t * Y * E ^ ((1 - a).toNat - t)) = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, a = 1 - n := ⟨(1 - a).toNat, by omega⟩
  rw [show (1 - (1 - (n : ℤ))).toNat = n by omega]
  set c := ((v : k) - ((v⁻¹ : kˣ) : k))⁻¹ with hc
  set Z : ℕ → A := fun m =>
    twAd E (serreTwists ((v ^ (1 - (n : ℤ)) : kˣ) : k) ((v ^ (2 : ℤ) : kˣ) : k) m) Y with hZ
  have hZ' : ∀ m, Z (m + 1) = twComm E ((v ^ (1 - (n : ℤ) + 2 * m) : kˣ) : k) (Z m) := fun m => by
    simp only [hZ, serreTwists_succ, twAd_cons, val_zpow_mul_pow, twComm]
  have hKZ : ∀ m, K * Z m = ((v ^ (1 - (n : ℤ) + 2 * m) : kˣ) : k) • (Z m * K) :=
    mul_twAd_serreTwists v (1 - (n : ℤ)) hE hY
  have hK'E : K' * E = ((v ^ (-2 : ℤ) : kˣ) : k) • (E * K') :=
    inverse_mul_eq hK hK' (by rw [mul_comm]; exact val_zpow_mul_neg v _) hE
  have hFE : F * E = E * F - c • (K - K') := by rw [← hEF]; abel
  -- the commutator with `F` lowers the index
  have hFZ : ∀ m : ℕ, F * Z (m + 1) = Z (m + 1) * F + (c * ∑ j ∈ Finset.range (m + 1),
      (((v ^ (-(1 - (n : ℤ) + 2 * j)) : kˣ) : k) -
        ((v ^ (1 - (n : ℤ) + 2 * j) : kˣ) : k))) • (Z m * K') := fun m => by
    have hKW := hKZ m
    have hK'W : K' * Z m = ((v ^ (-(1 - (n : ℤ) + 2 * m)) : kˣ) : k) • (Z m * K') :=
      inverse_mul_eq hK hK' (by rw [mul_comm]; exact val_zpow_mul_neg v _) hKW
    rw [hZ' m]
    induction m with
    | zero =>
      rw [mul_twComm_eq (V := 0) (α := 0) hFE hKW hK'W hK'E (by simpa [hZ] using hFY)]
      simp
    | succ m ih =>
      have := ih (hKZ m) (inverse_mul_eq hK hK' (by rw [mul_comm]; exact val_zpow_mul_neg v _)
        (hKZ m))
      rw [← hZ' m] at this
      rw [mul_twComm_eq hFE hKW hK'W hK'E this]
      have e : ((v ^ (1 - (n : ℤ) + 2 * ((m + 1 : ℕ) : ℤ)) : kˣ) : k) *
          ((v ^ (-2 : ℤ) : kˣ) : k) = ((v ^ (1 - (n : ℤ) + 2 * m) : kˣ) : k) := by
        rw [← Units.val_mul, ← zpow_add]
        congr 2
        push_cast
        ring
      rw [e, ← hZ' m, Finset.sum_range_succ _ (m + 1), mul_add, add_smul]
  -- the weights are pairwise different, so one of the iterates vanishes
  obtain ⟨d, hd⟩ : ∃ d, Z (n + d) = 0 := by
    by_contra! hne
    let f : Module.End k A := LinearMap.mulLeft k K ∘ₗ LinearMap.mulRight k K'
    have hf : ∀ d : ℕ, f.HasEigenvalue ((v ^ (1 - (n : ℤ) + 2 * (n + d : ℕ)) : kˣ) : k) := by
      intro d
      refine Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr ?_, hne d⟩
      simp only [f, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
        ← mul_assoc, hKZ, smul_mul_assoc]
      rw [mul_assoc, hK, mul_one]
    exact Set.infinite_range_of_injective
      ((zpow_weight_injective v hv _).comp fun i j (h : n + i = n + j) => Nat.add_left_cancel h)
      ((Module.End.finite_hasEigenvalue f).subset (Set.range_subset_iff.mpr hf))
  -- descend to the exponent `n`
  have hdesc : ∀ d, Z (n + d) = 0 → Z n = 0 := by
    intro d
    induction d with
    | zero => exact id
    | succ d ih =>
      intro h0
      refine ih ?_
      have h := hFZ (n + d)
      rw [show n + d + 1 = n + (d + 1) by rfl, h0, mul_zero, zero_mul, zero_add] at h
      have hne : c * ∑ j ∈ Finset.range (n + (d + 1)),
          (((v ^ (-(1 - (n : ℤ) + 2 * j)) : kˣ) : k) -
            ((v ^ (1 - (n : ℤ) + 2 * j) : kˣ) : k)) ≠ 0 := by
        have h1 : (v : k) - ((v⁻¹ : kˣ) : k) ≠ 0 := fun h => hv 2 two_ne_zero <| by
          rw [zpow_two]
          exact mul_eq_one_iff_eq_inv.mpr (Units.ext (sub_eq_zero.mp h))
        refine mul_ne_zero (inv_ne_zero h1) fun h2 => ?_
        have := sum_weights v n (n + (d + 1))
        rw [h2, mul_zero, eq_comm, mul_eq_zero] at this
        rcases this with e | e
        · exact hv _ (by omega) (Units.ext (sub_eq_zero.mp e))
        · refine hv ((n : ℤ) - 2 * (n + (d + 1) : ℕ) - -(n : ℤ)) (by omega) ?_
          rw [zpow_sub, Units.ext (sub_eq_zero.mp e), mul_inv_cancel]
      calc Z (n + d) = Z (n + d) * (K' * K) := by rw [hK', mul_one]
        _ = 0 := by rw [← mul_assoc, (smul_eq_zero.mp h.symm).resolve_left hne, zero_mul]
  have hser : qSerre k v n E Y = 0 := by
    rw [qSerre_eq_twAd]
    exact hdesc d hd
  rw [← smul_zero ((-1 : k) ^ n), ← hser, qSerre, Finset.smul_sum,
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  rw [show n + 1 - 1 - l = n - l by omega, qBinomial_symm v hl', smul_smul, Nat.sub_sub_self hl',
    ← mul_assoc, pow_sub₀ _ (neg_ne_zero.mpr one_ne_zero) hl', ← inv_pow, inv_neg, inv_one]

end QuantumGroup.GTL
