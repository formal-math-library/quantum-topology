/-
Rank-one lemmas: finite-dimensional representations of a quantum `sl₂`-triple.
-/
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Quantum `sl₂`-triples of endomorphisms

Four endomorphisms `E`, `F`, `K`, `K'` of a vector space over a field `k` form a *quantum
`sl₂`-triple* with parameter `p : kˣ` (`IsQuantumSl2Triple p E F K K'`) when they satisfy the
defining relations of `U_p(sl₂)`.  In the quantised enveloping algebra of a Cartan datum, each
simple root `i` gives such a triple, with `p = q_i`, on every representation; the results of this
file are the rank-one input for the study of its finite-dimensional representations.

Throughout, "not a root of unity" is the hypothesis `∀ n : ℕ, n ≠ 0 → p ^ n ≠ 1`.

## Main results

* `IsQuantumSl2Triple.swap`: the symmetry exchanging `E` with `F` and `K` with `K'`.
* `IsQuantumSl2Triple.E_mul_F_pow`: the commutator of `E` with a power of `F`.
* `IsQuantumSl2Triple.isNilpotent_F`, `IsQuantumSl2Triple.isNilpotent_E`: in finite dimension and
  for `p` not a root of unity, `E` and `F` are nilpotent.
* `IsQuantumSl2Triple.eigenvalue_of_primitive`: under the same hypotheses, an eigenvector of `K`
  killed by `E` has eigenvalue `± p ^ n` with `n : ℕ`.
* `IsQuantumSl2Triple.exists_aeval_eq_zero`: under the same hypotheses, some polynomial
  `∏_{j < N} (X² - p^(2j))` in `K` kills the kernel of `E`.  Consequently every non-zero
  `K`-stable subspace of the kernel of `E` contains an eigenvector of `K`
  (`IsQuantumSl2Triple.exists_eigenvector_of_le_ker`) and, when `2 ≠ 0`, `K` has no Jordan blocks
  on the kernel of `E` (`IsQuantumSl2Triple.eigenvector_of_pow_of_ker`).
* `IsQuantumSl2Triple.adjoint`: the adjoint action, a quantum `sl₂`-triple on the endomorphisms.
* `IsQuantumSl2Triple.eq_zero_of_mul_F`, `IsQuantumSl2Triple.eq_zero_of_mul_E`: an endomorphism
  commuting with `F` (with `E`) which `K` conjugates to its multiple by `p ^ n` (by `p ^ (-n)`),
  `n ≠ 0`, is zero.
-/

namespace QuantumGroup

open Polynomial

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- Four endomorphisms `E`, `F`, `K`, `K'` of a vector space form a quantum `sl₂`-triple with
parameter `p` when they satisfy the defining relations of the quantised enveloping algebra of
`sl₂`: `K` and `K'` are inverse to each other, `K E = p² E K`, `K F = p⁻² F K` and
`E F - F E = (K - K') / (p - p⁻¹)`. -/
structure IsQuantumSl2Triple (p : kˣ) (E F K K' : Module.End k V) : Prop where
  K_mul_K' : K * K' = 1
  K'_mul_K : K' * K = 1
  K_mul_E : K * E = ((p ^ 2 : kˣ) : k) • (E * K)
  K_mul_F : K * F = (((p ^ 2)⁻¹ : kˣ) : k) • (F * K)
  E_mul_F : E * F - F * E = ((p : k) - ((p⁻¹ : kˣ) : k))⁻¹ • (K - K')

namespace IsQuantumSl2Triple

variable {p : kˣ} {E F K K' : Module.End k V}

/-! ### Consequences of the relations -/

/-- The relation `K' E = p⁻² E K'`. -/
theorem K'_mul_E (h : IsQuantumSl2Triple p E F K K') :
    K' * E = (((p ^ 2)⁻¹ : kˣ) : k) • (E * K') := by
  have h1 : K' * (K * E) * K' = K' * (((p ^ 2 : kˣ) : k) • (E * K)) * K' := by rw [h.K_mul_E]
  rw [← mul_assoc, h.K'_mul_K, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc,
    h.K_mul_K', mul_one] at h1
  rw [h1, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

/-- The relation `K' F = p² F K'`. -/
theorem K'_mul_F (h : IsQuantumSl2Triple p E F K K') :
    K' * F = ((p ^ 2 : kˣ) : k) • (F * K') := by
  have h1 : K' * (K * F) * K' = K' * ((((p ^ 2)⁻¹ : kˣ) : k) • (F * K)) * K' := by
    rw [h.K_mul_F]
  rw [← mul_assoc, h.K'_mul_K, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc,
    h.K_mul_K', mul_one] at h1
  rw [h1, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]

/-- Exchanging `E` with `F` and `K` with `K'` turns a quantum `sl₂`-triple into another one, for
the same parameter. -/
theorem swap (h : IsQuantumSl2Triple p E F K K') : IsQuantumSl2Triple p F E K' K where
  K_mul_K' := h.K'_mul_K
  K'_mul_K := h.K_mul_K'
  K_mul_E := h.K'_mul_F
  K_mul_F := h.K'_mul_E
  E_mul_F := by
    rw [← neg_sub (E * F), h.E_mul_F, ← smul_neg, neg_sub]

/-- The relation `K F = p⁻² F K` with the scalar written in the field, in a form which can be
used under further products. -/
theorem K_mul_F_mul (h : IsQuantumSl2Triple p E F K K') (x : Module.End k V) :
    K * (F * x) = ((p : k)⁻¹ ^ 2) • (F * (K * x)) := by
  rw [← mul_assoc, h.K_mul_F, smul_mul_assoc, mul_assoc]
  simp

/-- The relation `K' F = p² F K'` with the scalar written in the field, in a form which can be
used under further products. -/
theorem K'_mul_F_mul (h : IsQuantumSl2Triple p E F K K') (x : Module.End k V) :
    K' * (F * x) = ((p : k) ^ 2) • (F * (K' * x)) := by
  rw [← mul_assoc, h.K'_mul_F, smul_mul_assoc, mul_assoc]
  simp

/-- The relation `K F = p⁻² F K` with the scalar written in the field. -/
theorem K_mul_F_field (h : IsQuantumSl2Triple p E F K K') :
    K * F = ((p : k)⁻¹ ^ 2) • (F * K) := by
  simpa using h.K_mul_F_mul 1

/-- The relation `K' F = p² F K'` with the scalar written in the field. -/
theorem K'_mul_F_field (h : IsQuantumSl2Triple p E F K K') :
    K' * F = ((p : k) ^ 2) • (F * K') := by
  simpa using h.K'_mul_F_mul 1

/-- Moving `K` past a power of `F`: `K F^n = p^(-2n) F^n K`. -/
theorem K_mul_F_pow (h : IsQuantumSl2Triple p E F K K') (n : ℕ) :
    K * F ^ n = ((((p ^ 2)⁻¹) ^ n : kˣ) : k) • (F ^ n * K) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, h.K_mul_F, mul_smul_comm, smul_smul,
      ← Units.val_mul, ← pow_succ, mul_assoc]

/-- The commutator of `E` with a power of `F`, cleared of denominators: for every `r`,
`(p - p⁻¹)² (E F^(r+1) - F^(r+1) E) = (p^(r+1) - p^(-r-1)) F^r (p^(-r) K - p^r K')`. -/
theorem E_mul_F_pow (h : IsQuantumSl2Triple p E F K K') (r : ℕ) :
    ((p : k) - (p : k)⁻¹) ^ 2 • (E * F ^ (r + 1) - F ^ (r + 1) * E) =
      ((p : k) ^ (r + 1) - (p : k)⁻¹ ^ (r + 1)) •
        (F ^ r * ((p : k)⁻¹ ^ r • K - (p : k) ^ r • K')) := by
  have hq : (p : k) * (p : k)⁻¹ = 1 := mul_inv_cancel₀ p.ne_zero
  have hEF : ((p : k) - (p : k)⁻¹) ^ 2 • (E * F - F * E) =
      ((p : k) - (p : k)⁻¹) • (K - K') := by
    rw [h.E_mul_F, Units.val_inv_eq_inv_val, smul_smul]
    congr 1
    by_cases hd : (p : k) - (p : k)⁻¹ = 0
    · simp [hd]
    · field_simp
  have hKF := h.K_mul_F_field
  have hK'F := h.K'_mul_F_field
  generalize (p : k)⁻¹ = qi at *
  generalize (p : k) = q at *
  induction r with
  | zero =>
    rw [zero_add, pow_one, pow_one, pow_one, hEF]
    simp only [pow_zero, one_smul, one_mul]
  | succ r ih =>
    have hqr : q ^ r * qi ^ r = 1 := by rw [← mul_pow, hq, one_pow]
    have key : E * F ^ (r + 1 + 1) - F ^ (r + 1 + 1) * E =
        (E * F ^ (r + 1) - F ^ (r + 1) * E) * F + F ^ (r + 1) * (E * F - F * E) := by
      rw [pow_succ F (r + 1)]
      noncomm_ring
    have step : (q - qi) ^ 2 • ((E * F ^ (r + 1) - F ^ (r + 1) * E) * F +
        F ^ (r + 1) * (E * F - F * E)) =
        ((q - qi) ^ 2 • (E * F ^ (r + 1) - F ^ (r + 1) * E)) * F +
          F ^ (r + 1) * ((q - qi) ^ 2 • (E * F - F * E)) := by
      rw [smul_add, smul_mul_assoc, mul_smul_comm]
    rw [key, step, ih, hEF]
    simp only [smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, mul_assoc, hKF,
      hK'F, pow_succ F r, smul_sub, smul_smul]
    match_scalars
    · linear_combination (q * qi ^ 2 - q ^ 2 * qi) * hqr + (qi - q) * hq
    · linear_combination -(q * qi ^ 2 - q ^ 2 * qi) * hqr - (qi - q) * hq

/-- A vector killed by `K` is zero. -/
theorem eq_zero_of_K_apply (h : IsQuantumSl2Triple p E F K K') {v : V} (hv : K v = 0) :
    v = 0 := by
  have h1 : (K' * K) v = 0 := by rw [Module.End.mul_apply, hv, map_zero]
  rwa [h.K'_mul_K, Module.End.one_apply] at h1

/-- On an eigenvector of `K`, the inverse `K'` acts by the inverse eigenvalue. -/
theorem K'_apply_of_K_apply (h : IsQuantumSl2Triple p E F K K') {v : V} {c : k}
    (hK : K v = c • v) : K' v = c⁻¹ • v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hc : c ≠ 0 := by
    rintro rfl
    exact hv (h.eq_zero_of_K_apply (by simpa using hK))
  have h1 : (K' * K) v = c • K' v := by rw [Module.End.mul_apply, hK, map_smul]
  rw [h.K'_mul_K, Module.End.one_apply] at h1
  rw [eq_inv_smul_iff₀ hc, ← h1]

/-- The kernel of `E` is stable under `K`. -/
theorem E_apply_K_apply (h : IsQuantumSl2Triple p E F K K') {v : V} (hE : E v = 0) :
    E (K v) = 0 := by
  have h1 := congrArg (fun f : Module.End k V => f v) h.K_mul_E
  simp only [Module.End.mul_apply, LinearMap.smul_apply, hE, map_zero] at h1
  exact (smul_eq_zero.1 h1.symm).resolve_left (Units.ne_zero _)

/-- The kernel of `E` is stable under `K'`. -/
theorem E_apply_K'_apply (h : IsQuantumSl2Triple p E F K K') {v : V} (hE : E v = 0) :
    E (K' v) = 0 := by
  have h1 := congrArg (fun f : Module.End k V => f v) h.K'_mul_E
  simp only [Module.End.mul_apply, LinearMap.smul_apply, hE, map_zero] at h1
  exact (smul_eq_zero.1 h1.symm).resolve_left (Units.ne_zero _)

/-- The adjoint action: a quantum `sl₂`-triple on `V` induces one on the endomorphisms of `V`,
in which `E` acts by `φ ↦ E φ - K φ K' E`, `F` by `φ ↦ (F φ - φ F) K`, `K` by `φ ↦ K φ K'` and
`K'` by `φ ↦ K' φ K`. -/
theorem adjoint (h : IsQuantumSl2Triple p E F K K') :
    IsQuantumSl2Triple p
      (LinearMap.mulLeft k E - LinearMap.mulLeft k K * LinearMap.mulRight k (K' * E))
      (LinearMap.mulRight k K * (LinearMap.mulLeft k F - LinearMap.mulRight k F))
      (LinearMap.mulLeft k K * LinearMap.mulRight k K')
      (LinearMap.mulLeft k K' * LinearMap.mulRight k K) := by
  have hq0 : (p : k) ≠ 0 := p.ne_zero
  have r1 : ∀ x, K * (K' * x) = x := fun x => by rw [← mul_assoc, h.K_mul_K', one_mul]
  have r2 : ∀ x, K' * (K * x) = x := fun x => by rw [← mul_assoc, h.K'_mul_K, one_mul]
  have r3 : ∀ x, K * (E * x) = (p : k) ^ 2 • (E * (K * x)) := fun x => by
    rw [← mul_assoc, h.K_mul_E, smul_mul_assoc, mul_assoc, Units.val_pow_eq_pow_val]
  have r4 := h.K_mul_F_mul
  have r5 : K' * E = (p : k)⁻¹ ^ 2 • (E * K') := by simpa using h.K'_mul_E
  have r5' : ∀ x, K' * (E * x) = (p : k)⁻¹ ^ 2 • (E * (K' * x)) := fun x => by
    rw [← mul_assoc, r5, smul_mul_assoc, mul_assoc]
  have r6 := h.K'_mul_F_field
  obtain ⟨a, ha⟩ : ∃ a : k, a = ((p : k) - ((p⁻¹ : kˣ) : k))⁻¹ := ⟨_, rfl⟩
  have r7 : ∀ x, E * (F * x) = F * (E * x) + a • (K * x - K' * x) := fun x => by
    rw [← mul_assoc, eq_add_of_sub_eq' h.E_mul_F, ← ha, add_mul, smul_mul_assoc, sub_mul,
      mul_assoc]
  constructor
  · refine LinearMap.ext fun φ => ?_
    simp only [Module.End.mul_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      Module.End.one_apply, mul_assoc, r1, h.K_mul_K', mul_one]
  · refine LinearMap.ext fun φ => ?_
    simp only [Module.End.mul_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      Module.End.one_apply, mul_assoc, r2, h.K'_mul_K, mul_one]
  · refine LinearMap.ext fun φ => ?_
    simp only [Module.End.mul_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, Units.val_pow_eq_pow_val, mul_assoc, mul_sub,
      sub_mul, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, r3, r5, r5']
    match_scalars <;> field_simp
  · refine LinearMap.ext fun φ => ?_
    simp only [Module.End.mul_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, Units.val_pow_eq_pow_val,
      Units.val_inv_eq_inv_val, mul_assoc, mul_sub, sub_mul, smul_sub, smul_mul_assoc,
      mul_smul_comm, smul_smul, r4, r6, h.K_mul_K', h.K'_mul_K, mul_one]
    match_scalars <;> field_simp
  · rw [← ha]
    refine LinearMap.ext fun φ => ?_
    simp only [Module.End.mul_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, mul_assoc, mul_sub, sub_mul, smul_sub,
      smul_mul_assoc, mul_smul_comm, smul_smul, mul_add, add_mul, smul_add, r3, r4, r5, r6, r7,
      h.K_mul_K', h.K'_mul_K, mul_one]
    match_scalars <;> field_simp <;> ring

/-! ### Polynomials in `K` -/

/-- A polynomial in `K` commutes with `K`. -/
theorem aeval_apply_apply (K : Module.End k V) (g : k[X]) (v : V) :
    aeval K g (K v) = K (aeval K g v) := by
  have h1 : aeval K g * K = K * aeval K g := by
    nth_rewrite 2 [← aeval_X (R := k) K]
    nth_rewrite 3 [← aeval_X (R := k) K]
    rw [← map_mul, ← map_mul, mul_comm]
  exact congrArg (fun f : Module.End k V => f v) h1

/-- If the value at `K` of `∏_{j < N} (X² - p^(2j))` kills a non-zero vector of a `K`-stable
subspace `W`, then `W` contains an eigenvector of `K`. -/
theorem exists_eigenvector_of_aeval_eq_zero {K : Module.End k V} {W : Submodule k V}
    (hWK : ∀ w ∈ W, K w ∈ W) (p : kˣ) (N : ℕ) :
    ∀ w ∈ W, w ≠ 0 →
      aeval K (∏ j ∈ Finset.range N, (X ^ 2 - C ((p : k) ^ (2 * j)))) w = 0 →
        ∃ v ∈ W, v ≠ 0 ∧ ∃ c : k, K v = c • v := by
  induction N with
  | zero =>
    intro w _ hw0 hw
    exact absurd (by simpa using hw) hw0
  | succ N ih =>
    intro w hwW hw0 hw
    by_cases h1 : K w - (p : k) ^ N • w = 0
    · exact ⟨w, hwW, hw0, (p : k) ^ N, sub_eq_zero.1 h1⟩
    have h1W : K w - (p : k) ^ N • w ∈ W := W.sub_mem (hWK w hwW) (W.smul_mem _ hwW)
    by_cases h2 : K (K w - (p : k) ^ N • w) + (p : k) ^ N • (K w - (p : k) ^ N • w) = 0
    · exact ⟨_, h1W, h1, -(p : k) ^ N, by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h2⟩
    refine ih _ (W.add_mem (hWK _ h1W) (W.smul_mem _ h1W)) h2 ?_
    have h3 : aeval K (X ^ 2 - C ((p : k) ^ (2 * N))) w =
        K (K w - (p : k) ^ N • w) + (p : k) ^ N • (K w - (p : k) ^ N • w) := by
      rw [map_sub (aeval (R := k) K), aeval_X_pow, aeval_C, LinearMap.sub_apply,
        Module.algebraMap_end_apply, pow_two K, Module.End.mul_apply, map_sub K, map_smul,
        smul_sub, smul_smul, pow_mul', pow_two]
      abel
    rwa [Finset.prod_range_succ, map_mul, Module.End.mul_apply, h3] at hw

/-- If a vector is killed by the values at `K` of a separable polynomial `g` and of a power of
`X - c`, then `K` multiplies it by `c`. -/
theorem apply_eq_smul_of_separable {K : Module.End k V} {g : k[X]} (hg : g.Separable) {v : V}
    (hgv : aeval K g v = 0) {c : k} {n : ℕ}
    (hn : ((K - c • (1 : Module.End k V)) ^ n) v = 0) : K v = c • v := by
  classical
  have hPv : aeval K ((X - C c) ^ n) v = 0 := by
    rw [map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
    exact hn
  set D := EuclideanDomain.gcd ((X - C c) ^ n) g with hD
  have hDv : aeval K D v = 0 := by
    rw [hD, EuclideanDomain.gcd_eq_gcd_ab, map_add, mul_comm, map_mul, mul_comm g, map_mul,
      LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, hPv, hgv, map_zero,
      map_zero, add_zero]
  have hDdvd : D ∣ X - C c := by
    obtain ⟨i, -, hi⟩ := (dvd_prime_pow (prime_X_sub_C c) n).1
      (EuclideanDomain.gcd_dvd_left ((X - C c) ^ n) g)
    rcases Nat.lt_or_ge i 2 with hi2 | hi2
    · exact hi.dvd.trans (pow_dvd_pow _ (Nat.lt_succ_iff.1 hi2) |>.trans (pow_one _).dvd)
    · have h1 : (X - C c) * (X - C c) ∣ g := by
        rw [← pow_two]
        exact (pow_dvd_pow _ hi2).trans (hi.symm.dvd.trans (EuclideanDomain.gcd_dvd_right _ g))
      exact absurd (hg.squarefree _ h1) (not_isUnit_X_sub_C c)
  obtain ⟨e, he⟩ := hDdvd
  have h3 : aeval K (X - C c) v = 0 := by
    rw [he, mul_comm, map_mul, Module.End.mul_apply, hDv, map_zero]
  rw [map_sub, aeval_X, aeval_C, LinearMap.sub_apply, Module.algebraMap_end_apply] at h3
  exact sub_eq_zero.1 h3

/-! ### Parameters which are not roots of unity -/

/-- A parameter which is not a root of unity has injective powers, also after squaring and
inverting. -/
theorem pow_injective_of_not_root (hp : ∀ n : ℕ, n ≠ 0 → p ^ n ≠ 1) :
    Function.Injective fun n : ℕ => ((((p ^ 2)⁻¹) ^ n : kˣ) : k) := by
  have h1 : ¬IsOfFinOrder ((p ^ 2)⁻¹) := by
    rw [isOfFinOrder_inv_iff]
    intro h2
    obtain ⟨n, hn, hn'⟩ := isOfFinOrder_iff_pow_eq_one.1 (h2.of_pow two_ne_zero)
    exact hp n hn.ne' hn'
  intro m n hmn
  exact injective_pow_iff_not_isOfFinOrder.2 h1 (Units.ext hmn)

/-- For a parameter which is not a root of unity, `p ^ (r + 1)` differs from its inverse. -/
theorem pow_sub_inv_pow_ne_zero (hp : ∀ n : ℕ, n ≠ 0 → p ^ n ≠ 1) (r : ℕ) :
    (p : k) ^ (r + 1) - (p : k)⁻¹ ^ (r + 1) ≠ 0 := by
  intro h0
  apply hp (2 * (r + 1)) (by omega)
  apply Units.ext
  have hp0 : (p : k) ^ (r + 1) ≠ 0 := pow_ne_zero _ p.ne_zero
  rw [Units.val_pow_eq_pow_val, Units.val_one, pow_mul', pow_two]
  rw [inv_pow, sub_eq_zero] at h0
  nth_rewrite 2 [h0]
  exact mul_inv_cancel₀ hp0

/-- When `2` is invertible and `p` is not a root of unity, the polynomial
`∏_{j < N} (X² - p^(2j))` is separable. -/
theorem separable_prod_X_sq_sub_C (hp : ∀ n : ℕ, n ≠ 0 → p ^ n ≠ 1) (h2 : (2 : k) ≠ 0)
    (N : ℕ) : (∏ j ∈ Finset.range N, (X ^ 2 - C ((p : k) ^ (2 * j)))).Separable := by
  have hinj : Function.Injective fun n : ℕ => p ^ n := by
    refine injective_pow_iff_not_isOfFinOrder.2 fun hfin => ?_
    obtain ⟨n, hn, hn'⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
    exact hp n hn.ne' hn'
  refine separable_prod' (fun i _ j _ hij => ?_) fun i _ => ?_
  · have hne : (p : k) ^ (2 * j) - (p : k) ^ (2 * i) ≠ 0 := by
      intro h0
      apply hij
      have h1 : p ^ (2 * i) = p ^ (2 * j) := by
        apply Units.ext
        rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
        exact (sub_eq_zero.1 h0).symm
      have := hinj h1
      omega
    refine ⟨C ((p : k) ^ (2 * j) - (p : k) ^ (2 * i))⁻¹,
      -C ((p : k) ^ (2 * j) - (p : k) ^ (2 * i))⁻¹, ?_⟩
    have h3 : C ((p : k) ^ (2 * j) - (p : k) ^ (2 * i))⁻¹ *
        (C ((p : k) ^ (2 * j)) - C ((p : k) ^ (2 * i))) = 1 := by
      rw [← C_sub, ← C_mul, inv_mul_cancel₀ hne, C_1]
    linear_combination h3
  · exact separable_X_pow_sub_C _ (by exact_mod_cast h2) (pow_ne_zero _ p.ne_zero)

/-- If `E ^ r F ^ r` kills a vector `v` of the kernel of `E`, then so does the value at `K` of
`∏_{j < r} (X² - p^(2j))`. -/
theorem aeval_apply_eq_zero_of_pow (h : IsQuantumSl2Triple p E F K K')
    (hp : ∀ n : ℕ, n ≠ 0 → p ^ n ≠ 1) (r : ℕ) :
    ∀ v : V, E v = 0 → (E ^ r) ((F ^ r) v) = 0 →
      aeval K (∏ j ∈ Finset.range r, (X ^ 2 - C ((p : k) ^ (2 * j)))) v = 0 := by
  induction r with
  | zero =>
    intro v _ hv
    simpa using hv
  | succ r ih =>
    intro v hE hv
    have hw : E ((p : k)⁻¹ ^ r • K v - (p : k) ^ r • K' v) = 0 := by
      rw [map_sub, map_smul, map_smul, h.E_apply_K_apply hE, h.E_apply_K'_apply hE, smul_zero,
        smul_zero, sub_zero]
    have key := congrArg (fun f : Module.End k V => (E ^ r) (f v)) (h.E_mul_F_pow r)
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply, hE, map_zero,
      sub_zero, map_smul] at key
    rw [← Module.End.mul_apply, ← pow_succ, hv, smul_zero] at key
    have h2 := (smul_eq_zero.1 key.symm).resolve_left (pow_sub_inv_pow_ne_zero hp r)
    have h3 := ih _ hw h2
    have hq : (p : k) ^ r * (p : k)⁻¹ ^ r = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ p.ne_zero, one_pow]
    have h4 : aeval K (X ^ 2 - C ((p : k) ^ (2 * r))) v =
        (p : k) ^ r • K ((p : k)⁻¹ ^ r • K v - (p : k) ^ r • K' v) := by
      have h5 : K (K' v) = v := by
        rw [← Module.End.mul_apply, h.K_mul_K', Module.End.one_apply]
      rw [map_sub (aeval (R := k) K), aeval_X_pow, aeval_C, LinearMap.sub_apply,
        Module.algebraMap_end_apply, pow_two K, Module.End.mul_apply, map_sub K, map_smul,
        map_smul, h5, smul_sub, smul_smul, smul_smul, hq, one_smul, pow_mul', pow_two]
    rw [Finset.prod_range_succ, map_mul, Module.End.mul_apply, h4, map_smul, aeval_apply_apply,
      h3, map_zero, smul_zero]

/-! ### Finite-dimensional representations -/

variable [FiniteDimensional k V]

/-- In a finite-dimensional representation of a quantum `sl₂`-triple whose parameter is not a
root of unity, `F` is nilpotent: its powers are eigenvectors of conjugation by `K` for pairwise
different eigenvalues, so only finitely many of them are non-zero. -/
theorem isNilpotent_F (h : IsQuantumSl2Triple p E F K K') (hp : ∀ n : ℕ, n ≠ 0 → p ^ n ≠ 1) :
    IsNilpotent F := by
  by_contra hF
  have hne : ∀ n : ℕ, F ^ n ≠ 0 := fun n hn => hF ⟨n, hn⟩
  have hli : LinearIndependent k fun n : ℕ => F ^ n := by
    refine Module.End.eigenvectors_linearIndependent'
      (LinearMap.mulLeft k K ∘ₗ LinearMap.mulRight k K')
      (fun n : ℕ => ((((p ^ 2)⁻¹) ^ n : kˣ) : k)) (pow_injective_of_not_root hp) _ fun n => ?_
    refine ⟨Module.End.mem_eigenspace_iff.2 ?_, hne n⟩
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    rw [← mul_assoc, h.K_mul_F_pow, smul_mul_assoc, mul_assoc, h.K_mul_K', mul_one]
  have := hli.finite_of_isNoetherian
  exact not_finite ℕ

/-- In a finite-dimensional representation of a quantum `sl₂`-triple whose parameter is not a
root of unity, `E` is nilpotent. -/
theorem isNilpotent_E (h : IsQuantumSl2Triple p E F K K') (hp : ∀ n : ℕ, n ≠ 0 → p ^ n ≠ 1) :
    IsNilpotent E :=
  h.swap.isNilpotent_F hp

/-- In a finite-dimensional representation of a quantum `sl₂`-triple whose parameter is not a
root of unity, the eigenvalue of `K` on an eigenvector killed by `E` is `p ^ n` or `-p ^ n` for
some natural number `n`. -/
theorem eigenvalue_of_primitive (h : IsQuantumSl2Triple p E F K K')
    (hp : ∀ n : ℕ, n ≠ 0 → p ^ n ≠ 1) {v : V} {c : k} (hv : v ≠ 0) (hE : E v = 0)
    (hK : K v = c • v) : ∃ n : ℕ, c = ((p ^ n : kˣ) : k) ∨ c = -((p ^ n : kˣ) : k) := by
  classical
  have hc : c ≠ 0 := by
    rintro rfl
    exact hv (h.eq_zero_of_K_apply (by simpa using hK))
  have hK' : K' v = c⁻¹ • v := h.K'_apply_of_K_apply hK
  obtain ⟨N, hN⟩ := h.isNilpotent_F hp
  have hex : ∃ n : ℕ, (F ^ n) v = 0 := ⟨N, by rw [hN, LinearMap.zero_apply]⟩
  obtain ⟨r, hr⟩ : ∃ r, Nat.find hex = r + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => hv ?_
    have := Nat.find_spec hex
    rwa [h0, pow_zero, Module.End.one_apply] at this
  have hr1 : (F ^ (r + 1)) v = 0 := hr ▸ Nat.find_spec hex
  have hr0 : (F ^ r) v ≠ 0 := Nat.find_min hex (by omega)
  have key := congrArg (fun f : Module.End k V => f v) (h.E_mul_F_pow r)
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply, hr1, hE, map_zero,
    sub_zero, smul_zero, hK, hK', map_smul, smul_smul, ← sub_smul] at key
  have h2 := (smul_eq_zero.1 key.symm).resolve_right hr0
  have h3 := (mul_eq_zero.1 h2).resolve_left (pow_sub_inv_pow_ne_zero hp r)
  refine ⟨r, ?_⟩
  have hq0 : (p : k) ^ r ≠ 0 := pow_ne_zero _ p.ne_zero
  have h4 : (c - (p : k) ^ r) * (c + (p : k) ^ r) = 0 := by
    rw [inv_pow] at h3
    field_simp at h3
    linear_combination h3
  rcases mul_eq_zero.1 h4 with h5 | h5
  · left
    rw [Units.val_pow_eq_pow_val]
    exact sub_eq_zero.1 h5
  · right
    rw [Units.val_pow_eq_pow_val]
    exact eq_neg_of_add_eq_zero_left h5

/-- In a finite-dimensional representation of a quantum `sl₂`-triple whose parameter is not a
root of unity, some polynomial `∏_{j < N} (X² - p^(2j))` in `K` kills the kernel of `E`. -/
theorem exists_aeval_eq_zero (h : IsQuantumSl2Triple p E F K K')
    (hp : ∀ n : ℕ, n ≠ 0 → p ^ n ≠ 1) :
    ∃ N : ℕ, ∀ v : V, E v = 0 →
      aeval K (∏ j ∈ Finset.range N, (X ^ 2 - C ((p : k) ^ (2 * j)))) v = 0 := by
  obtain ⟨N, hN⟩ := h.isNilpotent_F hp
  refine ⟨N, fun v hE => h.aeval_apply_eq_zero_of_pow hp N v hE ?_⟩
  rw [hN, LinearMap.zero_apply, map_zero]

/-- In a finite-dimensional representation of a quantum `sl₂`-triple whose parameter is not a
root of unity, every non-zero `K`-stable subspace of the kernel of `E` contains an eigenvector of
`K`. -/
theorem exists_eigenvector_of_le_ker (h : IsQuantumSl2Triple p E F K K')
    (hp : ∀ n : ℕ, n ≠ 0 → p ^ n ≠ 1) {W : Submodule k V} (hW : W ≠ ⊥)
    (hWE : W ≤ LinearMap.ker E) (hWK : ∀ w ∈ W, K w ∈ W) :
    ∃ v ∈ W, v ≠ 0 ∧ ∃ c : k, K v = c • v := by
  obtain ⟨w, hwW, hw0⟩ := (Submodule.ne_bot_iff W).1 hW
  obtain ⟨N, hN⟩ := h.exists_aeval_eq_zero hp
  exact exists_eigenvector_of_aeval_eq_zero hWK p N w hwW hw0
    (hN w (LinearMap.mem_ker.1 (hWE hwW)))

/-- In a finite-dimensional representation of a quantum `sl₂`-triple whose parameter is not a
root of unity, over a field in which `2 ≠ 0`, the operator `K` has no Jordan blocks on the kernel
of `E`: a generalised eigenvector of `K` killed by `E` is an eigenvector. -/
theorem eigenvector_of_pow_of_ker (h : IsQuantumSl2Triple p E F K K')
    (hp : ∀ n : ℕ, n ≠ 0 → p ^ n ≠ 1) (h2 : (2 : k) ≠ 0) {v : V} {c : k} (hE : E v = 0)
    {n : ℕ} (hn : ((K - c • (1 : Module.End k V)) ^ n) v = 0) : K v = c • v := by
  obtain ⟨N, hN⟩ := h.exists_aeval_eq_zero hp
  exact apply_eq_smul_of_separable (separable_prod_X_sq_sub_C hp h2 N) (hN v hE) hn

/-- In a finite-dimensional representation of a quantum `sl₂`-triple whose parameter is not a
root of unity, an endomorphism `φ` which commutes with `F` and satisfies `K φ = p ^ n φ K` for
some `n ≠ 0` vanishes: for the adjoint action it would be a lowest weight vector of positive
weight. -/
theorem eq_zero_of_mul_F (h : IsQuantumSl2Triple p E F K K')
    (hp : ∀ n : ℕ, n ≠ 0 → p ^ n ≠ 1) {φ : Module.End k V} (hF : φ * F = F * φ) {n : ℕ}
    (hn : n ≠ 0) (hK : K * φ = ((p ^ n : kˣ) : k) • (φ * K)) : φ = 0 := by
  by_contra hφ
  have h1 : (LinearMap.mulRight k K * (LinearMap.mulLeft k F - LinearMap.mulRight k F)) φ =
      0 := by
    simp only [Module.End.mul_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      LinearMap.sub_apply, hF, sub_self, zero_mul]
  have h2 : (LinearMap.mulLeft k K' * LinearMap.mulRight k K) φ =
      (((p ^ n)⁻¹ : kˣ) : k) • φ := by
    simp only [Module.End.mul_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    have h3 : K' * (K * φ) = K' * (((p ^ n : kˣ) : k) • (φ * K)) := by rw [hK]
    rw [← mul_assoc, h.K'_mul_K, one_mul, mul_smul_comm] at h3
    calc K' * (φ * K) = ((((p ^ n)⁻¹ : kˣ) : k) * ((p ^ n : kˣ) : k)) • (K' * (φ * K)) := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
      _ = (((p ^ n)⁻¹ : kˣ) : k) • φ := by rw [mul_smul, ← h3]
  obtain ⟨m, hm⟩ := h.adjoint.swap.eigenvalue_of_primitive hp hφ h1 h2
  apply hp (2 * (n + m)) (by omega)
  have h4 : ((p ^ (n + m) : kˣ) : k) = 1 ∨ ((p ^ (n + m) : kˣ) : k) = -1 := by
    rw [pow_add, Units.val_mul]
    rcases hm with hm | hm
    · left
      rw [← hm, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    · right
      rw [← neg_eq_iff_eq_neg] at hm
      rw [← hm, mul_neg, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  apply Units.ext
  rw [mul_comm, pow_mul, Units.val_pow_eq_pow_val, Units.val_one]
  rcases h4 with h4 | h4 <;> rw [h4] <;> norm_num

/-- In a finite-dimensional representation of a quantum `sl₂`-triple whose parameter is not a
root of unity, an endomorphism `φ` which commutes with `E` and satisfies `φ K = p ^ n K φ` for
some `n ≠ 0` vanishes. -/
theorem eq_zero_of_mul_E (h : IsQuantumSl2Triple p E F K K')
    (hp : ∀ n : ℕ, n ≠ 0 → p ^ n ≠ 1) {φ : Module.End k V} (hE : φ * E = E * φ) {n : ℕ}
    (hn : n ≠ 0) (hK : φ * K = ((p ^ n : kˣ) : k) • (K * φ)) : φ = 0 := by
  refine h.swap.eq_zero_of_mul_F hp hE hn ?_
  have h1 : K' * (φ * K) * K' = K' * (((p ^ n : kˣ) : k) • (K * φ)) * K' := by rw [hK]
  rwa [mul_assoc, mul_assoc, h.K_mul_K', mul_one, mul_smul_comm, ← mul_assoc K', h.K'_mul_K,
    one_mul, smul_mul_assoc] at h1

end IsQuantumSl2Triple

end QuantumGroup
