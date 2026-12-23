/-
The Weyl element of sl2 on extremal vectors.
-/
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-!
# The Weyl element of `sl₂` on extremal vectors

The operator `exp E ∘ exp (-F) ∘ exp E` of an `sl₂`-triple of operators sends a lowest weight
vector of a string to the highest one and conversely, with explicit scalars.
-/

namespace QuantumGroup

namespace Classical

open Finset

section Sl2

variable {k : Type*} [Field k] [CharZero k] {V : Type*} [AddCommGroup V] [Module k V]

/-- If `[H, E] = 2E` and `v` has weight `c` for `H`, then `E ^ s v` has weight `c + 2s`. -/
theorem sl2_weight_pow_apply (E H : Module.End k V) (hHE : H * E - E * H = (2 : k) • E) (c : k)
    (v : V) (hH : H v = c • v) (s : ℕ) : H ((E ^ s) v) = (c + 2 * s) • (E ^ s) v := by
  induction s with
  | zero => simp [hH]
  | succ s ih =>
    have h1 : H (E ((E ^ s) v)) = E (H ((E ^ s) v)) + (2 : k) • E ((E ^ s) v) := by
      have h := congrArg (fun T : Module.End k V => T ((E ^ s) v)) hHE
      simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply] at h
      rw [← h]
      abel
    rw [pow_succ', Module.End.mul_apply, h1, ih, map_smul, ← add_smul]
    congr 1
    push_cast
    ring

/-- If `[E, F] = H`, `[H, E] = 2E`, and `v` is killed by `F` and has weight `c` for `H`, then
`F E ^ (s + 1) v = -(s + 1) (c + s) E ^ s v`. -/
theorem sl2_lower_pow_succ_apply (E F H : Module.End k V) (hEF : E * F - F * E = H)
    (hHE : H * E - E * H = (2 : k) • E) (c : k) (v : V) (hF : F v = 0) (hH : H v = c • v)
    (s : ℕ) : F ((E ^ (s + 1)) v) = (-((s : k) + 1) * (c + s)) • (E ^ s) v := by
  have hcomm : ∀ x : V, F (E x) = E (F x) - H x := by
    intro x
    have h := congrArg (fun T : Module.End k V => T x) hEF
    simp only [LinearMap.sub_apply, Module.End.mul_apply] at h
    rw [← h]
    abel
  induction s with
  | zero => simp [hcomm, hF, hH]
  | succ s ih =>
    rw [pow_succ' E (s + 1), Module.End.mul_apply, hcomm, ih, map_smul,
      sl2_weight_pow_apply E H hHE c v hH (s + 1), ← Module.End.mul_apply, ← pow_succ', ← sub_smul]
    congr 1
    push_cast
    ring

omit [CharZero k] in
/-- Along a string `x 0, …, x r` on which `B` acts by `B (x 0) = 0` and
`B (x (s + 1)) = (r - s) x s`, the powers of `B` act by
`B ^ p (x s) = p! (r - s + p choose p) x (s - p)`. -/
theorem sl2_string_pow_apply (B : Module.End k V) (x : ℕ → V) (r : ℕ)
    (hB : ∀ s, s < r → B (x (s + 1)) = ((r - s : ℕ) : k) • x s) :
    ∀ p s, p ≤ s → s ≤ r →
      (B ^ p) (x s) = ((p.factorial * (r - s + p).choose p : ℕ) : k) • x (s - p) := by
  intro p
  induction p with
  | zero => intro s _ _; simp
  | succ p ih =>
    intro s hps hsr
    have h1 : s - p = (s - (p + 1)) + 1 := by omega
    rw [pow_succ', Module.End.mul_apply, ih s (by omega) hsr, map_smul, h1,
      hB (s - (p + 1)) (by omega), smul_smul, ← Nat.cast_mul]
    congr 2
    have h2 : r - (s - (p + 1)) = r - s + p + 1 := by omega
    have h3 := Nat.add_one_mul_choose_eq (r - s + p) p
    rw [h2, Nat.factorial_succ]
    have h4 : r - s + (p + 1) = r - s + p + 1 := by omega
    rw [h4]
    calc p.factorial * (r - s + p).choose p * (r - s + p + 1)
        = p.factorial * ((r - s + p + 1) * (r - s + p).choose p) := by ring
      _ = p.factorial * ((r - s + p + 1).choose (p + 1) * (p + 1)) := by rw [h3]
      _ = (p + 1) * p.factorial * (r - s + p + 1).choose (p + 1) := by ring

omit [CharZero k] in
/-- Along a string as in `sl2_string_pow_apply`, the power `B ^ (s + 1)` kills `x s`. -/
theorem sl2_string_pow_succ_apply (B : Module.End k V) (x : ℕ → V) (r : ℕ) (hB0 : B (x 0) = 0)
    (hB : ∀ s, s < r → B (x (s + 1)) = ((r - s : ℕ) : k) • x s) (s : ℕ) (hsr : s ≤ r) :
    (B ^ (s + 1)) (x s) = 0 := by
  rw [pow_succ', Module.End.mul_apply, sl2_string_pow_apply B x r hB s s le_rfl hsr, map_smul,
    Nat.sub_self, hB0, smul_zero]

omit [CharZero k] in
/-- The alternating sum of binomial coefficients over a triangle collapses to the last term:
`∑_{s ≤ r} ∑_{p ≤ s} (-1) ^ p (r - s + p choose p) g (s - p) = g r`. -/
theorem sl2_sum_alternating_choose_smul (g : ℕ → V) (r : ℕ) :
    ∑ s ∈ range (r + 1), ∑ p ∈ range (s + 1),
      ((-1 : k) ^ p * ((r - s + p).choose p : k)) • g (s - p) = g r := by
  have h1 : ∀ s ∈ range (r + 1), ∑ p ∈ range (s + 1),
      ((-1 : k) ^ p * ((r - s + p).choose p : k)) • g (s - p) =
      ∑ u ∈ range (s + 1), ((-1 : k) ^ (s - u) * ((r - u).choose (s - u) : k)) • g u := by
    intro s hs
    rw [mem_range] at hs
    rw [← sum_range_reflect _ (s + 1)]
    refine sum_congr rfl fun u hu => ?_
    rw [mem_range] at hu
    have e1 : s + 1 - 1 - u = s - u := by omega
    have e2 : r - s + (s - u) = r - u := by omega
    have e3 : s - (s - u) = u := by omega
    rw [e1, e2, e3]
  rw [sum_congr rfl h1]
  rw [sum_comm' (s' := fun u => Ico u (r + 1)) (t' := range (r + 1))
    (by intro s u; simp only [mem_range, mem_Ico]; omega)]
  have h2 : ∀ u ∈ range (r + 1), ∑ s ∈ Ico u (r + 1),
      ((-1 : k) ^ (s - u) * ((r - u).choose (s - u) : k)) • g u =
      (if r - u = 0 then (1 : k) else 0) • g u := by
    intro u hu
    rw [mem_range] at hu
    rw [← Finset.sum_smul, sum_Ico_eq_sum_range]
    congr 1
    have e1 : r + 1 - u = (r - u) + 1 := by omega
    rw [e1]
    have h := congrArg (Int.cast : ℤ → k) (Int.alternating_sum_range_choose (n := r - u))
    push_cast at h
    rw [← h]
    refine sum_congr rfl fun j _ => ?_
    rw [Nat.add_sub_cancel_left]
  rw [sum_congr rfl h2, sum_eq_single r]
  · simp
  · intro u hu hne
    rw [mem_range] at hu
    rw [if_neg (by omega), zero_smul]
  · intro h
    exact absurd (mem_range.mpr (Nat.lt_succ_self r)) h

/-- Let `E`, `F`, `H` be operators with `[E, F] = H`, `[H, E] = 2E`, `[H, F] = -2F`, and let
`φ`, `ψ` be linear maps that agree with `exp E` and `exp (-F)` on the vectors on which `E`,
respectively `F`, is nilpotent.  A vector `v` with `F v = 0`, `H v = -r v` and
`E ^ (r + 1) v = 0` is sent by `exp E ∘ exp (-F) ∘ exp E` to `E ^ r v / r!`. -/
theorem sl2_exp_apply_lowest (E F H : Module.End k V) (hEF : E * F - F * E = H)
    (hHE : H * E - E * H = (2 : k) • E) (hHF : H * F - F * H = -((2 : k) • F))
    (φ ψ : V →ₗ[k] V)
    (hφ : ∀ x N, (E ^ N) x = 0 → φ x = ∑ n ∈ range N, (n.factorial : k)⁻¹ • (E ^ n) x)
    (hψ : ∀ x N, (F ^ N) x = 0 →
      ψ x = ∑ n ∈ range N, ((-1 : k) ^ n * (n.factorial : k)⁻¹) • (F ^ n) x)
    (r : ℕ) (v : V) (hF : F v = 0) (hH : H v = -(r : k) • v) (hE : (E ^ (r + 1)) v = 0) :
    φ (ψ (φ v)) = (r.factorial : k)⁻¹ • (E ^ r) v := by
  have _ := hHF
  obtain ⟨x, hx⟩ : ∃ x : ℕ → V, x = fun s => (s.factorial : k)⁻¹ • (E ^ s) v := ⟨_, rfl⟩
  have hx0 : F (x 0) = 0 := by simp [hx, hF]
  have hxF : ∀ s, s < r → F (x (s + 1)) = ((r - s : ℕ) : k) • x s := by
    intro s hs
    simp only [hx]
    rw [map_smul, sl2_lower_pow_succ_apply E F H hEF hHE (-(r : k)) v hF hH s, smul_smul,
      smul_smul, Nat.cast_sub hs.le, Nat.factorial_succ]
    congr 1
    have h1 : (s.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr s.factorial_ne_zero
    have h2 : ((s : k) + 1) ≠ 0 := Nat.cast_add_one_ne_zero s
    push_cast
    field_simp
    ring
  have hφv : φ v = ∑ s ∈ range (r + 1), x s := by rw [hφ v (r + 1) hE, hx]
  have hψx : ∀ s, s ≤ r → ψ (x s) = ∑ p ∈ range (s + 1),
      ((-1 : k) ^ p * ((r - s + p).choose p : k)) • x (s - p) := by
    intro s hs
    rw [hψ (x s) (s + 1) (sl2_string_pow_succ_apply F x r hx0 hxF s hs)]
    refine sum_congr rfl fun p hp => ?_
    rw [mem_range] at hp
    rw [sl2_string_pow_apply F x r hxF p s (by omega) hs, smul_smul]
    congr 1
    have h1 : (p.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr p.factorial_ne_zero
    push_cast
    field_simp
  have hψφ : ψ (φ v) = x r := by
    rw [hφv, map_sum, ← sl2_sum_alternating_choose_smul (k := k) x r]
    exact sum_congr rfl fun s hs => hψx s (by rw [mem_range] at hs; omega)
  have hExr : (E ^ 1) (x r) = 0 := by
    simp only [hx]
    rw [map_smul, ← Module.End.mul_apply, ← pow_add, Nat.add_comm 1 r, hE, smul_zero]
  rw [hψφ, hφ (x r) 1 hExr]
  simp [hx]

/-- In the situation of `sl2_exp_apply_lowest`, a vector `v` with `E v = 0`, `H v = r v` and
`F ^ (r + 1) v = 0` is sent by `exp E ∘ exp (-F) ∘ exp E` to `(-1) ^ r F ^ r v / r!`. -/
theorem sl2_exp_apply_highest (E F H : Module.End k V) (hEF : E * F - F * E = H)
    (hHE : H * E - E * H = (2 : k) • E) (hHF : H * F - F * H = -((2 : k) • F))
    (φ ψ : V →ₗ[k] V)
    (hφ : ∀ x N, (E ^ N) x = 0 → φ x = ∑ n ∈ range N, (n.factorial : k)⁻¹ • (E ^ n) x)
    (hψ : ∀ x N, (F ^ N) x = 0 →
      ψ x = ∑ n ∈ range N, ((-1 : k) ^ n * (n.factorial : k)⁻¹) • (F ^ n) x)
    (r : ℕ) (v : V) (hE : E v = 0) (hH : H v = (r : k) • v) (hF : (F ^ (r + 1)) v = 0) :
    φ (ψ (φ v)) = ((-1 : k) ^ r * (r.factorial : k)⁻¹) • (F ^ r) v := by
  have _ := hHE
  have hFE : F * E - E * F = -H := by rw [← hEF]; abel
  have hHF' : (-H) * F - F * (-H) = (2 : k) • F := by
    rw [neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, hHF, neg_neg]
  have hH' : (-H) v = (-(r : k)) • v := by
    rw [LinearMap.neg_apply, hH, neg_smul]
  obtain ⟨y, hy⟩ : ∃ y : ℕ → V, y = fun s => (s.factorial : k)⁻¹ • (F ^ s) v := ⟨_, rfl⟩
  have hy0 : E (y 0) = 0 := by simp [hy, hE]
  have hyE : ∀ s, s < r → E (y (s + 1)) = ((r - s : ℕ) : k) • y s := by
    intro s hs
    simp only [hy]
    rw [map_smul, sl2_lower_pow_succ_apply F E (-H) hFE hHF' (-(r : k)) v hE hH' s, smul_smul,
      smul_smul, Nat.cast_sub hs.le, Nat.factorial_succ]
    congr 1
    have h1 : (s.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr s.factorial_ne_zero
    have h2 : ((s : k) + 1) ≠ 0 := Nat.cast_add_one_ne_zero s
    push_cast
    field_simp
    ring
  have hφv : φ v = v := by
    rw [hφ v 1 (by simpa using hE)]
    simp
  have hψv : ψ v = ∑ s ∈ range (r + 1), (-1 : k) ^ s • y s := by
    rw [hψ v (r + 1) hF]
    refine sum_congr rfl fun s _ => ?_
    simp only [hy]
    rw [smul_smul]
  have hφy : ∀ s, s ≤ r → φ (y s) = ∑ p ∈ range (s + 1),
      ((r - s + p).choose p : k) • y (s - p) := by
    intro s hs
    rw [hφ (y s) (s + 1) (sl2_string_pow_succ_apply E y r hy0 hyE s hs)]
    refine sum_congr rfl fun p hp => ?_
    rw [mem_range] at hp
    rw [sl2_string_pow_apply E y r hyE p s (by omega) hs, smul_smul]
    congr 1
    have h1 : (p.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr p.factorial_ne_zero
    push_cast
    field_simp
  have hφψ : φ (ψ v) = (-1 : k) ^ r • y r := by
    rw [hψv, map_sum, ← sl2_sum_alternating_choose_smul (k := k) (fun u => (-1 : k) ^ u • y u) r]
    refine sum_congr rfl fun s hs => ?_
    rw [mem_range] at hs
    rw [map_smul, hφy s (by omega), smul_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [mem_range] at hp
    rw [smul_smul, smul_smul]
    congr 1
    have h1 : s = (s - p) + p := by omega
    have h2 : (-1 : k) ^ s = (-1 : k) ^ (s - p) * (-1 : k) ^ p := by
      rw [← pow_add, ← h1]
    rw [h2]
    ring
  rw [hφv, hφψ]
  simp only [hy]
  rw [smul_smul]

end Sl2

end Classical

end QuantumGroup
