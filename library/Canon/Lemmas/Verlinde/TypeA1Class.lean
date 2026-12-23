/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Verlinde.Basic
import Canon.Lemmas.RootSystem.LevelWeights
import Canon.Lemmas.Verlinde.RankOneCharacter
import Canon.Lemmas.Verlinde.TypeA1
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The classes of the representations of `sl₂` at a level

For `sl₂`, the Cartan datum `typeA 1`, the weights of level at most `k` are the integers
`0, …, k`, and the class of the representation of highest weight `n` is the function
`σ ↦ sin ((n + 1) x) / sin x` with `x = (σ + 1) π / (k + 2)`.

## Main results

* `Verlinde.TypeA1.mem_levelWeights`: the weights of level at most `k`.
* `Verlinde.TypeA1.simpleClass_apply`: the values of the classes.
* `Verlinde.TypeA1.simpleClass_zero_apply`: the class of the vacuum is `1` at every weight.
* `Verlinde.TypeA1.simpleClass_level_one_apply`: at level `1` the class of the representation
  of dimension two has the values `1` and `-1` at the weights `0` and `1`.
-/

namespace Verlinde

namespace TypeA1

open QuantumGroup QuantumGroup.CartanDatum Finset

/-- For `sl₂` the weights of level at most `k` are the integers `0, …, k`. -/
theorem mem_levelWeights (k : ℕ) (x : Fin 1 → ℤ) :
    x ∈ levelWeights (typeA 1) k ↔ 0 ≤ x 0 ∧ x 0 ≤ k := by
  rw [levelWeights, CartanDatum.levelWeights_eq_alcoveLong, dif_pos (alcoveLong_finite _),
    Set.Finite.mem_toFinset, mem_alcoveLong, dualCoxeterNumber_eq]
  push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

/-- The angle `(σ + 1) π / (k + 2)` of a weight `σ` of `sl₂` of level at most `k` has a positive
sine. -/
theorem sin_angle_pos (k : ℕ) {σ : Fin 1 → ℤ} (hσ : σ ∈ levelWeights (typeA 1) k) :
    0 < Real.sin (Real.pi * ((σ 0 : ℝ) + 1) / ((k : ℝ) + 2)) := by
  obtain ⟨h0, hk⟩ := (mem_levelWeights k σ).1 hσ
  have h0' : (0 : ℝ) ≤ (σ 0 : ℝ) := by exact_mod_cast h0
  have hk' : (σ 0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  apply Real.sin_pos_of_pos_of_lt_pi
  · have := Real.pi_pos
    positivity
  · rw [div_lt_iff₀ hpos]
    have := Real.pi_pos
    nlinarith

/-- For `sl₂` the value of the character `e^μ` at the point `t_σ` of the torus is `exp (i μ x)`
with `x = (σ + 1) π / (k + 2)`. -/
theorem torusCharacter_eq (k : ℕ) (μ σ : Fin 1 → ℤ) :
    torusCharacter (typeA 1) k μ σ = Complex.exp ((μ 0 : ℂ) *
      ((Real.pi * ((σ 0 : ℝ) + 1) / ((k : ℝ) + 2) : ℝ) * Complex.I)) := by
  have hk : ((k : ℂ) + 2) ≠ 0 := by
    have h : ((k : ℝ) + 2) ≠ 0 := by positivity
    exact_mod_cast h
  rw [torusCharacter, scaledWeightForm_eq, index_eq, rootNorm_highestRoot, dualCoxeterNumber_eq]
  congr 1
  simp only [Pi.add_apply, rho]
  push_cast
  field_simp

/-- For `sl₂` at level `k` the value at the weight `σ` of the class of the representation of
highest weight `n` is `sin ((n + 1) x) / sin x` with `x = (σ + 1) π / (k + 2)`. -/
theorem simpleClass_apply (k n : ℕ) (σ : {σ // σ ∈ levelWeights (typeA 1) k}) :
    simpleClass (typeA 1) k (fun _ => (n : ℤ)) σ =
      ((Real.sin (((n : ℝ) + 1) * (Real.pi * ((σ.1 0 : ℝ) + 1) / ((k : ℝ) + 2))) /
        Real.sin (Real.pi * ((σ.1 0 : ℝ) + 1) / ((k : ℝ) + 2)) : ℝ) : ℂ) := by
  change (((typeA 1).weylCharacter fun _ => (n : ℤ)).coeff.sum fun μ m =>
    (m : ℂ) * torusCharacter (typeA 1) k μ σ) = _
  rw [sum_coeff_weylCharacter]
  refine (sum_congr rfl fun j _ => ?_).trans
    (sum_exp_eq_sin_div_sin _ (sin_angle_pos k σ.2).ne' n)
  have e : (((fun _ : Fin 1 => (n : ℤ) - 2 * (j : ℤ)) 0 : ℤ) : ℂ) = (n : ℂ) - 2 * j := by
    push_cast
    rfl
  rw [torusCharacter_eq, e]

/-- For `sl₂` the class of the trivial representation has the value `1` at every weight. -/
theorem simpleClass_zero_apply (k : ℕ) (σ : {σ // σ ∈ levelWeights (typeA 1) k}) :
    simpleClass (typeA 1) k 0 σ = 1 := by
  have h := simpleClass_apply k 0 σ
  have e : (fun _ : Fin 1 => ((0 : ℕ) : ℤ)) = 0 := by
    funext _
    exact Nat.cast_zero
  rw [e, Nat.cast_zero, zero_add, one_mul, div_self (sin_angle_pos k σ.2).ne',
    Complex.ofReal_one] at h
  exact h

/-- At level `1` the class of the representation of dimension two of `sl₂` has the value `1` at
the weight `0` and the value `-1` at the weight `1`. -/
theorem simpleClass_level_one_apply (σ : {σ // σ ∈ levelWeights (typeA 1) 1}) :
    simpleClass (typeA 1) 1 (fun _ => 1) σ = if σ.1 0 = 0 then 1 else -1 := by
  have h := simpleClass_apply 1 1 σ
  rw [Nat.cast_one] at h
  rw [h]
  obtain ⟨h0, h1⟩ := (mem_levelWeights 1 σ.1).1 σ.2
  have hs := (sin_angle_pos 1 σ.2).ne'
  have e : (((1 : ℕ) : ℝ) + 1) * (Real.pi * ((σ.1 0 : ℝ) + 1) / (((1 : ℕ) : ℝ) + 2)) =
      2 * (Real.pi * ((σ.1 0 : ℝ) + 1) / (((1 : ℕ) : ℝ) + 2)) := by
    push_cast
    ring
  rw [e, Real.sin_two_mul, mul_assoc, mul_div_assoc, mul_div_cancel_left₀ _ hs]
  have h01 : σ.1 0 = 0 ∨ σ.1 0 = 1 := by
    push_cast at h1
    omega
  rcases h01 with h | h
  · have e1 : Real.pi * ((σ.1 0 : ℝ) + 1) / (((1 : ℕ) : ℝ) + 2) = Real.pi / 3 := by
      rw [h]
      push_cast
      ring
    rw [if_pos h, e1, Real.cos_pi_div_three]
    push_cast
    norm_num
  · have e1 : Real.pi * ((σ.1 0 : ℝ) + 1) / (((1 : ℕ) : ℝ) + 2) = Real.pi - Real.pi / 3 := by
      rw [h]
      push_cast
      ring
    rw [if_neg (by omega), e1, Real.cos_pi_sub, Real.cos_pi_div_three]
    push_cast
    norm_num

end TypeA1

end Verlinde
