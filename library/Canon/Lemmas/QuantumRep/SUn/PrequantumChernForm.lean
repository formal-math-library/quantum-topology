/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.Faithful.Assembly.QuantumModuli

/-!
# The Chern form of the prequantum line bundle

The prequantum line bundle over the moduli space of flat `SU(n)`-connections with holonomy
`exp(2πid/n)` exists for every `d`.  Its Chern form is `2n / gcd(n, d)` times the symplectic form
`ω(φ₁, φ₂) = ∫ {φ₁ ∧ φ₂}`, and this property determines it.  In rank at least two no line bundle has
the Chern form `ω`, and none has the curvature `√-1 ω / 2π`.

## Main results

* `QuantumRep.SUn.exists_prequantumModuli_iff_hasChernForm`
-/

open Supplements Real

noncomputable section

namespace QuantumRep.SUn

variable {g n : ℕ}

/-- **The Chern form of the prequantum line bundle** `L` in genus `g ≥ 2` and rank `n ≥ 1`.  There is
such a line bundle, and a line bundle with a connection is one exactly when its Chern form is
`2n / gcd(n, d)` times `ω(φ₁, φ₂) = ∫ {φ₁ ∧ φ₂}`, which is its curvature divided by `-2π√-1`.  For
`n ≥ 2` no line bundle with a connection has the Chern form `ω`, nor the curvature `√-1 ω / 2π`, that
is the Chern form `-ω / 4π²`. -/
theorem exists_prequantumModuli_iff_hasChernForm (hg : 2 ≤ g) (hn : 0 < n) (d : ZMod n) :
    Nonempty (PrequantumModuli g n d) ∧
    (∀ L : ModuliLineBundle g n d, (∃ Q : PrequantumModuli g n d, Q.toModuliLineBundle = L) ↔
      L.HasChernForm (2 * (n / Nat.gcd n d.val : ℕ))) ∧
    (2 ≤ n → ∀ L : ModuliLineBundle g n d,
      ¬ L.HasChernForm 1 ∧ ¬ L.HasChernForm (-(1 / (4 * π ^ 2)))) := by
  refine ⟨FurtherTheory.Faithful.nonempty_prequantumModuli hg hn d, fun L =>
    ⟨fun ⟨Q, hQ⟩ => hQ ▸ hasChernForm_of_isAmpleGenerator Q.isAmpleGenerator,
      fun h => ⟨{ L with isAmpleGenerator := isAmpleGenerator_of_hasChernForm h }, rfl⟩⟩,
    fun h2 L => ?_⟩
  -- the Chern form is an even multiple of the symplectic form
  have key {s : ℝ} (h : L.HasChernForm s) : ∃ k : ℤ, ((2 * k : ℤ) : ℝ) = s := by
    obtain ⟨k, hk⟩ := h.exists_int h2
    exact ⟨k * ampleMultiple n d, by rw [hk]; push_cast; ring⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨k, hk⟩ := key h
    have : 2 * k = 1 := by exact_mod_cast hk
    omega
  · obtain ⟨k, hk⟩ := key h
    have h0 : 0 < 1 / (4 * π ^ 2) := by positivity
    have h1 : 1 / (4 * π ^ 2) < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith [two_le_pi]
    have h3 : -1 < 2 * k := by
      exact_mod_cast (show (-1 : ℝ) < ((2 * k : ℤ) : ℝ) by rw [hk]; linarith)
    have h4 : 2 * k < 0 := by
      exact_mod_cast (show ((2 * k : ℤ) : ℝ) < (0 : ℝ) by rw [hk]; linarith)
    omega

end QuantumRep.SUn

end
