/-
Sheets near the short orbit of an irrational ellipsoid are stable.
-/
import Canon.Lemmas.SeibergWitten.VortexPosition.StableTube
import Mathlib.NumberTheory.Real.Irrational

/-!
# Sheets near a short orbit

Let an orbit have the period one, and let the fibres turn by `2 π / T`, up to full turns. Sheets
that decay at the rate `2 π / T` wind as often as possible, if together with the multiplicity of the
orbit there are at most `T` of them.

## Main result

* `SeibergWitten.VortexPosition.isStableTube_of_le`
-/

open Complex SeibergWitten.VortexEnd
open scoped Real

noncomputable section

namespace SeibergWitten.VortexPosition

variable {T φ : ℝ} {m : ℤ}

/-- The rates of the modes that turn `i` times as fast as the fibres. -/
private theorem exists_rate_eq (hφ : φ = 2 * π * (1 / T + m)) {i : ℕ} {μ : ℝ}
    (h : exp (μ * (1 : ℝ) * I) = exp (i * φ * I)) : ∃ n : ℤ, μ = 2 * π * (i / T + n) := by
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h
  have h1 : μ = i * φ + n * (2 * π) := by
    have h2 := congrArg im hn
    simpa using h2
  refine ⟨i * m + n, ?_⟩
  rw [h1, hφ]
  push_cast
  ring

/-- **Sheets near a short orbit are stable.** -/
theorem isStableTube_of_le {S c : ℝ} (hT : 0 < T) (hTi : Irrational T)
    (hφ : φ = 2 * π * (1 / T + m)) {k q : ℕ} (hk : k + q ≤ T) {a : Fin q → ℂ → ℂ}
    (ha : IsSheets 1 φ S a) (hc : 0 < c)
    (hca : ∀ i b, S < b.re → c * Real.exp (-(2 * π / T * b.re)) ≤ ‖a i b‖) (a' : Fin 0 → ℂ → ℂ) :
    IsStableTube 1 φ S k a a' := by
  have hπ := Real.pi_pos
  have hprod (J : Finset (Fin q)) (b : ℂ) (hb : S < b.re) :
      c ^ J.card * Real.exp (-(J.card * (2 * π / T) * b.re)) ≤ ∏ i ∈ J, ‖a i b‖ := by
    have h1 : c ^ J.card * Real.exp (-(J.card * (2 * π / T) * b.re)) =
        ∏ _i ∈ J, c * Real.exp (-(2 * π / T * b.re)) := by
      rw [Finset.prod_const, mul_pow, ← Real.exp_nat_mul]
      ring_nf
    rw [h1]
    exact Finset.prod_le_prod (fun i _ => by positivity) fun i _ => hca i b hb
  refine ⟨one_pos, fun j hj h => ?_, ha, ⟨fun i => i.elim0, ⟨1, fun i => i.elim0⟩, fun i => i.elim0,
    1, one_pos, fun i => i.elim0⟩, fun b hb => ⟨fun i => norm_pos_iff.1 ((mul_pos hc
      (Real.exp_pos _)).trans_le (hca i b hb)), fun i => i.elim0⟩, fun j μ hj hμ h => ?_,
    fun j μ hj => absurd hj (Nat.not_lt_zero j), fun _ => ⟨q * (2 * π / T), 0,
      ⟨min (c ^ q) 1, lt_min (pow_pos hc q) one_pos, fun b hb => ⟨?_, by simp⟩⟩,
        fun j μ hj hjk h => ?_⟩⟩
  · obtain ⟨n, hn⟩ := exists_rate_eq (μ := 0) hφ (i := j) (by simpa using h.symm)
    have h1 : (j : ℝ) / T = -n := by
      have h2 := (mul_eq_zero.1 hn.symm).resolve_left (by positivity)
      linarith
    have h2 : (j : ℝ) = -n * T := (div_eq_iff hT.ne').1 h1
    have h3 : (n : ℝ) ≠ 0 := fun h3 => by
      rw [h3, neg_zero, zero_mul] at h2
      exact hj.ne' (by exact_mod_cast h2)
    refine hTi ⟨-j / n, ?_⟩
    push_cast
    rw [div_eq_iff h3, h2]
    ring
  · obtain ⟨n, hn⟩ := exists_rate_eq hφ (i := j + 1) (by exact_mod_cast h)
    obtain ⟨J, -, hJ⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin q))) (n := j)
      (by simpa using hj.le)
    have h1 : ((j + 1 : ℕ) : ℝ) / T ≤ 1 := (div_le_one hT).2 (le_trans (by exact_mod_cast hj)
      ((le_add_of_nonneg_left (Nat.cast_nonneg k)).trans hk))
    have hn0 : 0 ≤ n := by
      by_contra! h2
      have h3 : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h2
      nlinarith
    have h2 : 0 ≤ μ - j * (2 * π / T) := by
      have h3 : μ - j * (2 * π / T) = 2 * π * (1 / T + n) := by
        rw [hn]
        push_cast
        ring
      rw [h3]
      positivity
    refine ⟨J, hJ, c ^ j * Real.exp ((μ - j * (2 * π / T)) * S), by positivity, fun b hb => ?_⟩
    have h3 := hprod J b hb
    rw [hJ] at h3
    refine le_trans ?_ h3
    rw [mul_assoc, ← Real.exp_add]
    gcongr
    nlinarith
  · refine le_trans ?_ (by simpa using hprod Finset.univ b hb)
    gcongr
    exact min_le_left _ _
  · obtain ⟨n, rfl⟩ := exists_rate_eq hφ h
    rcases lt_or_ge n 0 with hn | hn
    · have h1 : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn
      have h2 : (j + q) / T ≤ 1 := (div_le_one hT).2 (le_trans (by gcongr) hk)
      have h3 : q * (2 * π / T) = 2 * π * ((j + q) / T - j / T) := by ring
      left
      rw [h3, ← mul_neg]
      gcongr
      linarith
    · right
      positivity

end SeibergWitten.VortexPosition
