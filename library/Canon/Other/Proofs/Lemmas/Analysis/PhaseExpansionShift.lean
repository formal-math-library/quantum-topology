import Canon.Other.Proofs.Lemmas.Analysis.PhaseExpansion
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Uniform expansions at a shifted level

A sequence that at the level `k` is a power of `k + n`, times `exp (a / (k + n))`, times a sequence
with a phase expansion at `k + n`, has a uniform expansion over any list of phases containing all
those with a nonzero coefficient.

## Main results

* `Canon.exists_injective_fin_range_eq`: a finite set with a chosen member as such a list;
* `Canon.HasPhaseExpansion.exists_hasUniformExpansion_shift`.
-/

noncomputable section

open Filter Asymptotics

namespace Canon

/-- A finite set is the range of an injective list which begins with a given member. -/
theorem exists_injective_fin_range_eq {X : Type*} {s : Set X} (hs : s.Finite) {x : X}
    (hx : x ∈ s) :
    ∃ (N : ℕ) (q : Fin (N + 1) → X), Function.Injective q ∧ q 0 = x ∧ Set.range q = s := by
  obtain ⟨N, hN⟩ := Nat.exists_eq_add_of_le' ((Set.ncard_pos hs).2 ⟨x, hx⟩)
  have : Finite s := hs.to_subtype
  let e : Fin (N + 1) ≃ s := ((Finite.equivFin s).trans (finCongr hN)).symm
  let e' : Fin (N + 1) ≃ s := (Equiv.swap 0 (e.symm ⟨x, hx⟩)).trans e
  refine ⟨N, fun i => (e' i : X), Subtype.val_injective.comp e'.injective, ?_, ?_⟩
  · simp [e']
  · ext y
    exact ⟨by rintro ⟨i, rfl⟩; exact (e' i).2, fun hy => ⟨e'.symm ⟨y, hy⟩, by simp⟩⟩

variable {ι : Type*} [Fintype ι] {W Z : ℕ → ℂ} {c : ι → UnitAddCircle} {D : ℤ} {A : ι → ℕ → ℂ}

/-- The uniform expansion of `k ↦ C (k + n) ^ (x / 2) exp (a / (k + n)) W (k + n)`. -/
theorem HasPhaseExpansion.exists_hasUniformExpansion_shift (h : HasPhaseExpansion W c D A)
    {m : ℕ} {q : Fin (m + 1) → UnitAddCircle} (hA : ∀ i, c i ∉ Set.range q → A i = 0)
    (n : ℕ) (C a : ℂ) (x : ℤ)
    (hZ : ∀ᶠ k in atTop, Z k =
      C * halfPower x (k + n) * Complex.exp (a / ((k + n : ℕ) : ℂ)) * W (k + n)) :
    ∃ (d : Fin (m + 1) → ℝ) (b : Fin (m + 1) → ℂ) (α : Fin (m + 1) → ℕ → ℂ),
      (∀ j, ∃ i : ℤ, d j = (i : ℝ) / 2) ∧
        HasUniformExpansion Z q d fun j l ↦ if l = 0 then b j else b j * α j l := by
  obtain ⟨B, hB⟩ := h.exists_restrict q hA
  obtain ⟨G, hG⟩ := exists_hasHalfPowerSeries (F := fun t => C * Complex.exp (a * t))
    (analyticAt_const.mul (analyticAt_const.mul analyticAt_id).cexp)
  obtain ⟨B', hB'⟩ := ((hB.mul_series hG).mul_halfPower x).comp_add n
  refine (hB'.congr ?_).exists_hasUniformExpansion
  filter_upwards [hZ] with k hk
  rw [hk, div_eq_mul_inv]
  ring

end Canon

end
