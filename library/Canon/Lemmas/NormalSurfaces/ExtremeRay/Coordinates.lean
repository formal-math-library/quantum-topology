/-
Extreme solutions of the matching equations.
-/
import Canon.Lemmas.NormalSurface.Gluing.CellDictionary
import Canon.Lemmas.NormalSurfaces.ExtremeRay.Certificate

/-!
# Extreme piece coordinates

In piece coordinates of a gluing of `n` tetrahedra, below the support of compatible coordinates
with positive Euler characteristic there is an extreme solution with positive Euler
characteristic.  It is compatible and connected, and its entries are at most `(10 * n)!`, so their
binary length is polynomial in `n`.

## Main results

* `NormalSurfaces.exists_isExtremeSolution_eulerCharacteristic_pos`: the extreme solution.
* `NormalSurfaces.IsExtremeSolution.isConnectedCoordinates`: extreme solutions are connected.
* `NormalSurfaces.IsExtremeSolution.apply_le_factorial`: they are small.

This file contains lemmas and auxiliary definitions only.
-/

open TetrahedralGluing NormalSurface

namespace NormalSurfaces

variable {n : ℕ} {g : TetrahedralGluing (Fin n)} {x : Fin n × Fin 10 → ℕ}

/-- The coefficients of the matching equations are `0`, `1` and `-1`. -/
theorem abs_le_one_of_mem_matchingEquations {r : Fin n × Fin 10 → ℤ}
    (hr : r ∈ g.matchingEquations) (i : Fin n × Fin 10) : |r i| ≤ (1 : ℕ) := by
  simp only [matchingEquations, List.mem_flatMap, List.mem_map] at hr
  obtain ⟨t, -, a, -, b, -, rfl⟩ := hr
  simpa using g.abs_matchingRow_le (t, a) b i

/-- Coordinates whose support lies in the support of compatible ones are compatible. -/
theorem isCompatible_of_support_subset {y : Fin n × Fin 10 → ℕ} (hx : IsCompatible x)
    (h : ∀ i, y i ≠ 0 → x i ≠ 0) : IsCompatible y :=
  fun t k l hk hl hne => (hx t k l hk hl hne).imp (fun e => by_contra fun hy => h _ hy e)
    fun e => by_contra fun hy => h _ hy e

/-- An extreme solution has entries at most `(10 * n)!`. -/
theorem IsExtremeSolution.apply_le_factorial (h : IsExtremeSolution g.matchingEquations x)
    (i : Fin n × Fin 10) : x i ≤ (10 * n).factorial := by
  simpa [mul_comm n 10] using
    h.apply_le (c := 1) (fun _ hr => abs_le_one_of_mem_matchingEquations hr) le_rfl i

/-- An extreme compatible solution is connected. -/
theorem IsExtremeSolution.isConnectedCoordinates
    (h : IsExtremeSolution g.matchingEquations x) (hc : IsCompatible x) :
    g.IsConnectedCoordinates x := by
  have hi := h.isIndecomposableSolution
  by_contra hcon
  obtain ⟨y, z, hy0, hz0, hy, -, hsum⟩ :=
    g.exists_solution_add_of_not_connected hi.2.1 hc hi.1 hcon
  rcases hi.2.2 y hy (hsum ▸ le_self_add) with e | e
  · exact hy0 e
  · exact hz0 (by simpa [e] using hsum)

/-- Below the support of a solution with positive Euler characteristic lies an extreme solution
with positive Euler characteristic. -/
theorem exists_isExtremeSolution_eulerCharacteristic_pos (hrev : g.HasNoReversedEdge)
    (hx : SolvesAll g.matchingEquations x) {χ : ℤ} (hχ : g.HasEulerCharacteristic x χ)
    (hpos : 0 < χ) :
    ∃ (y : Fin n × Fin 10 → ℕ) (χ' : ℤ), IsExtremeSolution g.matchingEquations y ∧
      (∀ i, y i ≠ 0 → x i ≠ 0) ∧ g.HasEulerCharacteristic y χ' ∧ 0 < χ' := by
  classical
  let F : (Fin n × Fin 10 → ℕ) → ℤ := fun a =>
    if h : ∃ c, g.HasEulerCharacteristic a c then h.choose else 0
  have hF : ∀ a, SolvesAll g.matchingEquations a → g.HasEulerCharacteristic a (F a) :=
    fun a ha => by
      have h := g.exists_hasEulerCharacteristic ((g.solvesAll_matchingEquations_iff a).1 ha)
      simp only [F, dif_pos h]
      exact h.choose_spec
  have hadd : ∀ a b, SolvesAll g.matchingEquations a → SolvesAll g.matchingEquations b →
      F (a + b) = F a + F b := fun a b ha hb => by
    have ha' := (g.solvesAll_matchingEquations_iff a).1 ha
    have hb' := (g.solvesAll_matchingEquations_iff b).1 hb
    have hab := (g.solvesAll_matchingEquations_iff _).2 (g.arcSum_add_eq_partner ha' hb')
    exact (hF _ hab).unique g
      (HasEulerCharacteristic.add g hrev ha' (hF a ha) (hF b hb))
  have hFx : 0 < F x := by rwa [(hF x hx).unique g hχ]
  obtain ⟨y, hy, hsupp, hp⟩ := exists_isExtremeSolution_pos F hadd hx hFx
  exact ⟨y, F y, hy, hsupp, hF y hy.2.1, hp⟩

end NormalSurfaces
