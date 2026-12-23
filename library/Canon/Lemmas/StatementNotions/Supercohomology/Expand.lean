import Canon.Lemmas.StatementNotions.Supercohomology.Cochain
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Coboundaries written out on the vertices

The coboundary of a cochain of degree at most five, as an alternating sum over the vertices.
-/

namespace StatementNotions.Cochain

variable {ι A : Type*} [AddCommGroup A]

/-- The coboundary of a cochain of degree two, written out. -/
theorem coboundary_two (c : (Fin 3 → ι) → A) (p q r s : ι) :
    coboundary c ![p, q, r, s] =
      c ![q, r, s] - c ![p, r, s] + c ![p, q, s] - c ![p, q, r] := by
  have h0 : (0 : Fin 4).removeNth ![p, q, r, s] = ![q, r, s] := by
    funext i; fin_cases i <;> rfl
  have h1 : (1 : Fin 4).removeNth ![p, q, r, s] = ![p, r, s] := by
    funext i; fin_cases i <;> rfl
  have h2 : (2 : Fin 4).removeNth ![p, q, r, s] = ![p, q, s] := by
    funext i; fin_cases i <;> rfl
  have h3 : (3 : Fin 4).removeNth ![p, q, r, s] = ![p, q, r] := by
    funext i; fin_cases i <;> rfl
  rw [coboundary, Fin.sum_univ_four, h0, h1, h2, h3]
  change (1 : ℤ) • _ + (-1 : ℤ) • _ + (1 : ℤ) • _ + (-1 : ℤ) • _ = _
  simp only [one_smul, neg_smul]
  abel

/-- The coboundary of a cochain of degree three, written out. -/
theorem coboundary_three (c : (Fin 4 → ι) → A) (p q r s t : ι) :
    coboundary c ![p, q, r, s, t] =
      c ![q, r, s, t] - c ![p, r, s, t] + c ![p, q, s, t] - c ![p, q, r, t] + c ![p, q, r, s] := by
  have h0 : (0 : Fin 5).removeNth ![p, q, r, s, t] = ![q, r, s, t] := by
    funext i; fin_cases i <;> rfl
  have h1 : (1 : Fin 5).removeNth ![p, q, r, s, t] = ![p, r, s, t] := by
    funext i; fin_cases i <;> rfl
  have h2 : (2 : Fin 5).removeNth ![p, q, r, s, t] = ![p, q, s, t] := by
    funext i; fin_cases i <;> rfl
  have h3 : (3 : Fin 5).removeNth ![p, q, r, s, t] = ![p, q, r, t] := by
    funext i; fin_cases i <;> rfl
  have h4 : (4 : Fin 5).removeNth ![p, q, r, s, t] = ![p, q, r, s] := by
    funext i; fin_cases i <;> rfl
  rw [coboundary, Fin.sum_univ_five, h0, h1, h2, h3, h4]
  change (1 : ℤ) • _ + (-1 : ℤ) • _ + (1 : ℤ) • _ + (-1 : ℤ) • _ + (1 : ℤ) • _ = _
  simp only [one_smul, neg_smul]
  abel

/-- The coboundary of a cochain of degree four, written out. -/
theorem coboundary_four (c : (Fin 5 → ι) → A) (p q r s t u : ι) :
    coboundary c ![p, q, r, s, t, u] =
      c ![q, r, s, t, u] - c ![p, r, s, t, u] + c ![p, q, s, t, u] - c ![p, q, r, t, u] +
        c ![p, q, r, s, u] - c ![p, q, r, s, t] := by
  have h0 : (0 : Fin 6).removeNth ![p, q, r, s, t, u] = ![q, r, s, t, u] := by
    funext i; fin_cases i <;> rfl
  have h1 : (1 : Fin 6).removeNth ![p, q, r, s, t, u] = ![p, r, s, t, u] := by
    funext i; fin_cases i <;> rfl
  have h2 : (2 : Fin 6).removeNth ![p, q, r, s, t, u] = ![p, q, s, t, u] := by
    funext i; fin_cases i <;> rfl
  have h3 : (3 : Fin 6).removeNth ![p, q, r, s, t, u] = ![p, q, r, t, u] := by
    funext i; fin_cases i <;> rfl
  have h4 : (4 : Fin 6).removeNth ![p, q, r, s, t, u] = ![p, q, r, s, u] := by
    funext i; fin_cases i <;> rfl
  have h5 : (5 : Fin 6).removeNth ![p, q, r, s, t, u] = ![p, q, r, s, t] := by
    funext i; fin_cases i <;> rfl
  rw [coboundary, Fin.sum_univ_six, h0, h1, h2, h3, h4, h5]
  change (1 : ℤ) • _ + (-1 : ℤ) • _ + (1 : ℤ) • _ + (-1 : ℤ) • _ + (1 : ℤ) • _ + (-1 : ℤ) • _ = _
  simp only [one_smul, neg_smul]
  abel

/-- The coboundary of a cochain of degree five, written out. -/
theorem coboundary_five (c : (Fin 6 → ι) → A) (p q r s t u v : ι) :
    coboundary c ![p, q, r, s, t, u, v] =
      c ![q, r, s, t, u, v] - c ![p, r, s, t, u, v] + c ![p, q, s, t, u, v] -
        c ![p, q, r, t, u, v] + c ![p, q, r, s, u, v] - c ![p, q, r, s, t, v] +
        c ![p, q, r, s, t, u] := by
  have h0 : (0 : Fin 7).removeNth ![p, q, r, s, t, u, v] = ![q, r, s, t, u, v] := by
    funext i; fin_cases i <;> rfl
  have h1 : (1 : Fin 7).removeNth ![p, q, r, s, t, u, v] = ![p, r, s, t, u, v] := by
    funext i; fin_cases i <;> rfl
  have h2 : (2 : Fin 7).removeNth ![p, q, r, s, t, u, v] = ![p, q, s, t, u, v] := by
    funext i; fin_cases i <;> rfl
  have h3 : (3 : Fin 7).removeNth ![p, q, r, s, t, u, v] = ![p, q, r, t, u, v] := by
    funext i; fin_cases i <;> rfl
  have h4 : (4 : Fin 7).removeNth ![p, q, r, s, t, u, v] = ![p, q, r, s, u, v] := by
    funext i; fin_cases i <;> rfl
  have h5 : (5 : Fin 7).removeNth ![p, q, r, s, t, u, v] = ![p, q, r, s, t, v] := by
    funext i; fin_cases i <;> rfl
  have h6 : (6 : Fin 7).removeNth ![p, q, r, s, t, u, v] = ![p, q, r, s, t, u] := by
    funext i; fin_cases i <;> rfl
  rw [coboundary, Fin.sum_univ_seven, h0, h1, h2, h3, h4, h5, h6]
  change (1 : ℤ) • _ + (-1 : ℤ) • _ + (1 : ℤ) • _ + (-1 : ℤ) • _ + (1 : ℤ) • _ + (-1 : ℤ) • _ +
    (1 : ℤ) • _ = _
  simp only [one_smul, neg_smul]
  abel

end StatementNotions.Cochain
