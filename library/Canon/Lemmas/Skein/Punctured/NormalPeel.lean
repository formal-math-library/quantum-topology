/-
Curves in normal position with corner arcs of both kinds.
-/
import Canon.Lemmas.Skein.Punctured.PeelCycle
import Canon.Lemmas.Skein.Punctured.PeelCircle

/-!
# Curves in normal position with corner arcs of both kinds

A curve in normal position with corner arcs of both kinds runs once round a lattice point,
through the four unit squares at this point (`Skein.Punctured.IsNormal.exists_round`): it does
not advance, and it is moved to a round circle about the lattice point by a straight move
(`Skein.Punctured.IsNormal.pClass_of_round`), so its class in the skein algebra is a multiple of
the class of the loop round the puncture.

## Main results

* `Skein.Punctured.IsNormal.period_eq_zero_of_alpha_of_beta`: such a curve does not advance.
* `Skein.Punctured.IsNormal.pClass_of_alpha_of_beta`: the class of such a curve is a multiple of
  the class of the loop round the puncture.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Punctured

open Set

variable (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- A curve in normal position with corner arcs of both kinds does not advance: it has corner
arcs round all four corners of the unit square, and the innermost corner arcs round a lattice
point, in the four unit squares at this point, follow each other and close up. -/
theorem IsNormal.period_eq_zero_of_alpha_of_beta {N : ℕ} {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ}
    (h : IsNormal N c w) (ha : arcCount N (IsAlpha c) ≠ 0) (hb : arcCount N (IsBeta c) ≠ 0) :
    w = 0 :=
  (h.exists_round ha hb).2.1

/-- **The loop round the puncture.**  A curve in normal position with corner arcs of both kinds
consists of four corner arcs round a lattice point; its class is a multiple of the class of the
loop round the puncture. -/
theorem IsNormal.pClass_of_alpha_of_beta {N : ℕ} {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ}
    (h : IsNormal N c w) (ha : arcCount N (IsAlpha c) ≠ 0) (hb : arcCount N (IsBeta c) ≠ 0) :
    ∃ r : R, pClass o' R A ![c] = r • punctureClass o' R A := by
  obtain ⟨rfl, rfl, O, k, σ, r₀, r₁, r₂, r₃, hO, hσ, h₀, h₁, h₂, h₃, h₁', h₃', h₀₂, e₀, e₁, e₂,
    e₃⟩ := h.exists_round ha hb
  exact h.pClass_of_round o' R A hO hσ h₀ h₁ h₂ h₃ h₁' h₃' h₀₂ e₀ e₁ e₂ e₃

end Skein.Punctured
