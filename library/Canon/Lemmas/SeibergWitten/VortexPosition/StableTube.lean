/-
The zeros of a section near the sheets of a curve of index one.
-/
import Canon.Lemmas.EmbeddedContact.Ends.Strands
import Canon.Lemmas.SeibergWitten.VortexEnd.Basic

/-!
# Stable sheets

Near an elliptic orbit a curve of index one has sheets that wind as often as possible, and between
its two ends there may be a cylinder with multiplicity. The zeros of solutions of the Seiberg-Witten
equations near such a current cannot move away from the sheets.

## Main definitions

* `SeibergWitten.VortexPosition.HasRootsNear`: functions with zeros near given points.
* `SeibergWitten.VortexPosition.IsStableTube`: sheets that wind as often as possible.
-/

open Complex EmbeddedContact.Ends Metric SeibergWitten.VortexEnd

noncomputable section

namespace SeibergWitten.VortexPosition

open Classical in
/-- On the disc of radius `d` the zeros of the function `f` are within `ε` of the points `y`, and on
circles at this distance from them its winding number is the number of these points inside. -/
def HasRootsNear (f : ℂ → ℂ) (d ε : ℝ) {m : ℕ} (y : Fin m → ℂ) : Prop :=
  (∀ x ∈ ball (0 : ℂ) d, f x = 0 → ∃ i, ‖x - y i‖ ≤ ε) ∧
    ∀ (z : ℂ) (s : ℝ), 0 < s → closedBall z s ⊆ ball 0 d → (∀ i, ε < |‖y i - z‖ - s|) →
      HasWinding (fun t => f (z + s * exp (2 * Real.pi * t * I))) 1
        ({i | y i ∈ ball z s} : Finset (Fin m)).card

/-- At an orbit of period `τ` where the fibres turn by `φ` the sheets `a` and `a'` of the two ends
of a curve wind as often as possible, and there are no modes of small size along the cylinder with
the multiplicity `k` between them. -/
structure IsStableTube (τ φ S : ℝ) (k : ℕ) {q q' : ℕ} (a : Fin q → ℂ → ℂ) (a' : Fin q' → ℂ → ℂ) :
    Prop where
  pos : 0 < τ
  exp_ne_one (j : ℕ) (hj : 0 < j) : exp (j * φ * I) ≠ 1
  isSheets : IsSheets τ φ S a
  isSheets_neg : IsSheets τ (-φ) S a'
  ne_zero (b : ℂ) (hb : S < b.re) : (∀ i, a i b ≠ 0) ∧ ∀ i, a' i b ≠ 0
  exists_le_prod (j : ℕ) (μ : ℝ) (hj : j < q) (hμ : 0 < μ)
    (h : exp (μ * τ * I) = exp ((j + 1) * φ * I)) : ∃ J : Finset (Fin q), J.card = j ∧ ∃ c > 0,
      ∀ b : ℂ, S < b.re → c * Real.exp (-(μ * b.re)) ≤ ∏ i ∈ J, ‖a i b‖
  exists_le_prod_neg (j : ℕ) (μ : ℝ) (hj : j < q') (hμ : 0 < μ)
    (h : exp (μ * τ * I) = exp (-((j + 1) * φ * I))) : ∃ J : Finset (Fin q'), J.card = j ∧ ∃ c > 0,
      ∀ b : ℂ, S < b.re → c * Real.exp (-(μ * b.re)) ≤ ∏ i ∈ J, ‖a' i b‖
  exists_rates (hk : k ≠ 0) : ∃ Λ Λ' : ℝ, (∃ c > 0, ∀ b : ℂ, S < b.re →
      c * Real.exp (-(Λ * b.re)) ≤ ∏ i, ‖a i b‖ ∧ c * Real.exp (-(Λ' * b.re)) ≤ ∏ i, ‖a' i b‖) ∧
    ∀ (j : ℕ) (μ : ℝ), 0 < j → j ≤ k → exp (μ * τ * I) = exp (j * φ * I) → μ ≤ -Λ ∨ Λ' ≤ μ

end SeibergWitten.VortexPosition
