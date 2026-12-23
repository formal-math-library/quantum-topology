/-
Mixing a family of fields along the circle with cut-off functions.
-/
import Canon.Lemmas.Topology.SelfLinkingOrder.Displacement

/-!
# Mixing fields with cut-off functions

Given fields `X N W` along the circle indexed by pairs of finite sets, and cut-off functions `χ p`
on the circle, `SelfLinkingOrder.mixed κ χ X N W` is the field
`X ∅ ∅ + ∑ p ∈ N, χ p • (X {p} ∅ - X ∅ ∅) + ∑ w ∈ W, χ (κ w) • (X ∅ {w} - X ∅ ∅)`.
Adding an element to `N` or `W` changes it only where the cut-off function of the element does not
vanish, and where exactly one cut-off function is `1` and the others vanish it is `X {p} ∅`,
`X ∅ {w}` or `X ∅ ∅`.
-/

open Set Function
open scoped ContDiff

noncomputable section

namespace SelfLinkingOrder

variable (κ : Circle → EuclideanSpace ℝ (Fin 3)) (χ : EuclideanSpace ℝ (Fin 3) → Circle → ℝ)
  (X : Finset (EuclideanSpace ℝ (Fin 3)) → Finset Circle → Circle → EuclideanSpace ℝ (Fin 3))

/-- The field `X ∅ ∅ + ∑ p ∈ N, χ p • (X {p} ∅ - X ∅ ∅) + ∑ w ∈ W, χ (κ w) • (X ∅ {w} - X ∅ ∅)`
along the circle. -/
def mixed (N : Finset (EuclideanSpace ℝ (Fin 3))) (W : Finset Circle) (z : Circle) :
    EuclideanSpace ℝ (Fin 3) :=
  X ∅ ∅ z + ∑ p ∈ N, χ p z • (X {p} ∅ z - X ∅ ∅ z) + ∑ w ∈ W, χ (κ w) z • (X ∅ {w} z - X ∅ ∅ z)

variable {κ χ X}

/-- A mixture of smooth fields with smooth cut-off functions is smooth. -/
theorem contDiff_mixed (hχ : ∀ p, ContDiff ℝ ∞ fun t => χ p (Circle.exp t))
    (hX : ∀ N W, ContDiff ℝ ∞ fun t => X N W (Circle.exp t))
    (N : Finset (EuclideanSpace ℝ (Fin 3))) (W : Finset Circle) :
    ContDiff ℝ ∞ fun t => mixed κ χ X N W (Circle.exp t) := by
  unfold mixed
  exact ((hX ∅ ∅).add (ContDiff.sum fun p _ => (hχ p).smul ((hX {p} ∅).sub (hX ∅ ∅)))).add
    (ContDiff.sum fun w _ => (hχ (κ w)).smul ((hX ∅ {w}).sub (hX ∅ ∅)))

/-- Adding `p₀` to the first set does not change the mixture where `χ p₀` vanishes. -/
theorem mixed_insert_left [DecidableEq (EuclideanSpace ℝ (Fin 3))]
    {N : Finset (EuclideanSpace ℝ (Fin 3))} {W : Finset Circle} {p₀ : EuclideanSpace ℝ (Fin 3)}
    {z : Circle} (hp : p₀ ∉ N) (h0 : χ p₀ z = 0) :
    mixed κ χ X (insert p₀ N) W z = mixed κ χ X N W z := by
  simp only [mixed, Finset.sum_insert hp, h0, zero_smul, zero_add]

/-- Adding `w₀` to the second set does not change the mixture where `χ (κ w₀)` vanishes. -/
theorem mixed_insert_right [DecidableEq Circle] {N : Finset (EuclideanSpace ℝ (Fin 3))}
    {W : Finset Circle} {w₀ : Circle} {z : Circle} (hw : w₀ ∉ W) (h0 : χ (κ w₀) z = 0) :
    mixed κ χ X N (insert w₀ W) z = mixed κ χ X N W z := by
  simp only [mixed, Finset.sum_insert hw, h0, zero_smul, zero_add]

/-- Where `χ q` is `1` and the other cut-off functions vanish, the mixture is `X {q} ∅` or
`X ∅ ∅`, according to whether `q` is in the first set. -/
theorem mixed_eq_of_left [DecidableEq (EuclideanSpace ℝ (Fin 3))]
    {N : Finset (EuclideanSpace ℝ (Fin 3))} {W : Finset Circle} {q : EuclideanSpace ℝ (Fin 3)}
    {z : Circle} (h1 : χ q z = 1) (hN : ∀ p ∈ N, p ≠ q → χ p z = 0)
    (hW : ∀ w ∈ W, χ (κ w) z = 0) :
    mixed κ χ X N W z = if q ∈ N then X {q} ∅ z else X ∅ ∅ z := by
  have e2 : ∑ w ∈ W, χ (κ w) z • (X ∅ {w} z - X ∅ ∅ z) = 0 :=
    Finset.sum_eq_zero fun w hw => by rw [hW w hw, zero_smul]
  rw [mixed, e2, add_zero]
  split_ifs with hq
  · rw [Finset.sum_eq_single_of_mem q hq fun p hp hne => by rw [hN p hp hne, zero_smul], h1,
      one_smul, add_sub_cancel]
  · rw [Finset.sum_eq_zero fun p hp => by
      rw [hN p hp fun h => hq (h ▸ hp), zero_smul], add_zero]

/-- Where `χ (κ w₀)` is `1` and the other cut-off functions vanish, the mixture is `X ∅ {w₀}` or
`X ∅ ∅`, according to whether `w₀` is in the second set. -/
theorem mixed_eq_of_right [DecidableEq Circle] {N : Finset (EuclideanSpace ℝ (Fin 3))}
    {W : Finset Circle} {w₀ : Circle} {z : Circle} (h1 : χ (κ w₀) z = 1)
    (hN : ∀ p ∈ N, χ p z = 0)
    (hW : ∀ w ∈ W, w ≠ w₀ → χ (κ w) z = 0) :
    mixed κ χ X N W z = if w₀ ∈ W then X ∅ {w₀} z else X ∅ ∅ z := by
  have e1 : ∑ p ∈ N, χ p z • (X {p} ∅ z - X ∅ ∅ z) = 0 :=
    Finset.sum_eq_zero fun p hp => by rw [hN p hp, zero_smul]
  rw [mixed, e1, add_zero]
  split_ifs with hw
  · rw [Finset.sum_eq_single_of_mem w₀ hw fun w hw' hne => by rw [hW w hw' hne, zero_smul], h1,
      one_smul, add_sub_cancel]
  · rw [Finset.sum_eq_zero fun w hw' => by
      rw [hW w hw' fun h => hw (h ▸ hw'), zero_smul], add_zero]

end SelfLinkingOrder
