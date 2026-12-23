import Canon.Other.Proofs.Lemmas.Knot.CodeValue.SmoothedValue
import Canon.Other.Proofs.Lemmas.Knot.Tangle.TurningParity

/-!
# The signs of a crossing and of its smoothings

The weight of a crossing does not depend on the slot it is read from. For four strands of one
colour, reversed at will, the parity signs of the crossing and of its two smoothings are computed.

## Main results

* `Canon.LinkDiagram.selfWeight_slotWord`
* `Canon.LinkDiagram.nested_sign`, `side_sign`, `crossing_sign`
-/

noncomputable section

namespace Canon

namespace LinkDiagram

open SlicedTangle

variable {κ : Type} (D : LinkDiagram) [D.Colouring κ] {G : Type} [CommGroup G] (θ : κ → G)

open Classical in
/-- The weight of a crossing read from any slot is that of its two colours and its sign. -/
theorem selfWeight_slotWord (c : Fin D.numCrossings) (k : Fin 4) :
    selfWeight θ (D.slotWord c k) =
      if D.colour (c, 1) = D.colour (c, 0)
      then θ (D.colour (c, 0)) ^ (if D.isPositive c then (1 : ℤ) else -1) else 1 := by
  have h₂ : D.colour (c, 2) = D.colour (c, 0) := D.colour_opposite c 0
  have h₃ : D.colour (c, 3) = D.colour (c, 1) := D.colour_opposite c 1
  by_cases h : D.colour (c, 1) = D.colour (c, 0)
  · cases hp : D.isPositive c <;> fin_cases k <;>
      simp [slotWord, crossingWord, cupsWord, selfWeight, Slice.selfFactor, Slice.whisker, slotEnd,
        isOutgoing, crossingIsPositive, hp, h, h₂, h₃]
  · cases hp : D.isPositive c <;> fin_cases k <;>
      simp [slotWord, crossingWord, cupsWord, selfWeight, Slice.selfFactor, Slice.whisker, slotEnd,
        h, h₂, h₃, Ne.symm h]

section Signs

variable {κ κ₂ : Type} [DecidableEq κ] {G : Type} [CommGroup G] [HasDistribNeg G] {k : κ}
  (θ : κ → G) {g : κ₂ → κ} {s : κ₂ → Bool} {a₀ a₁ a₂ a₃ : TangleEnd κ₂}
  (h₀ : g a₀.1 = k) (h₁ : g a₁.1 = k) (h₂ : g a₂.1 = k) (h₃ : g a₃.1 = k)
  (hd₀ : a₀.2 = false) (hd₂ : a₂.2 = true) (hd₁ : a₁.2 = !a₃.2)
include h₀ h₁ h₂ h₃ hd₀ hd₂

include hd₁ in
/-- Strands of colour `k` turned into two nested strands: evenly many, and the signs cancel. -/
theorem nested_sign (hf₁ : redirectEnd g s a₁ = (redirectEnd g s a₀).flip)
    (hf₂ : redirectEnd g s a₂ = (redirectEnd g s a₃).flip) :
    Even ([a₀, a₃, a₂, a₁].countP fun a => s a.1) ∧
      (reversalParity k g s [a₀, a₃, a₂, a₁] : G) *
        framedWeight k θ (smoothingWord false
          ![redirectEnd g s a₀, redirectEnd g s a₁, redirectEnd g s a₂, redirectEnd g s a₃]) =
        1 := by
  obtain ⟨q₀, d₀⟩ := a₀
  obtain ⟨q₁, d₁⟩ := a₁
  obtain ⟨q₂, d₂⟩ := a₂
  obtain ⟨q₃, d₃⟩ := a₃
  simp only at h₀ h₁ h₂ h₃ hd₀ hd₁ hd₂
  subst hd₀ hd₁ hd₂
  simp only [redirectEnd, TangleEnd.flip, Prod.mk.injEq] at hf₁ hf₂
  cases e₀ : s q₀ <;> cases e₁ : s q₁ <;> cases e₂ : s q₂ <;> cases e₃ : s q₃ <;> cases d₃ <;>
    simp [e₀, e₁, e₂, e₃] at hf₁ hf₂ <;>
    simp [smoothingWord, framedWeight, turningParity, selfWeight, Slice.turningFactor,
      Slice.selfFactor, reversalParity, redirectEnd, e₀, e₁, e₂, e₃, h₀, h₁, h₂, h₃, Nat.even_iff,
      pow_succ]

include hd₁ in
/-- Strands of colour `k` turned into two strands side by side: evenly many, and the signs make
`-1`. -/
theorem side_sign (hf₁ : redirectEnd g s a₁ = (redirectEnd g s a₂).flip)
    (hf₃ : redirectEnd g s a₃ = (redirectEnd g s a₀).flip) :
    Even ([a₀, a₃, a₂, a₁].countP fun a => s a.1) ∧
      (reversalParity k g s [a₀, a₃, a₂, a₁] : G) *
        framedWeight k θ (smoothingWord true
          ![redirectEnd g s a₀, redirectEnd g s a₁, redirectEnd g s a₂, redirectEnd g s a₃]) =
        -1 := by
  obtain ⟨q₀, d₀⟩ := a₀
  obtain ⟨q₁, d₁⟩ := a₁
  obtain ⟨q₂, d₂⟩ := a₂
  obtain ⟨q₃, d₃⟩ := a₃
  simp only at h₀ h₁ h₂ h₃ hd₀ hd₁ hd₂
  subst hd₀ hd₁ hd₂
  simp only [redirectEnd, TangleEnd.flip, Prod.mk.injEq] at hf₁ hf₃
  cases e₀ : s q₀ <;> cases e₁ : s q₁ <;> cases e₂ : s q₂ <;> cases e₃ : s q₃ <;> cases d₃ <;>
    simp [e₀, e₁, e₂, e₃] at hf₁ hf₃ <;>
    simp [smoothingWord, framedWeight, turningParity, selfWeight, Slice.turningFactor,
      Slice.selfFactor, reversalParity, redirectEnd, e₀, e₁, e₂, e₃, h₀, h₁, h₂, h₃, Nat.even_iff,
      pow_succ]

omit h₁ h₂ hd₂ in
/-- A crossing of two strands of colour `k`, read from its incoming lower slot. -/
theorem crossing_sign (hθ : (θ k)⁻¹ = -θ k) :
    framedWeight k θ (crossingWord (redirectEnd g (fun _ => false) a₃)
      (redirectEnd g (fun _ => false) a₀) true) = -θ k := by
  obtain ⟨q₀, d₀⟩ := a₀
  obtain ⟨q₃, d₃⟩ := a₃
  simp only at h₀ h₃ hd₀
  subst hd₀
  cases d₃ <;>
    simp [crossingWord, cupsWord, framedWeight, turningParity, selfWeight, Slice.turningFactor,
      Slice.selfFactor, Slice.whisker, redirectEnd, crossingIsPositive, h₀, h₃, hθ]

end Signs

end LinkDiagram

end Canon
