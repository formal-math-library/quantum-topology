import Canon.Other.Proofs.Lemmas.Knot.LinkingNumber

/-!
# Loops separated by a plane

A direction across the plane is a pole of the Gauss integral, so the loops do not link.

## Main results

* `Canon.gaussLinkingIntegral_eq_zero_of_le`
-/

noncomputable section

namespace Canon

open GaussIntegral in
/-- Loops separated by a plane `x = c` have Gauss integral zero. -/
theorem gaussLinkingIntegral_eq_zero_of_le {γ δ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : AreDisjointLoops γ δ) {c : ℝ} (hγ : ∀ s, γ s 0 < c) (hδ : ∀ t, c ≤ δ t 0) :
    gaussLinkingIntegral γ δ = 0 := by
  have ha : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  have hp : ∀ t, IsPole γ δ (EuclideanSpace.single 0 1) t := fun t s => ne_of_gt <|
    add_pos_of_nonneg_of_pos (norm_nonneg _) <| by
      simp [EuclideanSpace.inner_single_left]
      linarith [hγ s, hδ t]
  rw [gaussLinkingIntegral_eq_of_poles h ha ha (c := 1) (by simp) (fun t _ => hp t)
    fun t _ => hp t]
  have : δ 1 = δ 0 := h.periodic_right.eq
  simp [primitive, this]

end Canon

end
