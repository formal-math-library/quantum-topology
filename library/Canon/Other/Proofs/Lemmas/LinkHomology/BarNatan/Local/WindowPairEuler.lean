import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.Window
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ValueEuler

/-!
# A window pair changes the Euler characteristic alike

The two surfaces of a window pair are carried to one another by a homeomorphism that rests before
and after the time of the window, so the parts below each of its two times have the same Euler
characteristics.

## Main results

* `LinkCobordism.IsWindowPair.eq_of_hasEulerChar_below`.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} {G G' : LinkCobordism L₀ L₁} {centre : ℝ × ℝ} {radius a b : ℝ}

/-- Between the times of a window pair the Euler characteristics below change alike. -/
theorem IsWindowPair.eq_of_hasEulerChar_below (h : IsWindowPair G G' centre radius a b) {χ d d' : ℤ}
    (hχ : HasEulerChar (G.below a) χ) (hd : HasEulerChar (G.below b) (χ + d))
    (hd' : ∀ χ, HasEulerChar (G'.below a) χ → HasEulerChar (G'.below b) (χ + d')) : d = d' := by
  obtain ⟨a₁, b₁, ha₁, hb₁, -, e, he, hfix⟩ := h.agree
  obtain ⟨hw, -⟩ := h.isWindow
  set U : Set SpaceTime := {p | ¬(0 < a ∧ p.2 < a₁ ∨ b < 1 ∧ b₁ < p.2 ∨
    shadowPoint p ∉ openRoundDisc centre radius)}
  have hU : ∀ q ∉ U, e q = q := fun q hq => hfix q (not_not.1 hq)
  have hχ' : HasEulerChar (G'.below a) χ := by
    rcases (hw.subset (left_mem_Icc.2 hw.lt.le)).1.eq_or_lt with ha | ha
    · subst ha
      rw [← hχ.eulerCharacteristic_eq, G.hasEulerChar_below_zero.eulerCharacteristic_eq]
      exact G'.hasEulerChar_below_zero
    have hlt : ∀ q ∈ U, a < q.2 := fun q hq => lt_of_not_ge fun hle =>
      hq (.inl ⟨ha, hle.trans_lt ha₁⟩)
    exact hasEulerChar_below_congr he hU
      (fun q hq q' hq' => iff_of_false (hlt q hq).not_ge (hlt q' hq').not_ge) hχ
  have hdb : HasEulerChar (G'.below b) (χ + d) := by
    rcases (hw.subset (right_mem_Icc.2 hw.lt.le)).2.eq_or_lt with hb | hb
    · subst hb
      have hall : ∀ S : LinkCobordism L₀ L₁, S.below 1 = S.carrier := fun S =>
        inter_eq_left.2 fun q hq => (S.mem_slab q hq).2
      rw [hall] at hd ⊢
      exact (hd.of_homeomorph (e.image _)).of_homeomorph (Homeomorph.setCongr he)
    have hle : ∀ q ∈ U, q.2 ≤ b := fun q hq => not_lt.1 fun hlt =>
      hq (.inr (.inl ⟨hb, hb₁.trans hlt⟩))
    exact hasEulerChar_below_congr he hU
      (fun q hq q' hq' => iff_of_true (hle q hq) (hle q' hq')) hd
  exact add_left_cancel (hdb.eulerCharacteristic_eq.symm.trans (hd' χ hχ').eulerCharacteristic_eq)

end Canon.LinkCobordism

end
