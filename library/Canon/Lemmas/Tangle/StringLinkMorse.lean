/-
Every string link has a representative in Morse position over the same points.
-/
import Canon.Lemmas.Tangle.Closure.Existence
import Canon.Lemmas.Tangle.ProductIsotopy
import Canon.Tangle.StringLink

/-!
# String links in Morse position

A string link is moved into Morse position by an isotopy with fixed end points: its ends are
first made straight and vertical, then the critical points of the height are made non-degenerate.
The isotopy keeps the end points, so after renumbering the strands the result is a string link
over the same points (`TangleB.IsStringLink.exists_fixedEndIsotopic_isMorse`).
-/

namespace TangleB

variable {n : ℕ} {p : Fin n → ℝ}

/-- **Every string link is isotopic with fixed end points to a Morse string link over the same
points.** -/
theorem IsStringLink.exists_fixedEndIsotopic_isMorse {T : TangleB n 0} (hT : T.IsStringLink p) :
    ∃ T' : TangleB n 0, T'.IsStringLink p ∧ T'.IsMorse ∧ T.FixedEndIsotopic T' := by
  obtain ⟨S, hTS, hS, hv, -⟩ := exists_fixedEndIsotopic_straight_of_descending hT.2
  obtain ⟨U, hSU, hU, -⟩ := exists_fixedEndIsotopic_isMorseAt S (hS.hasVerticalEnds hv)
  have hTU := hTS.trans hSU
  obtain ⟨hw, hh, e, he⟩ := exists_perm_of_fixedEndIsotopic hTU
  refine ⟨U.permArcs e, ⟨hw.trans hT.1, fun i => ⟨(he i).1.trans ((hT.2 i).1.trans ?_),
      (he i).2.trans (hT.2 i).2⟩⟩,
    ⟨fun i => (isMorse_of_isMorseAt hU).1 (e i), fun j => j.elim0⟩,
    hTU.trans (isReparam_permArcs U e).fixedEndIsotopic⟩
  show (p i, 0, T.height) = (p i, 0, U.height)
  rw [hh]

end TangleB
