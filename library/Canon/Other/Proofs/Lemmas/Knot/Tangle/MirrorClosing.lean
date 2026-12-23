import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.ReflectedLink
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.RimMirrorExists
import Canon.Other.Proofs.Lemmas.Knot.Tangle.ClosingFill

/-!
# The mirror closing of a tangle diagram

A reflection of the picture over the disc of a tangle diagram in its rim gives a closing that has
the mirror image of the diagram outside, filled by the diagram in a link that agrees with the given
one over the disc.

## Main results

* `Canon.DrawnTangle.exists_mirrorClosing_of_isReflected`: the closing, given the reflected link;
* `Canon.DrawnTangle.exists_mirrorClosing`: every tangle diagram over a disc has one.
-/

noncomputable section

open Set

namespace Canon.DrawnTangle

variable {b : ℕ} {W : DrawnTangle b} {c : ℝ × ℝ} {r : ℝ}

/-- A reflected link gives a closing of the tangle diagram by its mirror image. -/
theorem exists_mirrorClosing_of_isReflected {X₀ : DrawnDiagram} (hW : W.IsOver X₀.link c r)
    {Φ : X₀.link.RimMirror c r} {N : Link} (hN : N.IsGeneric)
    (hag : X₀.link.AgreesOn N (roundDisc c r)) (href : Φ.IsReflected N) :
    ∃ (O : Closing b) (X : DrawnDiagram), O.center = c ∧ O.radius = r ∧
      W.code.IsMirrorOutside O.arcs O.positive ∧ Nonempty (O.Filled W X) ∧
      X₀.link.AgreesOn X.link (roundDisc c r) := by
  obtain ⟨ρ₀, hρ₀, hρ⟩ := N.exists_openRoundDisc_shadow
  set ρ := ρ₀ + (|c.1| + |c.2| + 2 * |r|) with hρdef
  have hρpos : 0 < ρ := by positivity
  have hmono : ∀ i s, N.shadow i s ∈ openRoundDisc ((0 : ℝ), (0 : ℝ)) ρ := fun i s =>
    lt_of_lt_of_le (show _ < ρ₀ ^ 2 from hρ i s)
      (pow_le_pow_left₀ hρ₀.le (le_add_of_nonneg_right (by positivity)) 2)
  have hsub : roundDisc c r ⊆ openRoundDisc ((0 : ℝ), (0 : ℝ)) ρ := fun Q hQ => by
    have hQ' : (Q.1 - c.1) ^ 2 + (Q.2 - c.2) ^ 2 ≤ r ^ 2 := hQ
    show (Q.1 - 0) ^ 2 + (Q.2 - 0) ^ 2 < ρ ^ 2
    have h₁ : |Q.1| ≤ |c.1| + |r| := by
      have := sq_le_sq.1 (show (Q.1 - c.1) ^ 2 ≤ r ^ 2 by nlinarith)
      have := abs_add_le (Q.1 - c.1) c.1
      rw [sub_add_cancel] at this
      linarith
    have h₂ : |Q.2| ≤ |c.2| + |r| := by
      have := sq_le_sq.1 (show (Q.2 - c.2) ^ 2 ≤ r ^ 2 by nlinarith)
      have := abs_add_le (Q.2 - c.2) c.2
      rw [sub_add_cancel] at this
      linarith
    nlinarith [sq_abs Q.1, sq_abs Q.2, abs_nonneg Q.1, abs_nonneg Q.2]
  obtain ⟨A, arcCircle, hmirror, hA⟩ := Link.RimMirror.exists_isPiece_isMirrorOutside hag href hN
    hW.isTangleIn hsub hmono hρpos
  obtain ⟨D, hD⟩ := hN.exists_isProjectionOf
  let X : DrawnDiagram := ⟨N, D, hD.nonempty_drawing.some⟩
  let O : Closing b := ⟨c, r, (0, 0), ρ, W.code.numCrossings, fun x => Φ.plane (W.point x),
    fun x => Φ.twinEnds (W.ends x), A, arcCircle, X.link.image⟩
  have hover : W.IsOver X.link c r := hW.of_agreesOn hag
  refine ⟨O, X, rfl, rfl, hmirror,
    Closing.nonempty_filled hover hρpos hmono ?_ fun _ _ => Iff.rfl, hag⟩
  rw [show X.asTangle.rim = fun o : Fin 0 => (o.elim0 : PictureEnd) from funext fun o => o.elim0]
  exact hA

/-- **Every tangle diagram over a disc has a closing by its mirror image**, filled by it in a link
that agrees with the given one over the disc. -/
theorem exists_mirrorClosing {X₀ : DrawnDiagram} (hW : W.IsOver X₀.link c r) :
    ∃ (O : Closing b) (X : DrawnDiagram), O.center = c ∧ O.radius = r ∧
      W.code.IsMirrorOutside O.arcs O.positive ∧ Nonempty (O.Filled W X) ∧
      X₀.link.AgreesOn X.link (roundDisc c r) := by
  have hr := hW.isPiece.proper.radius_pos
  obtain ⟨Φ⟩ := Link.exists_rimMirror X₀.drawing.generic hr hW.isPiece.isRimList
  obtain ⟨N, hN, hag, href⟩ := Φ.exists_reflected X₀.drawing.generic hr hW.isPiece.isRimList
  exact exists_mirrorClosing_of_isReflected hW hN hag href

end Canon.DrawnTangle

end
