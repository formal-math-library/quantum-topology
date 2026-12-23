import Canon.Other.Proofs.Lemmas.Knot.Tangle.Closing
import Canon.Other.Proofs.Lemmas.Knot.Tangle.MirrorClosing
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.MirrorCappingExistence
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.MirrorUnit

/-!
# Closings with cappings see the maps of a tangle diagram

A closing with as many crossings as the tangle diagram, of opposite signs, whose arc diagram has
cappings for the mirrored states sees the chain maps out of the tangle diagram up to homotopy and
sign. The mirror image gives every tangle diagram over a disc such a closing.

## Main results

* `Canon.DrawnTangle.Closing.isFaithful_of_mirrorCapping`: closings with cappings are faithful;
* `Canon.DrawnTangle.exists_faithful_closing`: every tangle diagram over a disc has one.
-/

noncomputable section

namespace Canon.DrawnTangle

namespace Closing

variable {b : ℕ} {O : Closing b} {W : DrawnTangle b}

/-- A closing with cappings for the mirrored states is faithful. -/
theorem isFaithful_of_mirrorCapping (e : Fin W.code.numCrossings ≃ Fin O.numOutside)
    (he : ∀ y, O.positive (e y) = !W.code.isPositive y)
    (M : W.MirrorCapping O.positive e O.arcs) : O.IsFaithful W :=
  fun _ _ X Y P Q f g h =>
    M.homotopic_of_map_eq he P.cut Q.cut X.asTangle.isPlanar Y.asTangle.isPlanar f g h

end Closing

/-- **Every tangle diagram over a disc has a faithful closing**, filled by it in a link that agrees
with the given one over the disc. -/
theorem exists_faithful_closing {b : ℕ} {W : DrawnTangle b} {c : ℝ × ℝ} {r : ℝ}
    {X₀ : DrawnDiagram} (hW : W.IsOver X₀.link c r) :
    ∃ (O : Closing b) (X : DrawnDiagram), O.center = c ∧ O.radius = r ∧ O.IsFaithful W ∧
      Nonempty (O.Filled W X) ∧ X₀.link.AgreesOn X.link (roundDisc c r) := by
  obtain ⟨O, X, hc, hr, ⟨e, he, hA⟩, hX, hag⟩ := exists_mirrorClosing hW
  exact ⟨O, X, hc, hr, Closing.isFaithful_of_mirrorCapping e he (W.mirrorCapping hA), hX, hag⟩

end Canon.DrawnTangle

end
