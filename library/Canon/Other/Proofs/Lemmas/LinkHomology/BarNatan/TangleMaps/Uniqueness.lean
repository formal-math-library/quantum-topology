import Canon.Other.Proofs.Lemmas.Knot.Tangle.FaithfulClosing
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.TangleMaps.Closings

/-!
# The map of a cobordism of tangle diagrams is unique

Every tangle diagram has a faithful closing, and filled by both ends of a cobordism it shows that
the maps of the cobordism are homotopic up to sign.

## Main result

* `Canon.TangleCobordism.IsMap.homotopic`: uniqueness up to homotopy and sign.
-/

noncomputable section

open CategoryTheory

namespace Canon.TangleCobordism

variable {X Y : DrawnDiagram} {c : ℝ × ℝ} {r : ℝ} {b : ℕ} {W W' : DrawnTangle b}

/-- The map of a cobordism of tangle diagrams is unique up to homotopy and sign. -/
theorem IsMap.homotopic {C : TangleCobordism X Y c r W W'} {f g : W.MapTo W'}
    (hf : C.IsMap f) (hg : C.IsMap g) :
    Nonempty (Homotopy f g) ∨ Nonempty (Homotopy f (-g)) :=
  let ⟨_, _, hc, hr, hfaith, ⟨P⟩, hX⟩ := DrawnTangle.exists_faithful_closing C.isOver
  hf.homotopic_of_isFaithful hg hc hr hfaith P hX

end Canon.TangleCobordism

end
