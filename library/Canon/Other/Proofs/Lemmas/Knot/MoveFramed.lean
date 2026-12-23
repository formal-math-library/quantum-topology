import Canon.Other.Proofs.Knot.Framed.Framing
import Canon.Other.Proofs.Lemmas.Knot.Framing
import Canon.Other.Proofs.Lemmas.Knot.FramedIsotopy
import Canon.Other.Proofs.Lemmas.Knot.Move

/-!
# Moving a framed link by an ambient isotopy

The end of an ambient isotopy carries a framed link, curves and framings, to an isotopic one.

## Main definitions

* `Canon.SpatialFramedLink.move`
-/

noncomputable section

namespace Canon.SpatialFramedLink

/-- The image of a framed link under the end of an ambient isotopy. -/
def move (F : SpatialFramedLink) (ψ : AmbientIsotopy) : SpatialFramedLink where
  toLink := F.toLink.move ψ
  framing i t := fderiv ℝ (ψ.toFun 1) (F.curve i t) (F.framing i t)
  isFraming i := (F.isFraming i).map (ψ.smooth_at 1) (ψ.smooth_inv_at 1) (ψ.left_inv 1)
    (F.smooth i) (F.periodic i)

/-- A moved framed link is isotopic to the framed link itself. -/
lemma isIsotopic_move (F : SpatialFramedLink) (ψ : AmbientIsotopy) : F.IsIsotopic (F.move ψ) :=
  ⟨Equiv.refl _, ψ, fun _ => .id, fun _ _ => rfl, fun i =>
    ((F.move ψ).isFraming i).homotopic_refl⟩

end Canon.SpatialFramedLink

end
