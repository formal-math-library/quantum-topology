import Canon.Other.Proofs.Knot.Cobordism.TangleCobordism.Basic
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Supported.Operations
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Supported.Outside
import Canon.Other.Proofs.Lemmas.Knot.Tangle.DrawnOver

/-!
# Composition of cobordisms between tangle diagrams

Cobordisms between tangle diagrams are stacked in time, the product being the identity, and are
seen over bigger discs into which their diagrams are inserted.

## Main definitions

* `Canon.TangleCobordism.product`, `Canon.TangleCobordism.stack`: identities and composition;
* `Canon.TangleCobordism.widen`: horizontal composition with products.
-/

noncomputable section

open Set

namespace Canon.TangleCobordism

variable {X Y Y' : DrawnDiagram} {c : ℝ × ℝ} {r : ℝ} {b : ℕ} {W W' W'' : DrawnTangle b}

/-- The product cobordism of a tangle diagram. -/
def product (X : DrawnDiagram) (W : DrawnTangle b) (hW : W.IsOver X.link c r) :
    TangleCobordism X X c r W W where
  toCollaredCobordism := CollaredCobordism.product X.link
  isSupported :=
    ⟨r / 2, ⟨half_pos hW.isPiece.proper.radius_pos, half_lt_self hW.isPiece.proper.radius_pos⟩,
      fun _ _ => and_comm⟩
  isOver := hW
  isOver' := hW
  rim_eq := rfl

/-- Stacking of cobordisms between tangle diagrams: the first in the first half of the time, the
second in the second. -/
def stack (C : TangleCobordism X Y c r W W') (C' : TangleCobordism Y Y' c r W' W'') :
    TangleCobordism X Y' c r W W'' where
  toCollaredCobordism := C.toCollaredCobordism.stack C'.toCollaredCobordism
  isSupported := C.isSupported.stack C'.isSupported
  isOver := C.isOver
  isOver' := C'.isOver'
  rim_eq := C'.rim_eq.trans C.rim_eq

/-- A cobordism between tangle diagrams over a disc is one between the diagrams over a bigger
disc into which they are inserted: horizontal composition one disc at a time, the rest of the
bigger disc holding a product. -/
def widen {c' : ℝ × ℝ} {r' : ℝ} {l : ℕ} {Z Z' : DrawnTangle l} (C : TangleCobordism X Y c r W W')
    (I : DrawnTangle.Insertion X Y c c' r r' W W' Z Z') :
    TangleCobordism X Y c' r' Z Z' where
  toCollaredCobordism := C.toCollaredCobordism
  isSupported :=
    C.isSupported.of_subset I.isPiece.proper.radius_pos (I.isPiece.proper.subset 0)
  isOver := I.isOver_big
  isOver' := I.isOver_big'
  rim_eq := I.rim_eq'

end Canon.TangleCobordism

end
