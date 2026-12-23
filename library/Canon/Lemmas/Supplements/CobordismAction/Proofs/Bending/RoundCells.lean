import Canon.Lemmas.Supplements.CobordismAction.Proofs.Bending.ChainPlane
import Canon.Lemmas.Supplements.CobordismAction.Proofs.Bending.Region
import Canon.Lemmas.Supplements.CobordismAction.Proofs.Bending.StrandFaces

/-!
# The round strand as cells of a plane

The plane with the round times and a strand is cut at selected intervals of the first two directions
and at all of the last one. These are cells of a plane of the framed bordisms with pictures to a
standard cell.

## Main definitions

* `Supplements.roundCell h g`: the cells with the strand of the gap `g`.
* `Supplements.planeCell h`: the cells without strand.

## Main results

* `Supplements.map_roundCell`: the faces.
* `Supplements.emptyPictures_planeCell`: the faces without strand.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherFusion
open CobordismLow.DimensionTwo.DualPart (cellIndex)
open FusionFieldTheory (appendIndex)

noncomputable section

namespace Supplements

variable {len : Fin 3 → ℕ} {K : Fin 2 → SimplexCategory} {α : Fin ((K 0).len + 1) →o Fin 4}
  {β : Fin ((K 1).len + 1) →o Fin 3}

variable (len) in
/-- The framed bordisms over the parameters of a standard cell, as one diagram. -/
abbrev baseDiagram : CobordismLow.Local.Diagram 3 :=
  Functor.uncurry.obj (baseBord.obj (.mk (Cell.standard len)))

variable (len α β) in
/-- The intervals selected in the first two directions; all of them in the last one. -/
def roundCuts : ∀ i, Fin (((appendIndex (n := 2) ⦋len 2⦌).obj K i).len + 1) →o
    Fin (roundLength (len 2) i + 1) := fun i => match i with
  | 0 => α
  | 1 => β
  | 2 => .id

variable (α β) in
/-- The inner intervals of the first direction are selected only over the annulus. -/
def IsRoundPair : Prop :=
  (∀ j, α j = 0 ∨ α j = 3) ∨ β 0 ≠ 0

/-- With all intervals of the last direction, such a selection is allowed. -/
theorem IsRoundPair.isRoundSelection (h : IsRoundPair α β) :
    IsRoundSelection (roundCuts len α β) :=
  h.imp id Or.inl

/-- The strand depends only on the selected intervals. -/
theorem roundStrand_congr {k : Fin 3 → ℕ} {a b : ℕ} (ha : a < len 0) (hb : b < len 1)
    {f f' : ∀ i, Fin (k i + 1) →o Fin (roundLength (len 2) i + 1)} (hf : IsRoundSelection f)
    (hf' : IsRoundSelection f') (h : f = f') : roundStrand ha hb hf = roundStrand ha hb hf' := by
  subst h
  rfl

/-- The strand in the plane with the round times, cut at selected intervals of the first two
directions. -/
def roundCell (h : IsRoundPair α β) (g : Fin (len 0) × Fin (len 1)) :
    ((chainPlane ⦋len 2⦌ ⋙ pictureDiagram len).obj (op K)) _⦋0⦌ :=
  roundStrand g.1.2 g.2.2 h.isRoundSelection

/-- The strand at fewer cuts. -/
theorem map_roundCell {m n : ℕ} {α' : Fin (m + 1) →o Fin 4} {β' : Fin (n + 1) →o Fin 3}
    (h' : IsRoundPair (K := cellIndex m n) α' β') (h : IsRoundPair α β)
    (g : Fin (len 0) × Fin (len 1)) (a : K 0 ⟶ ⦋m⦌) (b : K 1 ⟶ ⦋n⦌)
    (ha : ∀ x, α' (a.toOrderHom x) = α x) (hb : ∀ x, β' (b.toOrderHom x) = β x) :
    ((chainPlane ⦋len 2⦌ ⋙ pictureDiagram len).map (planeMap a b).op).app (op ⦋0⦌)
      (roundCell h' g) = roundCell h g := by
  refine (map_roundStrand g.1.2 g.2.2 ((chainPlane ⦋len 2⦌).map (planeMap a b).op) rfl
    h'.isRoundSelection).trans (roundStrand_congr _ _ _ _ (funext fun i => ?_))
  match i with
  | 0 => exact OrderHom.ext _ _ (funext ha)
  | 1 => exact OrderHom.ext _ _ (funext hb)
  | 2 => rfl

/-- The framed plane, cut at selected intervals of the first two directions. -/
def planeCell (h : IsRoundPair α β) :
    ((chainPlane ⦋len 2⦌ ⋙ baseDiagram len).obj (op K)) _⦋0⦌ :=
  ((roundPlane 0 h.isRoundSelection,
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom (toVertex len 0))) :
      FamilySimplex (Cell.standard len).dim 1 (op ((appendIndex (n := 2) ⦋len 2⦌).obj K)) (op ⦋0⦌))

variable (α β) in
/-- The selected intervals span a box without points of the strand. -/
def MissesPair : Prop :=
  α (Fin.last _) ≤ 1 ∨ 2 ≤ α 0 ∨ β (Fin.last _) ≤ 1 ∨ 2 ≤ β 0

/-- Where the strand is missed, there is only the framed plane. -/
theorem emptyPictures_planeCell (h : IsRoundPair α β) (hm : MissesPair α β)
    (g : Fin (len 0) × Fin (len 1)) :
    ((Functor.whiskerLeft (chainPlane ⦋len 2⦌) (emptyPictures len)).app _).app (op ⦋0⦌)
      (planeCell h) = roundCell h g :=
  (roundStrand_eq_empty g.1.2 g.2.2 h.isRoundSelection hm).symm

end Supplements
