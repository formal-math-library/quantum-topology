import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.MoveColumn
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.SameArcs

/-!
# The cuts of a resting column in the other order

Outside the disc of a resting column nothing moves, so the pair of cuts at its two ends is also a
pair of cuts in the other order, and the replacement with passing arcs matched is then turned
round.

## Main definitions

* `LinkCobordism.ColumnCut.swap`.

## Main results

* `LinkCobordism.ColumnCut.replacementWith_sameArcs_swap`.
-/

noncomputable section

open Set

namespace Canon

open LinkHomology.KhovanovRozansky

namespace LinkHomology.KhovanovRozansky.MarkingMatching

variable {b : ℕ} {D D' : VirtualTangleDiagram b}

/-- The passing arcs are the same in the other direction. -/
theorem symm_sameArcs {ν : Marking D} {ν' : Marking D'} :
    (sameArcs ν ν').symm = sameArcs ν' ν := by
  have h : (sameArcs ν ν').arcs.symm = (sameArcs ν' ν).arcs := PEquiv.ext fun j => by
    refine Option.ext fun k => ?_
    exact (PEquiv.mem_iff_mem _).trans
      ((mem_sameArcs_arcs.trans isSameArc_comm).trans mem_sameArcs_arcs.symm)
  simp only [sameArcs, symm, MarkingMatching.mk.injEq]
  exact ⟨rfl, rfl, h⟩

end LinkHomology.KhovanovRozansky.MarkingMatching

namespace LinkCobordism.ColumnCut

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ} {X Y : DrawnDiagram}
  (K : T.ColumnCut c r a b X.drawing Y.drawing) (hcol : T.IsColumn c r a b)
  (hrest : ∀ t ∈ Icc a b, ∀ z, (z 0, z 1) ∉ openRoundDisc c r →
    ((z, t) ∈ T.carrier ↔ z ∈ X.link.image))

/-- The two cuts of a resting column in the other order. -/
def swap : T.ColumnCut c r a b Y.drawing X.drawing :=
  have hV := K.isCutBy' hcol hrest
  have he : (fun i j => Prod.map K.motion.spaceMap id (K.hole i j)) = K.hole :=
    funext₂ fun i j => Prod.ext ((K.motion_rigid hcol hrest).2.1 i j) rfl
  have hC : (fun j => K.motion.spaceMap '' K.circle j) = K.circle :=
    funext (K.motion_rigid hcol hrest).2.2
  have hR : (PictureRegion.ofDisc (0, 0) K.largeRadius c r K.outside).map K.motion.planeMap =
      PictureRegion.ofDisc (0, 0) K.largeRadius c r K.outside := by
    simp only [PictureRegion.map, PictureRegion.ofDisc, Prod.mk.injEq, true_and]
    funext i
    induction i using Fin.addCases with
    | left x => simp [PictureHole.map]
    | right x => simp [PictureHole.map, (K.motion_rigid hcol hrest).1]
  { largeRadius := K.largeRadius
    motion := K.motion
    numOutside := K.numOutside
    outside := K.outside
    numEnds := K.numEnds
    code := K.code
    hole := K.hole
    circle := K.circle
    isPiece := hV.isPiece
    isPiece' := by rw [hR, he, hC]; exact K.isPiece
    tangle := K.tangle'
    point := K.point'
    ends := K.ends'
    innerCircle := K.innerCircle'
    tangle' := K.tangle
    point' := K.point
    ends' := K.ends
    innerCircle' := K.innerCircle
    isPlanar := K.isPlanar'
    isPlanar' := K.isPlanar
    tangle_outside := fun x => (K.tangle_outside x).symm
    isFilling := hV.isFilling
    isFilling' := fun i => by
      rw [show ((PictureRegion.ofDisc (0, 0) K.largeRadius c r K.outside).hole i).map
        K.motion.planeMap = (PictureRegion.ofDisc (0, 0) K.largeRadius c r K.outside).hole i from
        congrFun (congrArg PictureRegion.hole hR) i, congrFun he i]
      exact K.isFilling i
    cut := K.cut'
    cut' := K.cut
    crossingPoint_cut := K.crossingPoint_cut'
    crossingPoint_cut' := K.crossingPoint_cut
    circleSet_cut := hV.circleSet_cut
    circleSet_cut' := fun z => by rw [he, hC]; exact K.circleSet_cut z }

/-- With the passing arcs matched, the replacement of the swapped cuts is the replacement turned
round. -/
theorem replacementWith_sameArcs_swap :
    ((K.swap hcol hrest).replacementWith (Marking.minimal _) (Marking.minimal _)
        (fun _ => Nat.one_pos) (fun _ => Nat.one_pos) (MarkingMatching.sameArcs _ _)).symm =
      K.replacementWith (Marking.minimal _) (Marking.minimal _) (fun _ => Nat.one_pos)
        (fun _ => Nat.one_pos) (MarkingMatching.sameArcs _ _) := by
  refine (MarkingMatching.symm_toReplacement _ _ _).trans
    (congrArg (fun M => MarkingMatching.toReplacement M _ _) ?_)
  refine (FilledMarking.symm_lift _ _ _ _ _).trans
    (congrArg (FilledMarking.lift _ _ _ _) (funext fun i => ?_))
  induction i using Fin.addCases with
  | left z =>
    obtain rfl : z = 0 := Subsingleton.elim _ _
    exact MarkingMatching.symm_sameArcs
  | right x =>
    show ((K.swap hcol hrest).pieceMatchings _ _ _ (Fin.natAdd 1 x)).symm =
      K.pieceMatchings _ _ _ (Fin.natAdd 1 x)
    simp only [pieceMatchings, atDisc_outside]
    rw [MarkingMatching.symm_cast (atDisc_outside _ _ x) (atDisc_outside _ _ x) _ _
      (by simp [pieceMarkings, pieceMarkings']), MarkingMatching.symm_minimal]
    erw [atDisc_outside]
    rfl

end LinkCobordism.ColumnCut

end Canon

end
