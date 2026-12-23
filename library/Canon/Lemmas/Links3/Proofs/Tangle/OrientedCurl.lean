/-
Adding a curl to an oriented tangle code and to a link diagram.
-/
import Canon.KhovanovRozansky.LinkHomology
import Canon.Lemmas.Diagram.MoveSigns
import Canon.Lemmas.Tangle.LinkCodeMoves

/-!
# Curls of tangle codes and of link diagrams

The first Reidemeister move for codes of tangle diagrams, with the directions of the strands
carried along, is compared with the official move for link diagrams.  A link diagram is a tangle
diagram without end points.  For such diagrams the two relations agree: the tangle move is the
official move with the directions of the strands kept, and every orientation of the diagram with
the curl restricts to the one without it.

## Main definitions

* `Published3.Links.OrientedCurl.linkCode`: an oriented link diagram as an oriented tangle code.

## Main results

* `Published3.Links.OrientedCurl.addsOrientedCurl_linkCode_iff`: the oriented moves agree.
* `Published3.Links.OrientedCurl.exists_addsCurl_iff_of_orientation`,
  `Published3.Links.OrientedCurl.exists_addsCurl_iff`: the move between diagrams without
  orientations.
-/

open Diagram

namespace Published3.Links.OrientedCurl

/-- An oriented link diagram as an oriented tangle code without end points. -/
def linkCode (X : Σ D : PD, D.Orientation) : Σ R : TangleB.RawPD 0 0, R.Orientation :=
  ⟨(TangleB.PD.ofLinkCode X.1).toRaw, (KhovanovRozansky.linkOrientation X.1 X.2).toRaw⟩

variable {D D' : PD}

/-- The arcs of the tangle code after the strands through some crossings have been pulled
straight are those of the link diagram. -/
theorem straightened_inl (cs : List D.Crossing) (d : D.Dart) :
    (TangleB.PD.ofLinkCode D).toRaw.straightened cs (Sum.inl d) =
      Sum.inl (D.straightened cs d) := by
  suffices h : ∀ cs : List D.Crossing,
      (TangleB.PD.ofLinkCode D).toRaw.straightened cs = Sum.map (D.straightened cs) id from
    congrFun (h cs) _
  intro cs
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    show detach (detach ((TangleB.PD.ofLinkCode D).toRaw.straightened cs) _ _) _ _ = _
    rw [ih]
    exact (congrArg (detach · _ _) (detach_map_inl (D.straightened cs) (c, 0) (c, 2))).trans
      (detach_map_inl _ (c, 1) (c, 3))

/-- Pulling the strands through some crossings straight closes up as many strands of the tangle
code as of the link diagram. -/
theorem closedStrands_ofLinkCode (cs : List D.Crossing) :
    (TangleB.PD.ofLinkCode D).toRaw.closedStrands cs = D.closedStrands cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have h : (TangleB.PD.ofLinkCode D).toRaw.straightened cs = Sum.map (D.straightened cs) id := by
      funext d
      rcases d with d | p
      · exact straightened_inl cs d
      · exact isEmptyElim p
    show (TangleB.PD.ofLinkCode D).toRaw.closedStrands cs + _ + _ = _
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ih (if_congr ?_ rfl rfl)) (if_congr ?_ rfl rfl)
    · exact (Iff.of_eq (congrArg (· = Sum.inl (c, 2)) (straightened_inl cs (c, 0)))).trans
        Sum.inl_injective.eq_iff
    · exact (Iff.of_eq (congrArg (· = Sum.inl (c, 3)) (congrFun
        ((congrArg (detach · _ _) h).trans
          (detach_map_inl (D.straightened cs) (c, 0) (c, 2))) (Sum.inl (c, 1))))).trans
        Sum.inl_injective.eq_iff

/-- Erasing crossings is the same for link diagrams and for their tangle codes. -/
theorem erasesVia_iff (cs : List D'.Crossing) (f : D.Crossing → D'.Crossing)
    (r : D.Crossing → ZMod 4) :
    (TangleB.PD.ofLinkCode D').toRaw.ErasesVia cs (TangleB.PD.ofLinkCode D).toRaw f r ↔
      D'.ErasesVia cs D f r := by
  have hover : ∀ {E : PD} (x : E.Dart), (TangleB.PD.ofLinkCode E).toRaw.isOver x = E.isOver x :=
    fun {E} x => (E.isOver_eq x.1 x.2).symm
  refine and_congr (Iff.of_eq (congrArg (D.loops = D'.loops + ·) (closedStrands_ofLinkCode cs)))
    (and_congr Iff.rfl (and_congr Iff.rfl (and_congr ⟨fun h x i => ?_, fun h => ?_⟩
      ⟨fun h x i => ?_, fun h x => ?_⟩)))
  · exact Sum.inl_injective ((straightened_inl cs _).symm.trans (h (Sum.inl (x, i))))
  · rintro (⟨x, i⟩ | p)
    · exact (straightened_inl cs _).trans (congrArg Sum.inl (h x i))
    · exact isEmptyElim p
  · exact (hover _).symm.trans ((h (x, i)).trans (hover _))
  · exact (hover _).trans ((h x.1 x.2).trans (hover x).symm)

/-- **Adding a curl to an oriented diagram.**  For oriented link diagrams the move on tangle codes
is the official oriented move, for any turning sense of the curl and any order of the two layers
at its crossing. -/
theorem addsOrientedCurl_linkCode_iff (X Y : Σ D : PD, D.Orientation) :
    TangleB.RawPD.AddsOrientedCurl (linkCode X) (linkCode Y) ↔
      ∃ ccw firstOver, PD.AddsOrientedCurl ccw firstOver X Y := by
  constructor
  · rintro ⟨d, hd, f, r, he, hdir⟩
    exact ⟨_, _, d, Sum.inl_injective hd, rfl, rfl, f, r, (erasesVia_iff _ f r).1 he,
      fun x i => hdir (Sum.inl (x, i))⟩
  · rintro ⟨-, -, d, hd, -, -, f, r, he, hdir⟩
    refine ⟨d, congrArg Sum.inl hd, f, r, (erasesVia_iff _ f r).2 he, ?_⟩
    rintro (⟨x, i⟩ | p)
    · exact hdir x i
    · exact isEmptyElim p

/-- **Adding a curl.**  Let the link diagram `D'` have any orientation.  It is the diagram `D` with
a curl of either sign added, in the official sense, exactly when for some orientation of `D` the
move on tangle codes leads from `D` to `D'`. -/
theorem exists_addsCurl_iff_of_orientation (o' : D'.Orientation) :
    (∃ positive, PD.AddsCurl positive D D') ↔
      ∃ o : D.Orientation, TangleB.RawPD.AddsOrientedCurl (linkCode ⟨D, o⟩) (linkCode ⟨D', o'⟩) := by
  simp only [addsOrientedCurl_linkCode_iff]
  constructor
  · rintro ⟨-, d, hd, -, he⟩
    obtain ⟨o, ho⟩ := he.exists_erasesCarrying o'
    exact ⟨o, _, _, d, hd, rfl, rfl, ho⟩
  · rintro ⟨o, -, -, d, hd, -, -, f, r, he, -⟩
    exact ⟨!D'.isOver d, d, hd, (Bool.not_not _).symm, f, r, he⟩

/-- A link diagram is another one with a curl of either sign added exactly when the two have
orientations for which the move on tangle codes leads from the one to the other. -/
theorem exists_addsCurl_iff :
    (∃ positive, PD.AddsCurl positive D D') ↔ ∃ (o : D.Orientation) (o' : D'.Orientation),
      TangleB.RawPD.AddsOrientedCurl (linkCode ⟨D, o⟩) (linkCode ⟨D', o'⟩) := by
  constructor
  · intro h
    obtain ⟨o'⟩ := D'.nonempty_orientation
    obtain ⟨o, ho⟩ := (exists_addsCurl_iff_of_orientation o').1 h
    exact ⟨o, o', ho⟩
  · rintro ⟨o, o', h⟩
    exact (exists_addsCurl_iff_of_orientation o').2 ⟨o, h⟩

end Published3.Links.OrientedCurl
