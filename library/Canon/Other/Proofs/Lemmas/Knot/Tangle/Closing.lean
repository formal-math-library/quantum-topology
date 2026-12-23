import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.AgreeingLinks
import Canon.Other.Proofs.LinkHomology.BarNatan.TangleCobordismMaps

/-!
# Closings of a tangle diagram

A closing is the picture outside a disc of link diagrams. Tangle diagrams filling one closing
give insertions into link diagrams, and the maps of these compose and respect identities, the
middle diagrams being the same.

## Main definitions

* `Canon.DrawnTangle.Closing`, `Canon.DrawnTangle.Closing.Filled`: a picture outside a disc and
  the drawn links that fill it with a given tangle diagram;
* `Canon.DrawnTangle.Closing.Filled.insertion`: two fillings as an insertion;
* `Canon.DrawnTangle.Closing.IsFaithful`: closings that see the maps of a tangle diagram.
-/

noncomputable section

open CategoryTheory Set

namespace Canon.DrawnTangle

open BarNatan

variable {b : ℕ}

/-- A picture outside a disc with `b` points on its rim and none on the rim of the bigger disc. -/
structure Closing (b : ℕ) where
  /-- The centre of the disc. -/
  center : ℝ × ℝ
  /-- Its radius. -/
  radius : ℝ
  /-- The centre of the bigger disc. -/
  bigCenter : ℝ × ℝ
  /-- Its radius. -/
  bigRadius : ℝ
  /-- The number of crossings between the discs. -/
  numOutside : ℕ
  /-- Their places. -/
  outside : Fin numOutside → ℝ × ℝ
  /-- The ends at them. -/
  outsideEnds : Fin numOutside → Fin 4 → PictureEnd
  /-- The planar arc diagram. -/
  arcs : ArcCode (Fin.cons b fun _ => 4 : Fin (numOutside + 1) → ℕ) 0
  /-- The circles between the discs. -/
  arcCircle : Fin arcs.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))
  /-- The points of the picture outside the disc. -/
  outerImage : Set (EuclideanSpace ℝ (Fin 3))

namespace Closing

/-- The crossings of the closing are positive or negative. -/
abbrev positive (O : Closing b) (x : Fin O.numOutside) : Bool :=
  (O.outsideEnds x 1).2

/-- A drawn link that has the picture of the closing outside the disc and the tangle diagram `W`
over it. -/
structure Filled (O : Closing b) (W : DrawnTangle b) (X : DrawnDiagram) where
  isOver : W.IsOver X.link O.center O.radius
  isOver_big : X.asTangle.IsOver X.link O.bigCenter O.bigRadius
  isPiece : X.link.IsPiece
    ⟨O.bigCenter, O.bigRadius,
      Fin.cons (.disc O.center O.radius) fun x => .crossing (O.outside x)⟩
    (Fin.cases W.rim O.outsideEnds) X.asTangle.rim O.arcCircle O.arcs.arc
  /-- The diagram completing the tangle diagram. -/
  cut : Cut O.arcs (W.pieces O.positive) X.asTangle.code
  point_crossing : ∀ x, X.asTangle.point (cut.crossing ⟨0, x⟩) = W.point x
  point_outside : ∀ i x, X.asTangle.point (cut.crossing ⟨Fin.succ i, x⟩) = O.outside i
  circle_eq : ∀ z, X.asTangle.circle (cut.circle z) =
    X.link.filledCircle (Fin.cases W.ends fun x _ => O.outsideEnds x)
      (Fin.cases W.rim O.outsideEnds) X.asTangle.rim O.arcCircle
      (Fin.cases W.circle fun _ a => Fin.elim0 a) (Equiv.sumAssoc _ _ _ z)
  shadow_mem : ∀ i s, X.link.shadow i s ∈ openRoundDisc O.bigCenter O.bigRadius
  outer_iff : ∀ x : EuclideanSpace ℝ (Fin 3), (x 0, x 1) ∉ openRoundDisc O.center O.radius →
    (x ∈ X.link.image ↔ x ∈ O.outerImage)

variable {O : Closing b} {W W' W'' : DrawnTangle b} {X Y Z : DrawnDiagram}

/-- Two fillings of one closing are an insertion into their links. -/
def Filled.insertion (P : O.Filled W X) (Q : O.Filled W' Y) (h : W'.rim = W.rim) :
    Insertion X Y O.center O.bigCenter O.radius O.bigRadius W W' X.asTangle Y.asTangle where
  numOutside := O.numOutside
  outside := O.outside
  outsideEnds := O.outsideEnds
  arcs := O.arcs
  arcCircle := O.arcCircle
  isOver := P.isOver
  isOver' := Q.isOver
  rim_eq := h
  isOver_big := P.isOver_big
  isOver_big' := Q.isOver_big
  rim_eq' := funext fun o => o.elim0
  agrees x hx := (Q.outer_iff x hx.2).trans (P.outer_iff x hx.2).symm
  isPiece := P.isPiece
  isPiece' := Q.isPiece
  cut := P.cut
  cut' := Q.cut
  point_crossing := P.point_crossing
  point_crossing' := Q.point_crossing
  point_outside := P.point_outside
  point_outside' := Q.point_outside
  circle_eq := P.circle_eq
  circle_eq' := Q.circle_eq

/-- The identity goes to the identity. -/
theorem Filled.insertion_map_id (P : O.Filled W X) :
    (P.insertion P rfl).map (𝟙 _) = 𝟙 _ := by
  refine Eq.trans ?_ (P.cut.map_id (hT := W.isPlanar_pieces O.positive) X.asTangle.isPlanar)
  exact congrArg (P.cut.map P.cut _ _) (funext fun i => by
    refine Fin.cases ?_ (fun x => ?_) i <;> rfl)

/-- Maps through a middle filling compose. -/
theorem Filled.insertion_map_comp (P : O.Filled W X) (Q : O.Filled W' Y) (R : O.Filled W'' Z)
    (h : W'.rim = W.rim) (h' : W''.rim = W'.rim) (f : W.MapTo W') (g : W'.MapTo W'') :
    (P.insertion Q h).map f ≫ (Q.insertion R h').map g =
      (P.insertion R (h'.trans h)).map (f ≫ g) := by
  refine (P.cut.map_comp Q.cut R.cut _ _ _ _ _).trans ?_
  exact congrArg (P.cut.map R.cut _ _) (funext fun i => by
    refine Fin.cases ?_ (fun x => ?_) i
    · rfl
    · exact Category.comp_id _)

/-- The closing sees the chain maps out of `W` up to homotopy and sign. -/
def IsFaithful (O : Closing b) (W : DrawnTangle b) : Prop :=
  ∀ (W' : DrawnTangle b) (h : W'.rim = W.rim) (X Y : DrawnDiagram) (P : O.Filled W X)
    (Q : O.Filled W' Y) (f g : W.MapTo W'),
    (toKobUpToSign ℤ).map ((P.insertion Q h).map f) =
      (toKobUpToSign ℤ).map ((P.insertion Q h).map g) →
    Nonempty (Homotopy f g) ∨ Nonempty (Homotopy f (-g))

end Closing

end Canon.DrawnTangle

end
