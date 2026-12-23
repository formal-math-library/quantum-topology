import Canon.Other.Proofs.LinkHomology.BarNatan.Cut
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.Renaming
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.ExtendedSpanned

/-!
# The circles of a cut link diagram through its points

Without ends every component is a circle, and a cut of a link diagram reads the circle through a
point of the diagram as the component through that point in the arc diagram filled with the states
of the pieces. Renaming circles by injections carries components along.

## Main results

* `Canon.BarNatan.Cut.circleEquiv_fillCircle`, `Canon.BarNatan.Cut.sweepComponents_eq`;
* `Canon.ArcCode.exists_fillSpot`, `Canon.ArcCode.rename_pointComponent`.
-/

noncomputable section

namespace Canon.BarNatan.Smoothing

open Sum

variable {n : ℕ} {S T : Smoothing n}

/-- Components are carried along a renaming of circles that need not reach all of them. -/
def Component.rename (g : S.Circle → T.Circle) (hm : T.matching = S.matching) :
    S.Component → T.Component :=
  Quot.map (Sum.map g id) fun _ _ ⟨o, hx, hy⟩ =>
    ⟨o, by rw [hx]; rfl, by rw [hy, Cobordism.arc_eq_of_matching hm]; rfl⟩

/-- Without ends each component is a circle. -/
def Component.toCircle {S : Smoothing 0} : S.Component → S.Circle :=
  Quot.lift (Sum.elim id Fin.elim0) fun _ _ ⟨o, _⟩ => o.elim0

theorem Component.toCircle_map {S T : Smoothing 0} (θ : S.Circle ≃ T.Circle)
    (hm : T.matching = S.matching) (c : S.Component) :
    Component.toCircle (Component.map θ hm c) = θ (Component.toCircle c) := by
  induction c using Quot.ind with
  | mk x => rcases x with x | x; exacts [rfl, x.elim0]

theorem Component.toCircle_rename {S T : Smoothing 0} (g : S.Circle → T.Circle)
    (hm : T.matching = S.matching) (c : S.Component) :
    Component.toCircle (Component.rename g hm c) = g (Component.toCircle c) := by
  induction c using Quot.ind with
  | mk x => rcases x with x | x; exacts [rfl, x.elim0]

end Canon.BarNatan.Smoothing

namespace Canon.UnorientedVirtualTangleDiagram

open BarNatan BarNatan.Smoothing Sum

variable {C : UnorientedVirtualTangleDiagram 0}

/-- A slot or free circle as a point of the code. -/
def closedSpot : (Fin C.numCrossings × Fin 4) ⊕ Fin C.numFreeCircles → C.Spot :=
  Sum.map inl id

theorem closedSpot_surjective : Function.Surjective (closedSpot (C := C)) := by
  rintro ((x | i) | f)
  exacts [⟨inl x, rfl⟩, i.elim0, ⟨inr f, rfl⟩]

/-- The component of a closed code through a point is the circle through it. -/
theorem toCircle_stateComponent (hC : C.IsPlanar) (B : Finset (Fin C.numCrossings))
    (p : (Fin C.numCrossings × Fin 4) ⊕ Fin C.numFreeCircles) :
    Component.toCircle (stateComponent hC B (closedSpot p)) = closedCircleOf hC B p := by
  rcases p with x | f
  · show Component.toCircle (stateComponent hC B (inl (inl x))) = _
    rw [stateComponent_of_circle hC B fun o => o.elim0]
    rfl
  · rfl

end Canon.UnorientedVirtualTangleDiagram

namespace Canon.ArcCode

open BarNatan BarNatan.Smoothing UnorientedVirtualTangleDiagram Sum Relation

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} (D : ArcCode k l)
  {S T : ∀ i, Smoothing (k i)} (g : ∀ i, (S i).Circle → (T i).Circle)
  (hm : ∀ i, (T i).matching = (S i).matching)

/-- A filled injective renaming carries the component through a marked point to that through it. -/
theorem rename_pointComponent (a : Point k l) :
    Component.rename (D.circleMap g hm) (D.fillSmoothing_matching_eq hm)
      (D.pointComponent S a) = D.pointComponent T a := by
  by_cases ha : ∃ o, EqvGen (Step [holePartner S, D.arc]) a (inr o)
  · obtain ⟨o, ho⟩ := ha
    have ho' : EqvGen (Step [holePartner T, D.arc]) a (inr o) := by
      rw [holePartner_congr hm]
      exact ho
    rw [D.pointComponent_of_rim S ho, D.pointComponent_of_rim T ho']
    rfl
  · obtain ⟨L, hL⟩ := exists_eqvGen_loopPoint (not_exists.1 ha)
    rw [D.pointComponent_of_loop S hL]
    show circleComponent (S := D.fillSmoothing T) (inr (inl (D.holeLoopEquiv hm L))) = _
    refine (D.pointComponent_of_loop T (eqvGen_loopPoint ?_)).symm
    rw [D.mem_loopPoints_holeLoopEquiv hm, loopPoints_eq_orbitSet (loopPoint_mem L)]
    exact mem_orbitSet.2 hL

/-- A filled injective renaming carries components in the holes along. -/
theorem rename_holeComponent (i : Fin d) (c : (S i).Component) :
    Component.rename (D.circleMap g hm) (D.fillSmoothing_matching_eq hm) (D.holeComponent S i c) =
      D.holeComponent T i (Component.rename (g i) (hm i) c) := by
  induction c using Quot.ind with
  | mk x =>
    rcases x with c | o
    · rfl
    · exact D.rename_pointComponent g hm _

/-- Points whose components in the holes follow a renaming have components that follow the filled
renaming. -/
theorem rename_fillComponent {Q : Fin d → Type} (τ : ∀ i, Q i → (S i).Component)
    (τ' : ∀ i, Q i → (T i).Component) (s : D.FillSpot Q)
    (h : ∀ i q, s = inl (inl ⟨i, q⟩) → Component.rename (g i) (hm i) (τ i q) = τ' i q) :
    Component.rename (D.circleMap g hm) (D.fillSmoothing_matching_eq hm) (D.fillComponent S τ s) =
      D.fillComponent T τ' s := by
  rcases s with (⟨i, q⟩ | a) | c
  · exact (D.rename_holeComponent g hm i _).trans (congrArg (D.holeComponent T i) (h i q rfl))
  · exact D.rename_pointComponent g hm a
  · rfl

section Covering

variable (C : ∀ i, UnorientedVirtualTangleDiagram (k i)) (hC : ∀ i, (C i).IsPlanar)
  {A : ArcCode k 0}

/-- The circle through a point of the diagram filled with the states of the pieces. -/
abbrev fillCircle (A : ArcCode k 0) (B : ∀ i, Finset (Fin (C i).numCrossings))
    (s : A.FillSpot fun i => (C i).Spot) :
    (A.fillSmoothing (stateFamily C hC B)).Circle :=
  Component.toCircle (A.pieceComponent C hC B s)

/-- The circle through a place or marked point is its class. -/
theorem fillCircle_pieceSpot (B : ∀ i, Finset (Fin (C i).numCrossings))
    (z : FillPoint (l := 0) C) :
    fillCircle C hC A B (A.pieceSpot C z) =
      (A.pieceCircleEquiv C B hC).symm (inr ⟨Quotient.mk _ z, fun o => o.elim0⟩) := by
  rcases A.readsClass_pieceComponent C hC B z with ⟨o, -, -⟩ | ⟨L, c, h, hL, hc⟩
  · exact o.elim0
  · rw [fillCircle, h]
    exact (Equiv.eq_symm_apply _).2 (hL.trans (congrArg inr (Subtype.ext hc)))

/-- Every point of the filling lies, at every state, on the circle through one point of the
filled code. -/
theorem exists_fillSpot (s : A.FillSpot fun i => (C i).Spot) :
    ∃ y : (A.fill C).Spot, ∀ B, fillCircle C hC A B (A.fillSpot C y) = fillCircle C hC A B s := by
  have key : ∀ z : FillPoint (l := 0) C, ∃ y : (A.fill C).Spot, ∀ B,
      fillCircle C hC A B (A.fillSpot C y) = fillCircle C hC A B (A.pieceSpot C z) := fun z => by
    rcases A.exists_place_or_edgeLoop C [] z with ⟨x, hx⟩ | ⟨L, hL⟩
    · refine ⟨inl x, fun B => ?_⟩
      show fillCircle C hC A B (A.pieceSpot C _) = _
      rw [fillCircle_pieceSpot, fillCircle_pieceSpot]
      exact congrArg _ (congrArg inr (Subtype.ext
        (Quotient.sound (A.fillClasses_mono C (List.nil_subset [B]) hx))))
    · refine ⟨inr ((A.fillFreeEquiv C).symm (inr L)), fun B => ?_⟩
      show fillCircle C hC A B (Sum.elim _ (fun L : A.EdgeLoop C => A.pieceSpot C L.point) _) = _
      rw [Equiv.apply_symm_apply, Sum.elim_inr, fillCircle_pieceSpot, fillCircle_pieceSpot]
      exact congrArg _ (congrArg inr (Subtype.ext
        (Quotient.sound (A.fillClasses_mono C (List.nil_subset [B]) hL))))
  rcases s with (⟨i, w | f⟩ | a) | c
  · exact key (inl ⟨i, w⟩)
  · refine ⟨inr ((A.fillFreeEquiv C).symm (inl (inr ⟨i, f⟩))), fun B => ?_⟩
    simp only [fillSpot, Sum.elim_inr, Equiv.apply_symm_apply, Sum.elim_inl]
  · exact key (inr a)
  · refine ⟨inr ((A.fillFreeEquiv C).symm (inl (inl c))), fun B => ?_⟩
    simp only [fillSpot, Sum.elim_inr, Equiv.apply_symm_apply, Sum.elim_inl]

end Covering

end Canon.ArcCode

namespace Canon.BarNatan.Cut

open UnorientedVirtualTangleDiagram Sum

variable {d : ℕ} {k : Fin d → ℕ} {A : ArcCode k 0} {T : ∀ i, VirtualTangleDiagram (k i)}
  {D : VirtualTangleDiagram 0} (c : Cut A T D) (hT : ∀ i, (T i).IsPlanar) (hD : D.IsPlanar)

/-- The point of the filling at a slot or free circle of a closed diagram. -/
abbrev closedPoint (p : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles) :
    A.FillSpot fun i => (c.pieces i).Spot :=
  c.spot (closedSpot (C := D.toUnorientedVirtualTangleDiagram) p)

/-- The circles of the filling carry the circle through each point to that through the same point
of the diagram. -/
theorem circleEquiv_fillCircle (B : ∀ i, Finset (Fin (T i).numCrossings))
    (p : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles) :
    c.circleEquiv hT hD B (ArcCode.fillCircle c.pieces hT A B (c.closedPoint p)) =
      closedCircleOf hD (c.state B) p := by
  rw [ArcCode.fillCircle, ← Smoothing.Component.toCircle_map _ (c.matching_eq hT hD B),
    c.stateComponent_circleEquiv hT hD B, toCircle_stateComponent]

include hT in
/-- Every point of the filling lies, at every state, on the circle through a point of the
diagram. -/
theorem exists_closedPoint (s : A.FillSpot fun i => (c.pieces i).Spot) :
    ∃ p, ∀ B, ArcCode.fillCircle c.pieces hT A B (c.closedPoint p) =
      ArcCode.fillCircle c.pieces hT A B s := by
  obtain ⟨y, hy⟩ := ArcCode.exists_fillSpot c.pieces hT s
  obtain ⟨p, hp⟩ := closedSpot_surjective
    (((renumberPlace (D := A.fill c.pieces) c.renumber).sumCongr c.freeEquiv) y)
  refine ⟨p, fun B => ?_⟩
  rw [← hy B, closedPoint, hp, spot, Equiv.symm_apply_apply]

/-- The surface between two states of a cut diagram is the arc diagram filled with the surfaces
between those of the pieces. -/
theorem sweepComponents_eq {B B' : ∀ i, Finset (Fin (T i).numCrossings)}
    (f : ∀ i, Cobordism (ArcCode.stateFamily c.pieces hT B i)
      (ArcCode.stateFamily c.pieces hT B' i))
    (hf : ∀ i, (f i).components = sweepComponents (hT i) (B i) (B' i))
    (h : A.joinedState c.pieces B ⋖ A.joinedState c.pieces B') :
    sweepComponents hD (c.state B) (c.state B') =
      (A.fillCobordism f).components.map (ComponentData.map
        (atomMap (S := stateSmoothing hD (c.state B)) (T := stateSmoothing hD (c.state B'))
          (c.circleEquiv hT hD B) (c.circleEquiv hT hD B') id)) := by
  have hP := A.isPlanar_fill hT
  rw [c.isRenumbering.sweepComponents_eq c.freeEquiv hP hD (stateSaddle hP h) rfl,
    show (stateSaddle hP h).components = _ from A.sweepComponents_fill c.pieces hT hP f hf,
    Multiset.map_map]
  refine Multiset.map_congr rfl fun p _ => ?_
  rw [Function.comp_apply, ComponentData.map_map]
  congr 1
  funext a
  rcases a with x | x | x
  exacts [rfl, rfl, x.elim0]

end Canon.BarNatan.Cut

end
