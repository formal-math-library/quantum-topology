import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.CutSurfaces
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.SameSlot
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.ThirdMoveFrame

/-!
# The points of a triangle in a piece

In a piece whose crossings are the corners of a triangle and whose ways out end on the rim, a
state has no circle unless all corners close the small circle, and then it has that circle alone.
Sliding carries the component through each point to that through its image when the states match,
and so the maps of points of a third move through cuts follow the slide of the piece.

## Main results

* `Canon.UnorientedVirtualTangleDiagram.IsTriangleFrame.rename_of_arc`,
  `Canon.UnorientedVirtualTangleDiagram.IsTriangleFrame.exists_offCircle`;
* `Canon.UnorientedVirtualTangleDiagram.IsTriangleSlide.map_stateComponent`;
* `Canon.BarNatan.Cut.followsPoints_bigonPoint`, `Canon.BarNatan.Cut.followsPoints_isotopyPoint`.
-/

noncomputable section

namespace Canon.UnorientedVirtualTangleDiagram

open BarNatan BarNatan.Smoothing Sum Triangle

variable {n : ℕ} {P P' : UnorientedVirtualTangleDiagram n} {O : Type} [Fintype O] [IsEmpty O]
  {o : O ↪ Fin P.numCrossings} {o' : O ↪ Fin P'.numCrossings} {ε : Bool}
  {v : Fin 3 ↪ Fin P.numCrossings} {base : Fin 3 → Fin 4}
  {v' : Fin 3 ↪ Fin P'.numCrossings} {base' : Fin 3 → Fin 4}
  {B : Finset (Fin P.numCrossings)} {S : Fin 3 → Bool}

omit [IsEmpty O] in
/-- The paths of a local state are paths of the state. -/
theorem localSetoid_le_state (x y : P.Place) (h : P.localSetoid o B x y) :
    P.stateSetoid B x y := by
  classical
  have := localSetoid_le_stateSetoid (o := o) (σ := B) ∅ h
  rwa [joinState, Finset.map_empty, Finset.empty_union] at this

/-- With no crossing outside, the paths of a state are those of the local state. -/
theorem stateSetoid_le_local (x y : P.Place) (h : P.stateSetoid B x y) :
    P.localSetoid o B x y := by
  classical
  refine (Setoid.eqvGen_le (s := P.localSetoid o B) ?_ : P.stateSetoid B ≤ _) h
  rintro x y (rfl | rfl)
  · exact .rel _ _ (.inl rfl)
  · rcases x with x | i
    · refine .rel _ _ (.inr ?_)
      have hout : ¬∃ w, P.outerPlace o w = inl x := by
        rintro ⟨w | w, hw⟩
        exacts [isEmptyElim w.1, inr_ne_inl hw]
      rw [localPartner, if_neg hout]
    · exact Setoid.refl' _ _

/-- A triangle with a corner that opens it leads every slot to a way out. -/
theorem Triangle.isOut_exit : ∀ S : Fin 3 → Bool, (∃ k, S k = true) → ∀ s, IsOut (exit S s) := by
  decide +kernel

namespace IsTriangleFrame

variable (hv : IsTriangleFrame ε o v base)
  (hrim : ∀ x, IsOut x → ∃ i, P.edge (cornerPlace ε v base x) = inr i)

include hv

omit [Fintype O] in
/-- The crossings are the corners. -/
theorem exists_corner (c : Fin P.numCrossings) : ∃ k, v k = c := by
  by_contra h
  obtain ⟨i, -⟩ := (hv.exists_outer_iff c).2 fun hc => by
    obtain ⟨k, -, e⟩ := Finset.mem_map.1 hc
    exact h ⟨k, e⟩
  exact isEmptyElim i

omit [Fintype O] in
/-- The places are the slots at the corners and those of the rim. -/
theorem exists_place (x : P.Place) : (∃ s, cornerPlace ε v base s = x) ∨ ∃ i, x = inr i := by
  rcases x with ⟨c, r⟩ | i
  · obtain ⟨k, rfl⟩ := hv.exists_corner c
    exact .inl ⟨(k, orientSlot ε (r - base k)),
      congrArg (fun r' => (inl (v k, r') : P.Place)) (by simp [orientSlot_orientSlot])⟩
  · exact .inr ⟨i, rfl⟩

omit [IsEmpty O] in
/-- A slot is on the path of the way out that it leads to. -/
theorem state_exit (hS : ReadsState v base B S) (s : Slot) :
    P.stateSetoid B (cornerPlace ε v base s) (cornerPlace ε v base (exit S s)) :=
  localSetoid_le_state _ _ (hv.local_exit hS s)

include hrim

omit hv [Fintype O] [IsEmpty O] in
/-- A way out is on an arc. -/
theorem exists_rim_of_isOut {s : Slot} (hs : IsOut s) :
    ∃ i, P.stateSetoid B (cornerPlace ε v base s) (inr i) :=
  (hrim s hs).imp fun _ h => .rel _ _ (.inl h)

omit [IsEmpty O] in
/-- A slot that leads out is on an arc. -/
theorem exists_rim_of_exit (hS : ReadsState v base B S) {s : Slot} (hs : IsOut (exit S s)) :
    ∃ i, P.stateSetoid B (cornerPlace ε v base s) (inr i) :=
  (exists_rim_of_isOut hrim hs).imp fun _ h => Setoid.trans' _ (hv.state_exit hS s) h

/-- Where all slots lead out, every place is on an arc. -/
theorem exists_rim (hS : ReadsState v base B S) (hout : ∀ s, IsOut (exit S s)) (x : P.Place) :
    ∃ i, P.stateSetoid B x (inr i) := by
  rcases hv.exists_place x with ⟨s, rfl⟩ | ⟨i, rfl⟩
  exacts [hv.exists_rim_of_exit hrim hS (hout s), ⟨i, Setoid.refl' _ _⟩]

variable (hfree : P.numFreeCircles = 0) (hP : P.IsPlanar)

include hfree

/-- An opened triangle has no circle. -/
theorem isEmpty_circle (hS : ReadsState v base B S) (hout : ∀ s, IsOut (exit S s)) :
    IsEmpty (stateSmoothing hP B).Circle := by
  refine ⟨fun L => ?_⟩
  rcases L with ⟨K, hK⟩ | f
  · obtain ⟨x, -, hx⟩ := mem_circleSet_iff.1 hK
    obtain ⟨i, hi⟩ := hv.exists_rim hrim hS hout x
    exact hx i hi
  · exact (hfree ▸ f).elim0

omit hfree hrim

omit [IsEmpty O] in
/-- The sides of a triangle are one path when all corners close it. -/
theorem state_small (hS : ReadsState v base B fun _ => false) {s : Slot} (hs : ¬IsOut s) :
    P.stateSetoid B (cornerPlace ε v base (0, 0)) (cornerPlace ε v base s) := by
  have hiter : ∀ (m : ℕ) (s : Slot), P.stateSetoid B (cornerPlace ε v base s)
      (cornerPlace ε v base ((step fun _ => false)^[m] s)) := by
    intro m
    induction m with
    | zero => exact fun s => Setoid.refl' _ _
    | succ m ih =>
      intro s
      rw [Function.iterate_succ_apply]
      exact Setoid.trans' _ (localSetoid_le_state _ _ (hv.local_step hS s)) (ih _)
  have key : ∀ s : Slot, ¬IsOut s → ∃ m : Fin 3, (step fun _ => false)^[m] s = (0, 0) ∨
      (step fun _ => false)^[m] (partner (fun _ => false) s) = (0, 0) := by decide
  obtain ⟨m, h | h⟩ := key s hs
  · exact Setoid.symm' _ (h ▸ hiter m s)
  · exact Setoid.symm' _ (Setoid.trans' _ (localSetoid_le_state _ _
      (.rel _ _ (.inr (hv.localPartner_cornerPlace hS s)))) (h ▸ hiter m _))

/-- The small circle does not reach the rim. -/
theorem not_rim_small (hS : ReadsState v base B fun _ => false) (i : Fin n) :
    ¬P.stateSetoid B (cornerPlace ε v base (0, 0)) (inr i) := by
  classical
  intro h
  have hT := readsState_triangleState (v := v) (base := base) false (true, true)
  rw [opened_corners.1] at hT
  exact (hv.isCut hS hT).closed (inr i) (stateSetoid_le_local _ _ h)

/-- The component of a corner at the small circle is a circle. -/
theorem exists_smallCircle (hS : ReadsState v base B fun _ => false) :
    ∃ K, stateComponent hP B (inl (cornerPlace ε v base (0, 0))) = circleComponent K ∧
      stateComponent hP B (inl (cornerPlace ε v base (1, 0))) = circleComponent K :=
  ⟨_, stateComponent_of_circle hP B (hv.not_rim_small hS),
    (stateComponent_eq_of_stateSetoid hP B
        (hv.state_small hS (by decide : ¬IsOut (1, 0)))).symm.trans
      (stateComponent_of_circle hP B (hv.not_rim_small hS))⟩

include hrim hfree

/-- The closed triangle has one circle. -/
theorem subsingleton_circle (hS : ReadsState v base B fun _ => false) :
    Subsingleton (stateSmoothing hP B).Circle := by
  refine ⟨fun L L' => ?_⟩
  have key : ∀ L : (stateSmoothing hP B).Circle,
      stateComponent hP B (inl (cornerPlace ε v base (0, 0))) = circleComponent L := by
    rintro (⟨K, hK⟩ | f)
    · obtain ⟨x, rfl, hx⟩ := mem_circleSet_iff.1 hK
      rcases hv.exists_place x with ⟨s, rfl⟩ | ⟨i, rfl⟩
      · have hs : ¬IsOut s := fun h => (exists_rim_of_isOut hrim h).elim hx
        exact (stateComponent_eq_of_stateSetoid hP B (hv.state_small hS hs)).trans
          (stateComponent_of_circle hP B hx)
      · exact absurd (Setoid.refl' _ _) (hx i)
    · exact (hfree ▸ f).elim0
  exact circleComponent_injective ((key L).symm.trans (key L'))

variable {B' Bₛ B₂ : Finset (Fin P.numCrossings)} [IsEmpty (stateSmoothing hP B₂).Circle]
  (hS' : ReadsState v base B' fun _ => false)
  {k : Fin 3} (hS₂ : ReadsState v base B₂ fun l => decide (l = k))
  (g : (stateSmoothing hP B₂).Circle → (stateSmoothing hP B').Circle)
  (hmg : (stateSmoothing hP B').matching = (stateSmoothing hP B₂).matching)

include hS' hS₂

omit hrim in
/-- A point on an arc of the closed triangle is on that arc of the opened one. -/
theorem rename_of_arc (w : P.Spot)
    (h : ∃ κ, Component.rename g hmg κ = stateComponent hP B' w) :
    Component.rename g hmg (stateComponent hP B₂ w) = stateComponent hP B' w := by
  classical
  rcases w with x | f
  swap
  · exact (hfree ▸ f).elim0
  by_cases hx : ∃ i, P.stateSetoid B' x (inr i)
  · obtain ⟨i, hi⟩ := hx
    have hi₂ : P.stateSetoid B₂ x (inr i) :=
      localSetoid_le_state _ _ ((hv.isCut hS' hS₂).le (stateSetoid_le_local _ _ hi))
    rw [stateComponent_of_rim hP B₂ hi₂, stateComponent_of_rim hP B' hi]
    rfl
  · obtain ⟨κ, hκ⟩ := h
    rw [stateComponent_of_circle hP B' (not_exists.1 hx)] at hκ
    induction κ using Quot.ind with
    | mk z =>
      rcases z with z | i
      · exact (‹IsEmpty (stateSmoothing hP B₂).Circle›.false z).elim
      · exact absurd hκ.symm (circleComponent_ne_endComponent _ i)

/-- Each point has one off the small circle with its components in both ends of the saddle. -/
theorem exists_offCircle (hk : k ≠ 2)
    (hSₛ : ReadsState v base Bₛ (corners false (true, false))) (w : P.Spot) :
    ∃ w', stateComponent hP Bₛ w' = stateComponent hP Bₛ w ∧
      stateComponent hP B₂ w' = stateComponent hP B₂ w ∧
      Component.rename g hmg (stateComponent hP B₂ w') = stateComponent hP B' w' := by
  classical
  rcases w with x | f
  swap
  · exact (hfree ▸ f).elim0
  suffices h : ∃ y, P.stateSetoid Bₛ x y ∧ P.stateSetoid B₂ x y ∧
      ∃ i, P.stateSetoid B' y (inr i) by
    obtain ⟨y, h₁, h₂, i, hi⟩ := h
    exact ⟨inl y, (stateComponent_eq_of_stateSetoid hP _ h₁).symm,
      (stateComponent_eq_of_stateSetoid hP _ h₂).symm,
      rename_of_arc hv hfree hP hS' hS₂ g hmg _
        ⟨endComponent i, (stateComponent_of_rim hP B' hi).symm⟩⟩
  rcases hv.exists_place x with ⟨s, rfl⟩ | ⟨i, rfl⟩
  swap
  · exact ⟨_, Setoid.refl' _ _, Setoid.refl' _ _, i, Setoid.refl' _ _⟩
  by_cases hs : IsOut s
  · exact ⟨_, Setoid.refl' _ _, Setoid.refl' _ _, exists_rim_of_isOut hrim hs⟩
  have key : ∀ k : Fin 3, k ≠ 2 → ∀ s : Slot, ¬IsOut s → ∃ t : Slot, IsOut t ∧
      Joined (corners false (true, false)) (exit (corners false (true, false)) s) t ∧
      Joined (fun l => decide (l = k)) (exit (fun l => decide (l = k)) s) t := by decide +kernel
  obtain ⟨t, hr, h₁, h₂⟩ := key k hk s hs
  exact ⟨cornerPlace ε v base t,
    localSetoid_le_state _ _ (.trans _ _ _ (hv.local_exit hSₛ s) (hv.local_of_joined hSₛ h₁)),
    localSetoid_le_state _ _ (.trans _ _ _ (hv.local_exit hS₂ s) (hv.local_of_joined hS₂ h₂)),
    exists_rim_of_isOut hrim hr⟩

end IsTriangleFrame

/-- A point of a slid piece as one of the piece, read at the way out in a state of the former. -/
def triangleSpot (ε : Bool) (v' : Fin 3 ↪ Fin P'.numCrossings) (base' : Fin 3 → Fin 4)
    (S' : Fin 3 → Bool) (F : P.Place ≃ P'.Place) (hfree : P.numFreeCircles = P'.numFreeCircles) :
    P'.Spot → P.Spot :=
  Sum.map (F.symm ∘ toExit ε v' base' S') (Fin.cast hfree.symm)

namespace IsTriangleSlide

variable {F : P.Place ≃ P'.Place} (hF : IsTriangleSlide ε o o' v base v' base' F)
  {B' : Finset (Fin P'.numCrossings)} {S' : Fin 3 → Bool}
  (hrim' : ∀ x, IsOut x → ∃ i, P'.edge (cornerPlace ε v' base' x) = inr i)
  (hfree' : P'.numFreeCircles = 0)

include hF hrim' hfree'

/-- Between matched states without circles, any renaming carries the component through a point
of the slid piece read back to that through the point. -/
theorem map_stateComponent (hS : ReadsState v base B S) (hS' : ReadsState v' base' B' S')
    (hmatch : Matches S S') (hP : P.IsPlanar) (hP' : P'.IsPlanar)
    (θ : (stateSmoothing hP B).Circle ≃ (stateSmoothing hP' B').Circle)
    (hm : (stateSmoothing hP' B').matching = (stateSmoothing hP B).matching) (q : P'.Spot) :
    Component.map θ hm
        (stateComponent hP B (triangleSpot ε v' base' S' F hF.numFreeCircles_eq q)) =
      stateComponent hP' B' q := by
  rcases q with x | f
  swap
  · exact (hfree' ▸ f).elim0
  obtain ⟨i, hi⟩ := hF.frame'.exists_rim hrim' hS' (fun s => (hmatch.2 s).1) x
  have hpm := hF.symm.placeMap hS' hS hmatch.2
  have hback : P.stateSetoid B ((F.symm ∘ toExit ε v' base' S') x) (inr i) := by
    have h := hpm.localSetoid (stateSetoid_le_local (o := o') _ _ hi)
    rw [show (F.symm ∘ toExit ε v' base' S') (inr i) = P.outerPlace o (inr i) from
      hpm.map_outer (inr i)] at h
    exact localSetoid_le_state _ _ h
  show Component.map θ hm (stateComponent hP B (inl _)) = _
  rw [stateComponent_of_rim hP B hback, stateComponent_of_rim hP' B' hi]
  rfl

end IsTriangleSlide

end Canon.UnorientedVirtualTangleDiagram

namespace Canon.BarNatan.Cut

open Sum UnorientedVirtualTangleDiagram VirtualTangleDiagram ArcCode LinkHomology
open UnorientedVirtualTangleDiagram.Triangle (Slot IsOut exit Joined corners partner)
open ReidemeisterThreeData (modelSlot)

/-- A slot of an unchanged piece read in the piece before. -/
theorem castSpot_slot {n : ℕ} {P Q : VirtualTangleDiagram n} (h : P = Q)
    (x : Fin P.numCrossings) (r : Fin 4) :
    castSpot h (inl (inl (finCongr
      (congrArg (fun T : VirtualTangleDiagram n => T.numCrossings) h) x, r))) =
      inl (inl (x, r)) := by
  subst h
  rfl

variable {d : ℕ} {k : Fin d → ℕ} {A : ArcCode k 0} {T T' : ∀ i, VirtualTangleDiagram (k i)}
  {D D' : LinkDiagram} (c : Cut A T (VirtualTangleDiagram.ofLinkDiagram D))
  (c' : Cut A T' (VirtualTangleDiagram.ofLinkDiagram D'))
  (hT : ∀ i, (T i).IsPlanar) (hT' : ∀ i, (T' i).IsPlanar)
  (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar) {i₀ : Fin d}
  (hsame : ∀ i, i ≠ i₀ → T i = T' i) {O : Type} [Fintype O]
  [IsEmpty O] {o : O ↪ Fin (T i₀).numCrossings} {o' : O ↪ Fin (T' i₀).numCrossings}
  {v : Fin 3 ↪ Fin (T i₀).numCrossings} {v' : Fin 3 ↪ Fin (T' i₀).numCrossings}
  {F : (T i₀).Place ≃ (T' i₀).Place}

include hT' hD' in
/-- A map of points that keeps those outside the piece and keeps the slots at the corners on their
paths, read at the ways out of the slid triangle, follows the slide of the piece read so. -/
theorem followsPoints_of_corners {ε : Bool} {base base' : Fin 3 → Fin 4}
    (hF : IsTriangleSlide ε o o' v base v' base' F)
    {σ : ∀ i, (c'.pieces i).Spot → (c.pieces i).Spot}
    (hσ₀ : σ i₀ = Sum.map F.symm (Fin.cast hF.numFreeCircles_eq.symm))
    (hσ : ∀ i (h : i ≠ i₀), σ i = castSpot (hsame i h))
    {B : ∀ i, Finset (Fin (T i).numCrossings)} {S S' : Fin 3 → Bool}
    (hS : ReadsState v base (B i₀) S)
    {π : ∀ i, (c'.pieces i).Spot → (c.pieces i).Spot}
    (hπ₀ : π i₀ = triangleSpot ε v' base' S' F hF.numFreeCircles_eq)
    (hπ : ∀ i (h : i ≠ i₀), π i = castSpot (hsame i h))
    {φ : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram}
    (hat : ∀ s : Slot, ∃ t : Slot,
      φ (inl (c.crossing ⟨i₀, v s.1⟩, base s.1 + orientSlot ε s.2)) =
          inl (c'.crossing ⟨i₀, v' (UnorientedVirtualTangleDiagram.Triangle.slide t).1⟩,
            base' (UnorientedVirtualTangleDiagram.Triangle.slide t).1 +
              orientSlot ε (UnorientedVirtualTangleDiagram.Triangle.slide t).2) ∧
        Joined S (exit S s) (UnorientedVirtualTangleDiagram.Triangle.slide
          (exit S' (UnorientedVirtualTangleDiagram.Triangle.slide t))))
    (hout : ∀ i (h : i ≠ i₀) w r, φ (inl (c.crossing ⟨i, w⟩, r)) =
      inl (c'.crossing ⟨i, finCongr
        (congrArg (fun P : VirtualTangleDiagram (k i) => P.numCrossings) (hsame i h)) w⟩, r))
    (hfree : ∀ j, (∃ j', φ (inr j) = inr j') ∧
      fillCircle c.pieces hT A B (c.mapSpot c' σ (c'.closedPoint (φ (inr j)))) =
        fillCircle c.pieces hT A B (c.closedPoint (inr j))) :
    c.FollowsPoints c' hT B π φ := by
  have key : ∀ i w r w' r',
      stateComponent (hT i) (B i) (π i (inl (inl (w', r')))) =
        stateComponent (hT i) (B i) (inl (inl (w, r))) →
      fillCircle c.pieces hT A B (c.mapSpot c' π (c'.closedPoint (inl (c'.crossing ⟨i, w'⟩, r')))) =
        fillCircle c.pieces hT A B (c.closedPoint (inl (c.crossing ⟨i, w⟩, r))) :=
    fun i w r w' r' h => congrArg Smoothing.Component.toCircle
      ((congrArg (fun s => A.pieceComponent c.pieces hT B (c.mapSpot c' π s))
        (c'.spot_crossing i w' r')).trans
        ((congrArg (A.holeComponent (ArcCode.stateFamily c.pieces hT B) i) h).trans
          (congrArg (A.pieceComponent c.pieces hT B) (c.spot_crossing i w r)).symm))
  rintro (⟨z, r⟩ | j)
  · obtain ⟨⟨i, w⟩, rfl⟩ := c.crossing.surjective z
    rcases eq_or_ne i i₀ with rfl | h
    · -- at the corners
      rcases hF.frame.exists_place (inl (w, r)) with ⟨s, hs⟩ | ⟨i', hi'⟩
      swap
      · exact absurd hi' inl_ne_inr
      obtain ⟨hw, hr⟩ := Prod.ext_iff.1 (inl_injective hs)
      obtain ⟨t, hφ, hj⟩ := hat s
      have hs' : (c.crossing ⟨i, w⟩, r) =
          (c.crossing ⟨i, v s.1⟩, base s.1 + orientSlot ε s.2) :=
        Prod.ext (congrArg (fun w => c.crossing ⟨i, w⟩) hw).symm hr.symm
      refine (congrArg (fun p => fillCircle c.pieces hT A B (c.mapSpot c' π (c'.closedPoint p)))
        ((congrArg (fun x => φ (inl x)) hs').trans hφ)).trans (key i w r _ _ ?_)
      rw [hπ₀]
      show stateComponent (hT i) (B i) (inl (F.symm (toExit ε v' base' S'
        (cornerPlace ε v' base' (UnorientedVirtualTangleDiagram.Triangle.slide t)))))
          = _
      rw [toExit_cornerPlace, hF.symm.map_corner, ← hs]
      refine (stateComponent_eq_of_stateSetoid (hT i) (B i) ?_).symm
      exact localSetoid_le_state _ _
        (.trans _ _ _ (hF.frame.local_exit hS s) (hF.frame.local_of_joined hS hj))
    · -- outside the piece
      refine (congrArg (fun p => fillCircle c.pieces hT A B (c.mapSpot c' π (c'.closedPoint p)))
        (hout i h w r)).trans (key i w r _ r ?_)
      rw [hπ i h]
      exact congrArg (stateComponent (hT i) (B i)) (castSpot_slot (hsame i h) w r)
  · -- a free circle avoids the corners
    obtain ⟨⟨j', hj'⟩, hfol⟩ := hfree j
    refine Eq.trans ?_ hfol
    rcases hsp : c'.closedPoint (φ (inr j)) with (⟨i, q⟩ | a) | f
    all_goals try rfl
    rcases eq_or_ne i i₀ with rfl | h
    swap
    · simp only [mapSpot, Sum.map_inl, hπ i h, hσ i h]
    rcases q with x | g
    swap
    · simp only [mapSpot, Sum.map_inl, hπ₀, hσ₀]
      rfl
    rcases hF.frame'.exists_place x with ⟨s, rfl⟩ | ⟨i', rfl⟩
    · refine absurd ?_ (markedCircle_inr_ne_inl (D := D'.toUnorientedDiagram)
        (c'.state fun i => (∅ : Finset (Fin (T' i).numCrossings)))
        j'
        (c'.crossing ⟨i, v' s.1⟩, base' s.1 + orientSlot ε s.2))
      refine (closedCircleOf_eq_iff hD' (inr j') _).1 ?_
      refine (c'.circleEquiv_markedPoint hT' hD' _ _).symm.trans
        (Eq.trans ?_ (c'.circleEquiv_markedPoint hT' hD' _ _))
      refine congrArg (fun s => c'.circleEquiv hT' hD' _ (fillCircle c'.pieces hT' A _ s)) ?_
      exact ((congrArg c'.closedPoint hj').symm.trans hsp).trans
        (c'.spot_crossing i (v' s.1) _).symm
    · simp only [mapSpot, Sum.map_inl, hπ₀, hσ₀, triangleSpot, Sum.map_inl, Function.comp_apply]
      rw [toExit_of_forall_ne S' fun s e => inl_ne_inr e]

variable (M : ReidemeisterThreeData D D')
  (hF : IsTriangleSlide M.clockwise o o' v M.triangleBase v' M.slidBase F)
  (hcorner : ∀ j, c.crossing ⟨i₀, v j⟩ = M.cornerEmb j)
  (hcorner' : ∀ j, c'.crossing ⟨i₀, v' j⟩ = M.slidCornerEmb j)
  (hold : ∀ i (h : i ≠ i₀) x, M.samePlace (c.crossing ⟨i, x⟩) = c'.crossing ⟨i,
    finCongr (congrArg (fun P : VirtualTangleDiagram (k i) => P.numCrossings) (hsame i h)) x⟩)
  {σ : ∀ i, (c'.pieces i).Spot → (c.pieces i).Spot}
  (hσ₀ : σ i₀ = Sum.map F.symm (Fin.cast hF.numFreeCircles_eq.symm))
  (hσ : ∀ i (h : i ≠ i₀), σ i = castSpot (hsame i h))

include hT' hD' hcorner hcorner' hold hσ₀ hσ

/-- A map of the slots at the corners that keeps them on their paths, read at the ways out of the
slid triangle, follows the slide of the piece read so. -/
theorem followsPoints_localPoint {B : ∀ i, Finset (Fin (T i).numCrossings)}
    (hfollow : c.FollowsPoints c' hT B σ M.slidPoint) {S S' : Fin 3 → Bool}
    (hS : ReadsState v M.triangleBase (B i₀) S)
    {π : ∀ i, (c'.pieces i).Spot → (c.pieces i).Spot}
    (hπ₀ : π i₀ = triangleSpot M.clockwise v' M.slidBase S' F hF.numFreeCircles_eq)
    (hπ : ∀ i (h : i ≠ i₀), π i = castSpot (hsame i h))
    {ψ : Fin 3 × Fin 4 → Fin 3 × Fin 4}
    (hψ : ∀ s, ∃ t, modelSlot t = ψ (modelSlot s) ∧ Joined S (exit S s)
      (UnorientedVirtualTangleDiagram.Triangle.slide
        (exit S' (UnorientedVirtualTangleDiagram.Triangle.slide t)))) :
    c.FollowsPoints c' hT B π (M.slidPoint ∘ M.localPoint ψ) := by
  refine c.followsPoints_of_corners c' hT hT' hD' hsame hF hσ₀ hσ hS hπ₀ hπ (fun s => ?_)
    (fun i h w r => ?_) fun j => ⟨⟨_, rfl⟩, hfollow (inr j)⟩
  · obtain ⟨t, ht, hj⟩ := hψ s
    refine ⟨t, ?_, hj⟩
    have hs : (c.crossing ⟨i₀, v s.1⟩, M.triangleBase s.1 + orientSlot M.clockwise s.2) =
        M.localSlot (modelSlot s) :=
      (Prod.ext (hcorner s.1) rfl :
        (c.crossing ⟨i₀, v s.1⟩, M.triangleBase s.1 + orientSlot M.clockwise s.2) =
          (M.cornerEmb s.1, M.triangleBase s.1 + orientSlot M.clockwise s.2)).trans
        (inl_injective (M.cornerPlace_eq s))
    have e := M.isTriangleMove.slide.map_corner t
    rw [M.cornerPlace_eq, ht] at e
    refine (congrArg (fun x => (M.slidPoint ∘ M.localPoint ψ) (inl x)) hs).trans ?_
    rw [Function.comp_apply, ReidemeisterThreeData.localPoint, Sum.map_inl,
      extendLocal_apply M.localSlot_injective, M.slidPoint_inl]
    exact congrArg inl ((inl_injective e).trans (Prod.ext (hcorner' _).symm rfl))
  · have hne : ∀ j, M.corner j ≠ c.crossing ⟨i, w⟩ := fun j e =>
      h (congrArg Sigma.fst (c.crossing.injective (e.symm.trans (hcorner j).symm)))
    rw [Function.comp_apply, ReidemeisterThreeData.localPoint, Sum.map_inl,
      extendLocal_of_not ψ fun l hl => hne l.1 (congrArg Prod.fst hl), M.slidPoint_inl,
      M.slideEquiv_of_not (x := (c.crossing ⟨i, w⟩, r)) hne]
    exact congrArg inl (Prod.ext (hold i h w) rfl)

/-- At a middle state the points follow the slide of the piece along the map of the bigon. -/
theorem followsPoints_bigonPoint {B : ∀ i, Finset (Fin (T i).numCrossings)}
    (hfollow : c.FollowsPoints c' hT B σ M.slidPoint)
    (hS : ReadsState v M.triangleBase (B i₀) (corners false (true, false)))
    {π : ∀ i, (c'.pieces i).Spot → (c.pieces i).Spot}
    (hπ₀ : π i₀ = triangleSpot M.clockwise v' M.slidBase (corners false (true, false)) F
      hF.numFreeCircles_eq)
    (hπ : ∀ i (h : i ≠ i₀), π i = castSpot (hsame i h)) :
    c.FollowsPoints c' hT B π M.bigonPoint :=
  M.bigonPoint_eq ▸ c.followsPoints_localPoint c' hT hT' hD' hsame M hF hcorner hcorner' hold hσ₀
    hσ hfollow hS hπ₀ hπ (by decide +kernel)

/-- At a state of the layer the points follow the slide of the piece along the map of the
isotopy. -/
theorem followsPoints_isotopyPoint {B : ∀ i, Finset (Fin (T i).numCrossings)}
    (hfollow : c.FollowsPoints c' hT B σ M.slidPoint) (q : Bool × Bool)
    (hS : ReadsState v M.triangleBase (B i₀) (corners true q))
    {π : ∀ i, (c'.pieces i).Spot → (c.pieces i).Spot}
    (hπ₀ : π i₀ = triangleSpot M.clockwise v' M.slidBase (corners true q.swap) F
      hF.numFreeCircles_eq)
    (hπ : ∀ i (h : i ≠ i₀), π i = castSpot (hsame i h)) :
    c.FollowsPoints c' hT B π M.isotopyPoint :=
  M.isotopyPoint_eq ▸ c.followsPoints_localPoint c' hT hT' hD' hsame M hF hcorner hcorner' hold
    hσ₀ hσ hfollow hS hπ₀ hπ
    ((by decide +kernel : ∀ q : Bool × Bool, ∀ s : Slot, ∃ t : Slot,
      modelSlot t = LinkHomology.Triangle.isotopy (modelSlot s) ∧
        Joined (corners true q) (exit (corners true q) s)
          (UnorientedVirtualTangleDiagram.Triangle.slide (exit (corners true q.swap)
            (UnorientedVirtualTangleDiagram.Triangle.slide t)))) q)

end Canon.BarNatan.Cut

end
