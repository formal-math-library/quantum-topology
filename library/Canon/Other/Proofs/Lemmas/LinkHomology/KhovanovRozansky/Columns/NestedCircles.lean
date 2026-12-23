import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.RefinedCut
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.FilledCollapse
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.NestedCollapse

/-!
# Refining cuts keep the free circles of filled markings

In every state a mark of a filled marking is on the component of the edge or free circle it marks,
read in the pieces. Along the two levels of a refined cut and along the composite this is one
component. So a mark on a free circle collapses onto one on the same circle.

## Main definitions

* `FilledMarking.nameSpot`: the spot of the pieces at a name;
* `Nested.refinementCollapse`.

## Main results

* `FilledMarking.fillComponent_nameSpot`;
* `Nested.innerComponent_retract`.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open ArcCode BarNatan BarNatan.Smoothing CutMarking UnorientedVirtualTangleDiagram

/-- The spot of a diagram that a mark is on. -/
def Marking.markSpot {b : ℕ} {T : VirtualTangleDiagram b} (ν : Marking T) (m : ν.InternalMark) :
    T.toUnorientedVirtualTangleDiagram.Spot :=
  Sum.map Subtype.val id (ν.itemLine (.inr m))

namespace FilledMarking

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {A : ArcCode k l} {T : ∀ i, VirtualTangleDiagram (k i)}
  {D : VirtualTangleDiagram l}

/-- The spot of the pieces at a name. -/
def nameSpot {ν : ∀ i, Marking (T i)} :
    Name A ν → A.FillSpot fun i => (T i).toUnorientedVirtualTangleDiagram.Spot
  | .inl y => .inl (.inr (.inl y))
  | .inr (.inl a) => .inr a
  | .inr (.inr p) => .inl (.inl ⟨p.1, (ν p.1).markSpot p.2⟩)

/-- A spot of a line. -/
abbrev placeSpot (g : PiecePlace T l) :
    A.FillSpot fun i => (T i).toUnorientedVirtualTangleDiagram.Spot :=
  A.pieceSpot (fun i => (T i).toUnorientedVirtualTangleDiagram) g

variable (S : ∀ i, Smoothing (k i))
  (τ : ∀ i, (T i).toUnorientedVirtualTangleDiagram.Spot → (S i).Component)
  (hedge : ∀ i p, τ i (.inl ((T i).edge p)) = τ i (.inl p))
  (hrim : ∀ i o, τ i (.inl (.inr o)) = endComponent o)

include hedge hrim in
lemma fillComponent_placeSpot_eq {g g' : PiecePlace T l} (h : joinedSetoid A T g g') :
    A.fillComponent S τ (placeSpot g) = A.fillComponent S τ (placeSpot g') := by
  induction h with
  | rel x y h =>
    rcases h with rfl | rfl
    · rcases x with ⟨i, p⟩ | z
      · exact (congrArg (A.holeComponent S i) (hedge i p)).symm
      · exact A.pointComponent_eq_of_eqvGen S
          (.rel _ _ ⟨A.arc, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩)
    · rcases x with ⟨i, p | o⟩ | ⟨i, o⟩ | o
      · rfl
      · exact congrArg (A.holeComponent S i) (hrim i o)
      · exact (congrArg (A.holeComponent S i) (hrim i o)).symm
      · rfl
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'

include hedge hrim in
/-- The component at a line. -/
def lineComponent : Quotient (joinedSetoid A T) ⊕
    (Fin A.numFreeCircles ⊕ Σ i, Fin (T i).numFreeCircles) → (A.fillSmoothing S).Component :=
  Sum.elim
    (Quotient.lift (fun g => A.fillComponent S τ (placeSpot g)) fun _ _ h =>
      fillComponent_placeSpot_eq S τ hedge hrim h)
    (Sum.elim (fun a => A.fillComponent S τ (.inr a))
      fun p => A.fillComponent S τ (.inl (.inl ⟨p.1, .inr p.2⟩)))

variable {c : Cut A T D}

lemma spot_place (a : OuterPlace T l) :
    c.spot (.inl (place c a)) = placeSpot (remainingIncl k a) := by
  rcases a with ⟨i, x, s⟩ | o
  · exact c.spot_crossing i x s
  · exact c.spot_rim o

include hedge hrim in
lemma fillComponent_spot (e : DiagramEdge D ⊕ Fin D.numFreeCircles) :
    A.fillComponent S τ (c.spot (Sum.map Subtype.val id e)) =
      lineComponent S τ hedge hrim (diagramLine c e) := by
  rcases e with x | f
  · obtain ⟨a, ha⟩ := (place c).surjective x.1
    show A.fillComponent S τ (c.spot (.inl x.1)) =
      A.fillComponent S τ (placeSpot (remainingIncl k ((place c).symm x.1)))
    rw [← ha, Equiv.symm_apply_apply, spot_place]
  · obtain ⟨q, rfl⟩ := c.circle.surjective f
    have hspot : c.spot (.inr (c.circle q)) =
        Sum.elim (Sum.elim .inr fun p => .inl (.inl ⟨p.1, .inr p.2⟩))
          (fun S => A.pieceSpot c.pieces S.point) q := by
      simp [BarNatan.Cut.spot, ArcCode.fillSpot, BarNatan.Cut.freeEquiv]
    show A.fillComponent S τ (c.spot (.inr (c.circle q))) =
      lineComponent S τ hedge hrim (circleLine (c.circle.symm (c.circle q)))
    rw [hspot, Equiv.symm_apply_apply]
    rcases q with (a | p) | C <;> rfl

include hedge hrim in
/-- The two places of an edge of a cut diagram are on one component. -/
lemma fillComponent_spot_edge (p : (Fin D.numCrossings × Fin 4) ⊕ Fin l) :
    A.fillComponent S τ (c.spot (.inl (D.edge p))) = A.fillComponent S τ (c.spot (.inl p)) := by
  obtain ⟨a, rfl⟩ := (place c).surjective p
  rw [edge_place, spot_place, spot_place]
  exact fillComponent_placeSpot_eq S τ hedge hrim (.symm _ _
    ((A.mem_glueClass_iff fun i => (T i).edge_edge).1
      (A.pathJoins_pathPartner (fun i => (T i).edge_edge) (fun i => (T i).edge_ne) a).2))

variable {hdir : A.IsDirected (fun i => (T i).isInward) D.isInward} {ν : ∀ i, Marking (T i)}

include hedge hrim in
/-- A name is on the component of the edge or free circle that its mark is on. -/
theorem fillComponent_nameSpot (F : FilledMarking c hdir ν) (n : Name A ν) :
    A.fillComponent S τ (nameSpot n) =
      A.fillComponent S τ (c.spot (F.marking.markSpot (F.mark n))) := by
  rw [Marking.markSpot, fillComponent_spot S τ hedge hrim, ← F.lineOf_mark n]
  rcases n with y | a | ⟨i, x | x⟩ <;> rfl

end FilledMarking

lemma stateComponent_edge {b : ℕ} (T : VirtualTangleDiagram b) (hT : T.IsPlanar)
    (B : Finset (Fin T.numCrossings)) (p : (Fin T.numCrossings × Fin 4) ⊕ Fin b) :
    stateComponent hT B (.inl (T.edge p)) = stateComponent hT B (.inl p) :=
  stateComponent_eq_of_stateSetoid hT B (.symm _ _ (.rel _ _ (.inl rfl)))

namespace Nested

variable {d : ℕ} {k : Fin d → ℕ} {d' : Fin d → ℕ} {k' : ∀ i, Fin (d' i) → ℕ}
  {A : ArcCode k 0} {E : ∀ i, ArcCode (k' i) (k i)}
  {S : ∀ i j, VirtualTangleDiagram (k' i j)} {T : ∀ i, VirtualTangleDiagram (k i)}
  {D : LinkDiagram} {cA : Cut A T (VirtualTangleDiagram.ofLinkDiagram D)}
  {cE : ∀ i, Cut (E i) (S i) (T i)}
  {cC : Cut (A.comp E) (flatPieces S) (VirtualTangleDiagram.ofLinkDiagram D)}
  {hA : A.IsDirected (fun i => (T i).isInward) (VirtualTangleDiagram.ofLinkDiagram D).isInward}
  {hE : ∀ i, (E i).IsDirected (fun j => (S i j).isInward) (T i).isInward}
  {hC : (A.comp E).IsDirected (fun p => (flatPieces S p).isInward)
    (VirtualTangleDiagram.ofLinkDiagram D).isInward}
  {ρ : ∀ i j, Marking (S i j)}
  (Fi : ∀ i, FilledMarking (cE i) (hE i) (ρ i))
  (F : FilledMarking cA hA fun i => (Fi i).marking)
  (G : FilledMarking cC hC (flatMarkings ρ))
  (hS : ∀ i j, (S i j).IsPlanar) (B : ∀ i j, Finset (Fin (S i j).numCrossings))

/-- The component at a spot of the two levels, in the state of the innermost pieces. -/
abbrev stateInner := A.innerComponent E (fun i j => stateSmoothing (hS i j) (B i j))
  fun i j => stateComponent (hS i j) (B i j)

include hC in
lemma innerComponent_startName (z : NestPoint k' k 0) :
    stateInner hS B (A.nestSpot E (FilledMarking.nameSpot (startName A E S T D ρ z))) =
      stateInner hS B (A.nestPointSpot E z) := by
  have key : ∀ z', A.arcPaths E z z' →
      stateInner (A := A) (E := E) hS B (A.nestPointSpot E z') =
        stateInner hS B (A.nestPointSpot E z) := fun z' h =>
    A.innerComponent_eq_of_nestClasses E _ _
      (A.nestClasses_of_arcPaths E _ (Setoid.symm' _ h))
  rcases exists_start hC z with ⟨a, ha, h⟩ | ⟨L, hL⟩
  · rw [startName, pathStart_of_leaves S T D hC ha h]
    rcases a with y | o
    · exact key _ h
    · exact o.elim0
  · rw [startName, pathStart_loop hL]
    refine Eq.trans ?_ (key L.point (Setoid.symm' _ hL))
    simp [FilledMarking.nameSpot, ArcCode.nestSpot]

/-- A mark and the one onto which it goes are on one component. -/
theorem innerComponent_retract (x : F.marking.InternalMark) :
    stateInner hS B (A.nestSpot E (cC.spot (G.marking.markSpot (retract Fi F G x)))) =
      stateInner hS B (cA.refinedSpot cE (F.marking.markSpot x)) := by
  obtain ⟨n, rfl⟩ := F.mark.surjective x
  let Sm := fun i j => stateSmoothing (hS i j) (B i j)
  let τ := fun i j => stateComponent (hS i j) (B i j)
  let τE : ∀ i, (T i).toUnorientedVirtualTangleDiagram.Spot → (innerFill E Sm i).Component :=
    fun i s => (E i).fillComponent (Sm i) (τ i) ((cE i).spot s)
  have hedgeS : ∀ i j p, τ i j (.inl ((S i j).edge p)) = τ i j (.inl p) := fun i j =>
    stateComponent_edge (S i j) (hS i j) (B i j)
  have hrimS : ∀ i j o, τ i j (.inl (.inr o)) = endComponent o := fun i j o =>
    stateComponent_of_rim (hS i j) (B i j) (.refl _)
  have hedgeT : ∀ i p, τE i (.inl ((T i).edge p)) = τE i (.inl p) := fun i =>
    FilledMarking.fillComponent_spot_edge (Sm i) (τ i) (hedgeS i) (hrimS i)
  have hrimT : ∀ i o, τE i (.inl (.inr o)) = endComponent o := fun i o => by
    show (E i).fillComponent (Sm i) (τ i) ((cE i).spot _) = _
    rw [(cE i).spot_rim]
    exact (E i).pointComponent_of_rim _ (.refl _)
  -- at both levels
  have hlevels : ∀ s, A.fillComponent (innerFill E Sm) τE s =
      stateInner hS B (Sum.map (Sum.map (Sigma.map id fun i => (cE i).spot) id) id s) := by
    rintro ((⟨i, q⟩ | a) | a) <;> rfl
  -- along the composite
  have hflat : ∀ m, stateInner hS B (A.nestSpot E (FilledMarking.nameSpot m)) =
      stateInner hS B (A.nestSpot E (cC.spot (G.marking.markSpot (G.mark m)))) := fun m => by
    rw [stateInner, ← A.fillComponent_nest E, ← A.fillComponent_nest E]
    exact congrArg _ (G.fillComponent_nameSpot _ _ (fun p => hedgeS _ _) (fun p => hrimS _ _) m)
  have hF := F.fillComponent_nameSpot (innerFill E Sm) τE hedgeT hrimT n
  rw [hlevels (cA.spot _)] at hF
  rw [retract_mark, ← hflat]
  refine Eq.trans ?_ hF
  rcases n with y | a | ⟨i, m⟩
  · exact (innerComponent_startName (hC := hC) hS B _).trans rfl
  · simp [retractName, FilledMarking.nameSpot, ArcCode.nestSpot]
    rfl
  obtain ⟨m, rfl⟩ := (Fi i).mark.surjective m
  show _ = A.holeComponent (innerFill E Sm) i (τE i ((Fi i).marking.markSpot ((Fi i).mark m)))
  refine Eq.trans ?_ (congrArg (A.holeComponent (innerFill E Sm) i)
    ((Fi i).fillComponent_nameSpot (Sm i) (τ i) (hedgeS i) (hrimS i) m))
  simp only [retractName, Equiv.symm_apply_apply]
  rcases m with y | g | w
  · obtain ⟨⟨p, r⟩, hp⟩ := (flatEquiv fun i j => Fin (k' i j)).surjective ⟨i, y⟩
    have hp' := congrArg (flatEquiv fun i j => Fin (k' i j)).symm hp
    rw [Equiv.symm_apply_apply] at hp'
    simp only [innerRetract, ← hp']
    rw [flatEquiv_mk] at hp
    obtain ⟨rfl, hy⟩ := Sigma.mk.inj_iff.1 hp
    obtain rfl := eq_of_heq hy
    rfl
  · simp [innerRetract, FilledMarking.nameSpot, ArcCode.nestSpot]
    rfl
  · obtain ⟨⟨p, r⟩, hp⟩ := (flatEquiv fun i j => (ρ i j).InternalMark).surjective ⟨i, w⟩
    have hp' := congrArg (flatEquiv fun i j => (ρ i j).InternalMark).symm hp
    rw [Equiv.symm_apply_apply] at hp'
    simp only [innerRetract, ← hp']
    rw [flatEquiv_mk] at hp
    obtain ⟨rfl, hy⟩ := Sigma.mk.inj_iff.1 hp
    obtain rfl := eq_of_heq hy
    rfl

/-- The marking of two levels of a refined cut collapses onto that of the composite. -/
def refinementCollapse (h : BarNatan.Cut.IsRefinement cA cE cC) (hS : ∀ i j, (S i j).IsPlanar)
    (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar) :
    LinkMarking.Collapse G.marking F.marking :=
  collapse Fi F G h.crossing_eq fun f => by
    have hx : LinkMarking.toMark F.marking (.inr ⟨f, ⟨0, F.circleMarks_pos f⟩⟩) = .inr f := rfl
    refine ⟨_, hx, ?_⟩
    -- in a state the circle is a component of no other edge or circle
    have key := innerComponent_retract Fi F G hS (fun _ _ => ∅) (.inr ⟨f, ⟨0, F.circleMarks_pos f⟩⟩)
    rw [stateInner, h.component_eq _ hS] at key
    have hco := (h.stateComponent_circleEquiv hS hD (fun _ _ => ∅) _).symm.trans
      ((congrArg _ key).trans (h.stateComponent_circleEquiv hS hD (fun _ _ => ∅) _))
    generalize retract Fi F G _ = m at hco ⊢
    rcases m with ⟨⟨p, hp⟩, q⟩ | ⟨f', q⟩
    · change stateComponent hD _ (Sum.inl p) = stateComponent hD _ (Sum.inr f) at hco
      rw [stateComponent_of_circle hD _ (fun o => o.elim0)] at hco
      exact absurd (circleComponent_injective hco) Sum.inl_ne_inr
    · change stateComponent hD _ (Sum.inr f') = stateComponent hD _ (Sum.inr f) at hco
      exact congrArg Sum.inr (Sum.inr_injective (circleComponent_injective hco))

end Nested

end Canon.LinkHomology.KhovanovRozansky

end
