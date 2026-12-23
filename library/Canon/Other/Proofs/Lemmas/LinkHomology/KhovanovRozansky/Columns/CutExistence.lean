import Canon.Other.Proofs.Lemmas.Knot.Tangle.FillingIso
import Canon.Other.Proofs.Lemmas.Knot.Tangle.GlueEquiv
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ReindexedCut
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.NestedCircles

/-!
# Cuts along regrouped arc diagrams exist

A diagram cut along an arc diagram is cut along every relisting of its holes, and conversely: the
loops of edges and arcs correspond by the points on them. A diagram cut along a composite arc
diagram is cut along the outer one, into the pieces that the inner ones are cuts of: the free
circles are matched by the marks of the filled markings, which collapse onto one on the same
circle.

## Main results

* `BarNatan.Cut.exists_isReindexing_of_cut`, `BarNatan.Cut.exists_isReindexing_of_reindexed`;
* `BarNatan.Cut.exists_isRefinement`.
-/

noncomputable section

open Sum Relation

namespace Canon

namespace ArcCode

open LinkHomology.KhovanovRozansky.CutMarking

section Reindexing

variable {d d₁ : ℕ} {k : Fin d → ℕ} {l : ℕ} {π : Fin d₁ ≃ Fin d}
  {A₁ : ArcCode (fun i => k (π i)) l} {A : ArcCode k l}
  {T : ∀ j, VirtualTangleDiagram (k j)}

/-- A place of the pieces and the arc diagram with the holes relisted, in the first listing. -/
def reindexPlace (π : Fin d₁ ≃ Fin d) (T : ∀ j, VirtualTangleDiagram (k j)) (l : ℕ) :
    PiecePlace (fun i => T (π i)) l ≃ PiecePlace T l :=
  (Equiv.sigmaCongrLeft (β := fun j => Fin (T j).numCrossings × Fin 4 ⊕ Fin (k j)) π).sumCongr
    (reindexPoint π)

/-- A slot of the pieces or a point of the rim, in the first listing. -/
def reindexOuter (π : Fin d₁ ≃ Fin d) (T : ∀ j, VirtualTangleDiagram (k j)) (l : ℕ) :
    OuterPlace (fun i => T (π i)) l ≃ OuterPlace T l :=
  (Equiv.sigmaCongrLeft (β := fun j => Fin (T j).numCrossings × Fin 4) π).sumCongr (Equiv.refl _)

lemma remainingIncl_reindexOuter (a : OuterPlace (fun i => T (π i)) l) :
    remainingIncl k (reindexOuter π T l a) =
      reindexPlace π T l (remainingIncl (fun i => k (π i)) a) := by
  rcases a with a | o <;> rfl

namespace Reindexing

variable (h : Reindexing π A₁ A)

include h

lemma joined_reindexPlace (x : PiecePlace (fun i => T (π i)) l) :
    A.glueArc (fun i => (T i).edge) (reindexPlace π T l x) =
      reindexPlace π T l (A₁.glueArc (fun i => (T (π i)).edge) x) := by
  rcases x with ⟨i, z⟩ | z
  · rfl
  · exact congrArg inr (h.arc_eq z).symm

omit h in
lemma glueSwap_reindexPlace (x : PiecePlace (fun i => T (π i)) l) :
    glueSwap (reindexPlace π T l x) = reindexPlace π T l (glueSwap x) := by
  rcases x with ⟨i, a | j⟩ | ⟨i, j⟩ | o <;> rfl

lemma joinedSetoid_reindexPlace_symm {x y : PiecePlace T l} (hxy : joinedSetoid A T x y) :
    joinedSetoid A₁ (fun i => T (π i)) ((reindexPlace π T l).symm x)
      ((reindexPlace π T l).symm y) := by
  refine glueSetoid_map (fun x => ?_) (fun x => ?_) hxy <;>
    obtain ⟨x, rfl⟩ := (reindexPlace π T l).surjective x
  · rw [show A.glueArc _ _ = _ from h.joined_reindexPlace x, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply]
    exact .rel _ _ (.inl rfl)
  · rw [show glueSwap _ = _ from glueSwap_reindexPlace x, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply]
    exact .rel _ _ (.inr rfl)

/-- The paths through the pieces correspond. -/
lemma pathPartner_reindexOuter (a : OuterPlace (fun i => T (π i)) l) :
    A.pathPartner (fun i => (T i).edge_edge) (fun i => (T i).edge_ne) (reindexOuter π T l a) =
      reindexOuter π T l
        (A₁.pathPartner (fun i => (T (π i)).edge_edge) (fun i => (T (π i)).edge_ne) a) :=
  pathPartner_of_map (fun i => (T (π i)).edge_edge) (fun i => (T i).edge_edge)
    (fun i => (T (π i)).edge_ne) (fun i => (T i).edge_ne)
    (fun x => .rel _ _ (.inl (h.joined_reindexPlace x)))
    (fun x => .rel _ _ (.inr (glueSwap_reindexPlace x))) (reindexOuter π T l)
    (fun a => remainingIncl_reindexOuter a ▸ .refl _) a

/-- The loops of edges and arcs correspond by the points on them. -/
theorem exists_edgeLoopEquiv (T : ∀ j, VirtualTangleDiagram (k j)) :
    ∃ e : A₁.EdgeLoop (fun i => (T (π i)).toUnorientedVirtualTangleDiagram) ≃
        A.EdgeLoop (fun j => (T j).toUnorientedVirtualTangleDiagram),
      ∀ L, joinedSetoid A T (reindexPlace π T l L.point) (e L).point := by
  classical
  have hex : ∀ L : A₁.EdgeLoop (fun i => (T (π i)).toUnorientedVirtualTangleDiagram),
      ∃ L' : A.EdgeLoop (fun j => (T j).toUnorientedVirtualTangleDiagram),
        joinedSetoid A T (reindexPlace π T l L.point) L'.point := by
    intro L
    rcases A.exists_glueSetoid_or_mem_loops (e := fun i => (T i).edge) (fun i => (T i).edge_edge)
      (reindexPlace π T l L.point) with ⟨a, ha⟩ | hmem
    · obtain ⟨a, rfl⟩ := (reindexOuter π T l).surjective a
      rw [remainingIncl_reindexOuter] at ha
      have hback := h.joinedSetoid_reindexPlace_symm ha
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hback
      exact absurd (A₁.gluedClasses_of_glueSetoid hback) (L.not_fillClasses (Bs := []) a)
    · exact ⟨⟨_, hmem⟩,
        (A.mem_glueClass_iff fun i => (T i).edge_edge).1 (EdgeLoop.point_mem ⟨_, hmem⟩)⟩
  choose e he using hex
  refine ⟨Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card e).2
    ⟨fun L L' heq => ?_, ?_⟩), he⟩
  · have hback := h.joinedSetoid_reindexPlace_symm
      (.trans _ _ _ (he L) (.symm _ _ (heq ▸ he L')))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hback
    exact EdgeLoop.eq_of_fillClasses (Bs := []) (A₁.gluedClasses_of_glueSetoid hback)
  · simp only [Fintype.card_coe]
    exact (card_loops_of_maps (fun i => (T (π i)).edge_edge) (fun i => (T i).edge_edge)
      (f := reindexPlace π T l) (g := (reindexPlace π T l).symm)
      (fun x => .rel _ _ (.inl (h.joined_reindexPlace x)))
      (fun x => .rel _ _ (.inr (glueSwap_reindexPlace x))) (reindexOuter π T l)
      (fun a => remainingIncl_reindexOuter a ▸ .refl _)
      (fun y => h.joinedSetoid_reindexPlace_symm (.rel _ _ (.inl rfl)))
      (fun y => h.joinedSetoid_reindexPlace_symm (.rel _ _ (.inr rfl)))
      (fun y => by rw [Equiv.apply_symm_apply])
      (fun x => by rw [Equiv.symm_apply_apply])).symm

end Reindexing

end Reindexing

end ArcCode

namespace BarNatan.Cut

open ArcCode UnorientedVirtualTangleDiagram Smoothing LinkHomology.KhovanovRozansky
  LinkHomology.KhovanovRozansky.CutMarking

section

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {A : ArcCode k l}
  {T : ∀ i, VirtualTangleDiagram (k i)} {D : VirtualTangleDiagram l}

/-- The place of a diagram at a slot of a piece, given the crossings. -/
def placeAlong (e : (Σ i, Fin (T i).numCrossings) ≃ Fin D.numCrossings) :
    OuterPlace T l ≃ (Fin D.numCrossings × Fin 4) ⊕ Fin l :=
  ((Equiv.sigmaProdDistrib _ _).symm.trans (e.prodCongr (Equiv.refl _))).sumCongr (Equiv.refl _)

/-- Crossings that carry the paths through the pieces to the edges are a renumbering. -/
lemma isRenumbering_of_edge (e : (Σ i, Fin (T i).numCrossings) ≃ Fin D.numCrossings)
    (he : ∀ a, D.edge (placeAlong e a) = placeAlong e
      (A.pathPartner (fun i => (T i).edge_edge) (fun i => (T i).edge_ne) a)) :
    IsRenumbering (D := A.fill fun i => (T i).toUnorientedVirtualTangleDiagram)
      (D' := D.toUnorientedVirtualTangleDiagram)
      ((A.fillCrossing fun i => (T i).toUnorientedVirtualTangleDiagram).symm.trans e) := by
  intro x
  obtain ⟨a, rfl⟩ := (fillPlaceEquiv (fun i => (T i).numCrossings) l).surjective x
  have key : ∀ a : OuterPlace T l, renumberPlace
      (D := A.fill fun i => (T i).toUnorientedVirtualTangleDiagram)
      (D' := D.toUnorientedVirtualTangleDiagram)
      ((A.fillCrossing fun i => (T i).toUnorientedVirtualTangleDiagram).symm.trans e)
      (fillPlaceEquiv (fun i => (T i).numCrossings) l a) = placeAlong e a := by
    rintro (⟨i, x, s⟩ | o)
    · show inl (e (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, x⟩)), s) = inl (e ⟨i, x⟩, s)
      rw [Equiv.symm_apply_apply]
    · rfl
  rw [show (A.fill fun i => (T i).toUnorientedVirtualTangleDiagram).edge _ = _ from
    A.fillEdge_apply (fun i => (T i).toUnorientedVirtualTangleDiagram) a, key, key]
  exact (he a).symm

/-- The point of the filling at a free circle of a cut diagram. -/
lemma spot_circle (c : Cut A T D) (q) :
    c.spot (inr (c.circle q)) =
      Sum.elim (Sum.elim inr fun p => inl (inl ⟨p.1, inr p.2⟩))
        (fun L => A.pieceSpot c.pieces L.point) q := by
  simp [spot, ArcCode.fillSpot, freeEquiv]

end

section Reindexed

variable {d d₁ : ℕ} {k : Fin d → ℕ} {l : ℕ} {π : Fin d₁ ≃ Fin d}
  {A₁ : ArcCode (fun i => k (π i)) l} {A : ArcCode k l} (h : ArcCode.Reindexing π A₁ A)
  {T : ∀ j, VirtualTangleDiagram (k j)} {D : VirtualTangleDiagram l}

/-- The closed curves of the filling with the holes relisted, in the first listing. -/
def reindexCircle (T : ∀ j, VirtualTangleDiagram (k j)) :
    A₁.FillFree (fun i => (T (π i)).toUnorientedVirtualTangleDiagram) ⊕
        A₁.EdgeLoop (fun i => (T (π i)).toUnorientedVirtualTangleDiagram) ≃
      A.FillFree (fun j => (T j).toUnorientedVirtualTangleDiagram) ⊕
        A.EdgeLoop (fun j => (T j).toUnorientedVirtualTangleDiagram) :=
  (h.free.sumCongr (Equiv.sigmaCongrLeft (β := fun j => Fin (T j).numFreeCircles) π)).sumCongr
    (h.exists_edgeLoopEquiv T).choose

/-- Cuts with the same crossings and corresponding closed curves differ by the reindexing. -/
lemma isReindexing_of_circle (c₁ : Cut A₁ (fun i => T (π i)) D) (c : Cut A T D)
    (hcr : ∀ i a, c₁.crossing ⟨i, a⟩ = c.crossing ⟨π i, a⟩)
    (hci : ∀ z, c₁.circle z = c.circle (reindexCircle h T z)) : IsReindexing h c₁ c where
  crossing_eq := hcr
  linked f hT B := by
    obtain ⟨z, rfl⟩ := c₁.circle.surjective f
    rw [spot_circle, hci, spot_circle]
    rcases z with (a | ⟨i, g⟩) | L
    · rfl
    · rfl
    · have hsp : h.fillSpot (Q := fun j => (T j).toUnorientedVirtualTangleDiagram.Spot)
          (A₁.pieceSpot c₁.pieces L.point) =
            A.pieceSpot c.pieces (ArcCode.reindexPlace π T l L.point) := by
        generalize L.point = p
        rcases p with ⟨i, x | o⟩ | ⟨i, j⟩ | o <;> rfl
      show A.fillComponent _ _
          (h.fillSpot (Q := fun j => (T j).toUnorientedVirtualTangleDiagram.Spot)
            (A₁.pieceSpot c₁.pieces L.point)) =
        A.fillComponent _ _ (A.pieceSpot c.pieces ((h.exists_edgeLoopEquiv T).choose L).point)
      rw [hsp]
      exact FilledMarking.fillComponent_placeSpot_eq _ _
        (fun j => stateComponent_edge (T j) (hT j) (B j))
        (fun j o => stateComponent_of_rim (hT j) (B j) (.refl _))
        ((h.exists_edgeLoopEquiv T).choose_spec L)

/-- A cut diagram is cut along the relisted arc diagram. -/
theorem exists_isReindexing_of_cut (c : Cut A T D) :
    ∃ c₁ : Cut A₁ (fun i => T (π i)) D, IsReindexing h c₁ c := by
  let ψ := Equiv.sigmaCongrLeft (β := fun j => Fin (T j).numCrossings) π
  have hplace : ∀ a, placeAlong (T := fun i => T (π i)) (ψ.trans c.crossing) a =
      place c (ArcCode.reindexOuter π T l a) := by
    rintro (⟨i, x, s⟩ | o) <;> rfl
  refine ⟨⟨ψ.trans c.crossing, (reindexCircle h T).trans c.circle,
    fun i a => c.isPositive_eq (π i) a, h.isDirected c.isDirected, isRenumbering_of_edge _
        fun a => ?_⟩,
    isReindexing_of_circle h _ _ (fun i a => rfl) fun z => rfl⟩
  rw [hplace, hplace, edge_place, h.pathPartner_reindexOuter]

/-- A diagram cut along the relisted arc diagram is cut along the arc diagram. -/
theorem exists_isReindexing_of_reindexed (c₁ : Cut A₁ (fun i => T (π i)) D) :
    ∃ c : Cut A T D, IsReindexing h c₁ c := by
  let ψ := Equiv.sigmaCongrLeft (β := fun j => Fin (T j).numCrossings) π
  have hplace : ∀ a, placeAlong (ψ.symm.trans c₁.crossing) (ArcCode.reindexOuter π T l a) =
      place c₁ a := by
    rintro (⟨i, x, s⟩ | o)
    · show inl (c₁.crossing (ψ.symm (ψ ⟨i, x⟩)), s) = inl (c₁.crossing ⟨i, x⟩, s)
      rw [Equiv.symm_apply_apply]
    · rfl
  refine ⟨⟨ψ.symm.trans c₁.crossing, (reindexCircle h T).symm.trans c₁.circle, fun j a => ?_,
    h.isDirected_of (s := fun i => (T i).isInward) c₁.isDirected, isRenumbering_of_edge _ fun a =>
        ?_⟩, isReindexing_of_circle h _ _ (fun i a => ?_) fun z => ?_⟩
  · obtain ⟨⟨i, b⟩, hb⟩ := ψ.surjective ⟨j, a⟩
    show D.isPositive (c₁.crossing (ψ.symm ⟨j, a⟩)) = _
    rw [← hb, Equiv.symm_apply_apply, c₁.isPositive_eq]
    exact congrArg (fun p : Σ j, Fin (T j).numCrossings => (T p.1).isPositive p.2) hb
  · obtain ⟨a, rfl⟩ := (ArcCode.reindexOuter π T l).surjective a
    rw [hplace, h.pathPartner_reindexOuter, hplace, edge_place]
  · show _ = c₁.crossing (ψ.symm (ψ ⟨i, a⟩))
    rw [Equiv.symm_apply_apply]
  · show _ = c₁.circle ((reindexCircle h T).symm (reindexCircle h T z))
    rw [Equiv.symm_apply_apply]

end Reindexed

section Refined

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {d' : Fin d → ℕ} {k' : ∀ i, Fin (d' i) → ℕ}
  {A : ArcCode k l} {E : ∀ i, ArcCode (k' i) (k i)}
  {S : ∀ i j, VirtualTangleDiagram (k' i j)} {T : ∀ i, VirtualTangleDiagram (k i)}
  {D : VirtualTangleDiagram l}

/-- A diagram cut along a composite arc diagram is cut along the outer one, with the same
crossings. -/
theorem exists_crossing_eq (cE : ∀ i, Cut (E i) (S i) (T i))
    (cC : Cut (A.comp E) (flatPieces S) D)
    (hA : A.IsDirected (fun i => (T i).isInward) D.isInward) :
    ∃ cA : Cut A T D, ∀ p a, cC.crossing ⟨p, a⟩ =
      cA.crossing ⟨(finSigmaFinEquiv.symm p).1,
        (cE (finSigmaFinEquiv.symm p).1).crossing ⟨(finSigmaFinEquiv.symm p).2, a⟩⟩ := by
  let Q := fun i j => Fin (S i j).numCrossings
  let flat : (Σ p : Fin (∑ i, d' i), Fin (flatPieces S p).numCrossings) ≃ Σ i, Σ j, Q i j :=
    (Equiv.sigmaCongrLeft (β := fun q : Σ i, Fin (d' i) => Q q.1 q.2)
      finSigmaFinEquiv.symm).trans (Equiv.sigmaAssoc Q)
  let e : (Σ i, Fin (T i).numCrossings) ≃ Fin D.numCrossings :=
    (Equiv.sigmaCongrRight fun i => (cE i).crossing.symm).trans (flat.symm.trans cC.crossing)
  have he : ∀ p a, cC.crossing ⟨p, a⟩ = e ⟨(finSigmaFinEquiv.symm p).1,
      (cE (finSigmaFinEquiv.symm p).1).crossing ⟨(finSigmaFinEquiv.symm p).2, a⟩⟩ := by
    intro p a
    show _ = cC.crossing (flat.symm ⟨_, (cE _).crossing.symm _⟩)
    rw [Equiv.symm_apply_apply]
    exact congrArg cC.crossing (flat.symm_apply_apply ⟨p, a⟩).symm
  -- the pieces are filled by their cuts
  let g : ∀ i, (Σ j, Fin (S i j).numCrossings × Fin 4) ≃ Fin (T i).numCrossings × Fin 4 :=
    fun i => (Equiv.sigmaProdDistrib _ _).symm.trans ((cE i).crossing.prodCongr (Equiv.refl _))
  let B := fun i j => Fin (S i j).numCrossings × Fin 4
  let eS := fun i j => (S i j).edge
  have hee : ∀ i j (x : B i j ⊕ _), eS i j (eS i j x) = x := fun i j => (S i j).edge_edge
  have hne : ∀ i j (x : B i j ⊕ _), eS i j x ≠ x := fun i j => (S i j).edge_ne
  have hg : ∀ i x, (T i).edge ((g i).sumCongr (Equiv.refl _) x) =
      (g i).sumCongr (Equiv.refl _) (innerPaths E (e := eS) hee hne i x) :=
    fun i x => edge_place (cE i) x
  have hplace : ∀ a : OuterPlace (flatPieces S) l,
      placeAlong e (remainingMap g l (compEnd (B := B) a)) = place cC a := by
    rintro (⟨p, x, s⟩ | o)
    · exact congrArg (fun z => (inl (z, s) : (Fin D.numCrossings × Fin 4) ⊕ Fin l)) (he p x).symm
    · rfl
  have hpos : ∀ i a, D.isPositive (e ⟨i, a⟩) = (T i).isPositive a := by
    intro i a
    obtain ⟨⟨j, b⟩, rfl⟩ := (cE i).crossing.surjective a
    obtain ⟨p, hp⟩ := finSigmaFinEquiv.symm.surjective (⟨i, j⟩ : Σ i, Fin (d' i))
    obtain ⟨rfl, hj⟩ := Sigma.mk.inj_iff.1 hp
    obtain rfl := eq_of_heq hj
    exact (congrArg D.isPositive (he p b).symm).trans
      ((cC.isPositive_eq p b).trans ((cE _).isPositive_eq _ b).symm)
  have hren : ∀ a, D.edge (placeAlong e a) = placeAlong e
      (A.pathPartner (fun i => (T i).edge_edge) (fun i => (T i).edge_ne) a) := by
    intro a
    obtain ⟨a, rfl⟩ := (remainingMap g l).surjective a
    obtain ⟨a, rfl⟩ := (compEnd_bijective (B := B)).2 a
    rw [hplace, edge_place, ← hplace,
      A.pathPartner_remainingMap g (fun i => (E i).pathPartner_pathPartner (hee i) (hne i))
        (fun i => (T i).edge_edge) hg (fun i => (E i).pathPartner_ne (hee i) (hne i))
        (fun i => (T i).edge_ne)]
    exact congrArg (fun b => placeAlong e (remainingMap g l b))
      (A.pathPartner_comp E (e := eS) hee hne a)
  let P := fun i j => (S i j).toUnorientedVirtualTangleDiagram
  have hiso : ∀ i, ((E i).fill (P i)).IsIso (T i).toUnorientedVirtualTangleDiagram := fun i => by
    refine isIso_iff.2 ⟨(Fin.equiv_iff_eq.1 ⟨(cE i).freeEquiv⟩), (cE i).renumber, fun _ => false,
      fun x => ?_⟩
    have hp : ∀ y, placeEquiv (D := (E i).fill (P i))
        (D' := (T i).toUnorientedVirtualTangleDiagram) (cE i).renumber (fun _ => false) y =
          renumberPlace (D := (E i).fill (P i))
            (D' := (T i).toUnorientedVirtualTangleDiagram) (cE i).renumber y := by
      rintro (⟨c, s⟩ | o)
      · exact congrArg (fun z => inl ((cE i).renumber c, z)) (add_zero s)
      · rfl
    rw [hp, hp]
    exact (cE i).isRenumbering x
  have hfree : (A.fill fun i => (T i).toUnorientedVirtualTangleDiagram).numFreeCircles =
      D.numFreeCircles :=
    (isIso_iff.1 (A.fill_isIso hiso)).1.symm.trans
      ((A.fill_comp_edge E P).1.symm.trans (Fin.equiv_iff_eq.1 ⟨cC.freeEquiv⟩))
  exact ⟨⟨e, (A.fillFreeEquiv _).symm.trans (finCongr hfree), hpos, hA,
      isRenumbering_of_edge e hren⟩,
    he⟩

end Refined

section LinkDiagrams

variable {d : ℕ} {k : Fin d → ℕ} {d' : Fin d → ℕ} {k' : ∀ i, Fin (d' i) → ℕ}
  {A : ArcCode k 0} {E : ∀ i, ArcCode (k' i) (k i)}
  {S : ∀ i j, VirtualTangleDiagram (k' i j)} {T : ∀ i, VirtualTangleDiagram (k i)}
  {D : LinkDiagram}

/-- A link diagram cut along a composite arc diagram is cut along the outer one, so that the cut
along the composite refines the two levels. -/
theorem exists_isRefinement (cE : ∀ i, Cut (E i) (S i) (T i))
    (cC : Cut (A.comp E) (flatPieces S) (VirtualTangleDiagram.ofLinkDiagram D))
    (hA : A.IsDirected (fun i => (T i).isInward) (VirtualTangleDiagram.ofLinkDiagram D).isInward)
    (hE : ∀ i, (E i).IsDirected (fun j => (S i j).isInward) (T i).isInward)
    (hC : (A.comp E).IsDirected (fun p => (flatPieces S p).isInward)
      (VirtualTangleDiagram.ofLinkDiagram D).isInward)
    (hS : ∀ i j, (S i j).IsPlanar) (hT : ∀ i, (T i).IsPlanar)
    (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar) :
    ∃ cA : Cut A T (VirtualTangleDiagram.ofLinkDiagram D), IsRefinement cA cE cC := by
  obtain ⟨cA, hcr⟩ := exists_crossing_eq cE cC hA
  let ρ : ∀ i j, Marking (S i j) := fun i j => Marking.minimal (S i j)
  let Fi : ∀ i, FilledMarking (cE i) (hE i) (ρ i) := fun i =>
    (nonempty_filledMarking _ _ _ fun _ _ => Nat.one_pos).some
  let F : FilledMarking cA hA fun i => (Fi i).marking :=
    (nonempty_filledMarking _ _ _ fun i => (Fi i).circleMarks_pos).some
  let G : FilledMarking cC hC (Nested.flatMarkings ρ) :=
    (nonempty_filledMarking _ _ _ fun _ _ => Nat.one_pos).some
  let B₀ : ∀ i j, Finset (Fin (S i j).numCrossings) := fun _ _ => ∅
  have hspot : ∀ x, A.nestSpot E (cC.spot (inl x)) = cA.refinedSpot cE (inl x) := by
    rintro (⟨z, r⟩ | o)
    · obtain ⟨⟨p, a⟩, rfl⟩ := cC.crossing.surjective z
      rw [cC.spot_crossing, refinedSpot, hcr, cA.spot_crossing]
      simp [ArcCode.nestSpot, Sigma.map, (cE _).spot_crossing]
    · exact o.elim0
  -- the circles of the state without `1`-smoothings tell the free circles apart
  have hcirc : ∀ y f, Nested.stateInner (A := A) (E := E) hS B₀ (cA.refinedSpot cE y) =
      Nested.stateInner (A := A) (E := E) hS B₀ (cA.refinedSpot cE (inr f)) →
      stateComponent hD (cA.state fun i => (cE i).state (B₀ i)) y =
        stateComponent hD (cA.state fun i => (cE i).state (B₀ i)) (inr f) := fun y f e =>
    (stateComponent_levelsCircleEquiv cA cE hS hT hD B₀ y).symm.trans
      ((congrArg _ e).trans (stateComponent_levelsCircleEquiv cA cE hS hT hD B₀ _))
  have hex : ∀ f, ∃ g, ∀ (hS' : ∀ i j, (S i j).IsPlanar) B,
      Nested.stateInner (A := A) (E := E) hS' B (A.nestSpot E (cC.spot (inr g))) =
        Nested.stateInner (A := A) (E := E) hS' B (cA.refinedSpot cE (inr f)) := by
    intro f
    have key : ∀ (hS' : ∀ i j, (S i j).IsPlanar) B, _ := fun hS' B =>
      Nested.innerComponent_retract Fi F G hS' B (.inr ⟨f, ⟨0, F.circleMarks_pos f⟩⟩)
    generalize Nested.retract Fi F G _ = m at key
    rcases m with ⟨⟨p, hp⟩, q⟩ | ⟨g, q⟩
    · have h₀ := hcirc (inl p) f ((congrArg _ (hspot p).symm).trans (key hS B₀))
      rw [stateComponent_of_circle hD _ (fun o => o.elim0)] at h₀
      exact absurd (circleComponent_injective h₀) Sum.inl_ne_inr
    · exact ⟨g, key⟩
  choose g hg using hex
  have hinj : Function.Injective g := fun f f' e => by
    have h₀ := hcirc (inr f) f' ((hg f hS B₀).symm.trans
      ((congrArg _ (by rw [e])).trans (hg f' hS B₀)))
    exact Sum.inr_injective (circleComponent_injective h₀)
  let σ : Fin D.numFreeCircles ≃ Fin D.numFreeCircles :=
    Equiv.ofBijective g (Finite.injective_iff_bijective.1 hinj)
  let cA' : Cut A T (VirtualTangleDiagram.ofLinkDiagram D) :=
    ⟨cA.crossing, cA.circle.trans σ, cA.isPositive_eq, cA.isDirected, cA.isRenumbering⟩
  refine ⟨cA', hcr, fun f hS' B => ?_⟩
  obtain ⟨f, rfl⟩ := σ.surjective f
  have hsame : cA'.refinedSpot cE (inr (σ f)) = cA.refinedSpot cE (inr f) := by
    obtain ⟨z, rfl⟩ := cA.circle.surjective f
    show Sum.map _ id (cA'.spot (inr (cA'.circle z))) = Sum.map _ id (cA.spot (inr (cA.circle z)))
    rw [spot_circle, spot_circle]
  rw [hsame]
  exact hg f hS' B

end LinkDiagrams

end BarNatan.Cut

end Canon

end
