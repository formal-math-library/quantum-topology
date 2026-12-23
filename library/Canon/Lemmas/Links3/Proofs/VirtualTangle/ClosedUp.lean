import Canon.Lemmas.BarNatan.TangleAct
import Canon.Lemmas.Links3.Proofs.Virtual.VirtualCode
import Canon.Lemmas.Links3.Proofs.VirtualTangle.Diagram
import Canon.Lemmas.Links3.VirtualTangle.Wire
import Canon.Other.Proofs.Lemmas.Knot.Tangle.CloseUp
import Canon.Published3.VirtualTangle.CloseUp

/-!
# Closing up the codes of virtual tangle diagrams

`Canon.UnorientedVirtualTangleDiagram.closeUp` closes the code of a tangle diagram along a pairing
of its ends, and gives every end a kink first, so that no closed curve is left without crossings.
The official closure `Published3.VirtualTangleDiagram.closeUp` only adds the arcs outside.

## Main results

* `Published3.Links.VirtualTangleCode.isErasure_kinkEnds`: the diagram with a kink at every end is
  the diagram when the kinks are taken out.
* `Published3.Links.VirtualTangleCode.isIso_closeUp_kinkEnds`: the closed code is the code of the
  official closure of the diagram with a kink at every end.
-/

namespace Published3.Links.VirtualTangleCode

open BarNatan VirtualTangleDiagram

variable {b : ℕ}

section Kinks

variable (D : Canon.UnorientedVirtualTangleDiagram b)

/-- The edges of the code with a kink at every end: the end `i` runs through a new crossing, whose
slots `0` and `1` are joined, and comes out at its slot `3`. -/
def kinkEdge : (Fin (D.numCrossings + b) × Fin 4) ⊕ Fin b →
    (Fin (D.numCrossings + b) × Fin 4) ⊕ Fin b :=
  Sum.elim
    (fun x => Fin.addCases (fun c => .inl (D.closePlace (D.edge (.inl (c, x.2)))))
      (fun i => ![.inl (Fin.natAdd _ i, 1), .inl (Fin.natAdd _ i, 0),
        .inl (D.closePlace (D.edge (.inr i))), .inr i] x.2) x.1)
    fun i => .inl (Fin.natAdd _ i, 3)

/-- The edges of the diagram stay, those to its ends leading to the new crossings. -/
theorem kinkEdge_closePlace (x : (Fin D.numCrossings × Fin 4) ⊕ Fin b) :
    kinkEdge D (.inl (D.closePlace x)) = .inl (D.closePlace (D.edge x)) := by
  rcases x with ⟨c, s⟩ | i <;> simp [kinkEdge, Canon.UnorientedVirtualTangleDiagram.closePlace]

/-- The slots `0` and `1` of a new crossing are joined. -/
theorem kinkEdge_zero (i : Fin b) :
    kinkEdge D (.inl (Fin.natAdd _ i, 0)) = .inl (Fin.natAdd _ i, 1) := by simp [kinkEdge]

/-- The slots `1` and `0` of a new crossing are joined. -/
theorem kinkEdge_one (i : Fin b) :
    kinkEdge D (.inl (Fin.natAdd _ i, 1)) = .inl (Fin.natAdd _ i, 0) := by simp [kinkEdge]

/-- The slot `3` of a new crossing is joined to the end. -/
theorem kinkEdge_three (i : Fin b) :
    kinkEdge D (.inl (Fin.natAdd _ i, 3)) = .inr i := by simp [kinkEdge]

/-- Every edge leads back to where it comes from. -/
theorem kinkEdge_kinkEdge (x : (Fin (D.numCrossings + b) × Fin 4) ⊕ Fin b) :
    kinkEdge D (kinkEdge D x) = x := by
  rcases x with x | i
  · rcases D.exists_closePlace_or x with ⟨y, rfl⟩ | ⟨i, rfl | rfl | rfl⟩
    · rw [kinkEdge_closePlace, kinkEdge_closePlace, D.edge_edge]
    · rw [kinkEdge_zero, kinkEdge_one]
    · rw [kinkEdge_one, kinkEdge_zero]
    · rw [kinkEdge_three]; rfl
  · exact kinkEdge_three D i

/-- No edge joins a place to itself. -/
theorem kinkEdge_ne (x : (Fin (D.numCrossings + b) × Fin 4) ⊕ Fin b) : kinkEdge D x ≠ x := by
  rcases x with x | i
  · rcases D.exists_closePlace_or x with ⟨y, rfl⟩ | ⟨i, rfl | rfl | rfl⟩
    · rw [kinkEdge_closePlace]
      exact fun h => D.edge_ne y (D.closePlace_injective (Sum.inl_injective h))
    · simp [kinkEdge_zero]
    · simp [kinkEdge_one]
    · simp [kinkEdge_three]
  · exact Sum.inl_ne_inr

/-- The code of a tangle diagram with a kink added at every end. -/
@[reducible]
def kinkEnds : Canon.UnorientedVirtualTangleDiagram b where
  numCrossings := D.numCrossings + b
  numFreeCircles := D.numFreeCircles
  edge := Function.Involutive.toPerm _ (kinkEdge_kinkEdge D)
  edge_edge := kinkEdge_kinkEdge D
  edge_ne := kinkEdge_ne D

/-- The new crossings are kinks. -/
theorem isKink_kinkEnds (i : Fin b) : (kinkEnds D).IsKink (Fin.natAdd _ i) 0 :=
  kinkEdge_zero D i

/-- Running straight through a new crossing, one passes all its slots from the end on. -/
theorem kinkEnds_rel (i : Fin b)
    {g : (Fin (D.numCrossings + b) × Fin 4) ⊕ Fin b → (Fin (D.numCrossings + b) × Fin 4) ⊕ Fin b}
    (hg : ∀ s, g (.inl (Fin.natAdd _ i, s)) = .inl (Fin.natAdd _ i, s + 2)) (s : Fin 4) :
    Canon.generatedSetoid (kinkEnds D).edge g (.inr i) (.inl (Fin.natAdd _ i, s)) := by
  have h3 : Canon.generatedSetoid (kinkEnds D).edge g (.inr i) (.inl (Fin.natAdd _ i, 3)) :=
    .rel _ _ (.inl rfl)
  have h1 : Canon.generatedSetoid (kinkEnds D).edge g (.inr i) (.inl (Fin.natAdd _ i, 1)) :=
    .trans _ _ _ h3 (.rel _ _ (.inr (hg 3)))
  have h0 : Canon.generatedSetoid (kinkEnds D).edge g (.inr i) (.inl (Fin.natAdd _ i, 0)) :=
    .trans _ _ _ h1 (.rel _ _ (.inl (kinkEdge_one D i)))
  have h2 : Canon.generatedSetoid (kinkEnds D).edge g (.inr i) (.inl (Fin.natAdd _ i, 2)) :=
    .trans _ _ _ h0 (.rel _ _ (.inr (hg 0)))
  have hs : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by revert s; decide
  rcases hs with rfl | rfl | rfl | rfl
  exacts [h0, h1, h2, h3]

/-- A place of the diagram and the place that it becomes when the kinks are added lie on one
strand. -/
theorem kinkEnds_rel_closePlace
    {g : (Fin (D.numCrossings + b) × Fin 4) ⊕ Fin b → (Fin (D.numCrossings + b) × Fin 4) ⊕ Fin b}
    (hg : ∀ i s, g (.inl (Fin.natAdd _ i, s)) = .inl (Fin.natAdd _ i, s + 2))
    (x : (Fin D.numCrossings × Fin 4) ⊕ Fin b) :
    Canon.generatedSetoid (kinkEnds D).edge g (Sum.map (Prod.map (Fin.castAdd b) id) id x)
      (.inl (D.closePlace x)) := by
  rcases x with y | i
  exacts [.refl _, kinkEnds_rel D i (hg i) 2]

/-- A tangle diagram has as many components as the diagram with a kink at every end. -/
theorem numComponents_kinkEnds : (kinkEnds D).numComponents = D.numComponents := by
  let F : (Fin (D.numCrossings + b) × Fin 4) ⊕ Fin b → (Fin D.numCrossings × Fin 4) ⊕ Fin b :=
    Sum.elim (fun x => Fin.addCases (fun c => .inl (c, x.2)) .inr x.1) .inr
  have hF (x) : F (.inl (D.closePlace x)) = x := by
    rcases x with y | i <;> simp [F, Canon.UnorientedVirtualTangleDiagram.closePlace]
  have hF' (i : Fin b) (s : Fin 4) : F (.inl (Fin.natAdd _ i, s)) = .inr i := by simp [F]
  refine congrArg (· + D.numFreeCircles) ?_
  rw [Canon.numClassesUnder_eq_card_quotient (kinkEnds D).edge.injective
      (kinkEnds D).isPartner_opposite.involutive.injective,
    Canon.numClassesUnder_eq_card_quotient D.edge.injective
      D.isPartner_opposite.involutive.injective]
  have hrel (x) : F ((kinkEnds D).edge x) = D.edge (F x) ∨ F ((kinkEnds D).edge x) = F x := by
    rcases x with x | i
    · rcases D.exists_closePlace_or x with ⟨y, rfl⟩ | ⟨i, rfl | rfl | rfl⟩
      · exact .inl ((congrArg F (kinkEdge_closePlace D y)).trans
          ((hF _).trans (congrArg D.edge (hF y).symm)))
      · exact .inr ((congrArg F (kinkEdge_zero D i)).trans ((hF' i 1).trans (hF' i 0).symm))
      · exact .inr ((congrArg F (kinkEdge_one D i)).trans ((hF' i 0).trans (hF' i 1).symm))
      · exact .inr ((congrArg F (kinkEdge_three D i)).trans (hF' i 3).symm)
    · exact .inr (hF' i 3)
  have hopp (x) : F ((kinkEnds D).opposite x) = D.opposite (F x) := by
    rcases x with ⟨c, s⟩ | i
    · induction c using Fin.addCases with
      | left c => simp [F, Canon.UnorientedVirtualTangleDiagram.opposite]
      | right i => simp [F, Canon.UnorientedVirtualTangleDiagram.opposite]
    · rfl
  let G : (Fin D.numCrossings × Fin 4) ⊕ Fin b → (Fin (D.numCrossings + b) × Fin 4) ⊕ Fin b :=
    fun x => .inl (D.closePlace x)
  have hG (i : Fin b) (s : Fin 4) : Canon.generatedSetoid (kinkEnds D).edge (kinkEnds D).opposite
      (.inr i) (.inl (Fin.natAdd _ i, s)) := kinkEnds_rel D i (fun _ => rfl) s
  refine Nat.card_congr ⟨Quotient.map F fun x y h => ?_, Quotient.map G fun x y h => ?_, ?_, ?_⟩
  · refine Canon.generatedSetoid_map F (fun x => ?_) (fun x => .rel _ _ (.inr (hopp x).symm)) h
    rcases hrel x with hx | hx
    exacts [.rel _ _ (.inl hx.symm), hx ▸ .refl _]
  · refine Canon.generatedSetoid_map G (fun x => .rel _ _ (.inl (kinkEdge_closePlace D x)))
      (fun x => ?_) h
    rcases x with x | i
    exacts [.rel _ _ (.inr rfl), .refl _]
  · intro q
    induction q using Quotient.inductionOn with | _ x => ?_
    refine Quotient.sound ?_
    rcases x with x | i
    · rcases D.exists_closePlace_or x with ⟨y, rfl⟩ | ⟨i, rfl | rfl | rfl⟩
      · exact congrArg G (hF y) ▸ .refl _
      all_goals exact congrArg G (hF' i _) ▸ .trans _ _ _ (.symm _ _ (hG i 2)) (hG i _)
    · exact .symm _ _ (hG i 2)
  · intro q
    induction q using Quotient.inductionOn with | _ x => exact congrArg _ (hF x)

/-- **The kinks can be taken out**: when the new crossings are erased, with the strands running
straight through them, the diagram comes back. -/
theorem isErasure_kinkEnds : (kinkEnds D).IsErasure
    (Finset.univ.map (Fin.natAddEmb D.numCrossings)) D (Fin.castAdd b) := by
  refine ⟨Fin.castAdd_injective _ _, fun c => ?_, fun x => ?_, (numComponents_kinkEnds D).symm⟩
  · induction c using Fin.addCases with
    | left c =>
      refine iff_of_true ⟨c, rfl⟩ fun hm => ?_
      obtain ⟨i, -, hi⟩ := Finset.mem_map.1 hm
      exact (Nat.lt_of_lt_of_le c.2 (Nat.le_add_right _ i)).ne' (congrArg Fin.val hi)
    | right i =>
      refine iff_of_false ?_ (not_not.2 (Finset.mem_map_of_mem _ (Finset.mem_univ i)))
      rintro ⟨c, hc⟩
      exact (Nat.lt_of_lt_of_le c.2 (Nat.le_add_right _ i)).ne (congrArg Fin.val hc)
  · refine (Canon.mem_closureUnder_iff (kinkEnds D).edge.injective
      ((kinkEnds D).passThrough_involutive _).injective).2 ?_
    have h := kinkEnds_rel_closePlace D (g := (kinkEnds D).passThrough
      (Finset.univ.map (Fin.natAddEmb D.numCrossings))) fun i s =>
        if_pos (Finset.mem_map_of_mem _ (Finset.mem_univ i))
    exact .trans _ _ _ (h x) (.trans _ _ _ (.rel _ _ (.inl (kinkEdge_closePlace D x)))
      (.symm _ _ (h _)))

end Kinks

section Closure

variable {p : Fin b → Fin b} (hp : ∀ q, p (p q) = q) (hp' : ∀ q, p q ≠ q)
  {E : VirtualTangleDiagram b}

/-- The places where the arcs of a diagram and the arcs outside end, before they are joined. -/
abbrev ClosurePlace (E : VirtualTangleDiagram b) : Type :=
  ArcDiagram.SubstEnd (Fin 1) (fun _ => b) 0 (fun _ => Fin E.numCrossings) fun _ _ => 4

/-- An arc of a diagram between two crossings is an arc of its closure. -/
theorem pair_subst_outerArcs {y z : Σ _ : Fin E.numCrossings, Fin 4}
    (h : E.arcs.pair (.inr y) = .inr z) (i : Fin 1) :
    ((outerArcs p hp hp').subst fun _ => E.arcs).pair (.inr ⟨⟨i, y.1⟩, y.2⟩) =
      .inr ⟨⟨i, z.1⟩, z.2⟩ := by
  have key := through_eq_of_iterate (ArcDiagram.substArc_involutive (outerArcs p hp hp')
    fun _ => E.arcs) ArcDiagram.substSeam_involutive (z := .inr ⟨i, .inr y⟩) rfl 0
    (y := .inr ⟨i, .inr z⟩) (congrArg (fun w => (Sum.inr ⟨i, w⟩ : ClosurePlace E)) h) rfl
  exact congrArg (ArcDiagram.substProj _) key

/-- Two arcs of a diagram that lead to ends joined outside become one arc of its closure. -/
theorem pair_subst_outerArcs_of_inl {y z : Σ _ : Fin E.numCrossings, Fin 4} {q : Fin b}
    (h : E.arcs.pair (.inr y) = .inl q) (h' : E.arcs.pair (.inl (p q)) = .inr z) (i : Fin 1) :
    ((outerArcs p hp hp').subst fun _ => E.arcs).pair (.inr ⟨⟨i, y.1⟩, y.2⟩) =
      .inr ⟨⟨i, z.1⟩, z.2⟩ := by
  have ha : ArcDiagram.substArc (outerArcs p hp hp') (fun _ => E.arcs) (.inr ⟨i, .inr y⟩) =
    .inr ⟨i, .inl q⟩ := congrArg (fun w => (Sum.inr ⟨i, w⟩ : ClosurePlace E)) h
  have ha' : ArcDiagram.substArc (outerArcs p hp hp') (fun _ => E.arcs) (.inr ⟨i, .inl (p q)⟩) =
    .inr ⟨i, .inr z⟩ := congrArg (fun w => (Sum.inr ⟨i, w⟩ : ClosurePlace E)) h'
  have key := through_eq_of_iterate (ArcDiagram.substArc_involutive (outerArcs p hp hp')
    fun _ => E.arcs) ArcDiagram.substSeam_involutive (z := .inr ⟨i, .inr y⟩) rfl 2
    (y := .inr ⟨i, .inr z⟩) (by rw [ha]; exact ha') rfl
  exact congrArg (ArcDiagram.substProj _) key

/-- No closed curve arises in the closure of a diagram without arcs that join two ends. -/
theorem loops_subst_outerArcs (hE : ∀ q, ∃ z, E.arcs.pair (.inl q) = .inr z) :
    ((outerArcs p hp hp').subst fun _ => E.arcs).loops = E.arcs.loops := by
  have h : Fintype.card ((outerArcs p hp hp').SubstLoop fun _ => E.arcs) = 0 := by
    refine Fintype.card_eq_zero_iff.2 ((isEmpty_closedCurve_iff _ _).2 ?_)
    have ha (i : Fin 1) (q : Fin b) : ∃ z, ArcDiagram.substArc (outerArcs p hp hp')
        (fun _ => E.arcs) (.inr ⟨i, .inl q⟩) = .inr ⟨i, .inr z⟩ :=
      (hE q).imp fun z hz => congrArg (fun w => (Sum.inr ⟨i, w⟩ : ClosurePlace E)) hz
    rintro ((q | ⟨i, q⟩) | ⟨i, (q | y)⟩)
    · exact q.elim0
    · obtain ⟨z, hz⟩ := ha i q
      exact ⟨1, (congrArg ArcDiagram.substSeam hz).trans hz.symm⟩
    · obtain ⟨z, hz⟩ := ha i (p q)
      exact ⟨2, (congrArg ArcDiagram.substSeam hz).trans hz.symm⟩
    · exact ⟨0, rfl⟩
  change 0 + ∑ _ : Fin 1, E.arcs.loops + _ = _
  rw [h, Fin.sum_univ_one]
  omega

end Closure

variable (D : Canon.UnorientedVirtualTangleDiagram b)

/-- **Closures.** The closed code of a tangle diagram along a pairing `Q` of its ends is the code of
the official closure along `Q` of the diagram that has a kink at every end. -/
theorem isIso_closeUp_kinkEnds (Q : Canon.EndPairing b) :
    ((ofCode (kinkEnds D)).closeUp Q.1 Q.2.1 Q.2.2).IsIso
      (ofCode (VirtualStates.closedTangle (D.closeUp Q))) := by
  let E := ofCode (kinkEnds D)
  let P := (outerArcs Q.1 Q.2.1 Q.2.2).subst fun _ => E.arcs
  have hE (q : Fin b) : E.arcs.pair (.inl q) = .inr ⟨Fin.natAdd D.numCrossings q, 3⟩ := rfl
  -- an edge of the closed code, as an arc of the closure
  have key (x : Fin (D.numCrossings + b) × Fin 4) (i : Fin 1) :
      P.pair (.inr ⟨⟨i, x.1⟩, x.2⟩) =
        .inr ⟨⟨i, (D.closeEdge Q x).1⟩, (D.closeEdge Q x).2⟩ := by
    have hx : E.arcs.pair (.inr ⟨x.1, x.2⟩) = slotEquiv _ b (kinkEdge D (.inl x)) := rfl
    rcases D.exists_closePlace_or x with ⟨y, rfl⟩ | ⟨j, rfl | rfl | rfl⟩
    · rw [D.closeEdge_closePlace]
      rw [kinkEdge_closePlace] at hx
      exact pair_subst_outerArcs _ _ hx i
    · rw [D.closeEdge_zero]
      rw [kinkEdge_zero] at hx
      exact pair_subst_outerArcs _ _ hx i
    · rw [D.closeEdge_one]
      rw [kinkEdge_one] at hx
      exact pair_subst_outerArcs _ _ hx i
    · rw [D.closeEdge_three]
      rw [kinkEdge_three] at hx
      exact pair_subst_outerArcs_of_inl _ _ hx (hE _) i
  let β := Equiv.uniqueSigma fun _ : Fin 1 => Fin (D.numCrossings + b)
  refine isIso_of_arcs_eq_reindex P finSigmaFinEquiv β rfl (ArcDiagram.ext ?_ ?_) fun _ => rfl
  · rintro (q | ⟨c, s⟩)
    · exact q.elim0
    · exact (congrArg (ArcDiagram.reindexEnd (ks := fun _ => 4) β) (key (c, s) 0)).symm
  · exact (loops_subst_outerArcs _ _ fun q => ⟨_, hE q⟩).symm

end Published3.Links.VirtualTangleCode
