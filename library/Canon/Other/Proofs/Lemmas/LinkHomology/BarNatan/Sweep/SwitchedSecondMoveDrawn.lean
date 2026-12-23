import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.SwitchedSecondMove
import Canon.Other.Proofs.LinkHomology.Khovanov.Movie

/-!
# Switched second moves in drawings

If a second move is made over a set of the plane, the switched move is made there between the
switched drawings, on links with the same shadows and the order of the heights reversed at the
switched crossings.

## Main results

* `LinkHomology.Twin.crossingPoint_exchanged`, `LinkHomology.Twin.edgeInside_exchanged`: the
  switched drawing renumbered has crossings and edges in their places;
* `LinkHomology.ReidemeisterTwoData.isDrawnOver_switched`.
-/

noncomputable section

namespace Canon.LinkHomology

namespace Twin

open Sum (inl inr)

variable {D : LinkDiagram} {T : Finset (Fin D.numCrossings)} {odd : Fin D.numCrossings → Bool}
  {L N : Link} {V : D.Drawing L} (S : V.Switching T N)

/-- Renumbered back, a point of an exchanged twin is the switched point. -/
theorem point_exchanged (a b : Fin D.numCrossings) (p : MarkedPoint D.toUnorientedDiagram) :
    ((D.switchSet T).renumberRelabellingBack (m := D.numCrossings) (Equiv.swap a b)).point
        ((exchanged D T odd a b).point p) = D.switchPoint T p := by
  refine (congrArg (LinkDiagram.Relabelling.point _) (congrFun (slotMatch_point _) _)).trans ?_
  rcases p with x | k
  · exact congrArg inl (Prod.ext ((Equiv.swap a b).symm_apply_apply x.1) rfl)
  · rfl

/-- The drawn exchanged twin has each crossing at its place. -/
theorem crossingPoint_exchanged (a b c : Fin D.numCrossings) :
    (S.drawing.renumber (m := D.numCrossings) (Equiv.swap a b)).crossingPoint
      ((exchanged D T odd a b).crossing c) = V.crossingPoint c :=
  (congrArg S.drawing.crossingPoint ((Equiv.swap a b).symm_apply_apply c)).trans
    (S.crossingPoint_drawing c)

/-- The drawn exchanged twin has each edge in its place. -/
theorem edgeInside_exchanged {a b : Fin D.numCrossings} {x : Fin D.numCrossings × Fin 4}
    {y : Fin ((D.switchSet T).renumber (m := D.numCrossings) (Equiv.swap a b)).numCrossings ×
      Fin 4}
    (h : (exchanged D T odd a b).point (inl x) = inl y) (U : Set (ℝ × ℝ)) :
    (S.drawing.renumber (m := D.numCrossings) (Equiv.swap a b)).EdgeInside y U ↔
      V.EdgeInside x U := by
  have e := point_exchanged (odd := odd) (T := T) a b (inl x)
  rw [h] at e
  refine ((S.drawing.edgeInside_pullback _ _ U).trans
    (Iff.of_eq (congrArg (S.drawing.EdgeInside · U) ?_))).trans (S.edgeInside_drawing x U)
  exact Sum.inl.inj e

end Twin

namespace ReidemeisterTwoData

open LinkDiagram

variable {D E : LinkDiagram} (M : ReidemeisterTwoData D E) {T : Finset (Fin D.numCrossings)}
  {L L' N N' : Link} {V : D.Drawing L} {V' : E.Drawing L'}
  (S' : V'.Switching (M.switchedArc T) N')

/-- The sides of the switched bigon are those of the bigon, seen from the other ends. -/
theorem switchedSlot_side :
    M.switchedSlot T (E.edge (M.crossingA, M.s + 3)) =
        ((M.switched (T := T)).crossingA, (M.switched (T := T)).s) ∧
      M.switchedSlot T (E.edge (M.crossingA, M.s)) =
        ((M.switched (T := T)).crossingA, (M.switched (T := T)).s + 3) := by
  obtain ⟨-, h₁, h₂, -⟩ := M.isBigon
  rw [show E.edge (M.crossingA, M.s) = (M.crossingB, M.t) from h₁,
    show E.edge (M.crossingA, M.s + 3) = (M.crossingB, M.t + 1) from h₂,
    M.switchedSlot_crossingB, M.switchedSlot_crossingB]
  exact ⟨Prod.ext rfl ((by decide : ∀ t k : Fin 4, t + 1 - k = t - k + 1) _ _),
    Prod.ext rfl ((by decide : ∀ t k : Fin 4, t - k = t - k + 1 + 3) _ _)⟩

/-- **The switched second move is made where the move is.** -/
theorem isDrawnOver_switched {O : Set (ℝ × ℝ)}
    (h : (ReidemeisterMove.two M).IsDrawnOver V V' O) (S : V.Switching T N)
    (himage : N.image \ cylinderOver O = N'.image \ cylinderOver O)
    (hpoint : ∀ (p : Fin L.numComponents × ℝ) (q : Fin L'.numComponents × ℝ),
      L.shadow p.1 p.2 ∉ O → L.curve p.1 p.2 = L'.curve q.1 q.2 →
        N.curve (S.component p.1) p.2 = N'.curve (S'.component q.1) q.2) :
    (ReidemeisterMove.two (M.switched (T := T))).IsDrawnOver S.drawing
      (S'.drawing.renumber M.newSwap) O := by
  obtain ⟨hagree, -, hnew, hold', hnew'⟩ := h
  obtain ⟨hcross, -, hs', hcircle, himage'⟩ :=
    S.agreesOutside_drawing S' hagree himage hpoint
  obtain ⟨hA, hB⟩ := M.switchedSlot_side (T := T)
  have point : ∀ y, (S'.drawing.renumber M.newSwap).crossingPoint (M.switchedSlot T y).1 =
      V'.crossingPoint y.1 := fun y =>
    Twin.crossingPoint_exchanged (odd := fun _ => false) S' M.crossingA M.crossingB y.1
  have edge : ∀ y U, (S'.drawing.renumber M.newSwap).EdgeInside (M.switchedSlot T y) U ↔
      V'.EdgeInside y U := fun y U =>
    Twin.edgeInside_exchanged (odd := fun _ => false) S' (M.point_exchanged_eq _ (.inl y)) U
  refine ⟨⟨fun (c : Fin D.numCrossings) hc => ?_, fun c hc => absurd hc (Finset.notMem_empty c),
    fun (x : Fin E.numCrossings) hx => ?_, fun (k : Fin D.numFreeCircles) => ?_, himage'⟩,
    fun x hx => absurd hx List.not_mem_nil, fun (x : Fin E.numCrossings × Fin 4) hx => ?_,
    fun (x : Fin D.numCrossings × Fin 4) hx₁ hx₂ => ?_,
    fun (x : Fin E.numCrossings × Fin 4) hx₁ hx₂ => ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := hcross c hc
    exact ⟨h₁, h₂, (congrArg S'.drawing.crossingPoint
      (M.newSwap.symm_apply_eq.2 (M.newSwap_old c).symm)).trans h₃⟩
  · refine hs' (M.newSwap.symm x) ?_
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton.2 (Equiv.swap_apply_left _ _))
    · obtain rfl := Finset.mem_singleton.1 hx
      exact Finset.mem_insert.2 (Or.inl (Equiv.swap_apply_right _ _))
  · obtain ⟨p, q, hp, hq, hout, heq⟩ := hcircle k
    exact ⟨p, q, hp, (S'.drawing.liesOn_pullback _ _ q).2
      (((congrArg (LinkDiagram.Relabelling.point _) (M.point_exchanged_eq (fun _ => false)
        (M.freeCircle k))).symm.trans (Twin.point_exchanged _ _ _)).symm ▸ hq), hout, heq⟩
  · have key : ∀ y ∈ (ReidemeisterMove.two M).newSides,
        (S'.drawing.renumber M.newSwap).EdgeInside (M.switchedSlot T (E.edge y)) O := fun y hy =>
      (edge _ O).2 ((V'.edgeInside_edge y O).2 (hnew y hy))
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hA ▸ key _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · obtain rfl := List.mem_singleton.1 hx
      exact hB ▸ key _ List.mem_cons_self
  · obtain ⟨y, rfl⟩ := (D.rotateSlots (D.switchTurn T)).symm.surjective x
    exact absurd (hold' y (by rwa [← S.crossingPoint_drawing])
      ((S.edgeInside_drawing y _).1 hx₂)) (by simp [ReidemeisterMove.oldSides])
  · obtain ⟨y, rfl⟩ := (M.switchedSlot T).surjective x
    have h₁ : V'.crossingPoint y.1 ∈ O := (point y) ▸ hx₁
    have h₂ : V'.EdgeInside y (closure O) := (edge y _).1 hx₂
    have side : ∀ z, z ∈ (ReidemeisterMove.two M).newSides →
        M.switchedSlot T (E.edge z) ∈ (ReidemeisterMove.two (M.switched (T := T))).newSides := by
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hB ▸ List.mem_cons_of_mem _ List.mem_cons_self
      · obtain rfl := List.mem_singleton.1 hz
        exact hA ▸ List.mem_cons_self
    refine (hnew' y h₁ h₂).symm.imp (fun hy => ?_) fun hy => ?_
    · exact E.edge_edge y ▸ side _ hy
    · exact (M.edge_switchedSlot y).symm ▸ side _ hy

end ReidemeisterTwoData

end Canon.LinkHomology

end
