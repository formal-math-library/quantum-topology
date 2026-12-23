import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.TriangleInvariance
import Canon.Other.Proofs.Lemmas.LinkHomology.TriangleCircles

/-!
# The triangle of a third move in standard position

The data of a third move make the crossings `a`, `b`, `c`, read anticlockwise if the sliding strand
is over and clockwise if it is under, a triangle whose third corner is the one that the move keeps.
-/

noncomputable section

namespace Canon.LinkHomology.ReidemeisterThreeData

open UnorientedVirtualTangleDiagram Sum
open UnorientedVirtualTangleDiagram.Triangle (Slot)

variable {D D' : LinkDiagram} (M : ReidemeisterThreeData D D')

/-- The crossings that are not corners. -/
abbrev Outer : Type := {x : Fin D.numCrossings // ∀ k, M.corner k ≠ x}

/-- The crossings that are not corners, among those of `D`. -/
abbrev outerEmb : M.Outer ↪ Fin (VirtualTangleDiagram.ofLinkDiagram D).numCrossings :=
  Function.Embedding.subtype _

/-- The crossings that are not corners, among those of `D'`. -/
abbrev outerEmb' : M.Outer ↪ Fin (VirtualTangleDiagram.ofLinkDiagram D').numCrossings :=
  M.outerEmb.trans (finCongr M.numCrossings_eq).toEmbedding

/-- The corners `a`, `b`, `c`. -/
def cornerEmb : Fin 3 ↪ Fin (VirtualTangleDiagram.ofLinkDiagram D).numCrossings :=
  ⟨M.corner, M.corner_injective⟩

/-- The corners of the slid triangle: those in the places of `b`, `a`, `c`. -/
def slidCornerEmb : Fin 3 ↪ Fin (VirtualTangleDiagram.ofLinkDiagram D').numCrossings :=
  M.cornerEmb.trans
    ((Equiv.swap M.crossingA M.crossingB).trans (finCongr M.numCrossings_eq)).toEmbedding

/-- Whether the corners run clockwise. -/
def clockwise : Bool := decide ((M.s : ℕ) % 2 = 0)

/-- The first slot on the triangle at each corner in the anticlockwise sense. -/
def triangleBase : Fin 3 → Fin 4 :=
  if (M.s : ℕ) % 2 = 0 then ![M.s, M.t + 3, M.u + 3] else ![M.s + 3, M.t, M.u]

/-- The local slot of a slot at a corner: at `b` they are counted from the previous one. -/
def modelSlot (x : Slot) : Fin 3 × Fin 4 := if x.1 = 1 then (1, x.2 + 1) else x

theorem cornerPlace_eq (x : Slot) :
    cornerPlace (D := (VirtualTangleDiagram.ofLinkDiagram D).toUnorientedVirtualTangleDiagram)
      M.clockwise M.cornerEmb M.triangleBase x = inl (M.localSlot (modelSlot x)) := by
  obtain ⟨k, r⟩ := x
  have h : ∀ s t u r : Fin 4,
      let ε := decide ((s : ℕ) % 2 = 0)
      let b : Fin 3 → Fin 4 :=
        if (s : ℕ) % 2 = 0 then ![s, t + 3, u + 3] else ![s + 3, t, u]
      let o := fun r : Fin 4 => if (s : ℕ) % 2 = 1 then r else -r
      b 0 + orientSlot ε r = o r + (s - cornerTurn s) ∧
        b 1 + orientSlot ε r = o (r + 1) + (t - cornerTurn s) ∧
        b 2 + orientSlot ε r = o r + u := by decide
  obtain ⟨h0, h1, h2⟩ := h M.s M.t M.u r
  refine congrArg inl ?_
  fin_cases k
  exacts [Prod.ext rfl h0, Prod.ext rfl h1, Prod.ext rfl h2]

theorem modelSlot_side (x : Slot) :
    modelSlot (UnorientedVirtualTangleDiagram.Triangle.side x) =
      Triangle.side (modelSlot x) := by
  revert x; decide

theorem modelSlot_slide (x : Slot) :
    Triangle.slide (modelSlot x) =
      modelSlot ((UnorientedVirtualTangleDiagram.Triangle.slide x).1,
        (UnorientedVirtualTangleDiagram.Triangle.slide x).2 + 2) := by
  revert x; decide

/-- The first slot on the slid triangle at each corner: the opposite one. -/
def slidBase : Fin 3 → Fin 4 := fun k => M.triangleBase k + 2

/-- The places of `D` as those of `D'` after the slide. -/
def placeEquiv : (VirtualTangleDiagram.ofLinkDiagram D).Place ≃
    (VirtualTangleDiagram.ofLinkDiagram D').Place :=
  M.slideEquiv.sumCongr (Equiv.refl _)

/-- The data of a third move make a triangle move. -/
theorem isTriangleMove :
    IsTriangleMove (D := (VirtualTangleDiagram.ofLinkDiagram D).toUnorientedVirtualTangleDiagram)
      (D' := (VirtualTangleDiagram.ofLinkDiagram D').toUnorientedVirtualTangleDiagram)
      M.clockwise M.outerEmb M.outerEmb' M.cornerEmb M.triangleBase M.slidCornerEmb M.slidBase
      M.placeEquiv (finCongr M.numCrossings_eq) := by
  have hcorner : ∀ x, M.placeEquiv (cornerPlace
        (D := (VirtualTangleDiagram.ofLinkDiagram D).toUnorientedVirtualTangleDiagram)
        M.clockwise M.cornerEmb M.triangleBase x) =
      cornerPlace (D := (VirtualTangleDiagram.ofLinkDiagram D').toUnorientedVirtualTangleDiagram)
        M.clockwise M.slidCornerEmb M.slidBase
        (UnorientedVirtualTangleDiagram.Triangle.slide x) := fun x => by
    have e := M.cornerPlace_eq ((UnorientedVirtualTangleDiagram.Triangle.slide x).1,
      (UnorientedVirtualTangleDiagram.Triangle.slide x).2 + 2)
    rw [← modelSlot_slide] at e
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (inl_injective e)
    have h2 : ∀ (ε : Bool) (b r : Fin 4), b + orientSlot ε (r + 2) = b + 2 + orientSlot ε r := by
      decide
    rw [M.cornerPlace_eq]
    show inl (M.slideEquiv (M.localSlot (modelSlot x))) = _
    rw [M.slideEquiv_localSlot]
    refine congrArg inl (Prod.ext ?_ (e₂.symm.trans (h2 _ _ _)))
    have hs : ∀ k, Equiv.swap M.crossingA M.crossingB (M.corner k) =
        M.corner (Equiv.swap 0 1 k) := M.corner_injective.swap_apply 0 1
    show Fin.cast M.numCrossings_eq _ =
      Fin.cast M.numCrossings_eq (Equiv.swap M.crossingA M.crossingB (M.corner _))
    rw [show M.corner _ = M.corner _ from e₁, hs]
  have hedge : ∀ x, M.placeEquiv ((VirtualTangleDiagram.ofLinkDiagram D).edge x) =
      (VirtualTangleDiagram.ofLinkDiagram D').edge (M.placeEquiv x) := by
    rintro (x | i)
    · exact congrArg inl (M.edge_slideEquiv x).symm
    · exact i.elim0
  have hframe : IsTriangleFrame
      (D := (VirtualTangleDiagram.ofLinkDiagram D).toUnorientedVirtualTangleDiagram)
      M.clockwise M.outerEmb M.cornerEmb M.triangleBase := by
    refine ⟨fun x hx => ?_, fun c => ⟨?_, fun h => ⟨⟨c, fun k e => h ?_⟩, rfl⟩⟩⟩
    · rw [M.cornerPlace_eq, M.cornerPlace_eq, modelSlot_side]
      refine congrArg inl (M.side_localSlot _ ?_)
      revert hx; revert x; decide
    · rintro ⟨i, rfl⟩ h
      obtain ⟨k, -, e⟩ := Finset.mem_map.1 h
      exact i.2 k e
    · exact Finset.mem_map.2 ⟨k, Finset.mem_univ _, e⟩
  refine ⟨⟨hframe, ⟨fun x hx => ?_, fun y => ?_⟩, M.numFreeCircles_eq, hedge, fun w => ?_,
    hcorner⟩, ?_, ?_, ?_, fun j => ?_⟩
  · obtain ⟨z, rfl⟩ : ∃ z, UnorientedVirtualTangleDiagram.Triangle.slide z = x :=
      ⟨_, UnorientedVirtualTangleDiagram.Triangle.slide_slide x⟩
    have hz : ¬UnorientedVirtualTangleDiagram.Triangle.IsOut z := fun h =>
      hx (UnorientedVirtualTangleDiagram.Triangle.isOut_slide.2 h)
    rw [← hcorner, ← hedge, hframe.edge_side z hz, hcorner]
    congr 1
    revert z; decide
  · obtain ⟨x, rfl⟩ := (finCongr M.numCrossings_eq).surjective y
    refine Iff.trans ?_ ((hframe.exists_outer_iff x).trans (not_congr ?_))
    · exact exists_congr fun i => (finCongr M.numCrossings_eq).apply_eq_iff_eq
    · have hs : ∀ k, Equiv.swap M.crossingA M.crossingB (M.corner k) =
          M.corner (Equiv.swap 0 1 k) := M.corner_injective.swap_apply 0 1
      refine Finset.mem_map.trans (Iff.trans ⟨?_, ?_⟩ Finset.mem_map.symm) <;> rintro ⟨k, -, hk⟩ <;>
        refine ⟨Equiv.swap 0 1 k, Finset.mem_univ _, ?_⟩
      · show finCongr M.numCrossings_eq
            (Equiv.swap M.crossingA M.crossingB (M.corner (Equiv.swap 0 1 k))) = _
        rw [hs, Equiv.swap_apply_self]
        exact congrArg (finCongr M.numCrossings_eq) hk
      · refine (finCongr M.numCrossings_eq).injective ?_
        rw [← hk]
        exact congrArg (finCongr M.numCrossings_eq) (hs k).symm
  · rcases w with ⟨i, r⟩ | i
    · exact congrArg inl (M.slideEquiv_of_not (x := (i.1, r)) i.2)
    · exact i.elim0
  · have h : ∀ s : Fin 4, ((s + 2 : Fin 4) : ℕ) % 2 = (s : ℕ) % 2 ∧
        ((if (s : ℕ) % 2 = 0 then s else s + 3 : Fin 4) : ℕ) % 2 = 0 := by decide
    have h0 := (h M.s).2
    simp only [slidBase, (h _).1, triangleBase]
    split_ifs at h0 ⊢ <;> exact ⟨h0, h0⟩
  · have h : ∀ s : Fin 4, ((s + 2 : Fin 4) : ℕ) % 2 = (s : ℕ) % 2 := by decide
    have h1 : ∀ s t : Fin 4, (t : ℕ) % 2 = (s : ℕ) % 2 →
        ((if (s : ℕ) % 2 = 0 then t + 3 else t : Fin 4) : ℕ) % 2 = 1 := by decide
    have h1 := h1 M.s M.t M.t_parity
    simp only [slidBase, h, triangleBase]
    split_ifs at h1 ⊢ <;> exact ⟨h1, h1⟩
  · exact (by decide : ∀ s : Fin 4, ((s + 2 : Fin 4) : ℕ) % 2 = (s : ℕ) % 2) _
  · have hs : ∀ k, Equiv.swap M.crossingA M.crossingB (M.corner k) =
        M.corner (Equiv.swap 0 1 k) := M.corner_injective.swap_apply 0 1
    show Fin.cast M.numCrossings_eq (M.corner j) = Fin.cast M.numCrossings_eq
        (Equiv.swap M.crossingA M.crossingB (M.corner _))
    rw [hs]
    fin_cases j <;> rfl

/-- The kept corner is closed by the `0`-smoothing. -/
theorem triangleBase_two : (M.triangleBase 2 : ℕ) % 2 = 0 := by
  have h : ∀ s u : Fin 4, (u : ℕ) % 2 ≠ (s : ℕ) % 2 →
      ((if (s : ℕ) % 2 = 0 then u + 3 else u : Fin 4) : ℕ) % 2 = 0 := by decide
  have := h M.s M.u M.u_parity
  unfold triangleBase
  split_ifs at this ⊢ <;> exact this

end Canon.LinkHomology.ReidemeisterThreeData
