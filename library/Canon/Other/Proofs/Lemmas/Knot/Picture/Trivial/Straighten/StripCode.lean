import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.FilledHole
import Canon.Other.Proofs.Lemmas.Knot.Tangle.GlueEquiv
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Crossing

/-!
# An annulus with one crossing as an attached strip

If the strands between two rims run straight but for two neighbours which meet at one crossing,
the annulus filled with a code in the disc and the crossing is, crossing for crossing, that code
with a strip attached: straight strands with the strip of one crossing in a block.

## Main definitions

* `Canon.VirtualTangleDiagram.IsStripStep`: a code is another one with a given strip attached.

## Main results

* `Canon.ArcCode.IsAnnulus.isStripStep`.
-/

noncomputable section

namespace Canon

open Sum

variable {m a : ℕ}

namespace ArcCode

/-- The holes of an annulus with one crossing: the disc inside and the crossing. -/
abbrev annulusHoles (m : ℕ) : Fin 2 → ℕ := ![m, 4]

/-- The fillings of the holes of an annulus with one crossing. -/
def annulusFamily (T : VirtualTangleDiagram m) (p : Bool) :
    ∀ i, VirtualTangleDiagram (annulusHoles m i)
  | 0 => T
  | 1 => crossingTangle p

/-- The fillings of `attach`: the disc and the strip. -/
def stripFamily (T : VirtualTangleDiagram m) (B : VirtualTangleDiagram (m + m)) :
    ∀ i, VirtualTangleDiagram (attachHoles m i)
  | 0 => T
  | 1 => B

/-- The directions at the ends of a strip between rims with directions `s` inside and `t`
outside: an end inside enters where the strand leaves the disc. -/
def stripDirs (s t : Fin m → Bool) : Fin (m + m) → Bool :=
  endCases t fun j => !s j

/-- The crossing slot at an end of a strip of one crossing, the slot `r` at the first outer
end. -/
def stripSlot (r : Fin 4) (x : Fin (2 + 2)) : Fin 4 := (x : Fin 4) + r

/-- An annulus with one crossing: all strands run straight but those of the block at `a`, which
run to the slots of the crossing. -/
structure IsAnnulus (A : ArcCode (annulusHoles m) m) (h : a + 2 ≤ m) (r : Fin 4) : Prop where
  numFreeCircles_eq : A.numFreeCircles = 0
  outer : ∀ c : Fin 2,
    A.arc (inr (blockIndex h c)) = inl ⟨1, stripSlot r (outerEnd c)⟩
  inner : ∀ c : Fin 2,
    A.arc (inl ⟨0, blockIndex h c⟩) = inl ⟨1, stripSlot r (innerEnd c)⟩
  straight : ∀ j, (∀ c, j ≠ blockIndex h c) → A.arc (inr j) = inl ⟨0, j⟩

end ArcCode

open ArcCode

/-- The code `D'` is, crossing for crossing, the code `D` with the strip `B` attached. -/
def VirtualTangleDiagram.IsStripStep (D' D : VirtualTangleDiagram m)
    (B : VirtualTangleDiagram (m + m)) : Prop :=
  ∃ (hd : (attach m).IsDirected (fun i => (stripFamily D B i).isInward) D'.isInward),
    D'.IsIso ((attach m).orientedFill hd (stripFamily D B) fun _ => rfl)

/-- A code isomorphic to one with a strip attached is one too. -/
theorem VirtualTangleDiagram.IsStripStep.of_isIso {D D' D'' : VirtualTangleDiagram m}
    {B : VirtualTangleDiagram (m + m)} (h : D'.IsStripStep D B) (i : D''.IsIso D') :
    D''.IsStripStep D B := by
  obtain ⟨hd, hs⟩ := h
  have key : ∀ {t : Fin m → Bool}, D''.isInward = t → ∀ hd,
      D''.IsIso ((attach m).orientedFill (t := t) hd (stripFamily D B) fun _ => rfl) →
        D''.IsStripStep D B := by
    rintro t rfl hd hs
    exact ⟨hd, hs⟩
  exact key i.2.1 hd (i.trans hs)

namespace ArcCode

theorem isInward_stripCrossing (r : Fin 4) (p : Bool) (x : Fin (2 + 2)) :
    (VirtualTangleDiagram.stripCrossing r p).isInward x =
      (crossingTangle p).isInward (stripSlot r x) := by
  revert r p x
  decide

/-- The block of a crossing carries directions at the rims that agree with its own at its four
ends and continue on the other strands. -/
theorem isDirected_block_of {h : a + 2 ≤ m} {v : Fin (2 + 2) → Bool} {u : Fin (m + m) → Bool}
    (ho : ∀ c, u (outerEnd (blockIndex h c)) = v (outerEnd c))
    (hi : ∀ c, u (innerEnd (blockIndex h c)) = v (innerEnd c))
    (hs : ∀ j, (∀ c, j ≠ blockIndex h c) → u (innerEnd j) = !u (outerEnd j)) :
    (block h).IsDirected (fun _ => v) u := by
  have hflip : ∀ {b c : Bool}, b = !c → c = !b := fun h => by simp [h]
  rintro (⟨i, x⟩ | o)
  · obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ := exists_end (m := 2) x
    · show Sum.elim _ _ (blockPairing h (inl ⟨i, outerEnd c⟩)) = _
      rw [blockPairing_hole_outerEnd]
      simp [ho c]
    · show Sum.elim _ _ (blockPairing h (inl ⟨i, innerEnd c⟩)) = _
      rw [blockPairing_hole_innerEnd]
      simp [hi c]
  · obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := exists_end o <;> obtain ⟨c, rfl⟩ | hj := exists_blockIndex h j
    · show Sum.elim _ _ (blockPairing h (inr (outerEnd _))) = _
      rw [blockPairing_outerEnd_blockIndex]
      simp [ho c]
    · show Sum.elim _ _ (blockPairing h (inr (outerEnd _))) = _
      rw [blockPairing_outerEnd h hj]
      exact hs j hj
    · show Sum.elim _ _ (blockPairing h (inr (innerEnd _))) = _
      rw [blockPairing_innerEnd_blockIndex]
      simp [hi c]
    · show Sum.elim _ _ (blockPairing h (inr (innerEnd _))) = _
      rw [blockPairing_innerEnd h hj]
      exact hflip (hs j hj)

variable {A : ArcCode (annulusHoles m) m} {h : a + 2 ≤ m} {r : Fin 4} {p : Bool}
  {T : VirtualTangleDiagram m} {t : Fin m → Bool}
  (hA : A.IsAnnulus h r) (hdir : A.IsDirected (fun i => (annulusFamily T p i).isInward) t)

include hA hdir

/-- The block of the crossing carries the directions at the rims. -/
theorem IsAnnulus.isDirected_block :
    (block h).IsDirected (fun _ => (VirtualTangleDiagram.stripCrossing r p).isInward)
      (stripDirs T.isInward t) := by
  refine isDirected_block_of (fun c => ?_) (fun c => ?_) fun j hj => ?_
  · have := hdir (inr (blockIndex h c))
    rw [hA.outer c] at this
    rw [isInward_stripCrossing, stripDirs, endCases_outerEnd]
    simpa [annulusFamily] using this.symm
  · have := hdir (inl ⟨0, blockIndex h c⟩)
    rw [hA.inner c] at this
    rw [isInward_stripCrossing, stripDirs, endCases_innerEnd]
    simpa [annulusFamily] using this.symm
  · have := hdir (inr j)
    rw [hA.straight j hj] at this
    rw [stripDirs, endCases_innerEnd, endCases_outerEnd]
    simpa [annulusFamily] using this

/-- The annulus filled with a code and its crossing is the code with the block strip attached. -/
theorem IsAnnulus.isStripStep {u : Fin (m + m) → Bool}
    (hb : (block h).IsDirected (fun _ => (VirtualTangleDiagram.stripCrossing r p).isInward) u)
    (hu : u = stripDirs T.isInward t) :
    (A.orientedFill hdir (annulusFamily T p) fun _ => rfl).IsStripStep T
      ((block h).orientedFill hb
        (fun _ => VirtualTangleDiagram.stripCrossing r p) fun _ => rfl) := by
  subst hu
  set B := (block h).orientedFill (hA.isDirected_block hdir)
    (fun _ => VirtualTangleDiagram.stripCrossing r p) fun _ => rfl with hB
  have hdir' : (attach m).IsDirected (fun i => (stripFamily T B i).isInward) t := by
    have e : ∀ j, stripDirs T.isInward t (outerEnd j) = t j := fun j => endCases_outerEnd _ _ j
    have e' : ∀ j, stripDirs T.isInward t (innerEnd j) = !T.isInward j :=
      fun j => endCases_innerEnd _ _ j
    rintro (⟨i, x⟩ | o)
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · show Sum.elim _ _ (attachPairing m (inl ⟨0, x⟩)) = _
        simp [attachPairing, stripFamily, hB, isInward_orientedFill, e' x]
      · obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := exists_end (m := m) x
        · show Sum.elim _ _ (attachPairing m (inl ⟨1, outerEnd j⟩)) = _
          rw [attachPairing_outerEnd]
          simp [stripFamily, hB, isInward_orientedFill, e j]
        · show Sum.elim _ _ (attachPairing m (inl ⟨1, innerEnd j⟩)) = _
          rw [attachPairing_innerEnd]
          simp [stripFamily, hB, isInward_orientedFill, e' j]
    · show Sum.elim _ _ (attachPairing m (inr o)) = _
      simp [attachPairing, stripFamily, hB, isInward_orientedFill, e o]
  refine ⟨hdir', ?_⟩
  let U : ∀ i, UnorientedVirtualTangleDiagram (annulusHoles m i) :=
    fun i => (annulusFamily T p i).toUnorientedVirtualTangleDiagram
  let V : ∀ i, UnorientedVirtualTangleDiagram (attachHoles m i) :=
    fun i => (stripFamily T B i).toUnorientedVirtualTangleDiagram
  -- the edges of the strip
  let S : Fin 1 → UnorientedVirtualTangleDiagram (2 + 2) := fun _ =>
    (VirtualTangleDiagram.stripCrossing r p).toUnorientedVirtualTangleDiagram
  let σ : Fin 1 → Fin (2 + 2) → Fin 1 × Fin 4 := fun _ x => (0, stripSlot r x)
  have hσ : ∀ i x, (S i).edge (inr x) = inl (σ i x) := fun _ _ => rfl
  have hedge : ∀ x : Point (blockHoles 2) (m + m),
      B.edge (fillPlaceEquiv (fun _ : Fin 1 => 1) (m + m) (slotPlace S σ x)) =
        fillPlaceEquiv (fun _ : Fin 1 => 1) (m + m) (slotPlace S σ ((block h).arc x)) :=
    fun x => (block h).fillEdge_slotPlace S hσ x
  have hBo : ∀ c, B.edge (inr (outerEnd (blockIndex h c))) =
      inl ((0 : Fin 1), stripSlot r (outerEnd c)) := fun c =>
    (hedge (inr (outerEnd (blockIndex h c)))).trans (by
      rw [show (block h).arc (inr (outerEnd (blockIndex h c))) = _ from
        blockPairing_outerEnd_blockIndex h c]
      rfl)
  have hBi : ∀ c, B.edge (inr (innerEnd (blockIndex h c))) =
      inl ((0 : Fin 1), stripSlot r (innerEnd c)) := fun c =>
    (hedge (inr (innerEnd (blockIndex h c)))).trans (by
      rw [show (block h).arc (inr (innerEnd (blockIndex h c))) = _ from
        blockPairing_innerEnd_blockIndex h c]
      rfl)
  have hBs : ∀ j, (∀ c, j ≠ blockIndex h c) →
      B.edge (inr (outerEnd j)) = inr (innerEnd j) := fun j hj =>
    (hedge (inr (outerEnd j))).trans (by
      rw [show (block h).arc (inr (outerEnd j)) = _ from blockPairing_outerEnd h hj]
      rfl)
  -- every crossing slot is at one end
  have hend : ∀ u : Fin 4, (∃ c, u = stripSlot r (outerEnd c)) ∨
      ∃ c, u = stripSlot r (innerEnd c) :=
    (by decide : ∀ r u : Fin 4, (∃ c, u = stripSlot r (outerEnd c)) ∨
      ∃ c, u = stripSlot r (innerEnd c)) r
  let AU := fun i => Fin (U i).numCrossings × Fin 4
  let AV := fun i => Fin (V i).numCrossings × Fin 4
  let fHole : ∀ i, AU i ⊕ Fin (annulusHoles m i) → GluePlace (attachHoles m) m AV := fun
    | 0 => fun x => inl ⟨0, x⟩
    | 1 => fun x => inl ⟨1, inl ((0 : Fin 1), Sum.elim Prod.snd id x)⟩
  let fPoint : ∀ i, Fin (annulusHoles m i) → GluePlace (attachHoles m) m AV := fun
    | 0 => fun x => inr (inl ⟨0, x⟩)
    | 1 => fun x => inl ⟨1, inl ((0 : Fin 1), x)⟩
  let f : GluePlace (annulusHoles m) m AU → GluePlace (attachHoles m) m AV :=
    Sum.elim (fun y => fHole y.1 y.2) (Sum.elim (fun y => fPoint y.1 y.2) fun o => inr (inr o))
  let strand : Fin (m + m) → GluePlace (annulusHoles m) m AU :=
    endCases (fun j => inr (inr j)) fun j => inr (inl ⟨0, j⟩)
  let gHole : ∀ i, AV i ⊕ Fin (attachHoles m i) → GluePlace (annulusHoles m) m AU := fun
    | 0 => fun x => inl ⟨0, x⟩
    | 1 => Sum.elim (fun u => inl ⟨1, inl ((0 : Fin 1), u.2)⟩) strand
  let gPoint : ∀ i, Fin (attachHoles m i) → GluePlace (annulusHoles m) m AU := fun
    | 0 => fun x => inr (inl ⟨0, x⟩)
    | 1 => strand
  let g : GluePlace (attachHoles m) m AV → GluePlace (annulusHoles m) m AU :=
    Sum.elim (fun y => gHole y.1 y.2) (Sum.elim (fun y => gPoint y.1 y.2) fun o => inr (inr o))
  have hgo : ∀ j, strand (outerEnd j) = inr (inr j) := fun j =>
    endCases_outerEnd (fun j => (inr (inr j) : GluePlace (annulusHoles m) m AU))
      (fun j => inr (inl ⟨0, j⟩)) j
  have hgi : ∀ j, strand (innerEnd j) = inr (inl ⟨0, j⟩) := fun j =>
    endCases_innerEnd (fun j => (inr (inr j) : GluePlace (annulusHoles m) m AU))
      (fun j => inr (inl ⟨0, j⟩)) j
  let RA := A.glueSetoid fun i => (U i).edge
  let RB := (attach m).glueSetoid fun i => (V i).edge
  -- the steps of the strip and of the crossing
  have bArc : ∀ x, RB (inr x) (inr (attachPairing m x)) := fun x => .rel _ _ (.inl rfl)
  have bEdge : ∀ x, RB (inl ⟨1, x⟩) (inl ⟨1, B.edge x⟩) := fun x => .rel _ _ (.inl rfl)
  have bSwap : ∀ x, RB (inl ⟨1, inr x⟩) (inr (inl ⟨1, x⟩)) := fun x => .rel _ _ (.inr rfl)
  have bRim : ∀ j, RB (inr (inr j)) (inl ⟨1, inr (outerEnd j)⟩) := fun j =>
    .trans _ _ _ (bArc (inr j)) (.symm _ _ (bSwap _))
  have bHole : ∀ j, RB (inr (inl ⟨0, j⟩)) (inl ⟨1, inr (innerEnd j)⟩) := fun j =>
    .trans _ _ _ (bArc (inl ⟨0, j⟩)) (.symm _ _ (bSwap _))
  have bOuter : ∀ c, RB (inr (inr (blockIndex h c)))
      (inl ⟨1, inl ((0 : Fin 1), stripSlot r (outerEnd c))⟩) := fun c =>
    .trans _ _ _ (bRim _) (hBo c ▸ bEdge _)
  have bInner : ∀ c, RB (inr (inl ⟨0, blockIndex h c⟩))
      (inl ⟨1, inl ((0 : Fin 1), stripSlot r (innerEnd c))⟩) := fun c =>
    .trans _ _ _ (bHole _) (hBi c ▸ bEdge _)
  have bStraight : ∀ j, (∀ c, j ≠ blockIndex h c) →
      RB (inr (inr j)) (inr (inl ⟨0, j⟩)) := fun j hj =>
    .trans _ _ _ (bRim j) (.trans _ _ _ (hBs j hj ▸ bEdge _) (.symm _ _ (bHole j)))
  have aArc : ∀ x, RA (inr x) (inr (A.arc x)) := fun x => .rel _ _ (.inl rfl)
  have aSlot : ∀ x : Fin 4, RA (inr (inl ⟨1, x⟩)) (inl ⟨1, inl ((0 : Fin 1), x)⟩) := fun x =>
    .trans _ (inl ⟨1, inr x⟩) _ (.rel _ _ (.inr rfl)) (.rel _ _ (.inl rfl))
  have aOuter : ∀ c, RA (inr (inr (blockIndex h c)))
      (inl ⟨1, inl ((0 : Fin 1), stripSlot r (outerEnd c))⟩) := fun c =>
    .trans _ _ _ (hA.outer c ▸ aArc (inr (blockIndex h c))) (aSlot _)
  have aInner : ∀ c, RA (inr (inl ⟨0, blockIndex h c⟩))
      (inl ⟨1, inl ((0 : Fin 1), stripSlot r (innerEnd c))⟩) := fun c =>
    .trans _ _ _ (hA.inner c ▸ aArc (inl ⟨0, blockIndex h c⟩)) (aSlot _)
  have aStraight : ∀ j, (∀ c, j ≠ blockIndex h c) →
      RA (inr (inr j)) (inr (inl ⟨0, j⟩)) := fun j hj => hA.straight j hj ▸ aArc (inr j)
  have hBs' : ∀ j, (∀ c, j ≠ blockIndex h c) →
      B.edge (inr (innerEnd j)) = inr (outerEnd j) := fun j hj =>
    (congrArg B.edge (hBs j hj)).symm.trans (B.edge_edge _)
  have hBo' : ∀ c, B.edge (inl ((0 : Fin 1), stripSlot r (outerEnd c))) =
      inr (outerEnd (blockIndex h c)) := fun c =>
    (congrArg B.edge (hBo c)).symm.trans (B.edge_edge _)
  have hBi' : ∀ c, B.edge (inl ((0 : Fin 1), stripSlot r (innerEnd c))) =
      inr (innerEnd (blockIndex h c)) := fun c =>
    (congrArg B.edge (hBi c)).symm.trans (B.edge_edge _)
  have hgoR : ∀ j, RA (inr (inr j)) (strand (outerEnd j)) := fun j =>
    cast (congrArg (RA _) (hgo j).symm) (.refl _)
  have hgiR : ∀ j, RA (inr (inl ⟨0, j⟩)) (strand (innerEnd j)) := fun j =>
    cast (congrArg (RA _) (hgi j).symm) (.refl _)
  have hto : ∀ {x y}, A.arc x = y → RB (f (inr x)) (f (inr y)) →
      RB (f (inr x)) (f (inr (A.arc x))) := fun e h => e.symm ▸ h
  have harc : ∀ x, RB (f x) (f (A.glueArc (fun i => (U i).edge) x)) := by
    rintro (⟨i, x⟩ | z)
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact .rel _ _ (.inl rfl)
      · rcases x with ⟨i, u⟩ | x
        · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
          exact .refl _
        · exact .refl _
    · have hrim : ∀ j, RB (f (inr (inr j))) (f (inr (A.arc (inr j)))) := fun j => by
        obtain ⟨c, rfl⟩ | hj := exists_blockIndex h j
        · exact hto (hA.outer c) (bOuter c)
        · exact hto (hA.straight j hj) (bStraight j hj)
      have hin : ∀ j, RB (f (inr (inl ⟨0, j⟩))) (f (inr (A.arc (inl ⟨0, j⟩)))) := fun j => by
        obtain ⟨c, rfl⟩ | hj := exists_blockIndex h j
        · exact hto (hA.inner c) (bInner c)
        · exact hto ((congrArg A.arc (hA.straight j hj)).symm.trans (A.arc_arc _))
            (.symm _ _ (bStraight j hj))
      rcases z with ⟨i, x⟩ | o
      · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · exact hin x
        · refine .symm _ _ ?_
          obtain ⟨c, hc⟩ | ⟨c, hc⟩ := hend x
          · have e : A.arc (inl ⟨1, x⟩) = inr (blockIndex h c) := by
              rw [hc, ← hA.outer c, A.arc_arc]
            rw [show A.glueArc (fun i => (U i).edge) (inr (inl ⟨1, x⟩)) = inr (A.arc (inl ⟨1, x⟩))
              from rfl, e, hc]
            exact bOuter c
          · have e : A.arc (inl ⟨1, x⟩) = inl ⟨0, blockIndex h c⟩ := by
              rw [hc, ← hA.inner c, A.arc_arc]
            rw [show A.glueArc (fun i => (U i).edge) (inr (inl ⟨1, x⟩)) = inr (A.arc (inl ⟨1, x⟩))
              from rfl, e, hc]
            exact bInner c
      · exact hrim o
  have hswap : ∀ x, RB (f x) (f (glueSwap x)) := by
    rintro (⟨i, u | x⟩ | ⟨i, x⟩ | o)
    · exact .refl _
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      exacts [.rel _ _ (.inr rfl), .refl _]
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      exacts [.rel _ _ (.inr rfl), .refl _]
    · exact .refl _
  have harc' : ∀ y, RA (g y) (g ((attach m).glueArc (fun i => (V i).edge) y)) := by
    rintro (⟨i, x⟩ | z)
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact .rel _ _ (.inl rfl)
      · have hout : ∀ x : Fin (m + m), RA (g (inl ⟨1, inr x⟩)) (g (inl ⟨1, B.edge (inr x)⟩)) :=
          fun x => by
          obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := exists_end (m := m) x <;>
            obtain ⟨c, rfl⟩ | hj := exists_blockIndex h j
          · rw [hBo c]; show RA (strand _) _; rw [hgo]; exact aOuter c
          · rw [hBs j hj]; show RA (strand _) (strand _); rw [hgo, hgi]; exact aStraight j hj
          · rw [hBi c]; show RA (strand _) _; rw [hgi]; exact aInner c
          · rw [hBs' j hj]
            show RA (strand _) (strand _); rw [hgo, hgi]; exact .symm _ _ (aStraight j hj)
        rcases x with ⟨i, u⟩ | x
        · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
          obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ := hend u
          · show RA (inl ⟨1, inl ((0 : Fin 1), stripSlot r (outerEnd c))⟩)
              (g (inl ⟨1, B.edge (inl ((0 : Fin 1), stripSlot r (outerEnd c)))⟩))
            rw [hBo' c]
            exact .trans _ _ _ (.symm _ _ (aOuter c)) (hgoR _)
          · show RA (inl ⟨1, inl ((0 : Fin 1), stripSlot r (innerEnd c))⟩)
              (g (inl ⟨1, B.edge (inl ((0 : Fin 1), stripSlot r (innerEnd c)))⟩))
            rw [hBi' c]
            exact .trans _ _ _ (.symm _ _ (aInner c)) (hgiR _)
        · exact hout x
    · rcases z with ⟨i, x⟩ | o
      · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · exact hgiR x
        · obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := exists_end (m := m) x
          · show RA (strand _) (g (inr (attachPairing m (inl ⟨1, outerEnd j⟩))))
            rw [attachPairing_outerEnd, hgo]; exact .refl _
          · show RA (strand _) (g (inr (attachPairing m (inl ⟨1, innerEnd j⟩))))
            rw [attachPairing_innerEnd, hgi]; exact .refl _
      · exact hgoR o
  have hswap' : ∀ y, RA (g y) (g (glueSwap y)) := by
    rintro (⟨i, u | x⟩ | ⟨i, x⟩ | o)
    · exact .refl _
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      exacts [.rel _ _ (.inr rfl), .refl _]
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      exacts [.rel _ _ (.inr rfl), .refl _]
    · exact .refl _
  have hfg : ∀ y, RB (f (g y)) y := by
    have hstrand : ∀ x, RB (f (strand x)) (inl ⟨1, inr x⟩) := fun x => by
      obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := exists_end (m := m) x
      · rw [hgo]; exact bRim j
      · rw [hgi]; exact bHole j
    rintro (⟨i, x⟩ | ⟨i, x⟩ | o)
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact .refl _
      · rcases x with ⟨i, u⟩ | x
        · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
          exact .refl _
        · exact hstrand x
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact .refl _
      · exact .trans _ _ _ (hstrand x) (bSwap x)
    · exact .refl _
  have hgf : ∀ x, RA (g (f x)) x := by
    rintro (⟨i, x⟩ | ⟨i, x⟩ | o)
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact .refl _
      · rcases x with ⟨i, u⟩ | x
        · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
          exact .refl _
        · exact .trans _ _ _ (.symm _ _ (aSlot x)) (.symm _ _ (.rel _ _ (.inr rfl)))
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact .refl _
      · exact .symm _ _ (aSlot x)
    · exact .refl _
  -- the same slots remain
  have hn : ∀ i, (U i).numCrossings = (V i).numCrossings
    | 0 => rfl
    | 1 => rfl
  let ρ : Remaining m AU ≃ Remaining m AV :=
    (Equiv.sigmaCongrRight fun i => (finCongr (hn i)).prodCongr (Equiv.refl _)).sumCongr
      (Equiv.refl _)
  have hρ : ∀ b, RB (f (remainingIncl _ b)) (remainingIncl _ (ρ b)) := by
    rintro (⟨i, u⟩ | o)
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact .refl _
      · obtain ⟨i, u⟩ := u
        obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        exact .refl _
    · exact .refl _
  have he : ∀ i x, (U i).edge ((U i).edge x) = x := fun i => (U i).edge_edge
  have he' : ∀ i x, (V i).edge ((V i).edge x) = x := fun i => (V i).edge_edge
  have hN : ∑ i, (U i).numCrossings = ∑ i, (V i).numCrossings :=
    Finset.sum_congr rfl fun i _ => hn i
  refine ⟨?_, rfl, finCongr hN, fun c => ?_, fun x => ?_⟩
  · show A.numFreeCircles + ∑ i, (U i).numFreeCircles + _ =
      (attach m).numFreeCircles + ∑ i, (V i).numFreeCircles + _
    have hfree : B.numFreeCircles = 0 := by
      show (block h).numFreeCircles + ∑ i : Fin 1, (S i).numFreeCircles + _ = 0
      rw [(block h).card_loops_eq_zero_of_slots S hσ]
      rfl
    rw [hA.numFreeCircles_eq, Fin.sum_univ_two, Fin.sum_univ_two,
      show (V 1).numFreeCircles = 0 from hfree,
      card_loops_of_maps he he' harc hswap ρ hρ harc' hswap' hfg hgf]
    rfl
  · have key : ∀ (i : Fin 2) (u : Fin (U i).numCrossings),
        (stripFamily T B i).isPositive (Fin.cast (hn i) u) =
          (annulusFamily T p i).isPositive u := by
      intro i u
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · rfl
      · rfl
    have key' : ∀ (q : Σ i, Fin (U i).numCrossings) (q' : Σ i, Fin (V i).numCrossings),
        q' = ⟨q.1, Fin.cast (hn q.1) q.2⟩ → (stripFamily T B q'.1).isPositive q'.2 =
          (annulusFamily T p q.1).isPositive q.2 := by
      rintro q _ rfl
      exact key q.1 q.2
    obtain ⟨q, rfl⟩ := (finSigmaFinEquiv (n := fun i => (U i).numCrossings)).surjective c
    refine key' (finSigmaFinEquiv.symm (finSigmaFinEquiv q)) _ ?_
    rw [Equiv.symm_apply_apply]
    refine finSigmaFinEquiv.symm_apply_eq.2 ?_
    obtain ⟨i, u⟩ := q
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact Fin.ext rfl
    · exact Fin.ext rfl
  · obtain ⟨b, rfl⟩ := (fillPlaceEquiv (fun i => (U i).numCrossings) m).surjective x
    have key : ∀ b, Sum.map (Prod.map (finCongr hN) id) id
        (fillPlaceEquiv (fun i => (U i).numCrossings) m b) =
          fillPlaceEquiv (fun i => (V i).numCrossings) m (ρ b) := by
      rintro (⟨i, u⟩ | o)
      · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · exact congrArg inl (Prod.ext (Fin.ext rfl) rfl)
        · exact congrArg inl (Prod.ext (Fin.ext rfl) rfl)
      · rfl
    show Sum.map _ id (A.fillEdge U _) = (attach m).fillEdge V _
    refine (congrArg _ (A.fillEdge_apply U b)).trans ((key _).trans ?_)
    refine Eq.trans ?_ (congrArg ((attach m).fillEdge V) (key b)).symm
    refine Eq.trans ?_ ((attach m).fillEdge_apply V (ρ b)).symm
    exact congrArg _ (pathPartner_of_map he he' (fun i => (U i).edge_ne) (fun i => (V i).edge_ne)
      harc hswap ρ hρ b).symm

omit hA hdir in
/-- A code in the disc of an annulus whose strands all run straight across is the code over the
annulus and the disc. -/
theorem isIso_fill_of_straight {A : ArcCode (fun _ : Fin 1 => m) m} (hfree : A.numFreeCircles = 0)
    (harc : ∀ j, A.arc (inr j) = inl ⟨0, j⟩) (hd : A.IsDirected (fun _ => T.isInward) T.isInward) :
    (A.orientedFill hd (fun _ => T) fun _ => rfl).IsIso T := by
  let U : Fin 1 → UnorientedVirtualTangleDiagram m := fun _ => T.toUnorientedVirtualTangleDiagram
  have he : ∀ i x, (U i).edge ((U i).edge x) = x := fun i => (U i).edge_edge
  let R := A.glueSetoid fun i => (U i).edge
  let out : (Fin T.numCrossings × Fin 4) ⊕ Fin m → Remaining m fun i => Fin (U i).numCrossings × Fin 4 :=
    Sum.map (fun a => ⟨0, a⟩) id
  have hout : ∀ x, R (inl ⟨0, x⟩) (remainingIncl _ (out x)) := by
    rintro (a | j)
    · exact .refl _
    · exact .trans _ (inr (inl ⟨0, j⟩)) _ (.rel _ _ (.inr rfl)) (.rel _ _ (.inl (congrArg inr
        ((congrArg A.arc (harc j)).symm.trans (A.arc_arc (inr j))))))
  have hinj : Function.Injective out := by
    rintro (a | j) (b | i) he <;> simp [out] at he <;> simp [he]
  have hpartner : ∀ x, A.pathPartner he (fun i => (U i).edge_ne) (out x) = out (T.edge x) :=
    fun x => (A.pathPartner_eq_iff he _).2 ⟨fun h => T.edge_ne x (hinj h).symm,
      (A.mem_glueClass_iff he).2 (.trans _ _ _ (.symm _ _ (hout x))
        (.trans _ _ _ (.rel _ (inl ⟨0, T.edge x⟩) (.inl rfl)) (hout (T.edge x))))⟩
  have hloops : (A.loops fun i => (U i).edge).card = 0 := by
    refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun S hS => ?_)
    simp only [loops, Finset.mem_filter, Finset.mem_image] at hS
    obtain ⟨⟨x, -, rfl⟩, hmiss⟩ := hS
    suffices ∃ b, R x (remainingIncl _ b) from
      this.elim fun b hb => hmiss b ((A.mem_glueClass_iff he).2 hb)
    rcases x with ⟨i, x⟩ | ⟨i, j⟩ | o
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      exact ⟨_, hout x⟩
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      exact ⟨_, .trans _ _ _ (.rel _ _ (.inr rfl)) (hout (inr j))⟩
    · exact ⟨inr o, .refl _⟩
  refine ⟨?_, rfl, finCongr (by simp [ArcCode.orientedFill, ArcCode.fill]), fun c => ?_, fun x => ?_⟩
  · show A.numFreeCircles + ∑ i, (U i).numFreeCircles + _ = _
    rw [hfree, hloops, Fin.sum_univ_one]
    simp [U]
  · obtain ⟨⟨i, u⟩, rfl⟩ := (finSigmaFinEquiv (n := fun i => (U i).numCrossings)).surjective c
    obtain rfl : i = 0 := Subsingleton.elim _ _
    show T.isPositive _ = T.isPositive _
    refine congrArg T.isPositive (Fin.ext ?_)
    exact (finSigmaFinEquiv_apply (n := fun i => (U i).numCrossings) ⟨0, u⟩).trans (by simp)
  · obtain ⟨b, rfl⟩ := (fillPlaceEquiv (fun i => (U i).numCrossings) m).surjective x
    obtain ⟨y, rfl⟩ : ∃ y, out y = b := by
      rcases b with ⟨i, a⟩ | o
      · obtain rfl : i = 0 := Subsingleton.elim _ _
        exact ⟨inl a, rfl⟩
      · exact ⟨inr o, rfl⟩
    have key : ∀ y, Sum.map (Prod.map (finCongr (by simp [ArcCode.orientedFill, ArcCode.fill] :
        (A.orientedFill hd (fun _ => T) fun _ => rfl).numCrossings = T.numCrossings)) id) id
          (fillPlaceEquiv (fun i => (U i).numCrossings) m (out y)) = y := by
      rintro (⟨c, s⟩ | o)
      · refine congrArg inl (Prod.ext (Fin.ext ?_) rfl)
        exact (finSigmaFinEquiv_apply (n := fun i => (U i).numCrossings) ⟨0, c⟩).trans (by simp)
      · rfl
    refine (congrArg _ ((A.fillEdge_apply U (out y)).trans
      (congrArg _ (hpartner y)))).trans ((key _).trans ?_)
    exact congrArg T.edge (key y).symm

end ArcCode

end Canon

end
