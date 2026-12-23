import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.RadialStrips
import Canon.Other.Proofs.Lemmas.Knot.Tangle.AttachCrossing

/-!
# A block strip is an attached crossing

A code with a strip of one crossing in a block attached is the code with that crossing attached at
the two ends of the block.

## Main results

* `Canon.VirtualTangleDiagram.IsStripStep.exists_isIso_attachCrossing`.
-/

noncomputable section

namespace Canon.VirtualTangleDiagram

open Sum ArcCode

variable {m a : ℕ}

/-- The two ends of a block of two strands. -/
def blockEnds (h : a + 2 ≤ m) : Fin 2 ↪ Fin m :=
  ⟨blockIndex h, fun _ _ e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))⟩

/-- A code with a strip of one crossing in a block attached has, crossing for crossing, the edges
and directions of the code with the crossing attached at the ends of the block. -/
theorem IsStripStep.exists_isIso_attachCrossing {D D' : VirtualTangleDiagram m} {h : a + 2 ≤ m}
    {r : Fin 4} {p : Bool} {u : Fin (m + m) → Bool}
    {hb : (block h).IsDirected (fun _ => (stripCrossing r p).isInward) u}
    (hs : D'.IsStripStep D ((block h).orientedFill hb (fun _ => stripCrossing r p) fun _ => rfl)) :
    ∃ hdir : ∀ c, D.isInward (blockEnds h c) = slotLeaves p (innerSlot r c),
      D'.IsIso (D.attachCrossing (blockEnds h) r p hdir) := by
  obtain ⟨hd, hiso⟩ := hs
  set B := (block h).orientedFill hb (fun _ => stripCrossing r p) fun _ => rfl with hB
  -- the directions
  have hout : ∀ j, D'.isInward j = u (outerEnd j) := fun j => by
    have := hd (inr j)
    rw [show (attach m).arc (inr j) = inl ⟨1, outerEnd j⟩ from rfl] at this
    simpa [stripFamily, hB, isInward_orientedFill] using this.symm
  have hinn : ∀ j, u (innerEnd j) = !D.isInward j := fun j => by
    have := hd (inl ⟨0, j⟩)
    rw [show (attach m).arc (inl ⟨0, j⟩) = inl ⟨1, innerEnd j⟩ from rfl] at this
    simpa [stripFamily, hB, isInward_orientedFill] using this
  have hslot : ∀ x, (stripCrossing r p).isInward x = !slotLeaves p (stripSlot r x) :=
    (by decide : ∀ r p x, (stripCrossing r p).isInward x = !slotLeaves p (stripSlot r x)) r p
  have hub : ∀ c, u (outerEnd (blockIndex h c)) = !slotLeaves p (outerSlot r c) ∧
      u (innerEnd (blockIndex h c)) = !slotLeaves p (innerSlot r c) := fun c => by
    refine ⟨?_, ?_⟩
    · have := hb (inr (outerEnd (blockIndex h c)))
      rw [show (block h).arc (inr (outerEnd (blockIndex h c))) = _ from
        blockPairing_outerEnd_blockIndex h c] at this
      simpa [hslot] using this.symm
    · have := hb (inr (innerEnd (blockIndex h c)))
      rw [show (block h).arc (inr (innerEnd (blockIndex h c))) = _ from
        blockPairing_innerEnd_blockIndex h c] at this
      simpa [hslot] using this.symm
  have hus : ∀ j, (∀ c, j ≠ blockIndex h c) → u (innerEnd j) = !u (outerEnd j) := by
    intro j hj
    have := hb (inr (outerEnd j))
    rwa [show (block h).arc (inr (outerEnd j)) = _ from blockPairing_outerEnd h hj] at this
  have hdir : ∀ c, D.isInward (blockEnds h c) = slotLeaves p (innerSlot r c) := fun c => by
    show D.isInward (blockIndex h c) = _
    simpa [hinn] using (hub c).2
  refine ⟨hdir, hiso.trans ?_⟩
  set E := D.attachCrossing (blockEnds h) r p hdir
  have hne : ∀ j, (∀ c, j ≠ blockEnds h c) ↔ ∀ c, j ≠ blockIndex h c := fun _ => Iff.rfl
  let T : ∀ i, UnorientedVirtualTangleDiagram (attachHoles m i) :=
    fun i => (stripFamily D B i).toUnorientedVirtualTangleDiagram
  let A := fun i => Fin (T i).numCrossings × Fin 4
  let R := (attach m).glueSetoid fun i => (T i).edge
  have he : ∀ i x, (T i).edge ((T i).edge x) = x := fun i => (T i).edge_edge
  -- the edges of the strip
  let S : Fin 1 → UnorientedVirtualTangleDiagram (2 + 2) := fun _ =>
    (stripCrossing r p).toUnorientedVirtualTangleDiagram
  let σ : Fin 1 → Fin (2 + 2) → Fin 1 × Fin 4 := fun _ x => (0, stripSlot r x)
  have hσ : ∀ i x, (S i).edge (inr x) = inl (σ i x) := fun _ _ => rfl
  have hedge : ∀ x : Point (blockHoles 2) (m + m),
      B.edge (fillPlaceEquiv (fun _ : Fin 1 => 1) (m + m) (slotPlace S σ x)) =
        fillPlaceEquiv (fun _ : Fin 1 => 1) (m + m) (slotPlace S σ ((block h).arc x)) :=
    fun x => (block h).fillEdge_slotPlace S hσ x
  have hBo : ∀ c, B.edge (inr (outerEnd (blockIndex h c))) = inl ((0 : Fin 1), outerSlot r c) :=
    fun c => (hedge (inr (outerEnd (blockIndex h c)))).trans (by
      rw [show (block h).arc (inr (outerEnd (blockIndex h c))) = _ from
        blockPairing_outerEnd_blockIndex h c]
      rfl)
  have hBi : ∀ c, B.edge (inr (innerEnd (blockIndex h c))) = inl ((0 : Fin 1), innerSlot r c) :=
    fun c => (hedge (inr (innerEnd (blockIndex h c)))).trans (by
      rw [show (block h).arc (inr (innerEnd (blockIndex h c))) = _ from
        blockPairing_innerEnd_blockIndex h c]
      rfl)
  have hBs : ∀ j, (∀ c, j ≠ blockIndex h c) →
      B.edge (inr (outerEnd j)) = inr (innerEnd j) := fun j hj =>
    (hedge (inr (outerEnd j))).trans (by
      rw [show (block h).arc (inr (outerEnd j)) = _ from blockPairing_outerEnd h hj]
      rfl)
  -- the steps through the strip
  have bEdge : ∀ x, R (inl ⟨1, x⟩) (inl ⟨1, B.edge x⟩) := fun x => .rel _ _ (.inl rfl)
  have bRim : ∀ j, R (inr (inr j)) (inl ⟨1, inr (outerEnd j)⟩) := fun j =>
    .trans _ _ _ (.rel _ _ (.inl rfl)) (.symm _ _ (.rel _ _ (.inr rfl)))
  have bHole : ∀ j, R (inl ⟨0, inr j⟩) (inl ⟨1, inr (innerEnd j)⟩) := fun j =>
    .trans _ _ _ (.rel _ _ (.inr rfl))
      (.trans _ _ _ (.rel _ _ (.inl rfl)) (.symm _ _ (.rel _ _ (.inr rfl))))
  have bInner : ∀ c, R (inl ⟨0, inr (blockIndex h c)⟩)
      (inl ⟨1, inl ((0 : Fin 1), innerSlot r c)⟩) := fun c =>
    .trans _ _ _ (bHole _) (hBi c ▸ bEdge _)
  have bOuter : ∀ c, R (inr (inr (blockIndex h c)))
      (inl ⟨1, inl ((0 : Fin 1), outerSlot r c)⟩) := fun c =>
    .trans _ _ _ (bRim _) (hBo c ▸ bEdge _)
  have bStraight : ∀ j, (∀ c, j ≠ blockIndex h c) →
      R (inr (inr j)) (inl ⟨0, inr j⟩) := fun j hj =>
    .trans _ _ _ (bRim j) (.trans _ _ _ (hBs j hj ▸ bEdge _) (.symm _ _ (bHole j)))
  -- the places of the code with the crossing attached among those of the filled one
  let ψ : (Fin (D.numCrossings + 1) × Fin 4) ⊕ Fin m → Remaining m A :=
    Sum.elim (fun y => Fin.lastCases (inl ⟨1, ((0 : Fin 1), y.2)⟩)
      (fun x => inl ⟨0, (x, y.2)⟩) y.1) inr
  have hψlast : ∀ s, ψ (inl (Fin.last _, s)) = inl ⟨1, ((0 : Fin 1), s)⟩ :=
    fun s => by simp [ψ]
  have hψcast : ∀ x s, ψ (inl (Fin.castSucc x, s)) = inl ⟨0, (x, s)⟩ :=
    fun x s => by simp [ψ]
  have hπ : ∀ x, R (remainingIncl _ (ψ (attachPlace D (blockEnds h) r x)))
      (inl ⟨0, x⟩) := by
    rintro (⟨y, s⟩ | j)
    · show R (remainingIncl _ (ψ (inl (y.castSucc, s)))) _
      rw [hψcast]
      exact .refl _
    · obtain ⟨c, rfl⟩ | hj := exists_blockIndex h j
      · rw [show attachPlace D (blockEnds h) r (inr (blockIndex h c)) = _ from attachPlace_end c,
          hψlast]
        exact .symm _ _ (bInner c)
      · rw [attachPlace_of_ne ((hne j).2 hj)]
        exact bStraight j hj
  have hrel : ∀ z, R (remainingIncl _ (ψ z)) (remainingIncl _ (ψ (E.edge z))) := fun z => by
    show R _ (remainingIncl _ (ψ (attachEdge D (blockEnds h) r z)))
    obtain ⟨x, rfl⟩ | ⟨c, rfl | rfl⟩ :=
      exists_attachPlace (D := D) (e := blockEnds h) (r := r) z
    · rw [attachEdge_attachPlace]
      exact .trans _ _ _ (hπ x) (.trans _ _ _ (.rel _ _ (.inl rfl)) (.symm _ _ (hπ _)))
    · rw [attachEdge_outerSlot, hψlast]
      exact .symm _ _ (bOuter c)
    · rw [attachEdge_end, hψlast]
      exact bOuter c
  have hψinj : Function.Injective ψ := by
    rintro (⟨y, s⟩ | j) (⟨y', s'⟩ | j') e
    · induction y using Fin.lastCases with
      | last =>
        induction y' using Fin.lastCases with
        | last => simp [ψ] at e; obtain ⟨-, rfl⟩ := Prod.mk.inj e; rfl
        | cast y' => simp [ψ] at e
      | cast y =>
        induction y' using Fin.lastCases with
        | last => simp [ψ] at e
        | cast y' =>
          simp [ψ] at e
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
          rfl
    · induction y using Fin.lastCases <;> simp [ψ] at e
    · induction y' using Fin.lastCases <;> simp [ψ] at e
    · simp [ψ] at e
      rw [e]
  have hpartner : ∀ z, (attach m).pathPartner he (fun i => (T i).edge_ne) (ψ z) =
      ψ (E.edge z) :=
    fun z => ((attach m).pathPartner_eq_iff he fun i => (T i).edge_ne).2
      ⟨fun e => E.edge_ne z (hψinj e).symm, ((attach m).mem_glueClass_iff he).2 (hrel z)⟩
  -- no curve closes up
  have hloops : ((attach m).loops fun i => (T i).edge).card = 0 := by
    rw [Finset.card_eq_zero]
    refine Finset.eq_empty_of_forall_notMem fun S hS => ?_
    simp only [loops, Finset.mem_filter, Finset.mem_image] at hS
    obtain ⟨⟨x, -, rfl⟩, hfree⟩ := hS
    suffices ∃ a, R x (remainingIncl (attachHoles m) a) from
      this.elim fun a ha => hfree a (((attach m).mem_glueClass_iff he).2 ha)
    have hrim : ∀ o, ∃ a, R (inl ⟨1, inr o⟩) (remainingIncl (attachHoles m) a) := by
      intro o
      obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := exists_end (m := m) o
      · exact ⟨inr j, .symm _ _ (bRim j)⟩
      · exact ⟨ψ (attachPlace D (blockEnds h) r (inr j)),
          .trans _ _ _ (.symm _ _ (bHole j)) (.symm _ _ (hπ (inr j)))⟩
    rcases x with ⟨i, z | o⟩ | ⟨i, o⟩ | o
    · exact ⟨inl ⟨i, z⟩, .refl _⟩
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      exacts [⟨_, .symm _ _ (hπ (inr o))⟩, hrim o]
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact ⟨_, .trans _ _ _ (.symm _ _ (.rel _ _ (.inr rfl))) (.symm _ _ (hπ (inr o)))⟩
      · exact (hrim o).imp fun a ha => .trans _ _ _ (.symm _ _ (.rel _ _ (.inr rfl))) ha
    · exact ⟨inr o, .refl _⟩
  have hN : D.numCrossings + 1 = ∑ i, (T i).numCrossings :=
    (Fin.sum_univ_two fun i => (T i).numCrossings).symm
  have hplace : ∀ z, Sum.map (Prod.map (finCongr hN) id) id z =
      fillPlaceEquiv (fun i => (T i).numCrossings) m (ψ z) := by
    rintro (⟨y, s⟩ | j)
    · induction y using Fin.lastCases with
      | last =>
        rw [hψlast]
        exact congrArg inl (Prod.ext (Fin.ext (by simp [finSigmaFinEquiv_apply]; rfl)) rfl)
      | cast y =>
        rw [hψcast]
        exact congrArg inl (Prod.ext (Fin.ext (by simp [finSigmaFinEquiv_apply])) rfl)
    · rfl
  refine IsIso.symm ⟨?_, ?_, finCongr hN, fun c => ?_, fun z => ?_⟩
  · show D.numFreeCircles = (attach m).numFreeCircles + ∑ i, (T i).numFreeCircles + _
    have hfree : B.numFreeCircles = 0 := by
      show (block h).numFreeCircles + ∑ i : Fin 1, (S i).numFreeCircles + _ = 0
      rw [(block h).card_loops_eq_zero_of_slots S hσ]
      rfl
    rw [Fin.sum_univ_two, show (T 1).numFreeCircles = 0 from hfree, hloops]
    show _ = 0 + (D.numFreeCircles + 0) + 0
    omega
  · refine (funext fun j => ?_ : attachDirs D (blockEnds h) r p = D'.isInward)
    rw [hout]
    obtain ⟨c, rfl⟩ | hj := exists_blockIndex h j
    · rw [(hub c).1]
      fin_cases c
      · exact if_pos rfl
      · exact (if_neg ((blockEnds h).injective.ne (by decide : (1 : Fin 2) ≠ 0))).trans
          (if_pos rfl)
    · refine ((if_neg (hj 0)).trans (if_neg (hj 1))).trans ?_
      simpa [hinn] using hus j hj
  · have key : ∀ q : Σ i, Fin (T i).numCrossings,
        finSigmaFinEquiv q = finCongr hN c →
          (stripFamily D B q.1).isPositive q.2 = E.isPositive c := by
      rintro ⟨i, x⟩ hq
      have hv := congrArg Fin.val hq
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · obtain rfl : c = (x : Fin D.numCrossings).castSucc :=
          Fin.ext (by simp [finSigmaFinEquiv_apply] at hv; exact hv.symm)
        exact (Fin.snoc_castSucc (α := fun _ => Bool) (x := p) (p := D.isPositive) x).symm
      · obtain rfl : x = (⟨0, Nat.one_pos⟩ : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        obtain rfl : c = Fin.last _ :=
          Fin.ext (by simp [finSigmaFinEquiv_apply] at hv; exact hv.symm)
        exact (Fin.snoc_last (α := fun _ => Bool) p D.isPositive).symm
    exact key _ (Equiv.apply_symm_apply _ _)
  · show Sum.map (Prod.map (finCongr hN) id) id (E.edge z) =
      (attach m).fillEdge T (Sum.map (Prod.map (finCongr hN) id) id z)
    exact (hplace _).trans (((congrArg _ (hplace z)).trans
      (((attach m).fillEdge_apply T (ψ z)).trans (congrArg _ (hpartner z)))).symm)

end Canon.VirtualTangleDiagram
