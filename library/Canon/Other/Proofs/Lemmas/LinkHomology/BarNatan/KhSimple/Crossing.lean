import Canon.Other.Proofs.Lemmas.Knot.Tangle.FillSlots
import Canon.Other.Proofs.Lemmas.Knot.Tangle.LocalMove
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.BlockComplex
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Diagrams

/-!
# Strips of one crossing cancel

A crossing of two strands, in any rotation and of either sign, is a strip on two strands. Stacked
with the opposite crossing it makes a bigon with one strand over, which the second move takes out;
so the two strips cancel, also as a block of neighbouring strands of a wider strip
(Bar-Natan, Lemma 8.9).
-/

noncomputable section

namespace Canon.VirtualTangleDiagram

open Sum

/-- The strip of one crossing of sign `p`, with slot `r` at the first outer end. -/
def stripCrossing (r : Fin 4) (p : Bool) : VirtualTangleDiagram (2 + 2) :=
  ofSlotTable 1 (fun _ => p) (fun a => inr (a.2 - r)) (fun j => (0, j + r))
    (by revert r; decide) (by revert r; decide) (by revert r; decide) (by revert r p; decide)

/-- A crossing in a disc is planar. -/
theorem isPlanar_stripCrossing (r : Fin 4) (p : Bool) : (stripCrossing r p).IsPlanar := by
  revert r p
  unfold UnorientedVirtualTangleDiagram.IsPlanar
  decide +kernel

variable {b N : ℕ} {D D' : VirtualTangleDiagram b}

/-- A bigon made of all crossings is taken out if running straight through them joins the ends as
the diagram without crossings does, with as many strands. The edges are given by the functions
`F` and `F'`. -/
theorem isReidemeisterTwo_of_edges (hN : D.numCrossings = N) (hN' : D'.numCrossings = 0)
    (hin : D'.isInward = D.isInward) (F : (Fin N × Fin 4) ⊕ Fin b → (Fin N × Fin 4) ⊕ Fin b)
    (hF : ∀ y, D.edge (Sum.map (Prod.map (Fin.cast hN.symm) id) id y) =
      Sum.map (Prod.map (Fin.cast hN.symm) id) id (F y))
    (F' : Fin b → Fin b) (hF' : ∀ o, D'.edge (inr o) = inr (F' o)) (c d : Fin N) (s t : Fin 4)
    (hk : c ≠ d ∧ F (inl (c, s)) = inl (d, t) ∧ F (inl (c, s + 3)) = inl (d, t + 1) ∧
      (s : ℕ) % 2 = (t : ℕ) % 2)
    (hall : ∀ x, x = c ∨ x = d)
    (hstrands : (∀ o, inr (F' o) ∈
        closureUnder F (Sum.elim (fun a => inl (a.1, a.2 + 2)) inr) (inr o)) ∧
      numClassesUnder (α := (Fin 0 × Fin 4) ⊕ Fin b) (Sum.map id F') id =
        numClassesUnder F (Sum.elim (fun a => inl (a.1, a.2 + 2)) inr))
    (hcircles : D'.numFreeCircles = D.numFreeCircles) : D.IsReidemeisterTwo D' := by
  obtain ⟨⟨n, f, edge, edge_edge, edge_ne⟩, sign, inward, out⟩ := D
  obtain ⟨⟨n', f', edge', edge_edge', edge_ne'⟩, sign', inward', out'⟩ := D'
  obtain ⟨hcl, hclasses⟩ := hstrands
  dsimp only at hN hN' F hF F' hF' hk hall hcl hclasses hcircles hin
  subst hN hN'
  have hE : ⇑edge = F := funext fun y => by simpa using hF y
  have hE' : ⇑edge' = Sum.map id F' := funext fun y => by
    rcases y with ⟨x, _⟩ | o
    exacts [x.elim0, hF' o]
  subst hE
  have hmem : ∀ x, x ∈ ({c, d} : Finset (Fin n)) := fun x => by simpa using hall x
  have hsum : ∀ g : (Fin n × Fin 4) → (Fin n × Fin 4) ⊕ Fin b, ∀ h : (Fin n × Fin 4) ⊕ Fin b →
      (Fin n × Fin 4) ⊕ Fin b, (∀ a, h (inl a) = g a) → (∀ o, h (inr o) = inr o) →
      h = Sum.elim g inr := fun g h h₁ h₂ => funext fun y => by
    rcases y with a | o
    exacts [h₁ a, h₂ o]
  refine ⟨hin, c, d, s, t, fun x => x.elim0, hk, ⟨fun x => x.elim0,
    fun x => iff_of_false (fun ⟨y, _⟩ => y.elim0) (not_not.2 (hmem x)), fun x => ?_, ?_⟩,
    fun x => x.elim0⟩
  · rcases x with ⟨x, _⟩ | o
    · exact x.elim0
    rw [hsum (fun a => inl (a.1, a.2 + 2))
        (UnorientedVirtualTangleDiagram.passThrough ⟨n, f, edge, edge_edge, edge_ne⟩ {c, d})
        (fun a => if_pos (hmem a.1)) fun _ => rfl,
      show edge' (inr o) = inr (F' o) from hF' o]
    exact hcl o
  · unfold UnorientedVirtualTangleDiagram.numComponents
    dsimp only
    rw [hcircles, hE', hsum (fun a => inl (a.1, a.2 + 2))
        (UnorientedVirtualTangleDiagram.opposite ⟨n, f, edge, edge_edge, edge_ne⟩) (fun _ => rfl)
        fun _ => rfl, ← hclasses]
    congr 2
    funext y
    rcases y with ⟨x, _⟩ | o
    exacts [x.elim0, rfl]

end Canon.VirtualTangleDiagram

namespace Canon.BarNatan

open CategoryTheory ArcCode VirtualTangleDiagram Sum

/-- A crossing and, around it, the one that cancels it. -/
def crossingPair (r : Fin 4) (p : Bool) : ∀ i, VirtualTangleDiagram (stackHoles 2 i)
  | 0 => stripCrossing r p
  | 1 => stripCrossing r.rev (!p)

theorem isPlanar_crossingPair (r : Fin 4) (p : Bool) : ∀ i, (crossingPair r p i).IsPlanar
  | 0 => isPlanar_stripCrossing _ _
  | 1 => isPlanar_stripCrossing _ _

/-- The directions at the rim of the two crossings. -/
def crossingPairEnds (r : Fin 4) (p : Bool) : Fin (2 + 2) → Bool :=
  endCases (fun j => (stripCrossing r.rev (!p)).isInward (outerEnd j))
    (fun j => (stripCrossing r p).isInward (innerEnd j))

theorem isDirected_stack_crossingPair (r : Fin 4) (p : Bool) :
    (stack 2).IsDirected (fun i => (crossingPair r p i).isInward) (crossingPairEnds r p) := by
  unfold ArcCode.IsDirected
  revert r p
  decide +kernel

theorem isDirected_straight_crossingPair (r : Fin 4) (p : Bool) :
    (straight 2).IsDirected (s := fun i : Fin 0 => i.elim0) (crossingPairEnds r p) := by
  unfold ArcCode.IsDirected
  revert r p
  decide +kernel

/-- The edges of the two crossings joined: a bigon, whose ends run round it from the opposite
side. -/
def crossingPairEdge (r : Fin 4) :
    (Fin 2 × Fin 4) ⊕ Fin (2 + 2) → (Fin 2 × Fin 4) ⊕ Fin (2 + 2)
  | inl a => Sum.map id (· + 2) (bigonSlots (r + 1) (r.rev + 2) a)
  | inr o => inl (bigonEnds (r + 1) (r.rev + 2) (o + 2))

/-- The slot behind a marked point, the crossing inside numbered first. -/
def crossingPairPlace (r : Fin 4) : Point (stackHoles 2) (2 + 2) → (Fin 2 × Fin 4) ⊕ Fin (2 + 2)
  | inl ⟨0, (j : Fin 4)⟩ => inl (0, j + r)
  | inl ⟨1, (j : Fin 4)⟩ => inl (1, j + r.rev)
  | inr o => inr o

theorem surjective_crossingPairPlace (r : Fin 4) : Function.Surjective (crossingPairPlace r) := by
  unfold Function.Surjective
  revert r
  decide +kernel

theorem crossingPairPlace_arc (r : Fin 4) (x : Point (stackHoles 2) (2 + 2)) :
    crossingPairPlace r ((stack 2).arc x) = crossingPairEdge r (crossingPairPlace r x) := by
  revert r x
  decide +kernel

/-- The bigon: its two sides, and its corners on strands of one kind. -/
theorem crossingPairEdge_bigon (r : Fin 4) :
    crossingPairEdge r (inl (0, r + 1)) = inl (1, r.rev + 2) ∧
      crossingPairEdge r (inl (0, r + 1 + 3)) = inl (1, r.rev + 2 + 1) ∧
      ((r + 1 : Fin 4) : ℕ) % 2 = ((r.rev + 2 : Fin 4) : ℕ) % 2 := by
  revert r
  decide

/-- Running straight through both crossings joins the ends as the straight strip does, and gives
as many strands. -/
theorem crossingPairEdge_strands (r : Fin 4) :
    (∀ o : Fin (2 + 2), (inr ((endCases (m := 2) innerEnd outerEnd o) : Fin (2 + 2)) :
      (Fin 2 × Fin 4) ⊕ Fin (2 + 2)) ∈
        closureUnder (crossingPairEdge r) (Sum.elim (fun a => inl (a.1, a.2 + 2)) inr) (inr o)) ∧
    numClassesUnder (α := (Fin 0 × Fin 4) ⊕ Fin (2 + 2))
        (Sum.map id fun o : Fin (2 + 2) => endCases (m := 2) innerEnd outerEnd o) id =
      numClassesUnder (crossingPairEdge r) (Sum.elim (fun a => inl (a.1, a.2 + 2)) inr) := by
  revert r
  decide +kernel

/-- The two crossings make a bigon with one strand over, which the second move takes out. -/
theorem isReidemeisterTwo_crossingPair (r : Fin 4) (p : Bool) :
    ((stack 2).orientedFill (isDirected_stack_crossingPair r p) (crossingPair r p)
        fun _ => rfl).IsReidemeisterTwo
      ((straight 2).orientedFill (isDirected_straight_crossingPair r p) (fun i => i.elim0)
        fun i => i.elim0) := by
  let T : ∀ i, UnorientedVirtualTangleDiagram (stackHoles 2 i) :=
    fun i => (crossingPair r p i).toUnorientedVirtualTangleDiagram
  let σ : ∀ i, Fin (stackHoles 2 i) → Fin (T i).numCrossings × Fin 4
    | 0 => fun (j : Fin 4) => ((0 : Fin 1), j + r)
    | 1 => fun (j : Fin 4) => ((0 : Fin 1), j + r.rev)
  have hσ : ∀ i j, (T i).edge (inr j) = inl (σ i j) := fun
    | 0, _ => rfl
    | 1, _ => rfl
  have hplace : ∀ x, (fillPlaceEquiv _ _ (slotPlace T σ x) : (Fin 2 × Fin 4) ⊕ Fin (2 + 2)) =
      crossingPairPlace r x := by
    rintro (⟨i, j⟩ | o)
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · rfl
      · rfl
    · rfl
  have hedge : ∀ y : (Fin 2 × Fin 4) ⊕ Fin (2 + 2),
      ((stack 2).fillEdge T y : (Fin 2 × Fin 4) ⊕ Fin (2 + 2)) = crossingPairEdge r y := by
    intro y
    obtain ⟨x, rfl⟩ := surjective_crossingPairPlace r y
    exact (congrArg _ (hplace x).symm).trans
      (((stack 2).fillEdge_slotPlace T hσ x).trans ((hplace _).trans (crossingPairPlace_arc r x)))
  let S : ∀ i : Fin 0, UnorientedVirtualTangleDiagram (noHoles i) := fun i =>
    (i.elim0 : VirtualTangleDiagram (noHoles i)).toUnorientedVirtualTangleDiagram
  have hline : ∀ y : (Fin 0 × Fin 4) ⊕ Fin (2 + 2),
      ((straight 2).fillEdge S y : (Fin 0 × Fin 4) ⊕ Fin (2 + 2)) =
        Sum.map id (fun o : Fin (2 + 2) => endCases (m := 2) innerEnd outerEnd o) y := by
    rintro (⟨x, _⟩ | o)
    · exact x.elim0
    · exact (straight 2).fillEdge_slotPlace S (σ := fun i => i.elim0) (fun i => i.elim0) (inr o)
  refine isReidemeisterTwo_of_edges (N := 2) rfl rfl rfl (crossingPairEdge r) ?_
    (fun o => endCases (m := 2) innerEnd outerEnd o) (fun o => hline (inr o)) 0 1 (r + 1)
    (r.rev + 2) ⟨by decide, crossingPairEdge_bigon r⟩
    (by decide : ∀ c : Fin 2, c = 0 ∨ c = 1) (crossingPairEdge_strands r) ?_
  · intro y
    have hcast : ∀ (h : 2 = 2) (z : (Fin 2 × Fin 4) ⊕ Fin (2 + 2)),
        Sum.map (Prod.map (Fin.cast h) id) id z = z := by
      rintro h (⟨_, _⟩ | _) <;> rfl
    exact (congrArg _ (hcast _ y)).trans ((hedge y).trans (hcast _ _).symm)
  · show 0 + _ + ((straight 2).loops fun i => (S i).edge).card =
      0 + _ + ((stack 2).loops fun i => (T i).edge).card
    rw [(stack 2).card_loops_eq_zero_of_slots T hσ,
      (straight 2).card_loops_eq_zero_of_slots S (σ := fun i => i.elim0) fun i => i.elim0]
    rfl

/-- A crossing and the opposite one around it cancel. -/
theorem areEquivalentInDegreeZero_stack_crossing (r : Fin 4) (p : Bool) :
    AreEquivalentInDegreeZero (straightComplex ℤ 2)
      (stackComplex ((stripCrossing r p).bracket ℤ (isPlanar_stripCrossing r p))
        ((stripCrossing r.rev (!p)).bracket ℤ (isPlanar_stripCrossing r.rev (!p)))) :=
  areEquivalentInDegreeZero_straightComplex (stack 2) (isDirected_stack_crossingPair r p) rfl
    (straight 2) (isDirected_straight_crossingPair r p) rfl (crossingPair r p) (fun _ => rfl)
    (isPlanar_crossingPair r p) (fun i => i.elim0) (fun i => i.elim0)
    (isReidemeisterTwo_crossingPair r p)

/-- Crossings of two neighbouring strands of a wider strip cancel. -/
theorem areEquivalentInDegreeZero_stack_blockCrossing {m a : ℕ} (h : a + 2 ≤ m) (r : Fin 4)
    (p : Bool) :
    AreEquivalentInDegreeZero (straightComplex ℤ m)
      (stackComplex (blockComplex h ((stripCrossing r p).bracket ℤ (isPlanar_stripCrossing r p)))
        (blockComplex h
          ((stripCrossing r.rev (!p)).bracket ℤ (isPlanar_stripCrossing r.rev (!p))))) :=
  (areEquivalentInDegreeZero_stack_crossing r p).straightComplex_stack_block h

end Canon.BarNatan

end
