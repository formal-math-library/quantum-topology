import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Engine.Induced
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Generators.Moves
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.InnerEquivalence
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StepMaps.ErasureInside
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StepMaps.FirstSecondMoves
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StepParity

/-!
# Step maps of first and second moves

A homotopy equivalence of a replacement made by a move, of the parity by which the resolutions
change, induces a map of the move and one of its inverse. For a loop and for a bigon the inside of
the replacement is a kink and a strand, or a bigon and two arcs, whose complexes are isomorphic up
to the shift of their crossings.

## Main results

* `exists_isStepMap_of_isHomotopyEquivalence`: maps from an equivalence;
* `exists_isStepMap_one`, `exists_isStepMap_two`: first and second moves have maps both ways.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open VirtualTangleDiagram

variable {D D' : LinkDiagram} {n : ℕ}

/-- An equivalence of a replacement made by a move gives maps of the move and of its inverse. -/
theorem exists_isStepMap_of_isHomotopyEquivalence {m : ReidemeisterMove D D'}
    {L : DiagramMatching D D'} (hL : L.IsMove m) {p : ZMod 2}
    (hp : resolutionParity D' - resolutionParity D = p)
    {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain} (hf : L.IsHomotopyEquivalence n p f) :
    (∃ φ, IsStepMap n (.move m) φ) ∧ ∃ φ, IsStepMap n (.unmove m) φ := by
  subst hp
  have hneg : resolutionParity D - resolutionParity D' =
      resolutionParity D' - resolutionParity D := by
    rw [CharTwo.sub_eq_add, CharTwo.sub_eq_add, add_comm]
  obtain ⟨hf₀, g, hg, h₁, h₂⟩ := hf
  obtain ⟨φ, hφ⟩ := hf₀.exists_induces (add_sub_cancel _ _)
  obtain ⟨ψ, hψ⟩ := hg.exists_induces (by rw [← hneg]; exact add_sub_cancel _ _)
  refine ⟨⟨φ, L, f, hL, ⟨hf₀, g, hg, h₁, h₂⟩, ?_⟩, ψ, L.symm, g, hL, ?_, ?_⟩
  · simpa [MovieStep.degree] using hφ
  · show L.symm.IsHomotopyEquivalence n _ g
    rw [hneg]
    exact ⟨hg, f, hf₀, h₂, h₁⟩
  · simpa [MovieStep.degree] using hψ

/-- Erasing `k` crossings changes the parity of the resolutions by `k`. -/
lemma resolutionParity_sub_of_isErasure {S : Finset (Fin D'.numCrossings)}
    {old : Fin D.numCrossings → Fin D'.numCrossings}
    (h : D'.IsErasure S D.toUnorientedDiagram old) :
    resolutionParity D' - resolutionParity D = (S.card : ZMod 2) := by
  have hk : D.toUnorientedDiagram.numComponents = D'.toUnorientedDiagram.numComponents :=
    h.numComponents_eq
  have hc : (D'.numCrossings : ZMod 2) = D.numCrossings + S.card := by
    rw [← Nat.cast_add]
    exact congrArg _ h.numCrossings_add.symm
  rw [resolutionParity_eq, resolutionParity_eq, ← hk]
  push_cast
  rw [hc]
  ring

section Inner

variable {b : ℕ} {T T' : VirtualTangleDiagram b} {L : DiagramMatching D D'}

/-- A replacement with the sides of a local move inside has an equivalence of the parity of their
crossings. -/
theorem exists_isHomotopyEquivalence_of_isShiftedComplex (hfree : T.numFreeCircles = 0)
    (hfree' : T'.numFreeCircles = 0)
    (I : InnerTangle L (Marking.onInnerEdges T) (Marking.onInnerEdges T'))
    (h : IsShiftedComplex n T' T) :
    ∃ f, L.IsHomotopyEquivalence n (T.numCrossings + T'.numCrossings : ZMod 2) f := by
  have : IsEmpty (Marking.onInnerEdges T).MarklessCircle := ⟨fun f => (hfree ▸ f.1).elim0⟩
  have : IsEmpty (Marking.onInnerEdges T').MarklessCircle := ⟨fun f => (hfree' ▸ f.1).elim0⟩
  obtain ⟨hε, H⟩ := h.symm T.isInward rfl
  exact I.exists_isHomotopyEquivalence_of_iso rfl hε (H _ _).some

end Inner

section Kink

variable (M : ReidemeisterOneData D D')

/-- A kink and a strand are the inside of the replacement of a curl. -/
theorem nonempty_innerTangle_kink
    {pt : Fin D.numFreeCircles → (kinkPassing M).FreeSlot ⊕ Fin D'.numFreeCircles}
    (hbase : ∀ a, ∃! z, (kinkPassing M).next.SameCycle ((kinkPassing M).firstName pt z) a) :
    Nonempty (InnerTangle (kinkReplacement M hbase)
      (Marking.onInnerEdges (oneStrand ((kinkAt M.s).isInward 0)))
      (Marking.onInnerEdges (kinkAt M.s))) := by
  let e : Fin 1 ↪ Fin D'.numCrossings := ⟨fun _ => M.crossing, fun _ _ _ => Subsingleton.elim _ _⟩
  have hedge' : D'.edge (M.crossing, M.s + 1) = (M.crossing, M.s) := by
    rw [← edge_loop M, D'.edge_edge]
  have hend : ∀ r, (kinkPassing M).IsEnd (M.crossing, r) ↔ r = M.s ∨ r = M.s + 1 := fun r => by
    show IsSideEnd _ _ ↔ _
    simp only [IsSideEnd, List.mem_singleton]
    exact or_congr (by simp) ⟨fun h => by
        have := congrArg D'.edge h
        rw [D'.edge_edge, edge_loop M] at this
        exact (Prod.ext_iff.1 this).2,
      fun h => h ▸ hedge'⟩
  refine Passing.nonempty_innerTangle (T' := kinkAt M.s) _ rfl rfl rfl ?_ e ?_ ?_ (kinkEnds M.s)
    (fun _ => rfl) (fun a a' h => ?_) (fun a j h => ?_) (fun i j h => ?_)
  · funext j
    fin_cases j
    exacts [rfl, (isInward_kinkAt_one M.s).symm]
  · exact fun c => Finset.mem_singleton.trans
      ⟨fun h => ⟨(0 : Fin 1), h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
  · exact fun _ => LinkDiagram.isPositive_of_isKink M.isKink
  · change kinkSlots M.s a = .inl a' at h
    have hcases := (by decide : ∀ (s : Fin 4) (a a' : Fin 1 × Fin 4), kinkSlots s a = .inl a' →
      a.2 = s ∧ a'.2 = s + 1 ∨ a.2 = s + 1 ∧ a'.2 = s) M.s a a' h
    show D'.edge (M.crossing, a.2) = (M.crossing, a'.2) ∧
      (kinkPassing M).IsEnd (M.crossing, a.2)
    rcases hcases with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂, hend]
    exacts [⟨edge_loop M, .inl rfl⟩, ⟨hedge', .inr rfl⟩]
  · change kinkSlots M.s a = .inr j at h
    show ¬ (kinkPassing M).IsEnd (M.crossing, a.2)
    rw [hend]
    exact (by decide : ∀ (s : Fin 4) (a : Fin 1 × Fin 4) (j : Fin 2), kinkSlots s a = .inr j →
      ¬ (a.2 = s ∨ a.2 = s + 1)) M.s a j h
  · change Sum.inr (![1, 0] i) = Sum.inr j at h
    obtain rfl := Sum.inr.inj h
    show D'.opposite (D'.edge (D'.opposite (M.crossing, (kinkEnds M.s i).2))) =
      (M.crossing, (kinkEnds M.s (![1, 0] i)).2)
    fin_cases i
    · show D'.opposite (D'.edge (M.crossing, M.s + 2 + 2)) = (M.crossing, M.s + 3)
      rw [(by decide : ∀ r : Fin 4, r + 2 + 2 = r) M.s, edge_loop M]
      exact congrArg (Prod.mk _) ((by decide : ∀ r : Fin 4, r + 1 + 2 = r + 3) M.s)
    · show D'.opposite (D'.edge (M.crossing, M.s + 3 + 2)) = (M.crossing, M.s + 2)
      rw [(by decide : ∀ r : Fin 4, r + 3 + 2 = r + 1) M.s, hedge']
      rfl

/-- A first move and its inverse have step maps. -/
theorem exists_isStepMap_one (hn : 0 < n) :
    (∃ φ, IsStepMap n (.move (.one M)) φ) ∧ ∃ φ, IsStepMap n (.unmove (.one M)) φ := by
  obtain ⟨pt, hbase, hpoint⟩ := exists_firstNames_one M
  obtain ⟨I⟩ := nonempty_innerTangle_kink M hbase
  obtain ⟨f, hf⟩ := exists_isHomotopyEquivalence_of_isShiftedComplex rfl rfl I
    (IsShiftedComplex.kinkAt hn M.s)
  refine exists_isStepMap_of_isHomotopyEquivalence (isMove_kinkReplacement M hbase hpoint) ?_ hf
  rw [resolutionParity_sub_of_isErasure M.isErasure, Finset.card_singleton]
  show ((1 : ℕ) : ZMod 2) = ((0 : ℕ) : ZMod 2) + ((1 : ℕ) : ZMod 2)
  simp

end Kink

section Bigon

variable (M : ReidemeisterTwoData D D')

/-- The signs and slots of a bigon of a diagram fit. -/
lemma isBigonShape :
    IsBigonShape (D'.isPositive M.crossingA) (D'.isPositive M.crossingB) M.s M.t := by
  have h₁ := D'.isOutgoing_edge (M.crossingA, M.s)
  have h₂ := D'.isOutgoing_edge (M.crossingA, M.s + 3)
  rw [show D'.edge (M.crossingA, M.s) = (M.crossingB, M.t) from M.isBigon.2.1] at h₁
  rw [show D'.edge (M.crossingA, M.s + 3) = (M.crossingB, M.t + 1) from M.isBigon.2.2.1] at h₂
  exact ⟨M.isBigon.2.2.2, h₁, h₂⟩

/-- The code of the bigon. -/
abbrev bigonCode : VirtualTangleDiagram 4 :=
  bigonAt (D'.isPositive M.crossingA) (D'.isPositive M.crossingB) M.s M.t (isBigonShape M)

/-- A bigon and two arcs are the inside of the replacement of a bigon. -/
theorem nonempty_innerTangle_bigon
    {pt : Fin D.numFreeCircles → (bigonPassing M).FreeSlot ⊕ Fin D'.numFreeCircles}
    (hbase : ∀ a, ∃! z, (bigonPassing M).next.SameCycle ((bigonPassing M).firstName pt z) a) :
    Nonempty (InnerTangle (bigonReplacement M hbase)
      (Marking.onInnerEdges (arcsPair ((bigonCode M).isInward 0) ((bigonCode M).isInward 1)))
      (Marking.onInnerEdges (bigonCode M))) := by
  have hne : M.crossingA ≠ M.crossingB := M.isBigon.1
  let e : Fin 2 ↪ Fin D'.numCrossings := ⟨![M.crossingA, M.crossingB], fun i j h => by
    fin_cases i <;> fin_cases j <;> simp at h <;> first | rfl | exact absurd h hne |
      exact absurd h.symm hne⟩
  have h₁ : D'.edge (M.crossingA, M.s) = (M.crossingB, M.t) := M.isBigon.2.1
  have h₂ : D'.edge (M.crossingA, M.s + 3) = (M.crossingB, M.t + 1) := M.isBigon.2.2.1
  have h₁' : D'.edge (M.crossingB, M.t) = (M.crossingA, M.s) := by rw [← h₁, D'.edge_edge]
  have h₂' : D'.edge (M.crossingB, M.t + 1) = (M.crossingA, M.s + 3) := by
    rw [← h₂, D'.edge_edge]
  refine Passing.nonempty_innerTangle (T' := bigonCode M) _ rfl rfl rfl ?_ e ?_ ?_
    (bigonEnds M.s M.t) (fun _ => rfl) (fun a a' h => ?_) (fun a j h => ?_) (fun i j h => ?_)
  · exact isInward_bigonAt _ _ _ _ _
  · intro c
    show c ∈ ({M.crossingA, M.crossingB} : Finset _) ↔ ∃ x : Fin 2, e x = c
    rw [Fin.exists_fin_two, Finset.mem_insert, Finset.mem_singleton]
    exact or_congr eq_comm eq_comm
  · intro x
    fin_cases x <;> rfl
  · change bigonSlots M.s M.t a = .inl a' at h
    show D'.edge (e a.1, a.2) = (e a'.1, a'.2) ∧ (bigonPassing M).IsEnd (e a.1, a.2)
    have hcases := (by decide +kernel : ∀ (s t : Fin 4) (a a' : Fin 2 × Fin 4),
      bigonSlots s t a = .inl a' → (a = (0, s) ∧ a' = (1, t)) ∨ (a = (0, s + 3) ∧ a' = (1, t + 1)) ∨
        (a = (1, t) ∧ a' = (0, s)) ∨ (a = (1, t + 1) ∧ a' = (0, s + 3))) M.s M.t a a' h
    have hend := isSideEnd_bigon_iff M
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨h₁, (hend _).2 (.inl ⟨rfl, .inl rfl⟩)⟩, ⟨h₂, (hend _).2 (.inl ⟨rfl, .inr rfl⟩)⟩,
      ⟨h₁', (hend _).2 (.inr ⟨rfl, .inl rfl⟩)⟩, ⟨h₂', (hend _).2 (.inr ⟨rfl, .inr rfl⟩)⟩]
  · change bigonSlots M.s M.t a = .inr j at h
    have hcases := (by decide +kernel : ∀ (s t : Fin 4) (a : Fin 2 × Fin 4) (j : Fin 4),
      bigonSlots s t a = .inr j → (a.1 = 0 ∧ a.2 ≠ s ∧ a.2 ≠ s + 3) ∨
        (a.1 = 1 ∧ a.2 ≠ t ∧ a.2 ≠ t + 1)) M.s M.t a j h
    show ¬ (bigonPassing M).IsEnd (e a.1, a.2)
    refine fun hE => ?_
    rcases (isSideEnd_bigon_iff M _).1 hE with ⟨hc, hr⟩ | ⟨hc, hr⟩ <;>
      rcases hcases with ⟨ha, h₃, h₄⟩ | ⟨ha, h₃, h₄⟩ <;> simp only [ha] at hc
    exacts [hr.elim h₃ h₄, hne hc.symm, hne hc, hr.elim h₃ h₄]
  · change Sum.inr (![3, 2, 1, 0] i) = Sum.inr j at h
    obtain rfl := Sum.inr.inj h
    show D'.opposite (D'.edge (D'.opposite (e (bigonEnds M.s M.t i).1, (bigonEnds M.s M.t i).2))) =
      (e (bigonEnds M.s M.t (![3, 2, 1, 0] i)).1, (bigonEnds M.s M.t (![3, 2, 1, 0] i)).2)
    fin_cases i
    · show D'.opposite (D'.edge (M.crossingA, M.s + 1 + 2)) = (M.crossingB, M.t + 3)
      rw [(by decide : ∀ r : Fin 4, r + 1 + 2 = r + 3) M.s, h₂]
      exact congrArg (Prod.mk _) ((by decide : ∀ r : Fin 4, r + 1 + 2 = r + 3) M.t)
    · show D'.opposite (D'.edge (M.crossingA, M.s + 2 + 2)) = (M.crossingB, M.t + 2)
      rw [(by decide : ∀ r : Fin 4, r + 2 + 2 = r) M.s, h₁]
      rfl
    · show D'.opposite (D'.edge (M.crossingB, M.t + 2 + 2)) = (M.crossingA, M.s + 2)
      rw [(by decide : ∀ r : Fin 4, r + 2 + 2 = r) M.t, h₁']
      rfl
    · show D'.opposite (D'.edge (M.crossingB, M.t + 3 + 2)) = (M.crossingA, M.s + 1)
      rw [(by decide : ∀ r : Fin 4, r + 3 + 2 = r + 1) M.t, h₂']
      exact congrArg (Prod.mk _) ((by decide : ∀ r : Fin 4, r + 3 + 2 = r + 1) M.s)

/-- A second move and its inverse have step maps. -/
theorem exists_isStepMap_two (hn : 0 < n) :
    (∃ φ, IsStepMap n (.move (.two M)) φ) ∧ ∃ φ, IsStepMap n (.unmove (.two M)) φ := by
  obtain ⟨pt, hbase, hpoint⟩ := exists_firstNames_two M
  obtain ⟨I⟩ := nonempty_innerTangle_bigon M hbase
  obtain ⟨f, hf⟩ := exists_isHomotopyEquivalence_of_isShiftedComplex (n := n) rfl rfl I
    ((em _).elim (IsShiftedComplex.bigonAt_of_parallel n (isBigonShape M))
      (IsShiftedComplex.bigonAt_of_antiparallel hn (isBigonShape M)))
  refine exists_isStepMap_of_isHomotopyEquivalence (isMove_bigonReplacement M hbase hpoint) ?_ hf
  rw [resolutionParity_sub_of_isErasure M.isErasure, Finset.card_pair M.isBigon.1]
  show ((2 : ℕ) : ZMod 2) = ((0 : ℕ) : ZMod 2) + ((2 : ℕ) : ZMod 2)
  simp

end Bigon

end Canon.LinkHomology.KhovanovRozansky
