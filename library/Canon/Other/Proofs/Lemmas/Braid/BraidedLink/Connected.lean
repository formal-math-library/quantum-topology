import Canon.Other.Proofs.Lemmas.Braid.BraidedLink.Alexander
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Braided
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Closure
import Canon.Other.Proofs.Lemmas.Knot.ProjectionComponents
import Canon.Other.Proofs.Lemmas.Knot.StateCircles
import Canon.Other.Proofs.Lemmas.KnotPolynomial.KauffmanBraid.Edges
import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# Connected diagrams of links

A link with a component has a connected planar diagram: the closure of a word in which every
generator occurs, which a word for a braid of the link becomes when cancelling pairs are appended.

## Main results

* `Canon.BraidWord.isConnected_closureDiagram`
* `Canon.Link.exists_represents_isConnected`
-/

noncomputable section

namespace Canon

namespace BraidWord

open UnorientedDiagram

variable {n : ℕ} (w : BraidWord n)

/-- The crossings that touch one position are in one piece of the closure diagram. -/
lemma rel_of_touches {c c' : Fin w.length} {p : Fin n} (h : w.Touches c p) (h' : w.Touches c' p)
    (s s' : Fin 4) :
    generatedSetoid w.closureDiagram.edge w.closureDiagram.turn (c, s) (c', s') := by
  classical
  set G := generatedSetoid w.closureDiagram.edge w.closureDiagram.turn
  have hturn : ∀ (d : Fin w.length) (a b : Fin 4), G (d, a) (d, b) := by
    intro d a b
    have step : ∀ a : Fin 4, G (d, a) (d, a + 1) := fun a => .rel _ _ (.inr rfl)
    have h0 : ∀ b : Fin 4, G (d, 0) (d, b) := by
      intro b
      fin_cases b
      exacts [.refl _, step 0, .trans _ _ _ (step 0) (step 1),
        .trans _ _ _ (step 0) (.trans _ _ _ (step 1) (step 2))]
    exact .trans _ _ _ (.symm _ _ (h0 a)) (h0 b)
  have hnext : ∀ (d : Fin w.length), w.Touches d p → ∀ a b : Fin 4,
      G (d, a) (w.nextCrossing p d, b) := by
    intro d hd a b
    set x : Fin w.length × Fin 4 :=
      (d, slotAt (w.get d).2 true (decide (p = BraidGroup.right (w.get d).1)))
    have he : (w.closureEdge x).1 = w.nextCrossing p d := by
      show (if w.slotIsOut x then w.nextCrossing (w.slotPos x) x.1
        else (w.nextCrossing (w.slotPos x)).symm x.1) = _
      rw [w.slotIsOut_mk, w.slotPos_mk hd]
      rfl
    refine .trans _ _ _ (hturn d a x.2) (.trans _ (w.closureEdge x) _ (.rel _ _ (.inl rfl)) ?_)
    generalize w.closureEdge x = y at he ⊢
    obtain ⟨y, t⟩ := y
    subst he
    exact hturn _ t b
  rcases eq_or_ne c c' with rfl | hne
  · exact hturn c s s'
  set l := (List.finRange w.length).filter fun d => w.Touches d p
  have hc : c ∈ l := by simp [l, h]
  have hc' : c' ∈ l := by simp [l, h']
  have hl : l.Nodup := (List.nodup_finRange _).filter _
  have hlen : 2 ≤ l.length := by
    rw [← List.toFinset_card_of_nodup hl]
    exact Finset.one_lt_card.2 ⟨c, List.mem_toFinset.2 hc, c', List.mem_toFinset.2 hc', hne⟩
  have hcyc : (w.nextCrossing p).SameCycle c c' :=
    (List.isCycle_formPerm hl hlen).sameCycle
      ((List.formPerm_apply_mem_ne_self_iff _ hl _ hc).2 hlen)
      ((List.formPerm_apply_mem_ne_self_iff _ hl _ hc').2 hlen)
  obtain ⟨k, rfl⟩ := hcyc.exists_nat_pow_eq
  clear hc' hne hcyc h'
  induction k generalizing s' with
  | zero => exact hturn c s s'
  | succ k ih =>
    have hk : w.Touches ((w.nextCrossing p ^ k) c) p := by
      clear ih s'
      induction k with
      | zero => exact h
      | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact w.touches_nextCrossing ih
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact .trans _ _ _ (ih 0) (hnext _ hk 0 s')

/-- A word in which every generator occurs has a connected closure diagram. -/
theorem isConnected_closureDiagram (hn : 0 < n)
    (hw : ∀ i, ∃ c : Fin w.length, (w.get c).1 = i) : w.closureDiagram.IsConnected := by
  classical
  have hpieces : w.closureDiagram.numPieces =
      Nat.card (Quotient (generatedSetoid w.closureDiagram.edge w.closureDiagram.turn)) +
        w.closureDiagram.numFreeCircles := by
    have hinj : Function.Injective w.closureDiagram.turn := fun a b h =>
      Prod.ext (congrArg Prod.fst h :) (add_right_cancel (congrArg Prod.snd h : a.2 + 1 = b.2 + 1))
    rw [UnorientedDiagram.numPieces,
      numClassesUnder_eq_card_quotient w.closureDiagram.edge_injective hinj]
  show w.closureDiagram.numPieces = 1
  rw [hpieces]
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · -- one strand: no crossing and one circle
    obtain rfl : n = 1 := by omega
    have : IsEmpty (Fin w.length) := ⟨fun c => (w.get c).1.elim0⟩
    have : IsEmpty (Fin w.closureDiagram.numCrossings × Fin 4) := ⟨fun x => this.elim x.1⟩
    have : IsEmpty (Quotient (generatedSetoid w.closureDiagram.edge w.closureDiagram.turn)) :=
      ⟨fun q => Quotient.inductionOn q fun x => isEmptyElim x⟩
    rw [Nat.card_of_isEmpty, zero_add]
    show (Finset.univ.filter fun p => ∀ c, ¬ w.Touches c p).card = 1
    simp [Finset.filter_true_of_mem]
  choose c hc using hw
  have htouch : ∀ p : Fin n, ∃ d, w.Touches d p := by
    intro p
    by_cases hp : (p : ℕ) < n - 1
    · exact ⟨c ⟨p, hp⟩, .inl (by rw [hc]; rfl)⟩
    · exact ⟨c ⟨p - 1, by omega⟩, .inr (by rw [hc]; ext; simp [BraidGroup.right]; omega)⟩
  have hfree : w.closureDiagram.numFreeCircles = 0 := by
    show (Finset.univ.filter fun p => ∀ c, ¬ w.Touches c p).card = 0
    simp [htouch]
  rw [hfree, add_zero, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => Quotient.inductionOn₂ a b fun x y => Quotient.sound ?_⟩,
    ⟨Quotient.mk _ ((c ⟨0, by omega⟩ : Fin w.length), (0 : Fin 4))⟩⟩
  set G := generatedSetoid w.closureDiagram.edge w.closureDiagram.turn
  -- everything is in the piece of the first generator
  have hi : ∀ (k : ℕ) (hk : k < n - 1), G ((c ⟨0, by omega⟩ : Fin w.length), (0 : Fin 4))
      ((c ⟨k, hk⟩ : Fin w.length), (0 : Fin 4)) := by
    intro k hk
    induction k with
    | zero => exact .refl _
    | succ k ih =>
      refine .trans _ _ _ (ih (by omega)) (w.rel_of_touches (p := ⟨k + 1, by omega⟩)
        (.inr ?_) (.inl ?_) 0 0)
      · rw [hc]; rfl
      · rw [hc]; rfl
  have hall : ∀ z : Fin w.length × Fin 4, G ((c ⟨0, by omega⟩ : Fin w.length), (0 : Fin 4)) z := by
    rintro ⟨d, s⟩
    refine .trans _ _ _ (hi (w.get d).1 (w.get d).1.2)
      (w.rel_of_touches (p := BraidGroup.left (w.get d).1) (.inl ?_) (.inl rfl) 0 s)
    rw [hc]
  exact .trans _ _ _ (.symm _ _ (hall x)) (hall y)

/-- Cancelling pairs of every generator, appended to a word. -/
theorem exists_ofWord_eq_forall_mem :
    ∃ u : BraidWord n, BraidGroup.ofWord u = BraidGroup.ofWord w ∧
      ∀ i, ∃ c : Fin u.length, (u.get c).1 = i := by
  suffices ∀ l : List (Fin (n - 1)), ∃ u : BraidWord n,
      BraidGroup.ofWord u = BraidGroup.ofWord w ∧ ∀ i ∈ l, (i, true) ∈ u by
    obtain ⟨u, hu, h⟩ := this (List.finRange _)
    refine ⟨u, hu, fun i => ?_⟩
    obtain ⟨c, hc⟩ := List.mem_iff_get.1 (h i (List.mem_finRange i))
    exact ⟨c, congrArg Prod.fst hc⟩
  intro l
  induction l with
  | nil => exact ⟨w, rfl, by simp⟩
  | cons i l ih =>
    obtain ⟨u, hu, h⟩ := ih
    refine ⟨(i, true) :: (i, false) :: u, ?_, ?_⟩
    · rw [BraidGroup.ofWord_cons, BraidGroup.ofWord_cons, ← mul_assoc]
      simpa using hu
    · simp only [List.mem_cons]
      rintro j (rfl | hj)
      · exact .inl rfl
      · exact .inr (.inr (h j hj))

end BraidWord

open GeneralPosition in
/-- A link with a component has a connected planar diagram. -/
theorem Link.exists_represents_isConnected (L : Link) (hL : 0 < L.numComponents) :
    ∃ D : LinkDiagram, D.Represents L ∧ D.IsPlanar ∧ D.IsConnected := by
  obtain ⟨L', hLL', hb⟩ := L.exists_isIsotopic_isBraided
  obtain ⟨r, hr, hball⟩ := BraidTwist.exists_ball_isBraided hb
  obtain ⟨v, hv, hgen⟩ :=
    exists_mem_isGeneric_shearLink L' Metric.isOpen_ball (Metric.nonempty_ball.2 hr)
  obtain ⟨n, w, -, hiso⟩ := (hball v hv).exists_isIsotopic_closedLink hgen
  obtain ⟨u, hu, hmem⟩ := w.exists_ofWord_eq_forall_mem
  have h : L.IsIsotopic u.closedLink := (hLL'.trans (isIsotopic_shearLink L' v)).trans
    (hiso.trans (BraidWord.isIsotopic_closedLink_of_ofWord_eq hu.symm))
  have hrep : u.closureDiagram.Represents L := ⟨_, h, BraidWord.isProjectionOf_closedLink u⟩
  refine ⟨_, hrep, BraidWord.isPlanar_closureDiagram u,
    BraidWord.isConnected_closureDiagram u ?_ hmem⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [← hrep.numComponents_eq] at hL
    have : IsEmpty (Fin u.closureDiagram.numCrossings) := ⟨fun c => (u.get c).1.elim0⟩
    simp [UnorientedDiagram.numComponents, numClassesUnder] at hL
    exact absurd hL (by simp [BraidWord.closureDiagram])
  · exact hn

end Canon

end
