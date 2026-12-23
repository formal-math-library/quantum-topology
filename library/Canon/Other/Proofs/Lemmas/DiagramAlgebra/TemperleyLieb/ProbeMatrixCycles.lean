import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.InvariantsPairing

/-!
# The cycles of two graph states closed up along the edges

Two states `s` and `t` of a graph are laid along each edge in one row, first the strands of `t`
and then those of `s` in reverse, and closed up by a crossingless matching of this row at either
end of the edge. Since the states have no returns, every cycle that arises runs through at least
two arcs at the vertices; all cycles run through exactly two when the arcs at the vertices commute
with the matchings of the rows.
-/

noncomputable section

open Function Relation

namespace Canon

namespace Gluing

variable {W : Type*} [Finite W] {p q : W → W}

/-- Two pairings without a common arc close up to at most a quarter as many loops as there are
points, with equality exactly when they commute. -/
theorem four_mul_loops_le_and_eq_iff (hp : Involutive p) (hq : Involutive q) (hp' : ∀ a, p a ≠ a)
    (hq' : ∀ a, q a ≠ a) (hne : ∀ a, p a ≠ q a) :
    4 * loops p q ≤ Nat.card W ∧ (4 * loops p q = Nat.card W ↔ ∀ a, p (q a) = q (p a)) := by
  classical
  have := Fintype.ofFinite W
  set r := EqvGen.setoid fun a b => p a = b ∨ q a = b
  have hrp : ∀ a, r a (p a) := fun a => .rel _ _ (.inl rfl)
  have hrq : ∀ a, r a (q a) := fun a => .rel _ _ (.inr rfl)
  have key : ∀ a, 4 ≤ Nat.card {b // r a b} ∧
      (Nat.card {b // r a b} = 4 → p (q a) = q (p a)) := by
    intro a
    have h₁ : p (q a) ≠ a := fun h => hne a (by
      conv_lhs => rw [← h]
      rw [hp])
    have h₂ : q (p a) ≠ a := fun h => hne a (by
      conv_rhs => rw [← h]
      rw [hq])
    have hsub : ∀ b, b = p (q a) ∨ b = q (p a) →
        ({a, p a, q a, b} : Finset W) ⊆ Finset.univ.filter (r a) ∧
          ({a, p a, q a, b} : Finset W).card = 4 := by
      intro b hb
      refine ⟨fun c hc => ?_, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        rcases hc with rfl | rfl | rfl | rfl
        · exact .refl _
        · exact hrp a
        · exact hrq a
        · rcases hb with rfl | rfl
          · exact .trans _ _ _ (hrq a) (hrp _)
          · exact .trans _ _ _ (hrp a) (hrq _)
      · have e₁ : a ∉ ({p a, q a, b} : Finset W) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨(hp' a).symm, (hq' a).symm, by rcases hb with rfl | rfl <;> exact Ne.symm ‹_›⟩
        have e₂ : p a ∉ ({q a, b} : Finset W) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨hne a, ?_⟩
          rcases hb with rfl | rfl
          · exact fun h => hq' a (hp.injective h).symm
          · exact fun h => hq' (p a) h.symm
        have e₃ : q a ∉ ({b} : Finset W) := by
          simp only [Finset.mem_singleton]
          rcases hb with rfl | rfl
          · exact fun h => hp' (q a) h.symm
          · exact fun h => hp' a (hq.injective h).symm
        rw [Finset.card_insert_of_notMem e₁, Finset.card_insert_of_notMem e₂,
          Finset.card_insert_of_notMem e₃, Finset.card_singleton]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    obtain ⟨s₁, c₁⟩ := hsub _ (.inl rfl)
    refine ⟨c₁ ▸ Finset.card_le_card s₁, fun h4 => ?_⟩
    have e := Finset.eq_of_subset_of_card_le s₁ (by rw [h4, c₁])
    obtain ⟨s₂, -⟩ := hsub _ (.inr rfl)
    have hmem : q (p a) ∈ ({a, p a, q a, p (q a)} : Finset W) := e ▸ s₂ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h
    · exact absurd h h₂
    · exact absurd h (hq' _)
    · exact absurd (hq.injective h) (hp' _)
    · exact h.symm
  have : Fintype (Quotient r) := Fintype.ofFinite _
  have hclass : ∀ c : Quotient r, ∃ a, Nat.card {b // Quotient.mk r b = c} =
      Nat.card {b // r a b} :=
    fun c => by
    induction c using Quotient.inductionOn with | h a => ?_
    exact ⟨a, Nat.card_congr (Equiv.subtypeEquivRight fun b =>
      ⟨fun h => r.iseqv.symm (Quotient.exact h), fun h => Quotient.sound (r.iseqv.symm h)⟩)⟩
  have hge : ∀ c : Quotient r, 4 ≤ Nat.card {b // Quotient.mk r b = c} := fun c => by
    obtain ⟨a, ha⟩ := hclass c
    exact ha ▸ (key a).1
  have hloops : loops p q = Fintype.card (Quotient r) := Nat.card_eq_fintype_card
  have hsum := sum_card_class r
  have hle : 4 * loops p q ≤ Nat.card W := by
    rw [← hsum, hloops, mul_comm, ← smul_eq_mul, ← Finset.card_univ]
    exact Finset.card_nsmul_le_sum _ _ _ fun c _ => hge c
  refine ⟨hle, fun heq a => ?_, fun hcomm => le_antisymm hle ?_⟩
  · refine (key a).2 ?_
    by_contra hne4
    have hlt : 4 < Nat.card {b // Quotient.mk r b = Quotient.mk r a} := by
      rw [Nat.card_congr (Equiv.subtypeEquivRight fun b =>
        ⟨fun h => r.iseqv.symm (Quotient.exact h), fun h => Quotient.sound (r.iseqv.symm h)⟩ :
          {b // Quotient.mk r b = Quotient.mk r a} ≃ {b // r a b})]
      exact lt_of_le_of_ne (key a).1 (Ne.symm hne4)
    have := Finset.sum_lt_sum (s := Finset.univ) (f := fun _ : Quotient r => 4)
      (fun c _ => hge c) ⟨_, Finset.mem_univ _, hlt⟩
    rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
    rw [← heq, hloops] at this
    omega
  · rw [← hsum, hloops, mul_comm, ← smul_eq_mul, ← Finset.card_univ]
    refine Finset.sum_le_card_nsmul _ _ _ fun c _ => ?_
    obtain ⟨a, ha⟩ := hclass c
    rw [ha, Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine (Finset.card_le_card (t := {a, p a, q a, p (q a)}) fun b hb => ?_).trans
      Finset.card_le_four
    have hab := (Finset.mem_filter.1 hb).2
    clear hb ha
    let S : W → Prop := fun b => b = a ∨ b = p a ∨ b = q a ∨ b = p (q a)
    have hpS : ∀ b, S b → S (p b) := fun b h => by
      rcases h with rfl | rfl | rfl | rfl <;> simp [S, hp _]
    have hqS : ∀ b, S b → S (q b) := fun b h => by
      rcases h with rfl | rfl | rfl | rfl
      · simp [S]
      · simp [S, ← hcomm a]
      · simp [S, hq _]
      · simp [S, ← hcomm (q a), hq _]
    have hiff : ∀ b c, (p b = c ∨ q b = c) → (S b ↔ S c) := fun b c h => by
      rcases h with rfl | rfl
      · exact ⟨hpS b, fun h => by simpa [hp _] using hpS _ h⟩
      · exact ⟨hqS b, fun h => by simpa [hq _] using hqS _ h⟩
    have hS : ∀ b c, r b c → (S b ↔ S c) := fun b c h => by
      induction h with
      | rel b c h => exact hiff b c h
      | refl b => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ i₁ i₂ => exact i₁.trans i₂
    simpa [S] using (hS a b hab).1 (.inl rfl)

end Gluing

namespace TL

open PlanarMatching

variable {V E : Type*} {endPoint : E × Bool → V} {deg : V → ℕ}
  {ports : ∀ v, Fin (deg v) ≃ {x : E × Bool // endPoint x = v}} {N : ℕ}

/-- The ends of the strands of a state: at each end of an edge, as many as the colour of the
edge, counted in the order round the vertex. -/
abbrev StrandEnd (s : GraphState endPoint ports N) : Type _ :=
  Σ x : E × Bool, Fin (s.1 x.1 : ℕ)

/-- The strand ends of a state, sorted by the vertices. -/
def strandEndEquiv (s : GraphState endPoint ports N) :
    (Σ v, Fin (∑ i, (s.1 (ports v i).1.1 : ℕ))) ≃ StrandEnd s :=
  ((Equiv.sigmaCongrRight fun _ => finSigmaFinEquiv.symm).trans
    (Equiv.sigmaAssoc fun v i => Fin (s.1 (ports v i).1.1 : ℕ)).symm).trans
      (Equiv.sigmaCongrLeft (β := fun x : E × Bool => Fin (s.1 x.1 : ℕ))
        ((Equiv.sigmaCongrRight ports).trans (Equiv.sigmaFiberEquiv endPoint)))

/-- The end of an edge at which a strand end lies. -/
theorem strandEndEquiv_apply_fst (s : GraphState endPoint ports N) (v : V)
    (i : Fin (∑ i, (s.1 (ports v i).1.1 : ℕ))) :
    (strandEndEquiv s ⟨v, i⟩).1 = (ports v (finSigmaFinEquiv.symm i).1).1 :=
  rfl

/-- The arcs of a state at the vertices, on its strand ends. -/
def stateArc (s : GraphState endPoint ports N) : StrandEnd s → StrandEnd s :=
  strandEndEquiv s ∘ Sigma.map id (fun v => rowMap (s.2 v).1) ∘ (strandEndEquiv s).symm

/-- The arc at a strand end given by its vertex and its place in the row at the vertex. -/
theorem stateArc_strandEndEquiv (s : GraphState endPoint ports N) (v : V)
    (i : Fin (∑ i, (s.1 (ports v i).1.1 : ℕ))) :
    stateArc s (strandEndEquiv s ⟨v, i⟩) = strandEndEquiv s ⟨v, rowMap (s.2 v).1 i⟩ := by
  show strandEndEquiv s (Sigma.map id _ ((strandEndEquiv s).symm (strandEndEquiv s ⟨v, i⟩))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The arcs of a state form an involution. -/
theorem stateArc_involutive (s : GraphState endPoint ports N) : Involutive (stateArc s) :=
  fun z => by
    obtain ⟨⟨v, i⟩, rfl⟩ := (strandEndEquiv s).surjective z
    rw [stateArc_strandEndEquiv, stateArc_strandEndEquiv, rowMap_involutive]

/-- An arc of a state runs between different ends of edges at one vertex. -/
theorem stateArc_fst (s : GraphState endPoint ports N) (z : StrandEnd s) :
    (stateArc s z).1 ≠ z.1 ∧ endPoint (stateArc s z).1 = endPoint z.1 := by
  obtain ⟨⟨v, i⟩, rfl⟩ := (strandEndEquiv s).surjective z
  rw [stateArc_strandEndEquiv, strandEndEquiv_apply_fst, strandEndEquiv_apply_fst, (ports v _).2,
    (ports v _).2]
  exact ⟨fun h => (s.2 v).2 i (rowMap (s.2 v).1 i) (partner_inr_eq _ _)
    ((ports v).injective (Subtype.ext h)).symm, rfl⟩

/-- Reversal of the order of a row of strands when `η` holds. -/
def flipPerm (η : Bool) (a : ℕ) : Equiv.Perm (Fin a) :=
  cond η Fin.revPerm (Equiv.refl _)

/-- Flipping twice changes nothing. -/
theorem flipPerm_flipPerm (η : Bool) {a : ℕ} (i : Fin a) :
    flipPerm η a (flipPerm η a i) = i := by
  cases η <;> simp [flipPerm]

/-- The place in the row of an edge of the strand ends of the two states at its end `η`: the `a`
strands of the lower state come first, in the order round the vertex at end `false` and reversed
at end `true`, then the `b` strands of the upper one, the other way round. -/
def rowPlace (η : Bool) (a b : ℕ) : Fin a ⊕ Fin b ≃ Fin (a + b) :=
  (Equiv.sumCongr (flipPerm η a) (flipPerm (!η) b)).trans finSumFinEquiv

/-- The length of the row of an edge. -/
abbrev rowSize (s t : GraphState endPoint ports N) (e : E) : ℕ :=
  (t.1 e : ℕ) + (s.1 e : ℕ)

/-- The points of the rows at all ends of edges. -/
abbrev RowPoint (s t : GraphState endPoint ports N) : Type _ :=
  Σ x : E × Bool, Fin (rowSize s t x.1)

/-- The points of the rows are the strand ends of the two states. -/
def rowPointEquiv (s t : GraphState endPoint ports N) :
    StrandEnd t ⊕ StrandEnd s ≃ RowPoint s t :=
  (Equiv.sigmaSumDistrib (fun x : E × Bool => Fin (t.1 x.1 : ℕ))
      (fun x : E × Bool => Fin (s.1 x.1 : ℕ))).symm.trans
    (Equiv.sigmaCongrRight fun x => rowPlace x.2 _ _)

/-- A strand end of the lower state in its row. -/
theorem rowPointEquiv_inl (s t : GraphState endPoint ports N) (z : StrandEnd t) :
    rowPointEquiv s t (.inl z) = ⟨z.1, rowPlace z.1.2 _ _ (.inl z.2)⟩ :=
  rfl

/-- A strand end of the upper state in its row. -/
theorem rowPointEquiv_inr (s t : GraphState endPoint ports N) (z : StrandEnd s) :
    rowPointEquiv s t (.inr z) = ⟨z.1, rowPlace z.1.2 _ _ (.inr z.2)⟩ :=
  rfl

/-- The arcs of both states at the vertices, on the points of the rows. -/
def vertexArc (s t : GraphState endPoint ports N) : RowPoint s t → RowPoint s t :=
  rowPointEquiv s t ∘ Sum.map (stateArc t) (stateArc s) ∘ (rowPointEquiv s t).symm

/-- The matchings `m` at the ends `false` and `m'` at the ends `true`, on the points of the
rows. -/
def bandArc (s t : GraphState endPoint ports N) (m m' : ∀ e, PlanarMatching 0 (rowSize s t e))
    (z : RowPoint s t) : RowPoint s t :=
  ⟨z.1, rowMap (cond z.1.2 (m' z.1.1) (m z.1.1)) z.2⟩

/-- The number of cycles of the two states closed up by matchings of the rows. -/
def probeCycles (s t : GraphState endPoint ports N)
    (m m' : ∀ e, PlanarMatching 0 (rowSize s t e)) : ℕ :=
  Gluing.loops (vertexArc s t) (bandArc s t m m')

/-- The arc at a strand end of either state in its row. -/
theorem vertexArc_rowPointEquiv (s t : GraphState endPoint ports N)
    (z : StrandEnd t ⊕ StrandEnd s) :
    vertexArc s t (rowPointEquiv s t z) =
      rowPointEquiv s t (Sum.map (stateArc t) (stateArc s) z) := by
  show rowPointEquiv s t (Sum.map _ _ ((rowPointEquiv s t).symm (rowPointEquiv s t z))) = _
  rw [Equiv.symm_apply_apply]

/-- The arcs at the vertices form an involution that always changes the end of the edge. -/
theorem vertexArc_involutive_and_fst (s t : GraphState endPoint ports N) :
    Involutive (vertexArc s t) ∧ ∀ z, (vertexArc s t z).1 ≠ z.1 := by
  refine ⟨fun z => ?_, fun z => ?_⟩ <;>
    obtain ⟨z, rfl⟩ := (rowPointEquiv s t).surjective z <;>
    rcases z with z | z <;> rw [vertexArc_rowPointEquiv]
  · rw [vertexArc_rowPointEquiv, Sum.map_inl, Sum.map_inl, stateArc_involutive]
  · rw [vertexArc_rowPointEquiv, Sum.map_inr, Sum.map_inr, stateArc_involutive]
  · exact (stateArc_fst t z).1
  · exact (stateArc_fst s z).1

/-- The matchings of the rows form an involution. -/
theorem bandArc_involutive (s t : GraphState endPoint ports N)
    (m m' : ∀ e, PlanarMatching 0 (rowSize s t e)) : Involutive (bandArc s t m m') :=
  fun z => by
    simp only [bandArc]
    rw [rowMap_involutive]

/-- There are at most half as many cycles as strands in the rows, and as many only if the arcs at
the vertices commute with the matchings. -/
theorem two_mul_probeCycles_le_and_eq_iff [Fintype E] (s t : GraphState endPoint ports N)
    (m m' : ∀ e, PlanarMatching 0 (rowSize s t e)) :
    2 * probeCycles s t m m' ≤ ∑ e, rowSize s t e ∧
      (2 * probeCycles s t m m' = ∑ e, rowSize s t e ↔
        ∀ z, vertexArc s t (bandArc s t m m' z) = bandArc s t m m' (vertexArc s t z)) := by
  obtain ⟨hp, hfst⟩ := vertexArc_involutive_and_fst s t
  have hq : ∀ z, bandArc s t m m' z ≠ z := fun z h => by
    obtain ⟨x, i⟩ := z
    exact rowMap_ne _ i (eq_of_heq (Sigma.mk.inj h).2)
  obtain ⟨hle, hiff⟩ := Gluing.four_mul_loops_le_and_eq_iff (W := RowPoint s t) hp
    (bandArc_involutive s t m m') (fun z h => hfst z (congrArg Sigma.fst h)) hq
    (fun z h => hfst z (by rw [h]; rfl))
  have hcard : Nat.card (RowPoint s t) = 2 * ∑ e, rowSize s t e := by
    rw [Nat.card_sigma, Fintype.sum_prod_type, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by simp [two_mul]
  rw [hcard] at hle hiff
  refine ⟨by show 2 * Gluing.loops _ _ ≤ _; omega, ?_⟩
  rw [← hiff, probeCycles]
  omega

end TL

end Canon
