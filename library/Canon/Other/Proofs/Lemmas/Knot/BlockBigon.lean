import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.BlockCorner
import Canon.Other.Proofs.Lemmas.KnotPolynomial.BracketInvariance

/-!
# Erasing a block of nested bigons

Two bundles of parallels that cross twice, one bundle over at both places, bound nested bigons.
Erasing all of them keeps the bracket: the innermost one is an ordinary bigon, and what is left
after erasing a part of the block is again a block.
-/

namespace Canon.UnorientedDiagram

variable {D D' D'' : UnorientedDiagram}

/-- Erasing nothing changes nothing. -/
theorem isErasure_empty (D : UnorientedDiagram) : D.IsErasure ∅ D id :=
  ⟨Function.injective_id, by simp,
    fun x => (mem_closureUnder_passThrough_iff _ _).2 (.rel _ _ (Or.inl (by simp))), rfl⟩

/-- Erasing some crossings and then some others amounts to erasing all of them. -/
theorem IsErasure.trans {S : Finset (Fin D.numCrossings)}
    {e : Fin D'.numCrossings → Fin D.numCrossings} {S' : Finset (Fin D'.numCrossings)}
    {e' : Fin D''.numCrossings → Fin D'.numCrossings} (h : D.IsErasure S D' e)
    (h' : D'.IsErasure S' D'' e') {U : Finset (Fin D.numCrossings)}
    (hU : ∀ c, c ∈ U ↔ c ∈ S ∨ ∃ c' ∈ S', e c' = c) : D.IsErasure U D'' (e ∘ e') := by
  classical
  refine ⟨h.injective.comp h'.injective, fun c => ?_, fun x => ?_,
    h'.numComponents_eq.trans h.numComponents_eq⟩
  · rw [hU]
    constructor
    · rintro ⟨c', rfl⟩ (hc | ⟨d, hd, hdc⟩)
      · exact h.apply_not_mem _ hc
      · exact h'.apply_not_mem c' (h.injective hdc ▸ hd)
    · intro hc
      obtain ⟨d, rfl⟩ := (h.mem_range c).2 fun hS => hc (Or.inl hS)
      obtain ⟨d', rfl⟩ := (h'.mem_range d).2 fun hS => hc (Or.inr ⟨d, hS, rfl⟩)
      exact ⟨d', rfl⟩
  · have hle : D.throughSetoid S ≤ D.throughSetoid U := by
      refine Setoid.eqvGen_le ?_
      rintro a b (rfl | rfl)
      · exact .rel _ _ (Or.inl rfl)
      · by_cases ha : a.1 ∈ S
        · rw [passThrough, if_pos ha]
          exact .rel _ _ (Or.inr (by rw [passThrough, if_pos ((hU _).2 (Or.inl ha))]))
        · rw [passThrough, if_neg ha]
    rw [mem_closureUnder_passThrough_iff]
    refine generatedSetoid_map (f' := D.edge) (g' := D.passThrough U) (Prod.map e id)
      (fun y => hle (h.rel y)) (fun y => ?_) (h'.rel x)
    by_cases hy : y.1 ∈ S'
    · rw [passThrough, if_pos hy]
      refine .rel _ _ (Or.inr ?_)
      show D.passThrough U (Prod.map e id y) = Prod.map e id (D'.opposite y)
      rw [passThrough, if_pos (show (Prod.map e id y).1 ∈ U from
        (hU _).2 (Or.inr ⟨y.1, hy, rfl⟩))]
      rfl
    · rw [passThrough, if_neg hy]

/-- Two corners whose bundles lead on from each to the other; at each crossing of one bundle with
itself the same bundle is over. -/
structure IsBlockBigon (D : UnorientedDiagram) {p q : ℕ}
    (K : Fin p → Fin q → Fin D.numCrossings) (f : Fin 4)
    (K' : Fin q → Fin p → Fin D.numCrossings) (f' : Fin 4) : Prop where
  /-- The first corner. -/
  corner : D.IsCorner K f
  /-- The second corner. -/
  corner' : D.IsCorner K' f'
  /-- The bundle from the first corner to the second. -/
  join : D.CornersJoin K f K' f'
  /-- The bundle from the second corner to the first. -/
  join' : D.CornersJoin K' f' K f
  /-- The corners have no crossing in common. -/
  disjoint : ∀ (i : Fin p) (o : Fin q) (o' : Fin q) (i' : Fin p), K i o ≠ K' o' i'
  /-- One bundle is over at both corners and the other under. -/
  parity : (f : ℕ) % 2 ≠ (f' : ℕ) % 2

namespace IsBlockBigon

variable {p q : ℕ} {K : Fin p → Fin q → Fin D.numCrossings} {f : Fin 4}
  {K' : Fin q → Fin p → Fin D.numCrossings} {f' : Fin 4}

theorem symm (h : D.IsBlockBigon K f K' f') : D.IsBlockBigon K' f' K f where
  corner := h.corner'
  corner' := h.corner
  join := h.join'
  join' := h.join
  disjoint i o o' i' := (h.disjoint o' i' i o).symm
  parity := h.parity.symm

/-- The crossings of a block of bigons. -/
def crossings (K : Fin p → Fin q → Fin D.numCrossings) (K' : Fin q → Fin p → Fin D.numCrossings) :
    Finset (Fin D.numCrossings) :=
  Finset.univ.image (fun x : Fin p × Fin q => K x.1 x.2) ∪
    Finset.univ.image (fun x : Fin q × Fin p => K' x.1 x.2)

theorem mem_crossings {c : Fin D.numCrossings} :
    c ∈ crossings K K' ↔ (∃ i o, K i o = c) ∨ ∃ o i, K' o i = c := by
  simp [crossings]

theorem crossings_comm : crossings K' K = crossings K K' := Finset.union_comm _ _

/-- Through an erased sub-block, the next parallel of a bundle runs straight. -/
theorem through_join {p₁ : ℕ} {S : Finset (Fin D.numCrossings)} (h : D.IsBlockBigon K f K' f')
    (hS : ∀ (i : Fin p) (o : Fin q), (i : ℕ) < p₁ → K i o ∈ S ∧ K' o i ∈ S) (i : Fin p)
    (hi : (i : ℕ) = p₁) (o : Fin q) :
    D.throughSetoid S (K i o, f + 1) (K' o i, f') := by
  have hp₁ : ∀ (k : ℕ) (i : Fin p), (i : ℕ) = k → k ≤ p₁ →
      D.throughSetoid S (K i o, f + 1) (K' o i, f') := by
    intro k
    induction k with
    | zero => exact fun i hi _ => .rel _ _ (Or.inl (h.join i o i hi hi))
    | succ k ih =>
      intro i hi hk
      have hk' : k < p := by omega
      obtain ⟨hK, hK'⟩ := hS ⟨k, hk'⟩ o (Nat.lt_of_succ_le hk)
      have e4 : f + 3 + 2 = f + 1 := by clear * -; revert f; decide
      have e2 : f' + 2 + 2 = f' := by clear * -; revert f'; decide
      refine .trans _ _ _ (.rel _ _ (Or.inl
        (h.corner.forth ⟨k, hk'⟩ i o (by simp [hi])))) ?_
      refine .trans _ _ _ (.rel _ _ (Or.inr (show D.passThrough S (K ⟨k, hk'⟩ o, f + 3) =
        (K ⟨k, hk'⟩ o, f + 1) by simp [passThrough, hK, opposite, e4]))) ?_
      refine .trans _ _ _ (ih ⟨k, hk'⟩ rfl (by omega)) ?_
      refine .trans _ _ _ (.rel _ _ (Or.inr (show D.passThrough S (K' o ⟨k, hk'⟩, f') =
        (K' o ⟨k, hk'⟩, f' + 2) by simp [passThrough, hK', opposite]))) ?_
      exact .symm _ _ (.rel _ _ (Or.inl (h.corner'.back o ⟨k, hk'⟩ i (by simp [hi]))))
  exact hp₁ p₁ i hi le_rfl

/-- A block of `N` pairs of crossings can be erased without changing the bracket. -/
theorem kauffmanBracket_eq_of_mul_eq :
    ∀ (N : ℕ) {D D' : UnorientedDiagram} {p q : ℕ} {K : Fin p → Fin q → Fin D.numCrossings}
      {f : Fin 4} {K' : Fin q → Fin p → Fin D.numCrossings} {f' : Fin 4}
      {e : Fin D'.numCrossings → Fin D.numCrossings}, p * q = N → D.IsBlockBigon K f K' f' →
      D.IsErasure (crossings K K') D' e → D.kauffmanBracket = D'.kauffmanBracket := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih => ?_
  -- erase the parallels below `p₁` of the first bundle, then the rest
  have split : ∀ {D D' : UnorientedDiagram} {p q : ℕ} {K : Fin p → Fin q → Fin D.numCrossings}
      {f : Fin 4} {K' : Fin q → Fin p → Fin D.numCrossings} {f' : Fin 4}
      {e : Fin D'.numCrossings → Fin D.numCrossings}, p * q = N → 1 < p → 0 < q →
      D.IsBlockBigon K f K' f' → D.IsErasure (crossings K K') D' e →
      D.kauffmanBracket = D'.kauffmanBracket := by
    intro D D' p q K f K' f' e hN hp hq h he
    obtain ⟨p', rfl⟩ : ∃ p', p = 1 + p' := ⟨p - 1, by omega⟩
    let L : Fin 1 → Fin q → Fin D.numCrossings := fun i o => K (Fin.castAdd p' i) o
    let L' : Fin q → Fin 1 → Fin D.numCrossings := fun o i => K' o (Fin.castAdd p' i)
    have hL : D.IsBlockBigon L f L' f' :=
      { corner := ⟨fun i i' o o' hh => ⟨Subsingleton.elim _ _, (h.corner.injective _ _ _ _ hh).2⟩,
          fun i o o' ho => h.corner.back _ o o' ho,
          fun i i' o hi => h.corner.forth _ _ o (by simp at hi)⟩
        corner' := ⟨fun o o' i i' hh =>
            ⟨(h.corner'.injective _ _ _ _ hh).1, Subsingleton.elim _ _⟩,
          fun o i i' hi => h.corner'.back o _ _ (by simp at hi),
          fun o o' i ho => h.corner'.forth o o' _ ho⟩
        join := fun i o i' hi hi' => h.join _ o _ (by simp) (by simp)
        join' := fun o i o' ho ho' => h.join' o _ o' ho ho'
        disjoint := fun i o o' i' => h.disjoint _ o o' _
        parity := h.parity }
    obtain ⟨D₁, e₁, he₁⟩ := exists_isErasure D (crossings L L')
    have hnot : ∀ (i : Fin p') (o : Fin q), K (Fin.natAdd 1 i) o ∉ crossings L L' ∧
        K' o (Fin.natAdd 1 i) ∉ crossings L L' := by
      intro i o
      simp only [mem_crossings, L, L', not_or, not_exists]
      refine ⟨⟨fun j o' hh => ?_, fun o' j hh => h.disjoint _ o o' _ hh.symm⟩,
        ⟨fun j o' hh => h.disjoint _ o' o _ hh, fun o' j hh => ?_⟩⟩
      · have := congrArg Fin.val (h.corner.injective _ _ _ _ hh).1
        simp at this; omega
      · have := congrArg Fin.val (h.corner'.injective _ _ _ _ hh).2
        simp at this; omega
    choose M hM using fun (i : Fin p') (o : Fin q) => (he₁.mem_range _).2 (hnot i o).1
    choose M' hM' using fun (o : Fin q) (i : Fin p') => (he₁.mem_range _).2 (hnot i o).2
    have keep : ∀ {a b : Fin D₁.numCrossings} {r r' : Fin 4},
        D.edge (e₁ a, r) = (e₁ b, r') → D₁.edge (a, r) = (b, r') := fun hh =>
      he₁.edge_eq_of_edge hh
    have hR : D₁.IsBlockBigon M f M' f' :=
      { corner := ⟨fun i i' o o' hh => by
            have := h.corner.injective _ _ _ _
              ((hM i o).symm.trans ((congrArg e₁ hh).trans (hM i' o')))
            exact ⟨Fin.natAdd_injective _ _ this.1, this.2⟩,
          fun i o o' ho => keep (by rw [hM, hM]; exact h.corner.back _ o o' ho),
          fun i i' o hi => keep (by
            rw [hM, hM]; exact h.corner.forth _ _ o (by simp; omega))⟩
        corner' := ⟨fun o o' i i' hh => by
            have := h.corner'.injective _ _ _ _
              ((hM' o i).symm.trans ((congrArg e₁ hh).trans (hM' o' i')))
            exact ⟨this.1, Fin.natAdd_injective _ _ this.2⟩,
          fun o i i' hi => keep (by
            rw [hM', hM']; exact h.corner'.back o _ _ (by simp; omega)),
          fun o o' i ho => keep (by rw [hM', hM']; exact h.corner'.forth o o' _ ho)⟩
        join := fun i o i' hi hi' => by
          obtain rfl : i' = i := Fin.ext (hi'.trans hi.symm)
          refine he₁.edge_eq (fun hh => ?_) ?_
          · have := congrArg (fun x => e₁ x.1) hh
            simp only [hM, hM'] at this
            exact h.disjoint _ _ _ _ this.symm
          · simp only [Prod.map_apply, hM, hM', id]
            refine through_join (p₁ := 1) h (fun j o' hj => ?_) _ (by simp; omega) o
            obtain rfl : j = Fin.castAdd p' 0 := Fin.ext (by simp at hj ⊢; omega)
            exact ⟨mem_crossings.2 (Or.inl ⟨0, o', rfl⟩), mem_crossings.2 (Or.inr ⟨o', 0, rfl⟩)⟩
        join' := fun o i o' ho ho' => keep (by rw [hM', hM]; exact h.join' o _ o' ho ho')
        disjoint := fun i o o' i' hh => h.disjoint _ o o' _
          ((hM i o).symm.trans ((congrArg e₁ hh).trans (hM' o' i')))
        parity := h.parity }
    obtain ⟨D₂, e₂, he₂⟩ := exists_isErasure D₁ (crossings M M')
    have hall : D.IsErasure (crossings K K') D₂ (e₁ ∘ e₂) := by
      refine he₁.trans he₂ fun c => ?_
      simp only [mem_crossings]
      constructor
      · rintro (⟨i, o, rfl⟩ | ⟨o, i, rfl⟩)
        · induction i using Fin.addCases with
          | left i => exact Or.inl (Or.inl ⟨i, o, rfl⟩)
          | right i => exact Or.inr ⟨_, Or.inl ⟨i, o, rfl⟩, hM i o⟩
        · induction i using Fin.addCases with
          | left i => exact Or.inl (Or.inr ⟨o, i, rfl⟩)
          | right i => exact Or.inr ⟨_, Or.inr ⟨o, i, rfl⟩, hM' o i⟩
      · rintro ((⟨i, o, rfl⟩ | ⟨o, i, rfl⟩) | ⟨c', (⟨i, o, rfl⟩ | ⟨o, i, rfl⟩), rfl⟩)
        exacts [Or.inl ⟨_, o, rfl⟩, Or.inr ⟨o, _, rfl⟩, Or.inl ⟨_, o, (hM i o).symm⟩,
          Or.inr ⟨o, _, (hM' o i).symm⟩]
    rw [ih (1 * q) (by rw [← hN]; exact Nat.mul_lt_mul_of_pos_right (by omega) hq) rfl hL he₁,
      ih (p' * q) (by rw [← hN]; exact Nat.mul_lt_mul_of_pos_right (by omega) hq) rfl hR he₂]
    exact (hall.isIso he).kauffmanBracket_eq
  intro D D' p q K f K' f' e hN h he
  rcases Nat.eq_zero_or_pos (p * q) with h0 | h0
  · have hS : crossings K K' = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun c hc => ?_
      rcases mem_crossings.1 hc with ⟨i, o, -⟩ | ⟨o, i, -⟩ <;>
        exact absurd h0 (Nat.mul_pos i.pos o.pos).ne'
    exact ((isErasure_empty D).isIso (hS ▸ he)).kauffmanBracket_eq
  have hp : 0 < p := Nat.pos_of_mul_pos_right h0
  have hq : 0 < q := Nat.pos_of_mul_pos_left h0
  by_cases hp1 : 1 < p
  · exact split hN hp1 hq h he
  by_cases hq1 : 1 < q
  · exact split (by rw [← hN, Nat.mul_comm]) hq1 hp h.symm
      (by rw [crossings_comm]; exact he)
  obtain rfl : p = 1 := by omega
  obtain rfl : q = 1 := by omega
  have hS : crossings K K' = {K 0 0, K' 0 0} := by
    ext c
    simp only [mem_crossings, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨i, o, rfl⟩ | ⟨o, i, rfl⟩)
      · exact Or.inl (by rw [Subsingleton.elim i 0, Subsingleton.elim o 0])
      · exact Or.inr (by rw [Subsingleton.elim i 0, Subsingleton.elim o 0])
    · rintro (rfl | rfl)
      exacts [Or.inl ⟨0, 0, rfl⟩, Or.inr ⟨0, 0, rfl⟩]
  refine IsReidemeisterTwo.kauffmanBracket_eq
    ⟨K 0 0, K' 0 0, f + 1, f', e, ⟨h.disjoint 0 0 0 0, h.join 0 0 0 rfl rfl, ?_, ?_⟩, hS ▸ he⟩
  · rw [show f + 1 + 3 = f by clear * -; revert f; decide, ← h.join' 0 0 0 rfl rfl, D.edge_edge]
  · have := h.parity
    clear * - this
    revert f f' this
    decide

/-- A block of bigons can be erased without changing the bracket. -/
theorem kauffmanBracket_eq {e : Fin D'.numCrossings → Fin D.numCrossings}
    (h : D.IsBlockBigon K f K' f') (he : D.IsErasure (crossings K K') D' e) :
    D.kauffmanBracket = D'.kauffmanBracket :=
  kauffmanBracket_eq_of_mul_eq (p * q) rfl h he

end IsBlockBigon

end Canon.UnorientedDiagram
