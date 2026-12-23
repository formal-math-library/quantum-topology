import Canon.Other.Proofs.Lemmas.Knot.SmoothingPlanar
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.List.Cycle
import Mathlib.Data.Fintype.BigOperators

/-!
# Peeling a planar code

The crossings of a code are put one after another into a line of open slots, each with its four
slots in clockwise order, and neighbours in the line that share an edge are closed up. A planar
code can be used up in this way. The only input from planarity is that a circulation has a
potential: when all slots of the line have their partners in it, the edge from the first slot
separates the line, so an innermost such edge joins two neighbours.

## Main results

* `Canon.UnorientedDiagram.IsPlanar.isPeeled`: a planar code can be peeled to the empty line.
-/

namespace Canon.UnorientedDiagram

variable (D : UnorientedDiagram)

/-- The slots of a crossing in clockwise order, from the slot `k`. -/
def clockwiseSlots (c : Fin D.numCrossings) (k : Fin 4) : List (Fin D.numCrossings × Fin 4) :=
  [(c, k), (c, k + 3), (c, k + 2), (c, k + 1)]

/-- The crossings of `S` are drawn and `L` is the line of their slots that are still open. -/
inductive IsPeeled : Finset (Fin D.numCrossings) → List (Fin D.numCrossings × Fin 4) → Prop
  | nil : IsPeeled ∅ []
  | born {S : Finset (Fin D.numCrossings)} (A B : List (Fin D.numCrossings × Fin 4))
      (c : Fin D.numCrossings) (k : Fin 4) :
      IsPeeled S (A ++ B) → c ∉ S → IsPeeled (insert c S) (A ++ (D.clockwiseSlots c k ++ B))
  | cap {S : Finset (Fin D.numCrossings)} (A B : List (Fin D.numCrossings × Fin 4))
      (x : Fin D.numCrossings × Fin 4) :
      IsPeeled S (A ++ x :: D.edge x :: B) → IsPeeled S (A ++ B)

/-- The slot `a` comes before `b` on the boundary of a face, for the potential `ψ`. -/
def PotentialStep (ψ : Fin D.numCrossings × Fin 4 → ℝ)
    (a b : Fin D.numCrossings × Fin 4) : Prop :=
  ψ a = ψ (D.edge b)

/-- The facts kept while peeling: the open slots are distinct, every other slot of a drawn
crossing is closed up with another, flows at the open slots that sum to zero extend over the
drawn part, and potentials go round the line. -/
structure PeelInvariant (S : Finset (Fin D.numCrossings))
    (L : List (Fin D.numCrossings × Fin 4)) : Prop where
  nodup : L.Nodup
  fst_mem : ∀ x ∈ L, x.1 ∈ S
  closed : ∀ x : Fin D.numCrossings × Fin 4,
    x.1 ∈ S → x ∉ L → (D.edge x).1 ∈ S ∧ D.edge x ∉ L
  extends_flow : ∀ w : Fin D.numCrossings × Fin 4 → ℝ, (L.map w).sum = 0 →
    ∃ z : Fin D.numCrossings × Fin 4 → ℝ, (∀ x, x.1 ∉ S → z x = 0) ∧ (∀ x ∈ L, z x = w x) ∧
      (∀ x : Fin D.numCrossings × Fin 4, x.1 ∈ S → x ∉ L → z (D.edge x) = -z x) ∧
      ∀ c, ∑ s, z (c, s) = 0
  chain : ∀ z ψ : Fin D.numCrossings × Fin 4 → ℝ, (∀ x, ψ (D.turn (D.edge x)) = ψ x) →
    (∀ x, ψ (D.edge x) - ψ x = z x) → Cycle.Chain (D.PotentialStep ψ) (L : Cycle _)

variable {D}

/-- The slots of the clockwise list are those of the crossing. -/
theorem mem_clockwiseSlots {c : Fin D.numCrossings} {k : Fin 4}
    {x : Fin D.numCrossings × Fin 4} : x ∈ D.clockwiseSlots c k ↔ x.1 = c := by
  obtain ⟨d, s⟩ := x
  constructor
  · intro h
    simp [clockwiseSlots] at h
    rcases h with h | h | h | h <;> exact h.1
  · rintro rfl
    simp [clockwiseSlots]
    revert k s; decide

/-- The clockwise list of slots has no repetition. -/
theorem nodup_clockwiseSlots (c : Fin D.numCrossings) (k : Fin 4) :
    (D.clockwiseSlots c k).Nodup := by
  simp [clockwiseSlots]

/-- A sum over the four slots of a crossing in clockwise order. -/
theorem sum_clockwiseSlots (c : Fin D.numCrossings) (k : Fin 4)
    (z : Fin D.numCrossings × Fin 4 → ℝ) :
    ((D.clockwiseSlots c k).map z).sum = ∑ s, z (c, s) := by
  fin_cases k <;> simp [clockwiseSlots, Fin.sum_univ_four] <;> ring

/-- The boundary of the faces at a crossing, read clockwise. -/
theorem chain_clockwiseSlots {ψ : Fin D.numCrossings × Fin 4 → ℝ}
    (hψ : ∀ x, ψ (D.turn (D.edge x)) = ψ x) (c : Fin D.numCrossings) (k : Fin 4) :
    Cycle.Chain (D.PotentialStep ψ) (D.clockwiseSlots c k : Cycle _) := by
  have h : ∀ y, D.PotentialStep ψ (D.turn y) y := fun y => by
    simpa [PotentialStep, D.edge_edge] using hψ (D.edge y)
  simp only [clockwiseSlots, Cycle.chain_coe_cons, List.cons_append, List.nil_append,
    List.isChain_cons_cons, List.isChain_singleton, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := h (c, k + 3)
    rwa [show D.turn (c, k + 3) = (c, k) by simp [turn, add_assoc]] at this
  · have := h (c, k + 2)
    rwa [show D.turn (c, k + 2) = (c, k + 3) by simp [turn, add_assoc]] at this
  · have := h (c, k + 1)
    rwa [show D.turn (c, k + 1) = (c, k + 2) by simp [turn, add_assoc]] at this
  · exact h (c, k)

/-- The invariant for a first crossing on an empty line. -/
theorem PeelInvariant.born {S : Finset (Fin D.numCrossings)} (h : D.PeelInvariant S [])
    {c : Fin D.numCrossings} (hc : c ∉ S) (k : Fin 4) :
    D.PeelInvariant (insert c S) (D.clockwiseSlots c k) where
  nodup := nodup_clockwiseSlots c k
  fst_mem x hx := by simp [mem_clockwiseSlots.1 hx]
  closed x hx hxL := by
    rw [mem_clockwiseSlots] at hxL
    have := h.closed x (by simpa [hxL] using hx) (by simp)
    refine ⟨Finset.mem_insert_of_mem this.1, fun e => hc ?_⟩
    rw [← mem_clockwiseSlots.1 e]
    exact this.1
  extends_flow w hw := by
    refine ⟨fun x => if x.1 = c then w x else 0, ?_, ?_, ?_, ?_⟩
    · intro x hx
      simp at hx
      simp [hx.1]
    · intro x hx
      simp [mem_clockwiseSlots.1 hx]
    · intro x hx hxL
      rw [mem_clockwiseSlots] at hxL
      have := h.closed x (by simpa [hxL] using hx) (by simp)
      have : (D.edge x).1 ≠ c := fun e => hc (e ▸ this.1)
      simp [hxL, this]
    · intro d
      by_cases hd : d = c
      · subst hd
        simpa [sum_clockwiseSlots] using hw
      · simp [hd]
  chain _ _ hψ _ := chain_clockwiseSlots hψ c k

/-- The invariant when the crossing at the far end of the edge of an open slot is drawn beside
that slot and the edge is closed. -/
theorem PeelInvariant.join {S : Finset (Fin D.numCrossings)}
    {A B : List (Fin D.numCrossings × Fin 4)} {x : Fin D.numCrossings × Fin 4}
    (h : D.PeelInvariant S (A ++ x :: B)) (hy : (D.edge x).1 ∉ S) :
    D.PeelInvariant (insert (D.edge x).1 S)
      (A ++ ([((D.edge x).1, (D.edge x).2 + 3), ((D.edge x).1, (D.edge x).2 + 2),
        ((D.edge x).1, (D.edge x).2 + 1)] ++ B)) := by
  generalize hyd : D.edge x = y at hy ⊢
  obtain ⟨c, k⟩ := y
  dsimp only at hy ⊢
  have hxS : x.1 ∈ S := h.fst_mem x (by simp)
  have hxc : x.1 ≠ c := fun e => hy (e ▸ hxS)
  have hex : D.edge (c, k) = x := by rw [← hyd, D.edge_edge]
  have hQ : D.clockwiseSlots c k = (c, k) :: [(c, k + 3), (c, k + 2), (c, k + 1)] := rfl
  generalize hq : [(c, k + 3), (c, k + 2), (c, k + 1)] = Q at hQ ⊢
  have hQmem : ∀ z, z ∈ Q ↔ z.1 = c ∧ z ≠ (c, k) := by
    intro z
    have hn : ((c, k) :: Q).Nodup := hQ ▸ nodup_clockwiseSlots c k
    have := mem_clockwiseSlots (c := c) (k := k) (x := z)
    rw [hQ, List.mem_cons] at this
    constructor
    · exact fun hz => ⟨this.1 (Or.inr hz), fun e => (List.nodup_cons.1 hn).1 (e ▸ hz)⟩
    · exact fun hz => (this.2 hz.1).resolve_left hz.2
  have hAB : ∀ z, z ∈ A ∨ z ∈ B ↔ z ∈ A ++ x :: B ∧ z ≠ x := by
    intro z
    have hn := h.nodup
    rw [List.nodup_middle, List.nodup_cons] at hn
    constructor
    · intro hz
      refine ⟨by simp; tauto, ?_⟩
      rintro rfl
      exact hn.1 (List.mem_append.2 hz)
    · intro hz
      simp [hz.2] at hz
      exact hz
  have hne : ∀ z, z ∈ A ∨ z ∈ B → z.1 ≠ c := fun z hz e =>
    hy (e ▸ h.fst_mem z ((hAB z).1 hz).1)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hn := h.nodup
    rw [List.nodup_middle, List.nodup_cons, List.nodup_append] at hn
    have hQn : Q.Nodup := (List.nodup_cons.1 (hQ ▸ nodup_clockwiseSlots c k)).2
    simp only [List.nodup_append, List.mem_append]
    exact ⟨hn.2.1, ⟨hQn, hn.2.2.1, fun a ha b hb e =>
        hne b (Or.inr hb) (e ▸ ((hQmem a).1 ha).1)⟩,
      fun a ha b hb e => hb.elim (fun hb => hne a (Or.inl ha) (e ▸ ((hQmem b).1 hb).1))
        (fun hb => hn.2.2.2 a ha b hb e)⟩
  · intro z hz
    simp only [List.mem_append] at hz
    rcases hz with hz | hz | hz
    · exact Finset.mem_insert_of_mem (h.fst_mem z (by simp [hz]))
    · simp [((hQmem z).1 hz).1]
    · exact Finset.mem_insert_of_mem (h.fst_mem z (by simp [hz]))
  · intro z hz hzL
    simp only [List.mem_append, not_or] at hzL
    have hzQ := hzL.2.1
    rw [hQmem] at hzQ
    by_cases hzc : z.1 = c
    · obtain rfl : z = (c, k) := by tauto
      rw [hex]
      refine ⟨Finset.mem_insert_of_mem hxS, ?_⟩
      have := (hAB x).not.2 (by simp)
      simp only [List.mem_append, hQmem]
      tauto
    by_cases hzx : z = x
    · subst hzx
      rw [hyd]
      refine ⟨Finset.mem_insert_self _ _, ?_⟩
      have h₁ : ¬((c, k) ∈ A ∨ (c, k) ∈ B) := fun e => hne _ e rfl
      simp only [List.mem_append, hQmem]
      tauto
    have := h.closed z (by simpa [hzc] using hz) (fun e => by
      have := (hAB z).2 ⟨e, hzx⟩
      tauto)
    refine ⟨Finset.mem_insert_of_mem this.1, fun e => ?_⟩
    simp only [List.mem_append] at e
    rcases e with e | e | e
    · exact this.2 (((hAB _).1 (Or.inl e)).1)
    · exact hy (((hQmem _).1 e).1 ▸ this.1)
    · exact this.2 (((hAB _).1 (Or.inr e)).1)
  · intro w hw
    classical
    simp only [List.map_append, List.sum_append] at hw
    obtain ⟨z, hz₀, hzw, hze, hzs⟩ := h.extends_flow
      (fun a => if a = x then -((A.map w).sum + (B.map w).sum) else w a) (by
        have : ∀ l : List _, (∀ a ∈ l, a ≠ x) → (l.map fun a =>
            if a = x then -((A.map w).sum + (B.map w).sum) else w a) = l.map w :=
          fun l hl => List.map_congr_left fun a ha => if_neg (hl a ha)
        simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, if_true,
          this A fun a ha => ((hAB a).1 (Or.inl ha)).2,
          this B fun a ha => ((hAB a).1 (Or.inr ha)).2]
        ring)
    refine ⟨fun a => if a.1 = c then (if a = (c, k) then (A.map w).sum + (B.map w).sum else w a)
      else z a, ?_, ?_, ?_, ?_⟩
    · intro a ha
      simp at ha
      simp [ha.1, hz₀ a ha.2]
    · intro a ha
      simp only [List.mem_append] at ha
      rcases ha with ha | ha | ha
      · simp [hne a (Or.inl ha), hzw a ((hAB a).1 (Or.inl ha)).1, ((hAB a).1 (Or.inl ha)).2]
      · simp [((hQmem a).1 ha).1, ((hQmem a).1 ha).2]
      · simp [hne a (Or.inr ha), hzw a ((hAB a).1 (Or.inr ha)).1, ((hAB a).1 (Or.inr ha)).2]
    · intro a ha haL
      simp only [List.mem_append, not_or] at haL
      have haQ := haL.2.1
      rw [hQmem] at haQ
      by_cases hac : a.1 = c
      · obtain rfl : a = (c, k) := by tauto
        have := hzw x (by simp)
        simp only [hex, hxc, if_true, if_false] at this ⊢
        linarith
      by_cases hax : a = x
      · subst hax
        have := hzw a (by simp)
        simp only [if_true] at this
        simp only [hyd, hac, if_true, if_false]
        linarith
      · have hm : a ∉ A ++ x :: B := fun e => by
          have := (hAB a).2 ⟨e, hax⟩
          tauto
        have h' := h.closed a (by simpa [hac] using ha) hm
        have : (D.edge a).1 ≠ c := fun e => hy (e ▸ h'.1)
        simp [hac, this, hze a (by simpa [hac] using ha) hm]
    · intro d
      by_cases hd : d = c
      · subst hd
        refine (sum_clockwiseSlots d k fun a => if a.1 = d then
          (if a = (d, k) then (A.map w).sum + (B.map w).sum else w a) else z a).symm.trans ?_
        rw [hQ]
        have : Q.map (fun a => if a.1 = d then (if a = (d, k) then (A.map w).sum + (B.map w).sum
            else w a) else z a) = Q.map w := List.map_congr_left fun a ha => by
          simp [((hQmem a).1 ha).1, ((hQmem a).1 ha).2]
        simp only [List.map_cons, List.sum_cons, this, if_true]
        linarith
      · simpa [hd] using hzs d
  · intro z ψ hψ hz
    have h₁ : Cycle.Chain (D.PotentialStep ψ) ((x :: (B ++ A) : List _) : Cycle _) := by
      have hr : (x :: (B ++ A)) ~r (A ++ x :: B) := by
        simpa using List.isRotated_append (l := x :: B) (l' := A)
      rw [Cycle.coe_eq_coe.2 hr]
      exact h.chain z ψ hψ hz
    have h₂ := chain_clockwiseSlots hψ c k
    have hrot : (A ++ (Q ++ B)) ~r (Q ++ (B ++ A)) := by
      simpa using (List.isRotated_append (l := A) (l' := Q ++ B))
    rw [Cycle.coe_eq_coe.2 hrot, ← hq]
    simp only [clockwiseSlots, Cycle.chain_coe_cons, List.cons_append, List.nil_append,
      List.isChain_cons_cons, List.isChain_singleton, and_true] at h₁ h₂ ⊢
    refine ⟨h₂.2.1, h₂.2.2.1, ?_⟩
    -- the last slot of the new crossing is followed by what followed the old slot
    rcases hBA : B ++ A with _ | ⟨q, R⟩
    · rw [hBA] at h₁
      simp only [List.nil_append, List.isChain_cons_cons, List.isChain_singleton,
        and_true] at h₁ ⊢
      have e₁ := h₂.1
      have e₂ := h₂.2.2.2
      simp only [PotentialStep, hyd, hex] at h₁ e₁ e₂ ⊢
      linarith
    · rw [hBA] at h₁
      simp only [List.cons_append, List.isChain_cons_cons] at h₁ ⊢
      refine ⟨?_, ?_⟩
      · have e₂ := h₂.2.2.2
        have e₃ := h₁.1
        simp only [PotentialStep, hex] at e₂ e₃ ⊢
        linarith
      · have e₁ := h₂.1
        obtain ⟨R', r, hR⟩ : ∃ R' r, q :: R = R' ++ [r] := by
          rcases List.eq_nil_or_concat' (q :: R) with e | e
          · simp at e
          · exact e
        rw [← List.cons_append, hR, List.append_assoc, List.singleton_append] at h₁ ⊢
        rw [List.isChain_append_cons_cons] at h₁ ⊢
        refine ⟨h₁.2.1, ?_, List.isChain_singleton _⟩
        have := h₁.2.2.1
        simp only [PotentialStep, hyd] at this e₁ ⊢
        linarith

/-- The invariant when two neighbours that share an edge are closed up. -/
theorem PeelInvariant.cap {S : Finset (Fin D.numCrossings)}
    {A B : List (Fin D.numCrossings × Fin 4)} {x : Fin D.numCrossings × Fin 4}
    (h : D.PeelInvariant S (A ++ x :: D.edge x :: B)) : D.PeelInvariant S (A ++ B) := by
  have hn := h.nodup
  rw [List.nodup_middle, List.nodup_cons, List.nodup_middle, List.nodup_cons] at hn
  have hmem : ∀ z, z ∈ A ++ x :: D.edge x :: B ↔ z = x ∨ z = D.edge x ∨ z ∈ A ++ B := by
    intro z; simp; tauto
  have hxAB : x ∉ A ++ B := fun e => hn.1 (by
    simp only [List.mem_append, List.mem_cons] at e ⊢; tauto)
  have hne : ∀ z ∈ A ++ B, z ≠ x ∧ z ≠ D.edge x := fun z hz =>
    ⟨fun e => hxAB (e ▸ hz), fun e => hn.2.1 (e ▸ hz)⟩
  refine ⟨hn.2.2, fun z hz => h.fst_mem z ((hmem z).2 (Or.inr (Or.inr hz))), ?_, ?_, ?_⟩
  · intro z hz hzL
    by_cases h₁ : z = x
    · subst h₁
      exact ⟨h.fst_mem _ (by simp), hn.2.1⟩
    by_cases h₂ : z = D.edge x
    · subst h₂
      rw [D.edge_edge]
      exact ⟨h.fst_mem _ (by simp), hxAB⟩
    have := h.closed z hz (fun e => by have := (hmem z).1 e; tauto)
    exact ⟨this.1, fun e => this.2 ((hmem _).2 (Or.inr (Or.inr e)))⟩
  · intro w hw
    classical
    obtain ⟨z, hz₀, hzw, hze, hzs⟩ := h.extends_flow
      (fun a => if a = x ∨ a = D.edge x then 0 else w a) (by
        have : ∀ l : List _, (∀ a ∈ l, a ∈ A ++ B) → (l.map fun a =>
            if a = x ∨ a = D.edge x then 0 else w a) = l.map w :=
          fun l hl => List.map_congr_left fun a ha =>
            if_neg fun e => e.elim (hne a (hl a ha)).1 (hne a (hl a ha)).2
        simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, true_or,
          or_true, if_true, this A fun a ha => List.mem_append_left _ ha,
          this B fun a ha => List.mem_append_right _ ha] at hw ⊢
        simpa using hw)
    refine ⟨z, hz₀, fun a ha => ?_, fun a ha haL => ?_, hzs⟩
    · rw [hzw a ((hmem a).2 (Or.inr (Or.inr ha))), if_neg]
      exact fun e => e.elim (hne a ha).1 (hne a ha).2
    · have hx₀ : z x = 0 := by simp [hzw x (by simp)]
      have hy₀ : z (D.edge x) = 0 := by simp [hzw (D.edge x) (by simp)]
      by_cases h₁ : a = x
      · subst h₁; simp [hx₀, hy₀]
      by_cases h₂ : a = D.edge x
      · subst h₂; simp [D.edge_edge, hx₀, hy₀]
      exact hze a ha fun e => by have := (hmem a).1 e; tauto
  · intro z ψ hψ hz
    have h₁ : Cycle.Chain (D.PotentialStep ψ)
        ((x :: D.edge x :: (B ++ A) : List _) : Cycle _) := by
      have hr : (x :: D.edge x :: (B ++ A)) ~r (A ++ x :: D.edge x :: B) := by
        simpa using List.isRotated_append (l := x :: D.edge x :: B) (l' := A)
      rw [Cycle.coe_eq_coe.2 hr]
      exact h.chain z ψ hψ hz
    rw [Cycle.coe_eq_coe.2 (List.isRotated_append (l := A) (l' := B))]
    rcases List.eq_nil_or_concat' (B ++ A) with e | ⟨R, r, e⟩
    · rw [e]; simp
    rw [e] at h₁ ⊢
    rcases R with _ | ⟨q, R⟩
    · simp only [List.nil_append, Cycle.chain_coe_cons, List.cons_append, List.isChain_cons_cons,
        List.isChain_singleton, and_true] at h₁ ⊢
      simp only [PotentialStep, D.edge_edge] at h₁ ⊢
      linarith [h₁.1, h₁.2.1, h₁.2.2]
    · simp only [Cycle.chain_coe_cons, List.cons_append, List.isChain_cons_cons] at h₁ ⊢
      have e₁ := h₁.2.1
      have hR := h₁.2.2
      rw [List.append_assoc, List.singleton_append] at hR ⊢
      rw [← List.cons_append, List.isChain_append_cons_cons] at hR ⊢
      refine ⟨hR.1, ?_, List.isChain_singleton _⟩
      have e₂ := hR.2.1
      simp only [PotentialStep] at e₁ e₂ ⊢
      linarith

/-- When the open slots from one up to its partner have open partners, two neighbours among them
share an edge. -/
theorem PeelInvariant.exists_adjacent (hD : D.IsPlanar) {S : Finset (Fin D.numCrossings)}
    {L : List (Fin D.numCrossings × Fin 4)} (h : D.PeelInvariant S L) :
    ∀ {P I R : List (Fin D.numCrossings × Fin 4)} {x : Fin D.numCrossings × Fin 4},
      L = P ++ (x :: I ++ D.edge x :: R) → (∀ a ∈ x :: I, D.edge a ∈ L) →
      ∃ A B y, L = A ++ y :: D.edge y :: B ∧ y ∈ x :: I := by
  intro P I
  induction hk : I.length using Nat.strong_induction_on generalizing P I with
  | _ n ih =>
  intro R x hL hall
  rcases I with _ | ⟨d, I⟩
  · exact ⟨P, R, x, by simpa using hL, List.mem_cons_self⟩
  classical
  have hn := h.nodup
  rw [hL] at hn
  have hd : D.edge d ∈ d :: I := by
    by_contra hout
    set y := D.edge x with hy
    have hxy : x ≠ y := (D.edge_ne x).symm
    set w : Fin D.numCrossings × Fin 4 → ℝ :=
      fun a => (if a = x then 1 else 0) - (if a = y then 1 else 0) with hw
    have hcount : (L.map w).sum = 0 := by
      have hm : ∀ a, a ∈ L → L.count a = 1 := fun a => List.count_eq_one_of_mem h.nodup
      have hsum : ∀ a (l : List (Fin D.numCrossings × Fin 4)),
          (l.map fun b => if b = a then (1 : ℝ) else 0).sum = l.count a := by
        intro a l
        induction l with
        | nil => simp
        | cons b l ihl => simp [List.count_cons, ihl]; ring
      have hdiff : ∀ l : List (Fin D.numCrossings × Fin 4), (l.map w).sum =
          (l.map fun b => if b = x then (1 : ℝ) else 0).sum -
            (l.map fun b => if b = y then (1 : ℝ) else 0).sum := by
        intro l
        induction l with
        | nil => simp
        | cons b l ihl =>
          simp only [List.map_cons, List.sum_cons, ihl]
          simp only [hw]
          ring
      rw [hdiff, hsum, hsum, hm x (by simp [hL]), hm y (by simp [hL, hy])]
      simp
    obtain ⟨z, hz₀, hzw, hze, hzs⟩ := h.extends_flow w hcount
    have hzedge : ∀ a, z (D.edge a) = -z a := by
      intro a
      by_cases ha : a ∈ L
      · rw [hzw a ha]
        by_cases ha' : D.edge a ∈ L
        swap
        · have hS' : (D.edge a).1 ∉ S := fun e =>
            (h.closed _ e ha').2 (by rwa [D.edge_edge])
          have e₁ : a ≠ x := fun e => ha' (e ▸ hall x List.mem_cons_self)
          have e₂ : a ≠ y := fun e => ha' (by
            rw [e, hy, D.edge_edge]; simp [hL])
          simp [hz₀ _ hS', hw, e₁, e₂]
        rw [hzw _ ha']
        have e₁ : D.edge a = x ↔ a = y := by
          constructor <;> intro e
          · rw [hy, ← e, D.edge_edge]
          · rw [e, hy, D.edge_edge]
        have e₂ : D.edge a = y ↔ a = x := D.edge.injective.eq_iff
        simp only [hw, e₁, e₂]
        ring
      by_cases haS : a.1 ∈ S
      · exact hze a haS ha
      · by_cases hm : D.edge a ∈ L
        · have e₁ : D.edge a ≠ x := fun e => ha (by
            rw [← D.edge_edge a, e]
            exact hall x List.mem_cons_self)
          have e₂ : D.edge a ≠ y := fun e => ha (by
            rw [D.edge.injective (e.trans hy)]
            simp [hL])
          simp [hzw _ hm, hz₀ a haS, hw, e₁, e₂]
        have : (D.edge a).1 ∉ S := fun e =>
          haS (by simpa [D.edge_edge] using (h.closed _ e hm).1)
        simp [hz₀ a haS, hz₀ _ this]
    obtain ⟨ψ, hψ, hψz⟩ := hD.exists_potential hzedge hzs
    have hch : Cycle.Chain (D.PotentialStep ψ)
        ((x :: ((d :: I) ++ y :: (R ++ P)) : List _) : Cycle _) := by
      have := h.chain z ψ hψ hψz
      rw [hL, Cycle.coe_eq_coe.2 (List.isRotated_append (l := P))] at this
      simpa using this
    rw [Cycle.chain_coe_cons] at hch
    have hzero : ∀ a ∈ L, a ≠ x → a ≠ y → ψ (D.edge a) = ψ a := fun a ha h₁ h₂ => by
      have := hψz a
      rw [hzw a ha] at this
      simp [hw, h₁, h₂] at this
      linarith
    -- the potential is constant on either side
    have hconst : ∀ (a : Fin D.numCrossings × Fin 4) (l : List _),
        List.IsChain (D.PotentialStep ψ) (a :: l) →
        (∀ b ∈ l, b ∈ L ∧ b ≠ x ∧ b ≠ y) → ∀ b ∈ l, ψ b = ψ a := by
      intro a l
      induction l generalizing a with
      | nil => simp
      | cons c l ihl =>
        intro hc hb b hbm
        rw [List.isChain_cons_cons] at hc
        have e : ψ c = ψ a := by
          obtain ⟨h₁, h₂, h₃⟩ := hb c List.mem_cons_self
          rw [hc.1, hzero c h₁ h₂ h₃]
        rcases List.mem_cons.1 hbm with rfl | hbm
        · exact e
        · exact (ihl c hc.2 (fun b hb' => hb b (List.mem_cons_of_mem _ hb')) b hbm).trans e
    have hrot : L ~r x :: ((d :: I) ++ y :: (R ++ P)) := by
      rw [hL]
      simpa using (List.isRotated_append (l := P) (l' := x :: d :: I ++ y :: R))
    have hn' := hrot.nodup_iff.1 h.nodup
    rw [List.nodup_cons, List.nodup_middle, List.nodup_cons] at hn'
    have hmemL : ∀ b, b ∈ L ↔ b = x ∨ b ∈ d :: I ∨ b = y ∨ b ∈ R ++ P := fun b => by
      rw [hrot.mem_iff, List.mem_cons, List.mem_append, List.mem_cons (a := b) (b := y)]
    have hxI : x ∉ d :: I := fun e => hn'.1 (List.mem_append_left _ e)
    have hxRP : x ∉ R ++ P := fun e =>
      hn'.1 (List.mem_append_right _ (List.mem_cons_of_mem _ e))
    have hyI : y ∉ d :: I := fun e => hn'.2.1 (List.mem_append_left _ e)
    have hyRP : y ∉ R ++ P := fun e => hn'.2.1 (List.mem_append_right _ e)
    have hout' : D.edge d ∈ R ++ P := by
      rcases (hmemL _).1 (hall d (List.mem_cons_of_mem _ List.mem_cons_self)) with
        e | e | e | e
      · have : d = y := by rw [hy, ← e, D.edge_edge]
        exact absurd (this ▸ List.mem_cons_self) hyI
      · exact absurd e hout
      · have : d = x := D.edge.injective (e.trans hy)
        exact absurd (this ▸ List.mem_cons_self) hxI
      · exact e
    have hin : ∀ b ∈ d :: I, b ∈ L ∧ b ≠ x ∧ b ≠ y := fun b hb =>
      ⟨(hmemL b).2 (Or.inr (Or.inl hb)), fun e => hxI (e ▸ hb), fun e => hyI (e ▸ hb)⟩
    have hoth : ∀ b ∈ R ++ P, b ∈ L ∧ b ≠ x ∧ b ≠ y := fun b hb =>
      ⟨(hmemL b).2 (Or.inr (Or.inr (Or.inr hb))), fun e => hxRP (e ▸ hb), fun e => hyRP (e ▸ hb)⟩
    have h₁ : ψ d = ψ x := hconst x (d :: I)
      (hch.prefix ⟨y :: (R ++ P) ++ [x], by simp⟩) hin d List.mem_cons_self
    have h₂ : ψ (D.edge d) = ψ y := hconst y (R ++ P)
      (hch.infix ⟨x :: d :: I, [x], by simp⟩) hoth _ hout'
    have h₃ := hψz x
    rw [hzw x (by simp [hL])] at h₃
    rw [hzero d (hin d List.mem_cons_self).1 (hin d List.mem_cons_self).2.1
      (hin d List.mem_cons_self).2.2] at h₂
    simp [hw, hxy] at h₃
    linarith
  rcases List.mem_cons.1 hd with e | e
  · exact absurd e (D.edge_ne d)
  obtain ⟨I₁, I₂, rfl⟩ := List.append_of_mem e
  obtain ⟨A, B, z, hz, hzm⟩ := ih I₁.length (by simp [← hk]) (P := P ++ [x]) rfl
    (R := I₂ ++ D.edge x :: R) (x := d) (by simp [hL])
    fun a ha => hall a (List.mem_cons_of_mem _ (by
      rcases List.mem_cons.1 ha with rfl | ha <;> simp_all))
  exact ⟨A, B, z, hz, List.mem_cons_of_mem _ (by
    rcases List.mem_cons.1 hzm with rfl | hzm <;> simp_all)⟩

/-- A set of crossings closed under edges can be peeled to the empty line. -/
theorem IsPlanar.isPeeled_of_closed (hD : D.IsPlanar) {T : Finset (Fin D.numCrossings)}
    (hT : ∀ x : Fin D.numCrossings × Fin 4, x.1 ∈ T → (D.edge x).1 ∈ T) :
    D.IsPeeled T [] ∧ D.PeelInvariant T [] := by
  suffices key : ∀ (n : ℕ) (S : Finset (Fin D.numCrossings)) (L : List _),
      5 * (D.numCrossings - S.card) + L.length = n → S ⊆ T → D.IsPeeled S L →
      D.PeelInvariant S L → D.IsPeeled T [] ∧ D.PeelInvariant T [] by
    refine key _ ∅ [] rfl (Finset.empty_subset T) .nil
      ⟨by simp, by simp, by simp, fun w _ => ⟨0, ?_⟩, ?_⟩
    · simp
    · intros; exact Cycle.Chain.nil _
  intro n
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  intro S L hn hST hP hI
  have hlt : ∀ c ∉ S, (insert c S).card = S.card + 1 ∧ S.card < D.numCrossings := by
    intro c hc
    refine ⟨Finset.card_insert_of_notMem hc, ?_⟩
    simpa using Finset.card_lt_card (S.ssubset_univ_iff.2 fun e => hc (e ▸ Finset.mem_univ c))
  rcases L with _ | ⟨a, L'⟩
  · by_cases hS : S = T
    · exact hS ▸ ⟨hP, hI⟩
    obtain ⟨c, hcT, hc⟩ := Finset.exists_of_ssubset (lt_of_le_of_ne hST hS)
    refine ih _ ?_ (insert c S) (D.clockwiseSlots c 0) rfl (Finset.insert_subset hcT hST) ?_
      (hI.born hc 0)
    · have := hlt c hc
      simp [clockwiseSlots] at hn ⊢
      omega
    · simpa using IsPeeled.born [] [] c 0 hP hc
  by_cases hall : ∀ x ∈ a :: L', D.edge x ∈ a :: L'
  · obtain ⟨A, B, y, e, -⟩ : ∃ A B y, a :: L' = A ++ y :: D.edge y :: B ∧ y ∈ a :: L' := by
      have ha : D.edge a ∈ L' :=
        (List.mem_cons.1 (hall a List.mem_cons_self)).resolve_left (D.edge_ne a)
      obtain ⟨I, R, e⟩ := List.append_of_mem ha
      obtain ⟨A, B, y, h₁, h₂⟩ :=
        hI.exists_adjacent hD (P := []) (I := I) (R := R) (x := a) (by simp [e])
          fun b hb => hall b (by
            rcases List.mem_cons.1 hb with rfl | hb <;> simp_all)
      exact ⟨A, B, y, h₁, h₁ ▸ by simp⟩
    rw [e] at hn hP hI
    refine ih _ ?_ S (A ++ B) rfl hST (.cap A B y hP) hI.cap
    simp at hn ⊢
    omega
  · simp only [not_forall] at hall
    obtain ⟨x, hx, hout⟩ := hall
    obtain ⟨A, B, e⟩ := List.append_of_mem hx
    rw [e] at hn hP hI hout
    have hc : (D.edge x).1 ∉ S := fun h => by
      have := (hI.closed _ h hout).2
      rw [D.edge_edge] at this
      simp at this
    refine ih _ ?_ (insert (D.edge x).1 S) _ rfl
      (Finset.insert_subset (hT x (hST (hI.fst_mem x (by simp)))) hST) ?_ (hI.join hc)
    · have := hlt _ hc
      simp at hn ⊢
      omega
    · have h := IsPeeled.born (A ++ [x]) B (D.edge x).1 (D.edge x).2 (by simpa using hP) hc
      refine .cap A _ x ?_
      simpa [clockwiseSlots] using h

/-- A planar code can be peeled to the empty line. -/
theorem IsPlanar.isPeeled (hD : D.IsPlanar) : D.IsPeeled Finset.univ [] :=
  (hD.isPeeled_of_closed fun _ _ => Finset.mem_univ _).1

/-- A planar code can be peeled until only the two slots of a given edge are open. -/
theorem IsPlanar.isPeeled_cut (hD : D.IsPlanar) (a : Fin D.numCrossings × Fin 4) :
    D.IsPeeled Finset.univ [a, D.edge a] := by
  classical
  set T : Finset (Fin D.numCrossings) :=
    Finset.univ.filter fun c => ¬ D.pieceSetoid (c, 0) a with hTdef
  have hslot : ∀ c s, D.pieceSetoid (c, s) (c, 0) := by
    intro c s
    have h : ∀ u, D.pieceSetoid (c, u) (c, u + 1) := fun u => .rel _ _ (Or.inr rfl)
    fin_cases s
    exacts [Setoid.refl' _ _, Setoid.symm' _ (h 0),
      Setoid.symm' _ (Setoid.trans' _ (h 0) (h 1)),
      Setoid.symm' _ (Setoid.trans' _ (Setoid.trans' _ (h 0) (h 1)) (h 2))]
  have hT : ∀ x : Fin D.numCrossings × Fin 4, x.1 ∈ T → (D.edge x).1 ∈ T := by
    intro x hx
    simp only [hTdef, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact fun h => hx (Setoid.trans' _ (Setoid.symm' _ (hslot x.1 x.2))
      (Setoid.trans' _ (.rel _ _ (Or.inl rfl)) (Setoid.trans' _ (hslot _ (D.edge x).2) h)))
  obtain ⟨hP₀, hI₀⟩ := hD.isPeeled_of_closed hT
  have haT : a.1 ∉ T := by
    simpa [hTdef] using Setoid.symm' _ (hslot a.1 a.2)
  suffices key : ∀ (n : ℕ) (S : Finset (Fin D.numCrossings)) (R : List _),
      5 * (D.numCrossings - S.card) + R.length = n → T ⊆ S → Even (R.length + 1) →
      D.IsPeeled S (a :: R) → D.PeelInvariant S (a :: R) →
      D.IsPeeled Finset.univ [a, D.edge a] by
    refine key _ (insert a.1 T) [(a.1, a.2 + 3), (a.1, a.2 + 2), (a.1, a.2 + 1)] rfl
      (Finset.subset_insert _ _) ⟨2, rfl⟩ ?_
      (by simpa [clockwiseSlots] using hI₀.born haT a.2)
    simpa [clockwiseSlots] using IsPeeled.born [] [] a.1 a.2 hP₀ haT
  intro n
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  intro S R hn hTS heven hP hI
  have hn' := hI.nodup
  rw [List.nodup_cons] at hn'
  by_cases hall : ∀ x ∈ R, D.edge x ∈ a :: R
  swap
  · simp only [not_forall] at hall
    obtain ⟨x, hx, hout⟩ := hall
    obtain ⟨A, B, rfl⟩ := List.append_of_mem hx
    have hc : (D.edge x).1 ∉ S := fun h => by
      have := (hI.closed _ h hout).2
      rw [D.edge_edge] at this
      simp at this
    rw [← List.cons_append] at hP hI
    refine ih _ ?_ (insert (D.edge x).1 S) _ rfl (hTS.trans (Finset.subset_insert _ _)) ?_ ?_
      (by simpa using hI.join hc)
    · have := Finset.card_lt_card (S.ssubset_univ_iff.2 fun e => hc (e ▸ Finset.mem_univ _))
      rw [Finset.card_insert_of_notMem hc]
      simp at hn this ⊢
      omega
    · simp [parity_simps] at heven ⊢; tauto
    · have h := IsPeeled.born (a :: A ++ [x]) B (D.edge x).1 (D.edge x).2 (by simpa using hP) hc
      simpa using IsPeeled.cap (a :: A) _ x (by simpa [clockwiseSlots] using h)
  have capped : ∀ {P I Q : List (Fin D.numCrossings × Fin 4)} {x : Fin D.numCrossings × Fin 4},
      a :: R = P ++ (x :: I ++ D.edge x :: Q) →
      (∀ b ∈ x :: I, D.edge b ∈ a :: R ∧ (b = a → I ≠ [])) →
      D.IsPeeled Finset.univ [a, D.edge a] := by
    intro P I Q x hL hmem
    obtain ⟨A, B, y, e, hy⟩ := hI.exists_adjacent hD hL fun b hb => (hmem b hb).1
    have hya : y ≠ a := by
      intro hya
      rcases A with _ | ⟨a', A⟩
      · obtain ⟨-, hR⟩ := List.cons.inj e
        rw [hya] at hR
        rcases P with _ | ⟨p, P⟩
        · obtain ⟨rfl, hR'⟩ := List.cons.inj hL
          rcases I with _ | ⟨d, I⟩
          · exact (hmem a List.mem_cons_self).2 rfl rfl
          · have hd := (List.cons.inj (hR'.symm.trans hR)).1
            have := hn'.2
            rw [hR', hd] at this
            simp at this
        · obtain ⟨rfl, hR'⟩ := List.cons.inj hL
          refine hn'.1 ?_
          rw [hR']
          exact List.mem_append_right _ (List.mem_append_left _ (hya ▸ hy))
      · obtain ⟨rfl, hR⟩ := List.cons.inj e
        exact hn'.1 (by simp [hR, hya])
    rcases A with _ | ⟨a', A⟩
    · exact absurd (List.cons.inj e).1.symm hya
    obtain ⟨rfl, hR⟩ := List.cons.inj e
    rw [e] at hP hI
    refine ih _ ?_ S (A ++ B) rfl hTS ?_ (.cap (a :: A) B y hP) hI.cap
    · simp [hR] at hn ⊢; omega
    · simp [hR, parity_simps] at heven ⊢; tauto
  by_cases ha : D.edge a ∈ R
  · obtain ⟨I, Q, rfl⟩ := List.append_of_mem ha
    rcases I with _ | ⟨d, I⟩
    · rcases Q with _ | ⟨x, Q⟩
      · have hS : S = Finset.univ := by
          refine Finset.eq_univ_iff_forall.2 fun c => by_contra fun hc => ?_
          have hcT : ¬ c ∈ T := fun h => hc (hTS h)
          simp only [hTdef, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hcT
          have hstep : ∀ u v, D.pieceSetoid u v → (u.1 ∈ S ↔ v.1 ∈ S) := by
            intro u v huv
            induction huv with
            | rel u v huv =>
              rcases huv with rfl | rfl
              · have inL : ∀ w ∈ ([a, D.edge a] : List _), (D.edge w).1 ∈ S := by
                  simp [hI.fst_mem a (by simp), hI.fst_mem (D.edge a) (by simp), D.edge_edge]
                constructor <;> intro hu
                · by_cases hm : u ∈ ([a, D.edge a] : List _)
                  exacts [inL u hm, (hI.closed u hu hm).1]
                · by_cases hm : D.edge u ∈ ([a, D.edge a] : List _)
                  exacts [by simpa [D.edge_edge] using inL _ hm,
                    by simpa [D.edge_edge] using (hI.closed _ hu hm).1]
              · rfl
            | refl => rfl
            | symm _ _ _ h => exact h.symm
            | trans _ _ _ _ _ h h' => exact h.trans h'
          exact hc ((hstep _ _ hcT).2 (hI.fst_mem a (by simp)))
        exact hS ▸ by simpa using hP
      · have hx : D.edge x ∈ Q := by
          have := hall x (by simp)
          simp [D.edge_ne] at this
          rcases this with e | e | e
          · simp [← e, D.edge_edge] at hn'
          · simp [e] at hn'
          · exact e
        obtain ⟨I, Q, rfl⟩ := List.append_of_mem hx
        refine capped (P := [a, D.edge a]) (I := I) (Q := Q) (x := x) rfl fun b hb =>
          ⟨hall b (List.mem_cons_of_mem _ (List.mem_append_left _ hb : b ∈ (x :: I) ++ _)),
            fun e => absurd ?_ hn'.1⟩
        exact e ▸ List.mem_cons_of_mem _ (List.mem_append_left _ hb : b ∈ (x :: I) ++ _)
    · refine capped (P := []) (I := d :: I) (Q := Q) (x := a) (by simp) fun b hb =>
        ⟨?_, fun _ => by simp⟩
      rcases List.mem_cons.1 hb with rfl | hb
      · simp
      · exact hall b (List.mem_append_left _ hb)
  · rcases R with _ | ⟨x, Q⟩
    · simp at heven
    have hx : D.edge x ∈ Q := by
      have := hall x (by simp)
      simp [D.edge_ne] at this
      rcases this with e | e
      · exact absurd (by simp [← e, D.edge_edge]) ha
      · exact e
    obtain ⟨I, Q, rfl⟩ := List.append_of_mem hx
    refine capped (P := [a]) (I := I) (Q := Q) (x := x) rfl fun b hb =>
      ⟨hall b (List.mem_append_left _ hb : b ∈ (x :: I) ++ _), fun e => absurd ?_ hn'.1⟩
    exact e ▸ (List.mem_append_left _ hb : b ∈ (x :: I) ++ _)

end Canon.UnorientedDiagram
