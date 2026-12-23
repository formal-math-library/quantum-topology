import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CapCup
import Canon.Other.Proofs.Lemmas.KnotPolynomial.CutDiagram.Tour

/-!
# Two parallels along the tour of a cut diagram

Two neighbouring parallels of the cable of a cut knot diagram keep their places along the tour.
The crossings on them divide the cable into those of the cable with two parallels fewer and
crossings that, when straight, only join these.
-/

noncomputable section

namespace Canon.CutDiagram

open Finset PlanarMatching

attribute [local instance] Classical.propDecidable

section Skip

variable {n : ℕ}

/-- The positions of a pair of neighbours among `n + 2` positions. -/
def IsPairPos (q : Fin (n + 1)) (k : Fin (n + 2)) : Prop := (k : ℕ) = q ∨ (k : ℕ) = q + 1

theorem isPairPos_inl (q : Fin (n + 1)) (e : Fin 2) : IsPairPos q (skipEquiv q (.inl e)) := by
  simp [IsPairPos]; omega

theorem not_isPairPos_inr (q : Fin (n + 1)) (k : Fin n) : ¬IsPairPos q (skipEquiv q (.inr k)) := by
  simp only [IsPairPos, skipEquiv_inr]
  split <;> omega

theorem isPairPos_rev {q : Fin (n + 1)} {k : Fin (n + 2)} :
    IsPairPos q.rev k.rev ↔ IsPairPos q k := by
  simp only [IsPairPos, Fin.val_rev]
  omega

theorem skipEquiv_rev_inr (q : Fin (n + 1)) (k : Fin n) :
    skipEquiv q.rev (.inr k.rev) = (skipEquiv q (.inr k)).rev := by
  apply Fin.ext
  simp only [skipEquiv_inr, Fin.val_rev]
  split <;> split <;> omega

theorem skipEquiv_inr_injective (q : Fin (n + 1)) :
    Function.Injective fun k => skipEquiv q (.inr k) :=
  (skipEquiv q).injective.comp Sum.inr_injective

theorem exists_skipEquiv_inr {q : Fin (n + 1)} {k : Fin (n + 2)} (h : ¬IsPairPos q k) :
    ∃ j, skipEquiv q (.inr j) = k := by
  obtain ⟨e | j, rfl⟩ := (skipEquiv q).surjective k
  exacts [absurd (isPairPos_inl q e) h, ⟨j, rfl⟩]

end Skip

variable (K : CutDiagram) {n N : ℕ} (p : Fin (n + 1))

/-- The place of the pair among the parallels through a point. -/
def pairAt (x : (Fin K.numCrossings × Fin 4) ⊕ Fin 2) : Fin (n + 1) :=
  if K.side x then p else p.rev

theorem pairAt_edge (x : (Fin K.numCrossings × Fin 4) ⊕ Fin 2) :
    K.pairAt p (K.edge x) = (K.pairAt p x).rev := by
  by_cases h : K.side x <;> simp [pairAt, h, K.side_edge]

theorem pairAt_add_two (c : Fin K.numCrossings) (r : Fin 4) :
    K.pairAt p (.inl (c, r + 2)) = (K.pairAt p (.inl (c, r))).rev := by
  by_cases h : K.side (.inl (c, r)) <;> simp [pairAt, h, K.side_straight (c, r)]

theorem pairAt_inr_zero : K.pairAt p (.inr 0) = p := by simp [pairAt, K.side_inr_zero]

theorem pairAt_inr_one : K.pairAt p (.inr 1) = p.rev := by simp [pairAt, K.not_side_inr_one]

theorem pairAt_tour {t : ℕ} (ht : t ≤ K.tourLength) : K.pairAt p (K.tour t) = p := by
  simp [pairAt, show K.side (K.tour t) from ⟨t, ht, rfl⟩]

/-- The crossings on the pair. -/
def pairCrossings : Finset (Fin K.numCrossings × Fin (n + 2) × Fin (n + 2)) :=
  univ.filter fun x =>
    IsPairPos (K.pairAt p (.inl (x.1, 0))) x.2.1 ∨ IsPairPos (K.pairAt p (.inl (x.1, 1))) x.2.2

theorem mem_pairCrossings (c : Fin K.numCrossings) (r : Fin 4) (a b : Fin (n + 2)) :
    (c, gridPos r (a, b)) ∈ K.pairCrossings p ↔
      IsPairPos (K.pairAt p (.inl (c, r))) a ∨ IsPairPos (K.pairAt p (.inl (c, r + 1))) b := by
  have h2 : K.pairAt p (.inl (c, (2 : Fin 4))) = (K.pairAt p (.inl (c, 0))).rev :=
    K.pairAt_add_two p c 0
  have h3 : K.pairAt p (.inl (c, (3 : Fin 4))) = (K.pairAt p (.inl (c, 1))).rev :=
    K.pairAt_add_two p c 1
  have e : ∀ (q : Fin (n + 1)) k, IsPairPos q.rev k ↔ IsPairPos q k.rev := fun q k => by
    rw [← isPairPos_rev, Fin.rev_rev]
  fin_cases r <;> simp [pairCrossings, gridPos_eq, h2, h3, e, or_comm]
  exact or_comm

/-- A crossing of the smaller cable among those of the larger. -/
def keep (x : Fin K.numCrossings × Fin n × Fin n) :
    Fin K.numCrossings × Fin (n + 2) × Fin (n + 2) :=
  (x.1, skipEquiv (K.pairAt p (.inl (x.1, 0))) (.inr x.2.1),
    skipEquiv (K.pairAt p (.inl (x.1, 1))) (.inr x.2.2))

theorem keep_gridPos (c : Fin K.numCrossings) (r : Fin 4) (a b : Fin n) :
    K.keep p (c, gridPos r (a, b)) =
      (c, gridPos r (skipEquiv (K.pairAt p (.inl (c, r))) (.inr a),
        skipEquiv (K.pairAt p (.inl (c, r + 1))) (.inr b))) := by
  have h2 : K.pairAt p (.inl (c, (2 : Fin 4))) = (K.pairAt p (.inl (c, 0))).rev :=
    K.pairAt_add_two p c 0
  have h3 : K.pairAt p (.inl (c, (3 : Fin 4))) = (K.pairAt p (.inl (c, 1))).rev :=
    K.pairAt_add_two p c 1
  have e : ∀ (q : Fin (n + 1)) k,
      (skipEquiv q.rev (.inr k)).rev = skipEquiv q (.inr k.rev) := fun q k => by
    conv_lhs => rw [← Fin.rev_rev k, skipEquiv_rev_inr, Fin.rev_rev]
  fin_cases r <;> simp [keep, gridPos_eq, h2, h3, e]

theorem keep_injective : Function.Injective (K.keep (n := n) p) := by
  rintro ⟨c, a, b⟩ ⟨c', a', b'⟩ h
  simp only [keep, Prod.mk.injEq] at h
  obtain ⟨rfl, ha, hb⟩ := h
  rw [skipEquiv_inr_injective _ ha, skipEquiv_inr_injective _ hb]

theorem notMem_pairCrossings_iff (x : Fin K.numCrossings × Fin (n + 2) × Fin (n + 2)) :
    x ∉ K.pairCrossings p ↔ x ∈ Set.range (K.keep (n := n) p) := by
  constructor
  · intro h
    simp only [pairCrossings, mem_filter, mem_univ, true_and, not_or] at h
    obtain ⟨a, ha⟩ := exists_skipEquiv_inr h.1
    obtain ⟨b, hb⟩ := exists_skipEquiv_inr h.2
    exact ⟨(x.1, a, b), by simp [keep, ha, hb]⟩
  · rintro ⟨y, rfl⟩
    simp [pairCrossings, keep, not_isPairPos_inr]

section Lines

variable {π : Fin N ⊕ Fin N → Fin N ⊕ Fin N} {S : Finset (Fin K.numCrossings × Fin N × Fin N)}

/-- Points of the cable joined by edges, straight passage through the crossings in `S` and the
pairing `π` of the box. -/
abbrev cableThrough (S : Finset (Fin K.numCrossings × Fin N × Fin N))
    (π : Fin N ⊕ Fin N → Fin N ⊕ Fin N) : Setoid (K.CablePoint N) :=
  BoxSum.through (K.cableEdge N) S id π

/-- Along a line, straight crossings join the slots. -/
theorem through_segment (c : Fin K.numCrossings) (s : Fin 4) (a b b' : Fin N) (hb : b ≤ b')
    (hS : ∀ k, b ≤ k → k < b' → (c, gridPos s (a, k)) ∈ S) :
    K.cableThrough S π (.inl (.inl ((c, gridPos s (a, b)), s)))
      (.inl (.inl ((c, gridPos s (a, b')), s))) := by
  obtain ⟨d, hd⟩ : ∃ d, (b : ℕ) + d = b' := ⟨b' - b, by omega⟩
  induction d generalizing b' with
  | zero => rw [Fin.ext hd.symm]
  | succ d ih =>
    let b₀ : Fin N := ⟨b + d, by omega⟩
    have h0 : b₀ < b' := by simp only [Fin.lt_def, b₀]; omega
    refine .trans _ _ _ (ih b₀ (by simp only [Fin.le_def, b₀]; omega) (fun k hk hk' =>
      hS k hk (hk'.trans h0)) rfl) (.trans _ _ _ (.rel _ _ (.inr rfl)) ?_)
    rw [Sum.map_inl, Sum.map_inl, if_pos (hS b₀ (by simp only [Fin.le_def, b₀]; omega) h0)]
    refine .rel _ _ (.inl ?_)
    rw [cableEdge_apply, K.cableStep_inner' c s a b₀ b' (by simp [b₀]; omega)]

/-- From a slot to the port behind the last crossing of its line. -/
theorem through_port (c : Fin K.numCrossings) (s : Fin 4) (a b : Fin N)
    (hS : ∀ k, b ≤ k → (c, gridPos s (a, k)) ∈ S) :
    K.cableThrough S π (.inl (.inl ((c, gridPos s (a, b)), s)))
      (K.port (K.edge (.inl (c, s + 2))) a) := by
  let l : Fin N := ⟨N - 1, by have := a.pos; omega⟩
  have hl : b ≤ l := by simp only [Fin.le_def, l]; omega
  refine .trans _ _ _ (K.through_segment c s a b l hl fun k hk _ => hS k hk)
    (.trans _ _ _ (.rel _ _ (.inr rfl)) ?_)
  rw [Sum.map_inl, Sum.map_inl, if_pos (hS l hl)]
  refine .rel _ _ (.inl ?_)
  have hp : K.port (.inl (c, s + 2)) a.rev =
      .inl (.inl ((c, gridPos s (a, l)), s + 2)) := by
    simp only [port, gridPos_add_two, Fin.rev_rev]
    congr 7
  rw [← hp, cableEdge_apply, K.cableStep_port, Fin.rev_rev]

/-- The crossings on a parallel through the first `t` crossings of the tour. -/
theorem through_tour (i : Fin N) {t : ℕ} (ht : t ≤ K.tourLength)
    (hS : ∀ t' < t, ∀ c r, K.tour t' = .inl (c, r) → ∀ k, (c, gridPos r (i, k)) ∈ S) :
    K.cableThrough S π (.inr (.inr i)) (K.port (K.tour t) i) := by
  induction t with
  | zero =>
    refine .rel _ _ (.inl ?_)
    rw [cableEdge_apply]
    rfl
  | succ t ih =>
    obtain ⟨⟨c, r⟩, hx⟩ := K.tour_eq_inl (t := t) ht
    have h1 := ih (by omega) fun t' ht' => hS t' (by omega)
    rw [hx] at h1
    refine .trans _ _ _ h1 ?_
    rw [K.tour_succ, hx]
    exact K.through_port c r i _ fun k _ => hS t (by omega) c r hx k

/-- From the start of a line into it. -/
theorem through_slot (c : Fin K.numCrossings) (r : Fin 4) (i j : Fin N)
    (hS : ∀ k < j, (c, gridPos r (i, k)) ∈ S) :
    K.cableThrough S π (K.port (.inl (c, r)) i) (.inl (.inl ((c, gridPos r (i, j)), r))) :=
  K.through_segment c r i ⟨0, i.pos⟩ j (by simp [Fin.le_def]) fun k _ hk => hS k hk

end Lines

end Canon.CutDiagram
