/-
What the codes of vertical vertices and the moves between them say.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.Code
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.Realisation

/-!
# Circles, ends and moves of codes

The circles without chains are those with a torus end, an end of a code is the end of a position
on one circle, and a move in the list is the same as bijections of the circles and of the cones
with two signs, characters and shifts that keep kinds and invariants.

## Main results

* `LowDimensionalTopology.Fibred.VerticalCode.mem_allEnds`: the ends by positions.
* `LowDimensionalTopology.Fibred.VerticalMove.exists_data`, `LowDimensionalTopology.Fibred.mk_mem_verticalMoves`:
  the moves in the list.

This file contains lemmas and auxiliary definitions only.
-/

open LowDimensionalTopology.GraphSystems LowDimensionalTopology.AffineGluing LowDimensionalTopology.SeifertBordered

namespace LowDimensionalTopology.Fibred

/-- A sign is the sign of its bit. -/
theorem bitSign_decide (s : ℤˣ) : bitSign (decide (s = 1)) = s := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp [bitSign]

/-- The integer of a bit is its sign. -/
theorem coe_bitSign (b : Bool) : ((bitSign b : ℤˣ) : ℤ) = bitInt b := by cases b <;> rfl

/-- Equal bits give the product of the signs. -/
theorem bitSign_beq (a b : Bool) : bitSign (a == b) = bitSign a * bitSign b := by
  cases a <;> cases b <;> decide

namespace VerticalCode

variable {c : VerticalCode}

/-- A circle with a torus end carries no chain. -/
theorem not_chained_inl {j : Fin c.numCircles} {p : ℕ × Option ℕ} (h : c.circle j = Sum.inl p) :
    ¬ Chained c.full c.len j := by
  rintro ⟨hf, hl⟩
  obtain ⟨e, _ | k⟩ := p <;> simp [full, len, h, circleLen, circleMirror] at hf hl

/-- A circle without a torus end carries a chain. -/
theorem chained_inr (hc : c.IsValid) {j : Fin c.numCircles} {l : List ℕ}
    (h : c.circle j = Sum.inr l) : Chained c.full c.len j :=
  ⟨by simp [full, h, circleMirror], by
    have := hc.chain_ne _ (circle_mem j)
    rw [h, Ne, Sum.inr.injEq] at this
    simpa [len, h, circleLen, List.length_pos_iff] using this⟩

/-- The positions of the ends at a circle. -/
theorem length_circleEnds (hc : c.IsValid) (j : Fin c.numCircles) :
    (Chained c.full c.len j → (circleEnds (c.circle j)).length = c.len j) ∧
      (¬ Chained c.full c.len j → (circleEnds (c.circle j)).length = 1) := by
  rcases h : c.circle j with p | l
  · exact ⟨fun hch => absurd hch (not_chained_inl h), fun _ => rfl⟩
  · exact ⟨fun _ => by simp [circleEnds, len, h, circleLen],
      fun hn => absurd (chained_inr hc h) hn⟩

/-- The end at a position is an end. -/
theorem endNum_mem (j : Fin c.numCircles) {i : ℕ} (hi : i < (circleEnds (c.circle j)).length) :
    c.endNum j i ∈ c.allEnds := by
  refine List.mem_flatMap.2 ⟨_, circle_mem j, ?_⟩
  rw [endNum, List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

/-- The end of a circle without a chain is an end. -/
theorem endNum_zero_mem (hc : c.IsValid) {j : Fin c.numCircles} (hj : ¬ Chained c.full c.len j) :
    c.endNum j 0 ∈ c.allEnds :=
  endNum_mem j (by rw [(length_circleEnds hc j).2 hj]; exact one_pos)

/-- The end of a pair is an end. -/
theorem endNum_pair_mem (hc : c.IsValid) {j : Fin c.numCircles} (hj : c.full j = false)
    (i : Fin (c.len j)) : c.endNum j i ∈ c.allEnds :=
  endNum_mem j (by rw [(length_circleEnds hc j).1 ⟨hj, i.pos⟩]; exact i.isLt)

/-- **An end is that of a circle without a chain or of a pair.** -/
theorem mem_allEnds (hc : c.IsValid) {k : ℕ} (h : k ∈ c.allEnds) :
    (∃ j : Fin c.numCircles, ¬ Chained c.full c.len j ∧ k = c.endNum j 0) ∨
      ∃ (j : Fin c.numCircles) (i : Fin (c.len j)), c.full j = false ∧ k = c.endNum j i := by
  obtain ⟨x, hx, hk⟩ := List.mem_flatMap.1 h
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hk
  have e : c.circle j = c.2.2[j] := List.getD_eq_getElem _ _ hj
  set J : Fin c.numCircles := ⟨j, hj⟩
  have hlen := length_circleEnds hc J
  have hnum : (circleEnds c.2.2[j])[i] = c.endNum j i := by
    rw [endNum, e, List.getD_eq_getElem _ _ hi]
  by_cases hJ : Chained c.full c.len J
  · have := hlen.1 hJ
    rw [show c.circle J = c.2.2[j] from e] at this
    exact Or.inr ⟨J, ⟨i, this ▸ hi⟩, hJ.1, hnum⟩
  · have := hlen.2 hJ
    rw [show c.circle J = c.2.2[j] from e] at this
    obtain rfl : i = 0 := by omega
    exact Or.inl ⟨J, hJ, hnum⟩

/-- A mirror is that of a circle. -/
theorem mem_allMirrors {k : ℕ} (h : k ∈ c.allMirrors) :
    ∃ j : Fin c.numCircles, circleMirror (c.circle j) = some k := by
  obtain ⟨x, hx, hk⟩ := List.mem_filterMap.1 h
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  exact ⟨⟨j, hj⟩, by rw [show c.circle j = c.2.2[j] from List.getD_eq_getElem _ _ hj]; exact hk⟩

/-- The mirror of a circle is a mirror. -/
theorem mirror_mem {j : Fin c.numCircles} {k : ℕ} (h : circleMirror (c.circle j) = some k) :
    k ∈ c.allMirrors :=
  List.mem_filterMap.2 ⟨_, circle_mem j, h⟩

end VerticalCode

/-- The data of a move in the list: bijections keeping kinds and invariants, and shifts. -/
structure IsMoveData (c c' : VerticalCode) (m : VerticalMove)
    (σ : Fin c.numCircles ≃ Fin c'.numCircles) (τ : Fin c.numCones ≃ Fin c'.numCones) : Prop where
  /-- The circles. -/
  circleImage : ∀ j : Fin c.numCircles, m.circleImage j = σ j
  /-- The cones. -/
  coneImage : ∀ i : Fin c.numCones, m.coneImage i = τ i
  /-- Kinds are kept. -/
  full : ∀ j, c'.full (σ j) = c.full j
  /-- Lengths are kept. -/
  len : ∀ j, c'.len (σ j) = c.len j
  /-- Orders are kept. -/
  orders : ∀ i, c'.orders (τ i) = c.orders i
  /-- The invariants agree up to the signs. -/
  dvd : ∀ i, (c.orders i : ℤ) ∣
    ((bitSign m.1.2 : ℤˣ) : ℤ) * c'.invariants (τ i) - ((bitSign m.1.1 : ℤˣ) : ℤ) * c.invariants i

/-- A list that lists a permutation of the numbers below `k`. -/
theorem exists_equiv_of_mem_vertexMaps {k k' : ℕ} (hk : k = k') {l : List ℕ}
    (h : l ∈ vertexMaps k) : ∃ σ : Fin k ≃ Fin k', ∀ j : Fin k, l.getD j 0 = σ j := by
  obtain ⟨π, rfl⟩ := mem_vertexMaps.1 h
  subst hk
  exact ⟨π, fun j => by simp⟩

/-- The candidates. -/
theorem mem_moveCandidates {c : VerticalCode} {m : VerticalMove} : m ∈ moveCandidates c ↔
    m.2.1.1 ∈ vertexMaps c.numCircles ∧ m.2.1.2 ∈ vertexMaps c.numCones ∧
    m.2.2.1 ∈ selections (List.replicate c.numCircles (bif c.1.1 then [true] else [true, false])) ∧
    m.2.2.2 ∈ selections ((List.range c.numCircles).map fun j =>
      List.range (max (circleLen (c.circle j)) 1)) := by
  obtain ⟨⟨s, d⟩, ⟨σ, τ⟩, u, t⟩ := m
  simp only [moveCandidates, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨sd, -, σ', hσ, τ', hτ, u', hu, t', ht, -, ⟨rfl, rfl⟩, rfl, rfl⟩
    exact ⟨hσ, hτ, hu, ht⟩
  · rintro ⟨hσ, hτ, hu, ht⟩
    exact ⟨(s, d), ⟨s, by cases s <;> simp, d, by cases d <;> simp, rfl⟩, σ, hσ, τ, hτ, u, hu,
      t, ht, rfl, ⟨rfl, rfl⟩, rfl, rfl⟩

/-- **What a move in the list says.** -/
theorem VerticalMove.exists_data {c c' : VerticalCode} {m : VerticalMove}
    (h : m ∈ verticalMoves c c') :
    c.1 = c'.1 ∧ (c.1.1 = true → ∀ j < c.numCircles, m.bit j = true) ∧
      ∃ σ τ, IsMoveData c c' m σ τ := by
  rw [verticalMoves] at h
  cases hcond : (c.1 == c'.1) && (c.numCircles == c'.numCircles) && (c.numCones == c'.numCones)
  · simp [hcond] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
  obtain ⟨⟨h1, hn⟩, hr⟩ := hcond
  simp only [h1, hn, hr, beq_self_eq_true, Bool.and_self, cond_true, List.mem_filter,
    mem_moveCandidates] at h
  obtain ⟨⟨hσ, hτ, hu, -⟩, htest⟩ := h
  obtain ⟨σ, hσ'⟩ := exists_equiv_of_mem_vertexMaps hn (by rwa [← hn] at hσ)
  obtain ⟨τ, hτ'⟩ := exists_equiv_of_mem_vertexMaps hr (by rwa [← hr] at hτ)
  simp only [VerticalMove.test, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    beq_iff_eq] at htest
  obtain ⟨hc, hk⟩ := htest
  refine ⟨h1, fun hε j hj => ?_, σ, τ, hσ', hτ', fun j => ?_, fun j => ?_, fun i => ?_,
    fun i => ?_⟩
  · have hlen := (mem_selections.1 hu).length_eq
    rw [List.length_replicate] at hlen
    have hget := (mem_selections.1 hu).get (i := j) (by omega) (by
      simp only [List.length_replicate]; omega)
    rw [h1] at hε
    simp only [List.get_eq_getElem, List.getElem_replicate, hε, cond_true,
      List.mem_singleton] at hget
    rw [VerticalMove.bit, List.getD_eq_getElem _ _ (by omega)]
    exact hget
  · have := (hc j j.isLt).1
    rw [show m.circleImage j = σ j from hσ' j] at this
    exact this.symm
  · have := (hc j j.isLt).2
    rw [show m.circleImage j = σ j from hσ' j] at this
    exact this.symm
  · have := (hk i i.isLt).1
    rw [show m.coneImage i = τ i from hτ' i] at this
    exact this.symm
  · have := Int.dvd_of_emod_eq_zero (hk i i.isLt).2
    rw [VerticalMove.coneDefect, show m.coneImage i = τ i from hτ' i] at this
    rw [coe_bitSign, coe_bitSign, ← dvd_neg, neg_sub]
    exact this

/-- **The move of given data is in the list.** -/
theorem mk_mem_verticalMoves {c c' : VerticalCode} (h1 : c.1 = c'.1)
    (σ : Fin c.numCircles ≃ Fin c'.numCircles) (τ : Fin c.numCones ≃ Fin c'.numCones) (s d : ℤˣ)
    (u : Fin c.numCircles → ℤˣ) (hu : c.1.1 = true → ∀ j, u j = 1) (t : Fin c.numCircles → ℕ)
    (ht : ∀ j, t j < max (c.len j) 1) (hfull : ∀ j, c'.full (σ j) = c.full j)
    (hlen : ∀ j, c'.len (σ j) = c.len j) (hord : ∀ i, c'.orders (τ i) = c.orders i)
    (hdvd : ∀ i, (c.orders i : ℤ) ∣ (d : ℤ) * c'.invariants (τ i) - (s : ℤ) * c.invariants i) :
    ∃ m ∈ verticalMoves c c', IsMoveData c c' m σ τ ∧ bitSign m.1.1 = s ∧ bitSign m.1.2 = d ∧
      (∀ j : Fin c.numCircles, bitSign (m.bit j) = u j) ∧
        ∀ j : Fin c.numCircles, m.shift j = t j := by
  set m : VerticalMove := ((decide (s = 1), decide (d = 1)),
    (List.ofFn fun j => ((σ j : Fin _) : ℕ), List.ofFn fun i => ((τ i : Fin _) : ℕ)),
    List.ofFn fun j => decide (u j = 1), List.ofFn t)
  have hσ : ∀ j : Fin c.numCircles, m.circleImage j = σ j := fun j => by
    simp [m, VerticalMove.circleImage]
  have hτ : ∀ i : Fin c.numCones, m.coneImage i = τ i := fun i => by
    simp [m, VerticalMove.coneImage]
  have hn := Fin.equiv_iff_eq.1 ⟨σ⟩
  have hr := Fin.equiv_iff_eq.1 ⟨τ⟩
  refine ⟨m, ?_, ⟨hσ, hτ, hfull, hlen, hord, fun i => ?_⟩, bitSign_decide s, bitSign_decide d,
    fun j => ?_, fun j => ?_⟩
  · rw [verticalMoves, beq_iff_eq.2 h1, beq_iff_eq.2 hn, beq_iff_eq.2 hr, Bool.and_self,
      Bool.and_self, cond_true, List.mem_filter, mem_moveCandidates]
    have hperm : ∀ {k k' : ℕ} (e : Fin k ≃ Fin k'),
        List.ofFn (fun j => ((e j : Fin k') : ℕ)) ∈ vertexMaps k := fun {k k'} e => by
      obtain rfl := Fin.equiv_iff_eq.1 ⟨e⟩
      exact mem_vertexMaps.2 ⟨e, rfl⟩
    refine ⟨⟨hperm σ, hperm τ, mem_selections.2 (List.forall₂_iff_get.2 ⟨by simp [m], ?_⟩),
      mem_selections.2 (List.forall₂_iff_get.2 ⟨by simp [m], ?_⟩)⟩, ?_⟩
    · intro i hi _
      have hi' : i < c.numCircles := by simpa [m] using hi
      simp only [List.get_eq_getElem, List.getElem_replicate]
      cases hε : c.1.1
      · simp
      · simp [m, hu hε ⟨i, hi'⟩]
    · intro i hi _
      have hi' : i < c.numCircles := by simpa [m] using hi
      simpa [m, VerticalCode.len] using ht ⟨i, hi'⟩
    · simp only [VerticalMove.test, Bool.and_eq_true, List.all_eq_true, List.mem_range,
        beq_iff_eq]
      refine ⟨fun j hj => ?_, fun i hi => ?_⟩
      · rw [show m.circleImage j = σ ⟨j, hj⟩ from hσ ⟨j, hj⟩]
        exact ⟨(hfull ⟨j, hj⟩).symm, (hlen ⟨j, hj⟩).symm⟩
      · rw [VerticalMove.coneDefect, show m.coneImage i = τ ⟨i, hi⟩ from hτ ⟨i, hi⟩,
          ← coe_bitSign, ← coe_bitSign, bitSign_decide, bitSign_decide]
        refine ⟨(hord ⟨i, hi⟩).symm, Int.emod_eq_zero_of_dvd ?_⟩
        rw [← dvd_neg, neg_sub]
        exact hdvd ⟨i, hi⟩
  · rw [bitSign_decide, bitSign_decide]
    exact hdvd i
  · simp [m, VerticalMove.bit, bitSign_decide]
  · simp [m, VerticalMove.shift]

end LowDimensionalTopology.Fibred
