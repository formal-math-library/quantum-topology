import Canon.Lemmas.Quantum.Wire.StraightLine

/-!
# A counter in one-hot form

A reversible program, made of controlled negations into fresh wires, that counts how many of `T`
given wires hold `false`. The count is kept in one-hot form: for every number `t ≤ T` of bits
read, a row of `T + 1` wires holds `true` exactly at the place of the number of bits `false`
among the first `t` (`Quantum.Wire.countWire`). A bit `true` copies the row; a bit `false` moves
it one place to the right.

The bits counted are those of the wires `hbase + t * stride`, `t < T`.

## Main declarations

* `Quantum.Wire.countAssign`: the assignments of the counter, built from `List.range`,
  `List.flatMap`, `List.map`, sums and products.
* `Quantum.Wire.countWire_of_solution`: on bits that satisfy the assignments, the wire `(t, c)`
  tells whether `c` of the first `t` wires counted hold `false`.
* `Quantum.Wire.pairwise_countAssign`, `Quantum.Wire.countAssign_ctl`,
  `Quantum.Wire.le_of_mem_countAssign`: the targets of the assignments increase, the terms have
  at most two control wires, distinct and less than the first wire of the counter or the target,
  and the targets are wires of the counter.
-/

namespace Quantum

namespace Wire

/-- The wire of the counter, in the row `t` at the place `c`: it holds `true` when exactly `c`
of the first `t` wires counted hold `false`. -/
def countWire (T base t c : ℕ) : ℕ :=
  base + t * (T + 1) + c

/-- The number of wires of the counter of `T` bits: `T + 1` rows of `T + 1` wires. -/
def countSize (T : ℕ) : ℕ :=
  (T + 1) * (T + 1)

/-- The assignments of the row `t` of a counter: the first wire of the row receives the terms
`first`, and the wire at the place `c + 1` the terms `rest c`. -/
def countRow (T base t : ℕ) (first : List (List ℕ)) (rest : ℕ → List (List ℕ)) :
    List (ℕ × List (List ℕ)) :=
  (countWire T base t 0, first) :: (List.range T).map fun c => (countWire T base t (c + 1), rest c)

/-- The assignments of the counter of the `T` wires `hbase + t * stride`, `t < T`, with its own
wires from `base` on. The row `0` holds `true` at the place `0`. The row `t + 1` is the row `t`
if the wire `t` holds `true`, and the row `t` moved one place to the right if it holds
`false`. -/
def countAssign (T hbase stride base : ℕ) : List (ℕ × List (List ℕ)) :=
  countRow T base 0 [[]] (fun _ => []) ++
    (List.range T).flatMap fun t =>
      countRow T base (t + 1) [[countWire T base t 0, hbase + t * stride]] fun c =>
        [[countWire T base t (c + 1), hbase + t * stride], [countWire T base t c],
          [countWire T base t c, hbase + t * stride]]

/-- The targets of a row of a counter increase. -/
theorem pairwise_countRow (T base t : ℕ) (first : List (List ℕ)) (rest : ℕ → List (List ℕ)) :
    (countRow T base t first rest).Pairwise fun a b => a.1 < b.1 := by
  rw [countRow, List.pairwise_cons]
  refine ⟨fun b hb => ?_, ?_⟩
  · obtain ⟨c, -, rfl⟩ := List.mem_map.1 hb
    simp only [countWire]
    omega
  · rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp fun h => by
      simp only [countWire]
      omega

/-- The targets of the row `t` of a counter are wires of that row. -/
theorem le_of_mem_countRow {T base t : ℕ} {first : List (List ℕ)} {rest : ℕ → List (List ℕ)}
    {a : ℕ × List (List ℕ)} (ha : a ∈ countRow T base t first rest) :
    countWire T base t 0 ≤ a.1 ∧ a.1 < countWire T base (t + 1) 0 := by
  rw [countRow, List.mem_cons] at ha
  rcases ha with rfl | ha
  · simp only [countWire, Nat.succ_mul]
    omega
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
    have := List.mem_range.1 hc
    simp only [countWire, Nat.succ_mul]
    omega

/-- The targets of the assignments of a counter increase. -/
theorem pairwise_countAssign (T hbase stride base : ℕ) :
    (countAssign T hbase stride base).Pairwise fun a b => a.1 < b.1 := by
  rw [countAssign, List.pairwise_append]
  refine ⟨pairwise_countRow _ _ _ _ _, ?_, fun a ha b hb => ?_⟩
  · exact pairwise_flatMap_range (fun t => countWire T base (t + 1) 0)
      (fun t => by simp only [countWire, Nat.succ_mul]; omega)
      (fun t _ => pairwise_countRow _ _ _ _ _) (fun t _ a ha => le_of_mem_countRow ha)
  · obtain ⟨t, -, hb⟩ := List.mem_flatMap.1 hb
    have h1 := (le_of_mem_countRow ha).2
    have h2 := (le_of_mem_countRow hb).1
    simp only [countWire, Nat.succ_mul] at h1 h2
    omega

/-- The targets of the assignments of a counter are wires of the counter. -/
theorem le_of_mem_countAssign {T hbase stride base : ℕ} {a : ℕ × List (List ℕ)}
    (ha : a ∈ countAssign T hbase stride base) : base ≤ a.1 ∧ a.1 < base + countSize T := by
  have key : ∀ t ≤ T, ∀ first rest, a ∈ countRow T base t first rest →
      base ≤ a.1 ∧ a.1 < base + countSize T := by
    intro t ht first rest h
    obtain ⟨h1, h2⟩ := le_of_mem_countRow h
    have h3 : t * (T + 1) ≤ T * (T + 1) := Nat.mul_le_mul_right _ ht
    simp only [countWire, countSize, Nat.succ_mul] at h1 h2 ⊢
    omega
  rw [countAssign, List.mem_append] at ha
  rcases ha with ha | ha
  · exact key 0 (Nat.zero_le _) _ _ ha
  · obtain ⟨t, ht, ha⟩ := List.mem_flatMap.1 ha
    exact key (t + 1) (List.mem_range.1 ht) _ _ ha

/-- The terms of the assignments of a counter have at most two control wires, which are distinct
and less than the target, when the wires counted are less than those of the counter. -/
theorem countAssign_ctl {T hbase stride base : ℕ} (hh : ∀ t < T, hbase + t * stride < base)
    (a : ℕ × List (List ℕ)) (ha : a ∈ countAssign T hbase stride base) (ctl : List ℕ)
    (hc : ctl ∈ a.2) : ctl.length ≤ 2 ∧ ctl.Nodup ∧ ∀ i ∈ ctl, i < a.1 := by
  rw [countAssign, List.mem_append] at ha
  rcases ha with ha | ha
  · rw [countRow, List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [List.mem_singleton] at hc
      subst hc
      simp
    · obtain ⟨c, -, rfl⟩ := List.mem_map.1 ha
      exact absurd hc List.not_mem_nil
  · obtain ⟨t, ht, ha⟩ := List.mem_flatMap.1 ha
    have hlt := hh t (List.mem_range.1 ht)
    rw [countRow, List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [List.mem_singleton] at hc
      subst hc
      simp only [countWire, Nat.succ_mul]
      refine ⟨by simp, by simp; omega, fun i hi => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      omega
    · obtain ⟨c, hc', rfl⟩ := List.mem_map.1 ha
      have := List.mem_range.1 hc'
      simp only [List.mem_cons, List.not_mem_nil, or_false, countWire] at hc
      simp only [countWire, Nat.succ_mul]
      rcases hc with rfl | rfl | rfl
      · refine ⟨by simp, by simp; omega, fun i hi => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        omega
      · refine ⟨by simp, by simp, fun i hi => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        omega
      · refine ⟨by simp, by simp; omega, fun i hi => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        omega

/-- **The counter.** On bits that satisfy the assignments of the counter, the wire of the row
`t ≤ T` at the place `c ≤ T` tells whether exactly `c` of the first `t` wires counted hold
`false`. -/
theorem countWire_of_solution {T hbase stride base : ℕ} {s' : ℕ → Bool}
    (h : ∀ a ∈ countAssign T hbase stride base, s' a.1 = termsVal a.2 s') {t c : ℕ} (ht : t ≤ T)
    (hc : c ≤ T) :
    s' (countWire T base t c) =
      decide (c = (List.range t).countP fun i => !s' (hbase + i * stride)) := by
  induction t generalizing c with
  | zero =>
    rcases Nat.eq_zero_or_pos c with rfl | hpos
    · have h1 := h (countWire T base 0 0, [[]])
        (List.mem_append_left _ List.mem_cons_self)
      simpa using h1
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      have h1 := h (countWire T base 0 (c + 1), [])
        (List.mem_append_left _ (List.mem_cons_of_mem _
          (List.mem_map.2 ⟨c, List.mem_range.2 (by omega), rfl⟩)))
      simpa using h1
  | succ t ih =>
    have htT : t < T := ht
    have hcount : ((List.range (t + 1)).countP fun i => !s' (hbase + i * stride)) =
        ((List.range t).countP fun i => !s' (hbase + i * stride)) +
          if s' (hbase + t * stride) then 0 else 1 := by
      rw [List.range_succ, List.countP_append, List.countP_singleton]
      cases s' (hbase + t * stride) <;> rfl
    rw [hcount]
    rcases Nat.eq_zero_or_pos c with rfl | hpos
    · have h1 := h (countWire T base (t + 1) 0, [[countWire T base t 0, hbase + t * stride]])
        (List.mem_append_right _ (List.mem_flatMap.2 ⟨t, List.mem_range.2 htT,
          List.mem_cons_self⟩))
      simp only [termsVal_cons, termsVal_nil, Bool.xor_false, List.all_cons, List.all_nil,
        Bool.and_true] at h1
      rw [h1, ih htT.le (Nat.zero_le _)]
      cases s' (hbase + t * stride) <;> simp
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      have h1 := h (countWire T base (t + 1) (c + 1),
        [[countWire T base t (c + 1), hbase + t * stride], [countWire T base t c],
          [countWire T base t c, hbase + t * stride]])
        (List.mem_append_right _ (List.mem_flatMap.2 ⟨t, List.mem_range.2 htT,
          List.mem_cons_of_mem _ (List.mem_map.2 ⟨c, List.mem_range.2 (by omega), rfl⟩)⟩))
      simp only [termsVal_cons, termsVal_nil, Bool.xor_false, List.all_cons, List.all_nil,
        Bool.and_true] at h1
      rw [h1, ih htT.le hc, ih htT.le (by omega : c ≤ T)]
      cases s' (hbase + t * stride) <;> simp

end Wire

end Quantum
