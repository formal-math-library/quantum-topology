/-
The calculus of rational Dyck paths: vertices, levels, membership, the counts of unit squares and
of pairs of steps, outer vertices and the crossing numbers.
-/
import Canon.TorusLinkHomology.DyckPath
import Mathlib.Tactic

/-!
# Calculus of rational Dyck paths

General facts on the paths of `Canon/TorusLinkHomology/DyckPath.lean`, for use in the proofs on
Mellit's formula: how levels and vertices change along a path, the description of
`RationalDyck.dyckPaths` by its defining conditions, the unit squares on the two sides of a path,
the pairs formed by a horizontal and a later vertical step, the outer vertices and the crossing
number `RationalDyck.kLine` of an outer vertex.

* `RationalDyck.Path.mem_dyckPaths_iff`: the conditions for a list of steps to be a Dyck path.
* `RationalDyck.Path.level_injective`: for coprime `m`, `n` the level separates the lattice
  points of the strip `0 ≤ x < m`.
* `RationalDyck.Path.area_add_card_right_up_pairs`: the area of a Dyck path and the number of its
  pairs of a horizontal and a later vertical step add up to `(m - 1) * (n - 1) / 2`.
* `RationalDyck.Path.kLine_eq_card_horizontal`: the crossing number of an outer vertex counted on
  the horizontal steps.
-/

namespace RationalDyck

namespace Path

/-- A vertical step raises the level by `m`. -/
theorem level_add_up (m n : ℕ) (p : ℕ × ℕ) : level m n (p + (0, 1)) = level m n p + m := by
  simp [level]; ring

/-- A horizontal step lowers the level by `n`. -/
theorem level_add_right (m n : ℕ) (p : ℕ × ℕ) : level m n (p + (1, 0)) = level m n p - n := by
  simp [level]; ring

/-- Every path starts at the origin. -/
theorem vertex_zero (π : List (ℕ × ℕ)) : vertex π 0 = (0, 0) := by
  simp [vertex]; rfl

/-- After all the steps the path has reached its end point. -/
theorem vertex_of_length_le (π : List (ℕ × ℕ)) {i : ℕ} (h : π.length ≤ i) : vertex π i = π.sum := by
  simp [vertex, List.take_of_length_le h]

/-- Each vertex is the previous one moved by the step between them. -/
theorem vertex_succ (π : List (ℕ × ℕ)) {i : ℕ} (h : i < π.length) :
    vertex π (i + 1) = vertex π i + π[i] := by
  simp [vertex, List.sum_take_succ _ _ h]

/-- A path of unit steps has as many steps as the coordinates of its end point add up to. -/
theorem length_eq_sum (π : List (ℕ × ℕ)) (h : ∀ s ∈ π, s = (1, 0) ∨ s = (0, 1)) :
    π.length = π.sum.1 + π.sum.2 := by
  induction π with
  | nil => simp
  | cons a π ih =>
    have ha := h a (by simp)
    have := ih (fun s hs => h s (by simp [hs]))
    rcases ha with rfl | rfl <;> simp [this] <;> omega

/-- On a path made of unit steps the coordinates of the `i`-th vertex add up to `i`. -/
theorem vertex_fst_add_snd {π : List (ℕ × ℕ)} (hs : ∀ s ∈ π, s = (1, 0) ∨ s = (0, 1)) {i : ℕ}
    (hi : i ≤ π.length) : (vertex π i).1 + (vertex π i).2 = i := by
  have h := length_eq_sum (π.take i) (fun s hs' => hs s (List.mem_of_mem_take hs'))
  rw [List.length_take, min_eq_left hi] at h
  exact h.symm

/-- The coordinates of a vertex are bounded by those of the end point. -/
theorem vertex_le_sum (π : List (ℕ × ℕ)) (i : ℕ) :
    (vertex π i).1 ≤ π.sum.1 ∧ (vertex π i).2 ≤ π.sum.2 := by
  have h : π.sum = vertex π i + (π.drop i).sum := by
    rw [vertex, ← List.sum_append, List.take_append_drop]
  rw [h]
  simp

/-- Along a vertical step of a path the level goes up by `m`. -/
theorem level_vertex_succ_of_up (m n : ℕ) {π : List (ℕ × ℕ)} {i : ℕ} (h : π[i]? = some (0, 1)) :
    level m n (vertex π (i + 1)) = level m n (vertex π i) + m := by
  obtain ⟨hi, h⟩ := List.getElem?_eq_some_iff.1 h
  rw [vertex_succ π hi, h, level_add_up]

/-- Along a horizontal step of a path the level goes down by `n`. -/
theorem level_vertex_succ_of_right (m n : ℕ) {π : List (ℕ × ℕ)} {i : ℕ}
    (h : π[i]? = some (1, 0)) :
    level m n (vertex π (i + 1)) = level m n (vertex π i) - n := by
  obtain ⟨hi, h⟩ := List.getElem?_eq_some_iff.1 h
  rw [vertex_succ π hi, h, level_add_right]

/-- Every step of a path of unit steps is horizontal or vertical. -/
theorem step_cases {π : List (ℕ × ℕ)} (hs : ∀ s ∈ π, s = (1, 0) ∨ s = (0, 1)) {i : ℕ}
    (hi : i < π.length) : π[i]? = some (1, 0) ∨ π[i]? = some (0, 1) := by
  rw [List.getElem?_eq_getElem hi]
  rcases hs _ (List.getElem_mem hi) with h | h <;> simp [h]

/-- The level function separates lattice points whose first coordinate is less than `m`, when `m`
and `n` are coprime. -/
theorem level_injective {m n : ℕ} (hmn : Nat.Coprime m n) {p p' : ℕ × ℕ} (hp : p.1 < m)
    (hp' : p'.1 < m) (h : level m n p = level m n p') : p = p' := by
  have hm : 0 < m := by omega
  unfold level at h
  have h1 : (m : ℤ) ∣ (n : ℤ) * ((p.1 : ℤ) - p'.1) :=
    ⟨(p.2 : ℤ) - p'.2, by linarith⟩
  have h2 : (m : ℤ) ∣ (p.1 : ℤ) - p'.1 :=
    (Nat.isCoprime_iff_coprime.2 hmn).dvd_of_dvd_mul_left h1
  have h3 : (p.1 : ℤ) - p'.1 = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd h2
    rw [abs_lt]
    constructor <;> omega
  have h4 : p.1 = p'.1 := by omega
  have h5 : (m : ℤ) * ((p.2 : ℤ) - p'.2) = 0 := by
    have : (p.1 : ℤ) = p'.1 := by exact_mod_cast h4
    rw [this] at h
    linarith
  have h6 : (p.2 : ℤ) - p'.2 = 0 := by
    rcases mul_eq_zero.1 h5 with h | h
    · omega
    · exact h
  exact Prod.ext h4 (by omega)

/-- Both coordinates of the vertices grow along a path. -/
theorem vertex_mono (π : List (ℕ × ℕ)) {i j : ℕ} (h : i ≤ j) :
    (vertex π i).1 ≤ (vertex π j).1 ∧ (vertex π i).2 ≤ (vertex π j).2 := by
  have key : vertex π j = vertex π i + ((π.take j).drop i).sum := by
    unfold vertex
    rw [← List.sum_append]
    congr 1
    have := List.take_append_drop i (π.take j)
    rw [List.take_take, min_eq_left h] at this
    exact this.symm
  rw [key]
  simp

/-- A horizontal step moves the vertex one unit to the right. -/
theorem vertex_succ_of_right {π : List (ℕ × ℕ)} {i : ℕ} (h : π[i]? = some (1, 0)) :
    vertex π (i + 1) = ((vertex π i).1 + 1, (vertex π i).2) := by
  obtain ⟨hi, h⟩ := List.getElem?_eq_some_iff.1 h
  rw [vertex_succ π hi, h]
  rfl

/-- A vertical step moves the vertex one unit up. -/
theorem vertex_succ_of_up {π : List (ℕ × ℕ)} {i : ℕ} (h : π[i]? = some (0, 1)) :
    vertex π (i + 1) = ((vertex π i).1, (vertex π i).2 + 1) := by
  obtain ⟨hi, h⟩ := List.getElem?_eq_some_iff.1 h
  rw [vertex_succ π hi, h]
  rfl

/-- From a vertex that is not yet in the last column, the path reaches a horizontal step in the
column of that vertex. -/
theorem exists_right_step {π : List (ℕ × ℕ)} (hs : ∀ s ∈ π, s = (1, 0) ∨ s = (0, 1)) {i : ℕ}
    (hi : (vertex π i).1 < π.sum.1) :
    ∃ j, i ≤ j ∧ π[j]? = some (1, 0) ∧ (vertex π j).1 = (vertex π i).1 := by
  obtain ⟨k, hk⟩ : ∃ k, π.length - i = k := ⟨_, rfl⟩
  induction k generalizing i with
  | zero =>
    exfalso
    rw [vertex_of_length_le π (by omega)] at hi
    exact lt_irrefl _ hi
  | succ k ih =>
    have hlt : i < π.length := by omega
    rcases step_cases hs hlt with h | h
    · exact ⟨i, le_rfl, h, rfl⟩
    · have h1 := vertex_succ_of_up h
      have h2 : (vertex π (i + 1)).1 = (vertex π i).1 := by rw [h1]
      obtain ⟨j, hj, hj1, hj2⟩ := ih (i := i + 1) (by rw [h2]; exact hi) (by omega)
      exact ⟨j, by omega, hj1, by rw [hj2, h2]⟩

/-- Every column up to the last one contains a vertex of the path. -/
theorem exists_vertex_fst_eq {π : List (ℕ × ℕ)} (hs : ∀ s ∈ π, s = (1, 0) ∨ s = (0, 1)) {a : ℕ}
    (ha : a ≤ π.sum.1) : ∃ i, (vertex π i).1 = a := by
  induction a with
  | zero => exact ⟨0, by rw [vertex_zero]⟩
  | succ a ih =>
    obtain ⟨i, hi⟩ := ih (by omega)
    obtain ⟨j, -, hj1, hj2⟩ := exists_right_step hs (i := i) (by omega)
    exact ⟨j + 1, by rw [vertex_succ_of_right hj1]; simp [hj2, hi]⟩

/-- The second coordinate of a vertex counts the vertical steps before it. -/
theorem card_up_before {π : List (ℕ × ℕ)} (hs : ∀ s ∈ π, s = (1, 0) ∨ s = (0, 1)) {i : ℕ}
    (hi : i ≤ π.length) :
    ((Finset.range i).filter fun j => π[j]? = some (0, 1)).card = (vertex π i).2 := by
  induction i with
  | zero => simp [vertex_zero]
  | succ i ih =>
    have hlt : i < π.length := by omega
    rw [Finset.range_add_one, Finset.filter_insert]
    rcases step_cases hs hlt with h | h
    · have hne : ¬ π[i]? = some (0, 1) := by rw [h]; decide
      rw [if_neg hne, ih (by omega), vertex_succ_of_right h]
    · rw [if_pos h, Finset.card_insert_of_notMem (by simp), ih (by omega), vertex_succ_of_up h]

/-- The first coordinate of a vertex counts the horizontal steps before it. -/
theorem card_right_before {π : List (ℕ × ℕ)} (hs : ∀ s ∈ π, s = (1, 0) ∨ s = (0, 1)) {i : ℕ}
    (hi : i ≤ π.length) :
    ((Finset.range i).filter fun j => π[j]? = some (1, 0)).card = (vertex π i).1 := by
  induction i with
  | zero => simp [vertex_zero]
  | succ i ih =>
    have hlt : i < π.length := by omega
    rw [Finset.range_add_one, Finset.filter_insert]
    rcases step_cases hs hlt with h | h
    · rw [if_pos h, Finset.card_insert_of_notMem (by simp), ih (by omega), vertex_succ_of_right h]
    · have hne : ¬ π[i]? = some (1, 0) := by rw [h]; decide
      rw [if_neg hne, ih (by omega), vertex_succ_of_up h]

/-- Reflecting a lattice point of the open `m × n` box in its centre changes the sign of the level
of the lower right corner of its unit square. -/
theorem level_reflect {m n a b : ℕ} (ha : a + 2 ≤ m) (hb : b ≤ n) :
    level m n (m - 2 - a + 1, n - b) = -level m n (a + 1, b) := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le hb
  have e1 : a + 2 + a' - 2 - a + 1 = a' + 1 := by omega
  have e2 : b + b' - b = b' := by omega
  rw [e1, e2]
  simp only [level]
  push_cast
  ring

/-- For coprime `m` and `n` no lattice point strictly inside the box lies on the diagonal. -/
theorem level_ne_zero_of_lt {m n : ℕ} (hmn : Nat.Coprime m n) {a b : ℕ} (ha : a + 2 ≤ m) :
    level m n (a + 1, b) ≠ 0 := by
  intro h
  simp only [level] at h
  have h1 : m * b = n * (a + 1) := by
    have : (m : ℤ) * b = n * ((a : ℤ) + 1) := by push_cast at h; linarith
    exact_mod_cast this
  have h2 : m ∣ a + 1 := hmn.dvd_of_dvd_mul_left ⟨b, h1.symm⟩
  have := Nat.le_of_dvd (by omega) h2
  omega

/-- The lists from which `dyckPaths` selects are the lists of `k` unit steps. -/
theorem mem_sections_replicate (k : ℕ) (π : List (ℕ × ℕ)) :
    π ∈ (List.replicate k [((1 : ℕ), (0 : ℕ)), (0, 1)]).sections ↔
      π.length = k ∧ ∀ s ∈ π, s = (1, 0) ∨ s = (0, 1) := by
  rw [List.mem_sections]
  induction π generalizing k with
  | nil =>
    cases k with
    | zero => simp
    | succ k => simp [List.replicate_succ]
  | cons a π ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.replicate_succ, List.forall₂_cons, ih, List.length_cons, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, Nat.add_right_cancel_iff]
      tauto

/-- Membership in `dyckPaths m n` spelled out: unit steps to the right or upwards, end point
`(m, n)`, and every vertex on or above the diagonal. -/
theorem mem_dyckPaths_iff (m n : ℕ) (π : List (ℕ × ℕ)) :
    π ∈ dyckPaths m n ↔
      (∀ s ∈ π, s = (1, 0) ∨ s = (0, 1)) ∧ π.sum = (m, n) ∧
        ∀ i, 0 ≤ level m n (vertex π i) := by
  have key : (∀ p ∈ π.inits, 0 ≤ level m n p.sum) ↔ ∀ i, 0 ≤ level m n (vertex π i) := by
    constructor
    · intro h i
      exact h _ ((List.mem_inits _ _).2 (List.take_prefix i π))
    · intro h p hp
      rw [List.mem_inits, List.prefix_iff_eq_take] at hp
      rw [hp]
      exact h _
  unfold dyckPaths
  rw [List.mem_toFinset, List.mem_filter, mem_sections_replicate]
  simp only [decide_eq_true_eq, key]
  constructor
  · rintro ⟨⟨-, h1⟩, h2, h3⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨?_, h1⟩, h2, h3⟩
    rw [length_eq_sum π h1, h2]

/-- An `(m, n)`-Dyck path has `m + n` steps. -/
theorem length_of_mem {m n : ℕ} {π : List (ℕ × ℕ)} (hπ : π ∈ dyckPaths m n) :
    π.length = m + n := by
  obtain ⟨hs, hsum, -⟩ := (mem_dyckPaths_iff m n π).1 hπ
  rw [length_eq_sum π hs, hsum]

/-- A Dyck path in a box with positive sides starts with a vertical step. -/
theorem first_step_up {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {π : List (ℕ × ℕ)}
    (hπ : π ∈ dyckPaths m n) : π[0]? = some (0, 1) := by
  obtain ⟨hs, hsum, hlev⟩ := (mem_dyckPaths_iff m n π).1 hπ
  have hlen := length_of_mem hπ
  rcases step_cases hs (i := 0) (by omega) with h | h
  · have h1 := level_vertex_succ_of_right m n h
    have h2 := hlev 1
    rw [vertex_zero] at h1
    simp only [zero_add] at h1
    rw [h1] at h2
    simp [level] at h2
    omega
  · exact h

/-- A Dyck path in a box with positive sides ends with a horizontal step. -/
theorem last_step_right {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {π : List (ℕ × ℕ)}
    (hπ : π ∈ dyckPaths m n) : π[m + n - 1]? = some (1, 0) := by
  obtain ⟨hs, hsum, hlev⟩ := (mem_dyckPaths_iff m n π).1 hπ
  have hlen := length_of_mem hπ
  rcases step_cases hs (i := m + n - 1) (by omega) with h | h
  · exact h
  · have h1 := level_vertex_succ_of_up m n h
    have h2 := hlev (m + n - 1)
    have h3 : m + n - 1 + 1 = m + n := by omega
    rw [h3, vertex_of_length_le π (by omega), hsum] at h1
    have h0 : level m n (m, n) = 0 := by simp [level]; ring
    rw [h0] at h1
    have : (0 : ℤ) < m := by exact_mod_cast hm
    omega

/-- For coprime `m` and `n`, exactly `(m - 1) * (n - 1) / 2` unit squares of the `m × n` box have
their lower right corner on or above the diagonal: these are the squares between the diagonal and
the left and upper sides of the box. -/
theorem card_squares_above {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : Nat.Coprime m n) :
    ((Finset.range m ×ˢ Finset.range n).filter
      fun c : ℕ × ℕ => 0 ≤ level m n (c.1 + 1, c.2)).card = (m - 1) * (n - 1) / 2 := by
  have h1 : (Finset.range m ×ˢ Finset.range n).filter
        (fun c : ℕ × ℕ => 0 ≤ level m n (c.1 + 1, c.2)) =
      (Finset.range (m - 1) ×ˢ Finset.Icc 1 (n - 1)).filter
        (fun c : ℕ × ℕ => 0 ≤ level m n (c.1 + 1, c.2)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨ha, hb⟩, hl⟩
      refine ⟨⟨?_, ?_, by omega⟩, hl⟩
      · by_contra hcon
        have ham : a + 1 = m := by omega
        simp only [level] at hl
        have hb' : (b : ℤ) + 1 ≤ n := by exact_mod_cast hb
        have hm' : (0 : ℤ) < m := by exact_mod_cast hm
        have ham' : ((a : ℤ) + 1) = m := by exact_mod_cast ham
        push_cast at hl
        rw [ham'] at hl
        nlinarith
      · by_contra hcon
        have hb0 : b = 0 := by omega
        subst hb0
        simp only [level] at hl
        have hn' : (0 : ℤ) < n := by exact_mod_cast hn
        push_cast at hl
        nlinarith
    · rintro ⟨⟨ha, hb1, hb2⟩, hl⟩
      exact ⟨⟨by omega, by omega⟩, hl⟩
  have h2 : ((Finset.range (m - 1) ×ˢ Finset.Icc 1 (n - 1)).filter
        (fun c : ℕ × ℕ => 0 ≤ level m n (c.1 + 1, c.2))).card =
      ((Finset.range (m - 1) ×ˢ Finset.Icc 1 (n - 1)).filter
        (fun c : ℕ × ℕ => ¬ 0 ≤ level m n (c.1 + 1, c.2))).card := by
    refine Finset.card_nbij' (fun c => (m - 2 - c.1, n - c.2)) (fun c => (m - 2 - c.1, n - c.2))
      ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ hc
      simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc,
        Set.mem_ofPred_eq] at hc ⊢
      obtain ⟨⟨ha, hb1, hb2⟩, hl⟩ := hc
      refine ⟨⟨by omega, by omega, by omega⟩, ?_⟩
      rw [level_reflect (by omega) (by omega)]
      have := level_ne_zero_of_lt hmn (a := a) (b := b) (by omega)
      omega
    · rintro ⟨a, b⟩ hc
      simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc,
        Set.mem_ofPred_eq] at hc ⊢
      obtain ⟨⟨ha, hb1, hb2⟩, hl⟩ := hc
      refine ⟨⟨by omega, by omega, by omega⟩, ?_⟩
      rw [level_reflect (by omega) (by omega)]
      omega
    · rintro ⟨a, b⟩ hc
      simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc,
        Set.mem_ofPred_eq] at hc
      obtain ⟨⟨ha, hb1, hb2⟩, -⟩ := hc
      ext <;> simp <;> omega
    · rintro ⟨a, b⟩ hc
      simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc,
        Set.mem_ofPred_eq] at hc
      obtain ⟨⟨ha, hb1, hb2⟩, -⟩ := hc
      ext <;> simp <;> omega
  have h3 := Finset.card_filter_add_card_filter_not
    (s := Finset.range (m - 1) ×ˢ Finset.Icc 1 (n - 1))
    (fun c : ℕ × ℕ => 0 ≤ level m n (c.1 + 1, c.2))
  rw [Finset.card_product, Finset.card_range, Nat.card_Icc] at h3
  rw [h1]
  have h4 : n - 1 + 1 - 1 = n - 1 := by omega
  rw [h4] at h3
  omega

/-- The unit squares of the box below a path of unit steps from the origin to `(m, n)`, counted
through the horizontal steps over them: over each horizontal step there are as many squares as
its height. -/
theorem card_squares_below {π : List (ℕ × ℕ)} (hs : ∀ s ∈ π, s = (1, 0) ∨ s = (0, 1)) :
    ((Finset.range π.sum.1 ×ˢ Finset.range π.sum.2).filter fun c : ℕ × ℕ =>
        ∃ i ≤ π.length, (vertex π i).1 = c.1 ∧ c.2 + 1 ≤ (vertex π i).2).card =
      ∑ i ∈ (Finset.range π.length).filter (fun i => π[i]? = some (1, 0)), (vertex π i).2 := by
  have hsig : ∑ i ∈ (Finset.range π.length).filter (fun i => π[i]? = some (1, 0)),
      (vertex π i).2 = (((Finset.range π.length).filter (fun i => π[i]? = some (1, 0))).sigma
        fun i => Finset.range (vertex π i).2).card := by
    rw [Finset.card_sigma]
    simp
  rw [hsig]
  symm
  refine Finset.card_bij (fun x _ => ((vertex π x.1).1, x.2)) ?_ ?_ ?_
  · rintro ⟨i, b⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hx
    obtain ⟨⟨hi, hE⟩, hb⟩ := hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    have h1 := vertex_succ_of_right hE
    have h2 := (vertex_le_sum π (i + 1)).1
    have h3 := (vertex_le_sum π i).2
    rw [h1] at h2
    exact ⟨⟨by simpa using h2, by omega⟩, i, hi.le, rfl, hb⟩
  · rintro ⟨i, b⟩ hx ⟨i', b'⟩ hx' heq
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hx hx'
    obtain ⟨⟨hi, hE⟩, hb⟩ := hx
    obtain ⟨⟨hi', hE'⟩, hb'⟩ := hx'
    simp only [Prod.mk.injEq] at heq
    obtain ⟨h1, rfl⟩ := heq
    have hii : i = i' := by
      rcases lt_trichotomy i i' with h | h | h
      · have := (vertex_mono π (i := i + 1) (j := i') h).1
        rw [vertex_succ_of_right hE] at this
        simp only at this h1
        omega
      · exact h
      · have := (vertex_mono π (i := i' + 1) (j := i) h).1
        rw [vertex_succ_of_right hE'] at this
        simp only at this h1
        omega
    subst hii
    rfl
  · rintro ⟨a, b⟩ hc
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hc
    obtain ⟨⟨ha, hb⟩, i, hi, h1, h2⟩ := hc
    obtain ⟨j, hij, hE, hj⟩ := exists_right_step hs (i := i) (by rw [h1]; exact ha)
    refine ⟨⟨j, b⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range]
      have hjl := (List.getElem?_eq_some_iff.1 hE).1
      have := (vertex_mono π hij).2
      exact ⟨⟨hjl, hE⟩, by omega⟩
    · simp [hj, h1]

/-- The pairs formed by a horizontal step and a later vertical step, counted through the
horizontal step: after it there are as many vertical steps as the path still has to climb. -/
theorem card_right_up_pairs {π : List (ℕ × ℕ)} (hs : ∀ s ∈ π, s = (1, 0) ∨ s = (0, 1)) :
    ((Finset.range π.length ×ˢ Finset.range π.length).filter fun s : ℕ × ℕ =>
        s.1 < s.2 ∧ π[s.1]? = some (1, 0) ∧ π[s.2]? = some (0, 1)).card =
      ∑ i ∈ (Finset.range π.length).filter (fun i => π[i]? = some (1, 0)),
        (π.sum.2 - (vertex π i).2) := by
  rw [Finset.card_filter, Finset.sum_product, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  by_cases hE : π[i]? = some (1, 0)
  · rw [if_pos hE]
    have h1 : ∑ j ∈ Finset.range π.length,
        (if i < j ∧ π[i]? = some (1, 0) ∧ π[j]? = some (0, 1) then 1 else 0) =
        ((Finset.range π.length).filter fun j => i < j ∧ π[j]? = some (0, 1)).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [hE]
    rw [h1]
    have h2 := Finset.card_filter_add_card_filter_not
      (s := (Finset.range π.length).filter fun j => π[j]? = some (0, 1)) (fun j => j < i + 1)
    rw [card_up_before hs le_rfl, vertex_of_length_le π le_rfl] at h2
    have h3 : ((Finset.range π.length).filter fun j => π[j]? = some (0, 1)).filter
        (fun j => j < i + 1) = (Finset.range (i + 1)).filter fun j => π[j]? = some (0, 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨⟨-, h⟩, h'⟩
        exact ⟨h', h⟩
      · rintro ⟨h', h⟩
        exact ⟨⟨by omega, h⟩, h'⟩
    have h4 : ((Finset.range π.length).filter fun j => π[j]? = some (0, 1)).filter
        (fun j => ¬ j < i + 1) =
        (Finset.range π.length).filter fun j => i < j ∧ π[j]? = some (0, 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨⟨h0, h⟩, h'⟩
        exact ⟨h0, by omega, h⟩
      · rintro ⟨h0, h', h⟩
        exact ⟨⟨h0, h⟩, by omega⟩
    rw [h3, h4, card_up_before hs (by omega), vertex_succ_of_right hE] at h2
    simp only at h2
    omega
  · rw [if_neg hE]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [hE]

/-- The squares of the box whose lower right corner is below the diagonal lie below every Dyck
path. -/
theorem exists_vertex_above_of_level_neg {m n : ℕ} (hm : 0 < m) {π : List (ℕ × ℕ)}
    (hπ : π ∈ dyckPaths m n) {a b : ℕ} (ha : a < m) (hl : ¬ 0 ≤ level m n (a + 1, b)) :
    ∃ i ≤ π.length, (vertex π i).1 = a ∧ b + 1 ≤ (vertex π i).2 := by
  obtain ⟨hs, hsum, hlev⟩ := (mem_dyckPaths_iff m n π).1 hπ
  obtain ⟨i, hi⟩ := exists_vertex_fst_eq hs (a := a) (by rw [hsum]; exact ha.le)
  obtain ⟨j, -, hE, hj⟩ := exists_right_step hs (i := i) (by rw [hi, hsum]; exact ha)
  have hjl := (List.getElem?_eq_some_iff.1 hE).1
  refine ⟨j, hjl.le, by rw [hj, hi], ?_⟩
  have h1 := hlev (j + 1)
  rw [vertex_succ_of_right hE, hj, hi] at h1
  simp only [level] at h1 hl
  push_cast at h1 hl
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have : (b : ℤ) < (vertex π j).2 := by
    by_contra hcon
    have hcon' := not_lt.1 hcon
    nlinarith
  omega

/-- For coprime `m` and `n`, the area of an `(m, n)`-Dyck path and the number of pairs formed by a
horizontal step and a later vertical step add up to `(m - 1) * (n - 1) / 2`: each such pair is a
unit square between the path and the left and upper sides of the box. -/
theorem area_add_card_right_up_pairs {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : Nat.Coprime m n)
    {π : List (ℕ × ℕ)} (hπ : π ∈ dyckPaths m n) :
    area m n π + ((Finset.range π.length ×ˢ Finset.range π.length).filter fun s : ℕ × ℕ =>
        s.1 < s.2 ∧ π[s.1]? = some (1, 0) ∧ π[s.2]? = some (0, 1)).card =
      (m - 1) * (n - 1) / 2 := by
  obtain ⟨hs, hsum, hlev⟩ := (mem_dyckPaths_iff m n π).1 hπ
  have hB := card_squares_below hs
  have hO := card_right_up_pairs hs
  rw [hsum] at hB hO
  simp only at hB hO
  have hE : ((Finset.range π.length).filter fun i => π[i]? = some (1, 0)).card = m := by
    rw [card_right_before hs le_rfl, vertex_of_length_le π le_rfl, hsum]
  have hsumE : ∑ i ∈ (Finset.range π.length).filter (fun i => π[i]? = some (1, 0)),
        (vertex π i).2 + ∑ i ∈ (Finset.range π.length).filter (fun i => π[i]? = some (1, 0)),
        (n - (vertex π i).2) = m * n := by
    rw [← Finset.sum_add_distrib, ← hE, Finset.card_eq_sum_ones, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := (vertex_le_sum π i).2
    rw [hsum] at this
    simp only at this
    omega
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.range m ×ˢ Finset.range n).filter fun c : ℕ × ℕ =>
        ∃ i ≤ π.length, (vertex π i).1 = c.1 ∧ c.2 + 1 ≤ (vertex π i).2)
    (fun c : ℕ × ℕ => 0 ≤ level m n (c.1 + 1, c.2))
  have harea : ((Finset.range m ×ˢ Finset.range n).filter fun c : ℕ × ℕ =>
        ∃ i ≤ π.length, (vertex π i).1 = c.1 ∧ c.2 + 1 ≤ (vertex π i).2).filter
        (fun c : ℕ × ℕ => 0 ≤ level m n (c.1 + 1, c.2)) =
      (Finset.range m ×ˢ Finset.range n).filter fun c : ℕ × ℕ =>
        0 ≤ level m n (c.1 + 1, c.2) ∧
          ∃ i ≤ π.length, (vertex π i).1 = c.1 ∧ c.2 + 1 ≤ (vertex π i).2 := by
    rw [Finset.filter_filter]
    refine Finset.filter_congr fun c _ => ?_
    exact and_comm
  have hneg : ((Finset.range m ×ˢ Finset.range n).filter fun c : ℕ × ℕ =>
        ∃ i ≤ π.length, (vertex π i).1 = c.1 ∧ c.2 + 1 ≤ (vertex π i).2).filter
        (fun c : ℕ × ℕ => ¬ 0 ≤ level m n (c.1 + 1, c.2)) =
      (Finset.range m ×ˢ Finset.range n).filter fun c : ℕ × ℕ =>
        ¬ 0 ≤ level m n (c.1 + 1, c.2) := by
    rw [Finset.filter_filter]
    refine Finset.filter_congr fun c hc => ?_
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hc
    exact ⟨fun h => h.2, fun h => ⟨exists_vertex_above_of_level_neg hm hπ hc.1 h, h⟩⟩
  have hbox := Finset.card_filter_add_card_filter_not
    (s := Finset.range m ×ˢ Finset.range n) (fun c : ℕ × ℕ => 0 ≤ level m n (c.1 + 1, c.2))
  rw [Finset.card_product, Finset.card_range, Finset.card_range, card_squares_above hm hn hmn]
    at hbox
  rw [harea, hneg] at hsplit
  unfold area
  omega

/-- Membership in `outerVertices` spelled out. -/
theorem mem_outerVertices_iff (π : List (ℕ × ℕ)) (v : ℕ × ℕ) :
    v ∈ outerVertices π ↔
      ∃ i, π[i]? = some (0, 1) ∧ π[i + 1]? = some (1, 0) ∧ vertex π (i + 1) = v := by
  unfold outerVertices
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [Finset.mem_filter] at hi
    exact ⟨i, hi.2.1, hi.2.2, rfl⟩
  · rintro ⟨i, h1, h2, rfl⟩
    refine ⟨i, ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨(List.getElem?_eq_some_iff.1 h1).1, h1, h2⟩

/-- A Dyck path in a box with positive sides has an outer vertex. -/
theorem outerVertices_nonempty {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {π : List (ℕ × ℕ)}
    (hπ : π ∈ dyckPaths m n) : (outerVertices π).Nonempty := by
  obtain ⟨hs, hsum, hlev⟩ := (mem_dyckPaths_iff m n π).1 hπ
  have hlen := length_of_mem hπ
  have hex : ∃ j, π[j]? = some (1, 0) := ⟨_, last_step_right hm hn hπ⟩
  classical
  have hj := Nat.find_spec hex
  have hmin := fun k => Nat.find_min hex (m := k)
  set j := Nat.find hex with hjdef
  have hjlt : j < π.length := (List.getElem?_eq_some_iff.1 hj).1
  have hj0 : j ≠ 0 := by
    intro h0
    rw [h0, first_step_up hm hn hπ] at hj
    simp at hj
  have hprev : π[j - 1]? = some (0, 1) := by
    rcases step_cases hs (i := j - 1) (by omega) with h | h
    · exact absurd h (hmin (j - 1) (by omega))
    · exact h
  refine ⟨vertex π (j - 1 + 1), ?_⟩
  unfold outerVertices
  rw [Finset.mem_image]
  refine ⟨j - 1, ?_, rfl⟩
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨by omega, hprev, ?_⟩
  have : j - 1 + 1 = j := by omega
  rw [this]
  exact hj

/-- An outer vertex of a Dyck path lies strictly to the left of the right side of the box and
strictly above the diagonal. -/
theorem outerVertex_fst_lt {m n : ℕ} {π : List (ℕ × ℕ)} (hπ : π ∈ dyckPaths m n) {v : ℕ × ℕ}
    (hv : v ∈ outerVertices π) : v.1 < m := by
  obtain ⟨hs, hsum, hlev⟩ := (mem_dyckPaths_iff m n π).1 hπ
  obtain ⟨i, h1, h2, rfl⟩ := (mem_outerVertices_iff π v).1 hv
  obtain ⟨hi, h2'⟩ := List.getElem?_eq_some_iff.1 h2
  have h3 := vertex_succ π hi
  rw [h2'] at h3
  have h4 := (vertex_le_sum π (i + 1 + 1)).1
  rw [h3, hsum] at h4
  simp at h4
  omega

/-- When `m` and `n` are coprime, the levels of the outer vertices of a Dyck path are pairwise
different. -/
theorem level_injOn_outerVertices {m n : ℕ} (hmn : Nat.Coprime m n) {π : List (ℕ × ℕ)}
    (hπ : π ∈ dyckPaths m n) {v w : ℕ × ℕ} (hv : v ∈ outerVertices π) (hw : w ∈ outerVertices π)
    (h : level m n v = level m n w) : v = w :=
  level_injective hmn (outerVertex_fst_lt hπ hv) (outerVertex_fst_lt hπ hw) h

/-- For coprime `m` and `n` exactly one outer vertex of a Dyck path is left out of `vStar`: the
farthest outer vertex is unique. -/
theorem card_vStar_add_one {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : Nat.Coprime m n)
    {π : List (ℕ × ℕ)} (hπ : π ∈ dyckPaths m n) :
    (vStar m n π).card + 1 = (outerVertices π).card := by
  obtain ⟨v₀, hv₀, hmax⟩ :=
    Finset.exists_max_image (outerVertices π) (level m n) (outerVertices_nonempty hm hn hπ)
  have h : vStar m n π = (outerVertices π).erase v₀ := by
    ext v
    unfold vStar
    rw [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hv, w, hw, hlt⟩
      refine ⟨?_, hv⟩
      rintro rfl
      exact absurd (hmax w hw) (not_le.2 hlt)
    · rintro ⟨hne, hv⟩
      refine ⟨hv, v₀, hv₀, lt_of_le_of_ne (hmax v hv) ?_⟩
      intro heq
      exact hne (level_injOn_outerVertices hmn hπ hv hv₀ heq)
  rw [h, Finset.card_erase_of_mem hv₀]
  have := Finset.card_pos.2 ⟨v₀, hv₀⟩
  omega

/-- On a Dyck path with `m`, `n` coprime, the only vertex on the line through an outer vertex
parallel to the diagonal is that outer vertex. -/
theorem index_of_level_eq {m n : ℕ} (hm : 0 < m) (hmn : Nat.Coprime m n) {π : List (ℕ × ℕ)}
    (hπ : π ∈ dyckPaths m n) {i : ℕ} (h1 : π[i]? = some (0, 1)) (h2 : π[i + 1]? = some (1, 0))
    {j : ℕ} (hj : j ≤ π.length)
    (h : level m n (vertex π j) = level m n (vertex π (i + 1))) : j = i + 1 := by
  obtain ⟨hs, hsum, hlev⟩ := (mem_dyckPaths_iff m n π).1 hπ
  have hv : vertex π (i + 1) ∈ outerVertices π := (mem_outerVertices_iff π _).2 ⟨i, h1, h2, rfl⟩
  have hi : i + 1 < π.length := (List.getElem?_eq_some_iff.1 h2).1
  have hpos : 0 < level m n (vertex π (i + 1)) := by
    rw [level_vertex_succ_of_up m n h1]
    have := hlev i
    have : (0 : ℤ) < m := by exact_mod_cast hm
    omega
  have hle := vertex_le_sum π j
  rw [hsum] at hle
  have hlt : (vertex π j).1 < m := by
    by_contra hcon
    have hx : (vertex π j).1 = m := by have := hle.1; simp at this; omega
    have hy : ((vertex π j).2 : ℤ) ≤ n := by exact_mod_cast hle.2
    rw [← h] at hpos
    unfold level at hpos
    rw [hx] at hpos
    nlinarith
  have heq := level_injective hmn hlt (outerVertex_fst_lt hπ hv) h
  have e1 := vertex_fst_add_snd hs hj
  have e2 := vertex_fst_add_snd hs (i := i + 1) (by omega)
  rw [heq] at e1
  omega

/-- The number `k(v)` of an outer vertex can also be counted on the horizontal steps: for coprime
`m` and `n`, the line through an outer vertex `v` of a Dyck path parallel to the diagonal crosses
as many horizontal steps as vertical steps. -/
theorem kLine_eq_card_horizontal {m n : ℕ} (hm : 0 < m) (hmn : Nat.Coprime m n)
    {π : List (ℕ × ℕ)} (hπ : π ∈ dyckPaths m n) {v : ℕ × ℕ} (hv : v ∈ outerVertices π) :
    kLine m n π v =
      ((Finset.range π.length).filter fun i =>
        π[i]? = some (1, 0) ∧ level m n (vertex π (i + 1)) < level m n v ∧
          level m n v < level m n (vertex π i)).card := by
  obtain ⟨hs, hsum, hlev⟩ := (mem_dyckPaths_iff m n π).1 hπ
  obtain ⟨i₀, h1, h2, rfl⟩ := (mem_outerVertices_iff π v).1 hv
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hpos : 0 < level m n (vertex π (i₀ + 1)) := by
    rw [level_vertex_succ_of_up m n h1]
    have := hlev i₀
    omega
  set c := level m n (vertex π (i₀ + 1)) with hc
  have hend : level m n (vertex π π.length) = 0 := by
    rw [vertex_of_length_le π le_rfl, hsum]
    simp [level]; ring
  have hstart : level m n (vertex π 0) = 0 := by
    rw [vertex_zero]; simp [level]
  -- the indicator of being strictly above the line
  let A : ℕ → ℤ := fun j => if c < level m n (vertex π j) then 1 else 0
  have hstep : ∀ j ∈ Finset.range π.length,
      A (j + 1) - A j =
        (if π[j]? = some (0, 1) ∧ level m n (vertex π j) < c ∧ c < level m n (vertex π (j + 1))
          then (1 : ℤ) else 0) -
        (if π[j]? = some (1, 0) ∧ level m n (vertex π (j + 1)) < c ∧ c < level m n (vertex π j)
          then (1 : ℤ) else 0) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hne1 : level m n (vertex π j) = c → j = i₀ + 1 :=
      index_of_level_eq hm hmn hπ h1 h2 (by omega)
    have hne2 : level m n (vertex π (j + 1)) = c → j + 1 = i₀ + 1 :=
      index_of_level_eq hm hmn hπ h1 h2 (by omega)
    have hn' : (0 : ℤ) ≤ n := by positivity
    rcases step_cases hs hj with h | h
    · have hL := level_vertex_succ_of_right m n h
      have hne : level m n (vertex π (j + 1)) ≠ c := by
        intro heq
        have := hne2 heq
        have hj' : j = i₀ := by omega
        rw [hj', h1] at h
        simp at h
      simp only [A, h, true_and]
      split_ifs <;> omega
    · have hL := level_vertex_succ_of_up m n h
      have hne : level m n (vertex π j) ≠ c := by
        intro heq
        have := hne1 heq
        rw [this, h2] at h
        simp at h
      simp only [A, h, true_and]
      split_ifs <;> omega
  have htel : ∑ j ∈ Finset.range π.length, (A (j + 1) - A j) = A π.length - A 0 :=
    Finset.sum_range_sub A π.length
  have hA : A π.length - A 0 = 0 := by
    simp only [A, hend, hstart]
    split_ifs <;> omega
  rw [Finset.sum_congr rfl hstep, Finset.sum_sub_distrib, hA] at htel
  have key : ((kLine m n π (vertex π (i₀ + 1)) : ℕ) : ℤ) =
      (((Finset.range π.length).filter fun i =>
        π[i]? = some (1, 0) ∧ level m n (vertex π (i + 1)) < level m n (vertex π (i₀ + 1)) ∧
          level m n (vertex π (i₀ + 1)) < level m n (vertex π i)).card : ℤ) := by
    unfold kLine
    rw [Finset.card_filter, Finset.card_filter]
    push_cast
    linarith
  exact_mod_cast key

/-- The line through the outer vertex farthest from the diagonal crosses no vertical step: the
number `k` vanishes on the outer vertices that `vStar` leaves out. -/
theorem kLine_eq_zero_of_not_mem_vStar {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {π : List (ℕ × ℕ)}
    (hπ : π ∈ dyckPaths m n) {v : ℕ × ℕ} (hv : v ∈ outerVertices π) (hv' : v ∉ vStar m n π) :
    kLine m n π v = 0 := by
  obtain ⟨hs, hsum, hlev⟩ := (mem_dyckPaths_iff m n π).1 hπ
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hmax : ∀ w ∈ outerVertices π, level m n w ≤ level m n v := by
    intro w hw
    by_contra hcon
    exact hv' (by unfold vStar; exact Finset.mem_filter.2 ⟨hv, w, hw, not_le.1 hcon⟩)
  unfold kLine
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro i hi ⟨h1, h2, h3⟩
  rw [Finset.mem_range] at hi
  -- a vertex of greatest level
  obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image (Finset.range (π.length + 1))
    (fun j => level m n (vertex π j)) ⟨0, by simp⟩
  rw [Finset.mem_range] at hj
  have hbig : level m n v < level m n (vertex π j) :=
    lt_of_lt_of_le h3 (hjmax (i + 1) (by rw [Finset.mem_range]; omega))
  have hvpos : 0 < level m n v := lt_of_le_of_lt (hlev i) h2
  have hend : level m n (vertex π π.length) = 0 := by
    rw [vertex_of_length_le π le_rfl, hsum]
    simp [level]; ring
  have hstart : level m n (vertex π 0) = 0 := by
    rw [vertex_zero]; simp [level]
  have hj0 : j ≠ 0 := by rintro rfl; omega
  have hjN : j ≠ π.length := by rintro rfl; omega
  have hprev : π[j - 1]? = some (0, 1) := by
    rcases step_cases hs (i := j - 1) (by omega) with h | h
    · have hL := level_vertex_succ_of_right m n h
      have := hjmax (j - 1) (by rw [Finset.mem_range]; omega)
      have e : j - 1 + 1 = j := by omega
      rw [e] at hL
      omega
    · exact h
  have hnext : π[j]? = some (1, 0) := by
    rcases step_cases hs (i := j) (by omega) with h | h
    · exact h
    · have hL := level_vertex_succ_of_up m n h
      have := hjmax (j + 1) (by rw [Finset.mem_range]; omega)
      omega
  have hjout : vertex π j ∈ outerVertices π := by
    rw [mem_outerVertices_iff]
    refine ⟨j - 1, hprev, ?_, ?_⟩ <;> rw [show j - 1 + 1 = j by omega]
    exact hnext
  exact absurd (hmax _ hjout) (not_le.2 hbig)

/-- A vertical step of a Dyck path starts strictly to the left of the right side of the box. -/
theorem vertex_fst_lt_of_up {m n : ℕ} (hm : 0 < m) {π : List (ℕ × ℕ)} (hπ : π ∈ dyckPaths m n)
    {j : ℕ} (hj : π[j]? = some (0, 1)) : (vertex π j).1 < m := by
  obtain ⟨hs, hsum, hlev⟩ := (mem_dyckPaths_iff m n π).1 hπ
  have hjlen : j < π.length := (List.getElem?_eq_some_iff.1 hj).1
  have h1 := vertex_le_sum π j
  have h2 := vertex_le_sum π (j + 1)
  rw [hsum] at h1 h2
  have h3 := vertex_succ_of_up hj
  have h4 := hlev j
  by_contra hcon
  have hx : (vertex π j).1 = m := by have := h1.1; simp at this; omega
  have hy : (vertex π j).2 + 1 ≤ n := by
    have := h2.2
    rw [h3] at this
    simpa using this
  unfold level at h4
  rw [hx] at h4
  have hy' : ((vertex π j).2 : ℤ) + 1 ≤ n := by exact_mod_cast hy
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  nlinarith

end Path

end RationalDyck
