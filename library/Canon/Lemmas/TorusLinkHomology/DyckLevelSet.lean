/-
Rational Dyck paths and their sets of levels: the dictionary between the two models.
-/
import Canon.Lemmas.TorusLinkHomology.DyckPathCalculus
import Canon.Lemmas.TorusLinkHomology.DyckSet
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Dyck paths and Dyck sets

For coprime positive `m` and `n` the map sending an `(m, n)`-Dyck path to the set of levels of
the lattice points under it, `RationalDyck.levelSet`, is a bijection from the Dyck paths onto the
Dyck sets of `Canon/Lemmas/TorusLinkHomology/DyckSet.lean`, and the statistics of a path can be
read off its set of levels.

## Main results

* `RationalDyck.isDyckSet_levelSet`: the set of levels under a Dyck path is a Dyck set.
* `RationalDyck.levelSet_injOn`: a Dyck path is determined by its set of levels.
* `RationalDyck.exists_levelSet_eq`, `RationalDyck.image_levelSet_dyckPaths`: every Dyck set is
  the set of levels under a Dyck path.
* `RationalDyck.image_level_area_squares`: the levels of the lower right corners of the unit
  squares counted by the area.
* `RationalDyck.mem_levelSet_and_add_right_not_mem_iff`,
  `RationalDyck.mem_levelSet_and_add_left_not_mem_iff`: the vertical and the horizontal steps.
* `RationalDyck.image_level_outerVertices`: the levels of the outer vertices.
* `RationalDyck.kLine_eq_card_levelSet`: the crossing number of a lattice point.
-/

namespace RationalDyck

variable {m n : ℕ} {π : List (ℕ × ℕ)}

/-- The level of the point above `(x, y)` is larger by `m`. -/
theorem level_up (m n x y : ℕ) : level m n (x, y + 1) = level m n (x, y) + m :=
  Path.level_add_up m n (x, y)

/-- The level of the point to the right of `(x, y)` is smaller by `n`. -/
theorem level_right (m n x y : ℕ) : level m n (x + 1, y) = level m n (x, y) - n :=
  Path.level_add_right m n (x, y)

/-- Two vertices of a path of unit steps that coincide have the same number. -/
theorem eq_of_vertex_eq (hs : ∀ s ∈ π, s = (1, 0) ∨ s = (0, 1)) {i j : ℕ} (hi : i ≤ π.length)
    (hj : j ≤ π.length) (h : vertex π i = vertex π j) : i = j := by
  rw [← Path.vertex_fst_add_snd hs hi, ← Path.vertex_fst_add_snd hs hj, h]

/-- A path of unit steps that has not yet passed the column `a`, a column up to its last one,
has a later vertex in the column `a`. -/
theorem exists_le_vertex_fst_eq (hs : ∀ s ∈ π, s = (1, 0) ∨ s = (0, 1)) {a : ℕ}
    (ha : a ≤ π.sum.1) {i₀ : ℕ} (hi₀ : i₀ ≤ π.length) (h₀ : (vertex π i₀).1 ≤ a) :
    ∃ i, i₀ ≤ i ∧ i ≤ π.length ∧ (vertex π i).1 = a := by
  obtain ⟨i, hi⟩ := Path.exists_vertex_fst_eq hs ha
  rcases Nat.lt_or_ge i i₀ with hlt | hge
  · have := (Path.vertex_mono π hlt.le).1
    exact ⟨i₀, le_rfl, hi₀, by omega⟩
  · rcases Nat.le_total i π.length with hle | hle
    · exact ⟨i, hge, hle, hi⟩
    · refine ⟨π.length, hi₀, le_rfl, ?_⟩
      rw [Path.vertex_of_length_le π le_rfl, ← Path.vertex_of_length_le π hle]
      exact hi

/-- A path of unit steps leaves every column before its last one by a horizontal step. -/
theorem exists_right_step_of_lt (hs : ∀ s ∈ π, s = (1, 0) ∨ s = (0, 1)) {x : ℕ}
    (hx : x < π.sum.1) : ∃ i, π[i]? = some (1, 0) ∧ (vertex π i).1 = x := by
  obtain ⟨i, hi⟩ := Path.exists_vertex_fst_eq hs hx.le
  obtain ⟨j, -, hj, hjx⟩ := Path.exists_right_step hs (i := i) (by rw [hi]; exact hx)
  exact ⟨j, hj, hjx.trans hi⟩

/-- For coprime `m` and `n`, a multiple `m * a` of `m` that is `n` times a positive number at most
`m` is `n * m`. -/
theorem eq_of_mul_eq_mul_succ (hmn : Nat.Coprime m n) {a b : ℕ} (hb : b < m)
    (h : m * a = n * (b + 1)) : b + 1 = m ∧ a = n := by
  have hm : 0 < m := by omega
  have hdvd : m ∣ b + 1 := hmn.dvd_of_dvd_mul_left ⟨a, h.symm⟩
  have hbm : b + 1 = m := Nat.le_antisymm hb (Nat.le_of_dvd (Nat.succ_pos b) hdvd)
  refine ⟨hbm, ?_⟩
  rw [hbm, Nat.mul_comm n m] at h
  exact Nat.eq_of_mul_eq_mul_left hm h

/-- For coprime `m` and `n` every number is congruent modulo `m` to the level of a point of the
column `x`, for some `x < m`. -/
theorem exists_lt_dvd_add_mul (hm : 0 < m) (hmn : Nat.Coprime m n) (j : ℕ) :
    ∃ x < m, m ∣ j + n * x := by
  have : NeZero m := ⟨hm.ne'⟩
  let u : (ZMod m)ˣ := ZMod.unitOfCoprime n hmn.symm
  refine ⟨(-(j : ZMod m) * ((u⁻¹ : (ZMod m)ˣ) : ZMod m)).val, ZMod.val_lt _, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [ZMod.natCast_zmod_val]
  have hu : (n : ZMod m) = (u : ZMod m) := (ZMod.coe_unitOfCoprime n hmn.symm).symm
  rw [hu]
  have h1 : (u : ZMod m) * ((u⁻¹ : (ZMod m)ˣ) : ZMod m) = 1 := Units.mul_inv u
  linear_combination (-(j : ZMod m)) * h1

/-- The lattice point `(x, y)` lies on or below the path `π`: the path passes through a point
`(x, h)` with `y ≤ h`. -/
def Under (π : List (ℕ × ℕ)) (x y : ℕ) : Prop :=
  ∃ i ≤ π.length, (vertex π i).1 = x ∧ y ≤ (vertex π i).2

/-- A point below a point that lies on or below a path lies on or below the path. -/
theorem Under.mono_snd {x y y' : ℕ} (h : Under π x y) (hy : y' ≤ y) : Under π x y' := by
  obtain ⟨i, hi, hx, hle⟩ := h
  exact ⟨i, hi, hx, hy.trans hle⟩

/-- A point on or below a path is not higher than the end point of the path. -/
theorem Under.snd_le {x y : ℕ} (h : Under π x y) : y ≤ π.sum.2 := by
  obtain ⟨i, hi, -, hle⟩ := h
  have h2 := (Path.vertex_mono π hi).2
  rw [Path.vertex_of_length_le π le_rfl] at h2
  exact hle.trans h2

/-- At the left end of a horizontal step the points of the column that lie on or below the path
are those not higher than that end. -/
theorem under_iff_of_right {i : ℕ} (h : π[i]? = some (1, 0)) (y : ℕ) :
    Under π (vertex π i).1 y ↔ y ≤ (vertex π i).2 := by
  obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.1 h
  constructor
  · rintro ⟨i', -, hx, hle⟩
    rcases Nat.lt_or_ge i i' with hlt | hge
    · have h1 := (Path.vertex_mono π (Nat.succ_le_of_lt hlt)).1
      rw [Path.vertex_succ_of_right h] at h1
      simp only at h1
      omega
    · exact hle.trans (Path.vertex_mono π hge).2
  · intro hy
    exact ⟨i, hi.le, rfl, hy⟩

/-- A point to the right of a point that lies on or below a path of unit steps, and not beyond
the last column, lies on or below the path. -/
theorem under_of_le (hs : ∀ s ∈ π, s = (1, 0) ∨ s = (0, 1)) {x x' y : ℕ} (hxx' : x ≤ x')
    (hx' : x' ≤ π.sum.1) (h : Under π x y) : Under π x' y := by
  obtain ⟨i, hi, hx, hle⟩ := h
  obtain ⟨i', hii', hi', hx''⟩ := exists_le_vertex_fst_eq hs hx' hi (by omega)
  exact ⟨i', hi', hx'', hle.trans (Path.vertex_mono π hii').2⟩

/-- Membership in the set of levels under a path. -/
theorem mem_levelSet_iff {j : ℕ} :
    j ∈ levelSet m n π ↔ ∃ p : ℕ × ℕ, p.1 < m ∧ 1 ≤ p.2 ∧ p.2 ≤ n ∧ 0 < level m n p ∧
      Under π p.1 p.2 ∧ (level m n p).toNat = j := by
  unfold levelSet Under
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Finset.mem_Icc]
  constructor
  · rintro ⟨p, ⟨⟨h1, h2, h3⟩, h4, h5⟩, h6⟩
    exact ⟨p, h1, h2, h3, h4, h5, h6⟩
  · rintro ⟨p, h1, h2, h3, h4, h5, h6⟩
    exact ⟨p, ⟨⟨h1, h2, h3⟩, h4, h5⟩, h6⟩

/-- A point of positive level has positive height. -/
theorem one_le_snd_of_level_pos {p : ℕ × ℕ} (h : 0 < level m n p) : 1 ≤ p.2 := by
  rcases Nat.eq_zero_or_pos p.2 with h0 | h0
  · unfold level at h
    rw [h0] at h
    have : (0 : ℤ) ≤ (n : ℤ) * p.1 := by positivity
    simp only [Nat.cast_zero, mul_zero, zero_sub] at h
    omega
  · exact h0

/-- For coprime `m` and `n` and a path that ends at `(m, n)`, the level of a point of the strip
`0 ≤ x < m` with positive level belongs to the set of levels under the path exactly when the
point lies on or below the path. -/
theorem toNat_level_mem_levelSet_iff (hmn : Nat.Coprime m n) (hsum : π.sum = (m, n))
    {p : ℕ × ℕ} (hp : p.1 < m) (hl : 0 < level m n p) :
    (level m n p).toNat ∈ levelSet m n π ↔ Under π p.1 p.2 := by
  rw [mem_levelSet_iff]
  constructor
  · rintro ⟨p', h1, -, -, h4, h5, h6⟩
    have heq : level m n p' = level m n p := by omega
    rw [Path.level_injective hmn h1 hp heq] at h5
    exact h5
  · intro h
    have h2 : p.2 ≤ n := by
      have := h.snd_le
      rwa [hsum] at this
    exact ⟨p, hp, one_le_snd_of_level_pos hl, h2, hl, h, rfl⟩


/-- The top of a column of a Dyck path: in every column `x < m` the path leaves through a
horizontal step at a point `(x, h)`, the points of the column that lie on or below the path are
those not higher than `h`, and the right end `(x + 1, h)` of the step is on or above the
diagonal. -/
theorem exists_top {x : ℕ} (hπ : π ∈ dyckPaths m n) (hx : x < m) :
    ∃ h i, π[i]? = some (1, 0) ∧ vertex π i = (x, h) ∧ (∀ y, Under π x y ↔ y ≤ h) ∧
      n * (x + 1) ≤ m * h ∧ h ≤ n := by
  obtain ⟨hs, hsum, hlev⟩ := (Path.mem_dyckPaths_iff m n π).1 hπ
  obtain ⟨i, hi, hix⟩ := exists_right_step_of_lt hs (x := x) (by rw [hsum]; exact hx)
  refine ⟨(vertex π i).2, i, hi, Prod.ext hix rfl, fun y => ?_, ?_, ?_⟩
  · rw [← hix]
    exact under_iff_of_right hi y
  · have h1 := hlev (i + 1)
    rw [Path.vertex_succ_of_right hi, hix] at h1
    unfold level at h1
    have h2 : (n : ℤ) * ((x : ℤ) + 1) ≤ (m : ℤ) * ((vertex π i).2 : ℤ) := by
      push_cast at h1
      linarith
    exact_mod_cast h2
  · have h1 : Under π x (vertex π i).2 := by
      rw [← hix]
      exact (under_iff_of_right hi _).2 le_rfl
    have h2 := h1.snd_le
    rwa [hsum] at h2

/-- The set of levels under a path lies between `1` and `m * n`. -/
theorem levelSet_subset_Icc (m n : ℕ) (π : List (ℕ × ℕ)) :
    levelSet m n π ⊆ Finset.Icc 1 (m * n) := by
  intro j hj
  obtain ⟨p, -, -, h3, h4, -, h6⟩ := mem_levelSet_iff.1 hj
  rw [Finset.mem_Icc]
  have h7 : level m n p ≤ (m : ℤ) * n := by
    unfold level
    have h8 : (m : ℤ) * (p.2 : ℤ) ≤ (m : ℤ) * n :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast h3) (by positivity)
    have h9 : (0 : ℤ) ≤ (n : ℤ) * p.1 := by positivity
    linarith
  have h10 : ((m * n : ℕ) : ℤ) = (m : ℤ) * n := by push_cast; ring
  constructor <;> omega

/-- **The set of levels under a Dyck path is a Dyck set**, for coprime `m` and `n`. -/
theorem isDyckSet_levelSet (hm : 0 < m) (hmn : Nat.Coprime m n) (hπ : π ∈ dyckPaths m n) :
    IsDyckSet m n (levelSet m n π) := by
  obtain ⟨hs, hsum, hlev⟩ := (Path.mem_dyckPaths_iff m n π).1 hπ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have := Finset.mem_Icc.1 (levelSet_subset_Icc m n π h0)
    omega
  · intro j hj0 hjmn
    obtain ⟨x, hx, y, hy⟩ := exists_lt_dvd_add_mul hm hmn j
    obtain ⟨h, i, -, -, hunder, hdyck, -⟩ := exists_top hπ hx
    have hlevel : level m n (x, y) = j := by
      unfold level
      have : ((j + n * x : ℕ) : ℤ) = ((m * y : ℕ) : ℤ) := by rw [hy]
      push_cast at this
      simp only
      linarith
    have hyh : y ≤ h := by
      have h1 : m * y < m * (h + 1) := by
        rw [← hy, Nat.mul_add, Nat.mul_one]
        have : n * (x + 1) = n * x + n := by ring
        omega
      exact Nat.lt_succ_iff.1 (Nat.lt_of_mul_lt_mul_left h1)
    have hmem := (toNat_level_mem_levelSet_iff hmn hsum (p := (x, y)) hx (by omega)).2
      ((hunder y).2 hyh)
    rw [hlevel] at hmem
    simpa using hmem
  · intro hmem
    obtain ⟨p, h1, h2, h3, h4, -, h6⟩ := mem_levelSet_iff.1 hmem
    have h7 : level m n p = (m : ℤ) + n := by
      have : (level m n p).toNat = m + n := h6
      omega
    unfold level at h7
    obtain ⟨y', hy'⟩ : ∃ y', p.2 = y' + 1 := ⟨p.2 - 1, by omega⟩
    have h8 : m * y' = n * (p.1 + 1) := by
      rw [hy'] at h7
      push_cast at h7
      have : (m : ℤ) * y' = (n : ℤ) * ((p.1 : ℤ) + 1) := by linarith
      exact_mod_cast this
    have := (eq_of_mul_eq_mul_succ hmn h1 h8).2
    omega
  · intro j hj0 hmem
    obtain ⟨p, h1, h2, h3, h4, h5, h6⟩ := mem_levelSet_iff.1 hmem
    obtain ⟨y', hy'⟩ : ∃ y', p.2 = y' + 1 := ⟨p.2 - 1, by omega⟩
    have h7 : level m n (p.1, y') = j := by
      have h8 := level_up m n p.1 y'
      rw [← hy'] at h8
      have h9 : level m n p = (j : ℤ) + m := by
        have : (level m n p).toNat = j + m := h6
        omega
      have h10 : level m n (p.1, p.2) = level m n p := rfl
      omega
    have hmem' := (toNat_level_mem_levelSet_iff hmn hsum (p := (p.1, y')) h1 (by omega)).2
      (h5.mono_snd (by omega))
    rw [h7] at hmem'
    simpa using hmem'
  · intro j hj0 hmem
    obtain ⟨p, h1, h2, h3, h4, h5, h6⟩ := mem_levelSet_iff.1 hmem
    have h9 : level m n p = (j : ℤ) + n := by
      have : (level m n p).toNat = j + n := h6
      omega
    have h7 : level m n (p.1 + 1, p.2) = j := by
      have h8 := level_right m n p.1 p.2
      have h10 : level m n (p.1, p.2) = level m n p := rfl
      omega
    have hlt : p.1 + 1 < m := by
      rcases Nat.lt_or_ge (p.1 + 1) m with h | h
      · exact h
      · exfalso
        have h11 : p.1 + 1 = m := by omega
        unfold level at h7
        rw [h11] at h7
        have h12 : (m : ℤ) * (p.2 : ℤ) ≤ (m : ℤ) * n :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast h3) (by positivity)
        simp only at h7
        have h13 : (n : ℤ) * (m : ℤ) = (m : ℤ) * n := by ring
        omega
    have hmem' := (toNat_level_mem_levelSet_iff hmn hsum (p := (p.1 + 1, p.2)) hlt (by omega)).2
      (under_of_le hs (Nat.le_succ _) (by rw [hsum]; exact hlt.le) h5)
    rw [h7] at hmem'
    simpa using hmem'

/-- The set of levels under a Dyck path is one of the Dyck sets. -/
theorem levelSet_mem_dyckSets (hm : 0 < m) (hmn : Nat.Coprime m n) (hπ : π ∈ dyckPaths m n) :
    levelSet m n π ∈ dyckSets m n :=
  mem_dyckSets_iff.2 ⟨levelSet_subset_Icc m n π, isDyckSet_levelSet hm hmn hπ⟩


/-- The level of the upper left corner of a unit square exceeds that of its lower right corner by
`m + n`. -/
theorem level_up_eq_level_right (m n x y : ℕ) :
    level m n (x, y + 1) = level m n (x + 1, y) + m + n := by
  rw [level_up, level_right]
  ring

/-- For coprime `m` and `n` the lower right corner of a unit square of the `m × n` box is not on
the diagonal. -/
theorem level_succ_ne_zero (hmn : Nat.Coprime m n) {x y : ℕ} (hx : x < m) (hy : y < n) :
    level m n (x + 1, y) ≠ 0 := by
  intro h0
  unfold level at h0
  have h1 : m * y = n * (x + 1) := by
    have : (m : ℤ) * y = (n : ℤ) * ((x : ℤ) + 1) := by
      push_cast at h0
      linarith
    exact_mod_cast this
  have := (eq_of_mul_eq_mul_succ hmn hx h1).2
  omega

/-- **The unit squares counted by the area** of a Dyck path, in terms of the set `S` of levels
under it, for coprime `m` and `n`: the levels of their lower right corners are the `j` with
`0 < j ≤ m * n` and `j + m + n` in `S`. -/
theorem image_level_area_squares (hmn : Nat.Coprime m n) (hπ : π ∈ dyckPaths m n) :
    ((Finset.range m ×ˢ Finset.range n).filter fun c : ℕ × ℕ =>
        0 ≤ level m n (c.1 + 1, c.2) ∧
          ∃ i ≤ π.length, (vertex π i).1 = c.1 ∧ c.2 + 1 ≤ (vertex π i).2).image
      (fun c => (level m n (c.1 + 1, c.2)).toNat) =
      (Finset.Ioc 0 (m * n)).filter fun j => j + m + n ∈ levelSet m n π := by
  obtain ⟨hs, hsum, hlev⟩ := (Path.mem_dyckPaths_iff m n π).1 hπ
  ext j
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Finset.mem_Ioc]
  constructor
  · rintro ⟨c, ⟨⟨hc1, hc2⟩, hc3, hc4⟩, rfl⟩
    have hne := level_succ_ne_zero hmn hc1 hc2
    have h2 := level_up_eq_level_right m n c.1 c.2
    have hmem := (toNat_level_mem_levelSet_iff hmn hsum (p := (c.1, c.2 + 1)) hc1 (by omega)).2 hc4
    have h3 : (level m n (c.1 + 1, c.2)).toNat + m + n = (level m n (c.1, c.2 + 1)).toNat := by
      omega
    rw [← h3] at hmem
    have := Finset.mem_Icc.1 (levelSet_subset_Icc m n π hmem)
    exact ⟨⟨by omega, by omega⟩, hmem⟩
  · rintro ⟨⟨hj0, -⟩, hmem⟩
    obtain ⟨p, h1, h2, h3, h4, h5, h6⟩ := mem_levelSet_iff.1 hmem
    obtain ⟨y', hy'⟩ : ∃ y', p.2 = y' + 1 := ⟨p.2 - 1, by omega⟩
    have h7 : level m n p = level m n (p.1 + 1, y') + m + n := by
      have h8 : level m n (p.1, y' + 1) = level m n p := by rw [← hy']
      rw [← h8]
      exact level_up_eq_level_right m n p.1 y'
    refine ⟨(p.1, y'), ⟨⟨h1, by omega⟩, ?_, ?_⟩, ?_⟩
    · change 0 ≤ level m n (p.1 + 1, y')
      omega
    · change ∃ i ≤ π.length, (vertex π i).1 = p.1 ∧ y' + 1 ≤ (vertex π i).2
      rw [← hy']
      exact h5
    · change (level m n (p.1 + 1, y')).toNat = j
      omega

/-- For coprime `m` and `n` the unit squares counted by the area of a path are separated by the
levels of their lower right corners. -/
theorem injOn_level_area_squares (hmn : Nat.Coprime m n) (π : List (ℕ × ℕ)) :
    Set.InjOn (fun c : ℕ × ℕ => (level m n (c.1 + 1, c.2)).toNat)
      (((Finset.range m ×ˢ Finset.range n).filter fun c : ℕ × ℕ =>
        0 ≤ level m n (c.1 + 1, c.2) ∧
          ∃ i ≤ π.length, (vertex π i).1 = c.1 ∧ c.2 + 1 ≤ (vertex π i).2) :
        Set (ℕ × ℕ)) := by
  intro c hc c' hc' heq
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hc hc'
  have hne := level_succ_ne_zero hmn hc.1.1 hc.1.2
  have hne' := level_succ_ne_zero hmn hc'.1.1 hc'.1.2
  have h2 := level_up_eq_level_right m n c.1 c.2
  have h2' := level_up_eq_level_right m n c'.1 c'.2
  have h3 : level m n (c.1, c.2 + 1) = level m n (c'.1, c'.2 + 1) := by
    have : (level m n (c.1 + 1, c.2)).toNat = (level m n (c'.1 + 1, c'.2)).toNat := heq
    omega
  have h4 := Path.level_injective hmn (p := (c.1, c.2 + 1)) (p' := (c'.1, c'.2 + 1)) hc.1.1
    hc'.1.1 h3
  have h5 := congrArg Prod.fst h4
  have h6 := congrArg Prod.snd h4
  simp only at h5 h6
  exact Prod.ext h5 (by omega)

/-- **The left ends of the horizontal steps** of a Dyck path, in terms of the set of levels under
it: a point `p` of the strip `0 ≤ x < m` with positive level is the left end of a horizontal step
exactly when its level is in the set and the level of the point above it is not. -/
theorem mem_levelSet_and_add_left_not_mem_iff (hmn : Nat.Coprime m n) (hπ : π ∈ dyckPaths m n)
    {p : ℕ × ℕ} (hp : p.1 < m) (hl : 0 < level m n p) :
    ((level m n p).toNat ∈ levelSet m n π ∧ (level m n p).toNat + m ∉ levelSet m n π) ↔
      ∃ i, π[i]? = some (1, 0) ∧ vertex π i = p := by
  obtain ⟨hs, hsum, hlev⟩ := (Path.mem_dyckPaths_iff m n π).1 hπ
  have hup : (level m n p).toNat + m = (level m n (p.1, p.2 + 1)).toNat := by
    rw [level_up]
    have : level m n (p.1, p.2) = level m n p := rfl
    omega
  have hl' : 0 < level m n (p.1, p.2 + 1) := by
    rw [level_up]
    have : level m n (p.1, p.2) = level m n p := rfl
    omega
  rw [hup, toNat_level_mem_levelSet_iff hmn hsum hp hl,
    toNat_level_mem_levelSet_iff hmn hsum (p := (p.1, p.2 + 1)) hp hl']
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨h, i, hi, hv, hunder, -, -⟩ := exists_top hπ hp
    refine ⟨i, hi, ?_⟩
    rw [hv]
    have h3 := (hunder p.2).1 h1
    have h4 : ¬ p.2 + 1 ≤ h := fun h5 => h2 ((hunder _).2 h5)
    exact Prod.ext rfl (by simp only; omega)
  · rintro ⟨i, hi, hv⟩
    have h1 := under_iff_of_right hi
    rw [hv] at h1
    exact ⟨(h1 _).2 le_rfl, fun h2 => by have := (h1 _).1 h2; omega⟩

/-- **The upper ends of the vertical steps** of a Dyck path, in terms of the set of levels under
it: a point `p` of the strip `0 ≤ x < m` with positive level is the upper end of a vertical step
exactly when its level is in the set and the level of the point to its left is not. -/
theorem mem_levelSet_and_add_right_not_mem_iff (hmn : Nat.Coprime m n)
    (hπ : π ∈ dyckPaths m n) {p : ℕ × ℕ} (hp : p.1 < m) (hl : 0 < level m n p) :
    ((level m n p).toNat ∈ levelSet m n π ∧ (level m n p).toNat + n ∉ levelSet m n π) ↔
      ∃ i, π[i]? = some (0, 1) ∧ vertex π (i + 1) = p := by
  obtain ⟨hs, hsum, hlev⟩ := (Path.mem_dyckPaths_iff m n π).1 hπ
  have hy : 1 ≤ p.2 := one_le_snd_of_level_pos hl
  -- the level of the point to the left, when there is one
  have hleft : ∀ x', p.1 = x' + 1 →
      ((level m n p).toNat + n ∈ levelSet m n π ↔ Under π x' p.2) := by
    intro x' hx'
    have h1 : level m n (x', p.2) = level m n p + n := by
      have h2 := level_right m n x' p.2
      rw [← hx'] at h2
      have : level m n (p.1, p.2) = level m n p := rfl
      omega
    have h3 : (level m n p).toNat + n = (level m n (x', p.2)).toNat := by omega
    rw [h3]
    exact toNat_level_mem_levelSet_iff hmn hsum (p := (x', p.2)) (by omega) (by omega)
  -- in the first column there is no such level in the set
  have hzero : p.1 = 0 → (level m n p).toNat + n ∉ levelSet m n π := by
    intro hx0 hmem
    obtain ⟨p', h1, h2, h3, h4, -, h6⟩ := mem_levelSet_iff.1 hmem
    have h7 : level m n p' = level m n p + n := by omega
    unfold level at h7
    rw [hx0] at h7
    have h8 : m * p'.2 = m * p.2 + n * (p'.1 + 1) := by
      have : (m : ℤ) * p'.2 = (m : ℤ) * p.2 + (n : ℤ) * ((p'.1 : ℤ) + 1) := by
        push_cast at h7
        linarith
      exact_mod_cast this
    have h9 : p.2 ≤ p'.2 := by
      have hm : 0 < m := by omega
      have : m * p.2 ≤ m * p'.2 := by omega
      exact Nat.le_of_mul_le_mul_left this hm
    obtain ⟨e, he⟩ : ∃ e, p'.2 = p.2 + e := ⟨p'.2 - p.2, by omega⟩
    have h10 : m * e = n * (p'.1 + 1) := by
      rw [he, Nat.mul_add] at h8
      omega
    have := (eq_of_mul_eq_mul_succ hmn h1 h10).2
    omega
  constructor
  · rintro ⟨h1, h2⟩
    rw [toNat_level_mem_levelSet_iff hmn hsum hp hl] at h1
    obtain ⟨h, i₁, hi₁, hv₁, hunder, -, -⟩ := exists_top hπ hp
    obtain ⟨hi₁len, -⟩ := List.getElem?_eq_some_iff.1 hi₁
    have hyh : p.2 ≤ h := (hunder _).1 h1
    have hi₁eq : p.1 + h = i₁ := by
      have := Path.vertex_fst_add_snd hs hi₁len.le
      rw [hv₁] at this
      exact this
    -- the vertex number `p.1 + p.2` is `p`
    have hk : p.1 + p.2 ≤ π.length := by omega
    have hsumk := Path.vertex_fst_add_snd hs hk
    have hmono := Path.vertex_mono π (show p.1 + p.2 ≤ i₁ by omega)
    rw [hv₁] at hmono
    have hnotleft : ∀ x', p.1 = x' + 1 → ¬ Under π x' p.2 := fun x' hx' hu =>
      h2 ((hleft x' hx').2 hu)
    have hvk : vertex π (p.1 + p.2) = p := by
      rcases Nat.lt_or_ge (vertex π (p.1 + p.2)).1 p.1 with hlt | hge
      · exfalso
        obtain ⟨x', hx'⟩ : ∃ x', p.1 = x' + 1 := ⟨p.1 - 1, by omega⟩
        have hu : Under π (vertex π (p.1 + p.2)).1 (vertex π (p.1 + p.2)).2 :=
          ⟨p.1 + p.2, hk, rfl, le_rfl⟩
        have hu' : Under π x' (vertex π (p.1 + p.2)).2 :=
          under_of_le hs (by omega) (by rw [hsum]; simp only; omega) hu
        exact hnotleft x' hx' (hu'.mono_snd (by omega))
      · exact Prod.ext (by omega) (by omega)
    -- the step before it is vertical
    obtain ⟨k, hk'⟩ : ∃ k, p.1 + p.2 = k + 1 := ⟨p.1 + p.2 - 1, by omega⟩
    rw [hk'] at hvk hk
    refine ⟨k, ?_, hvk⟩
    rcases Path.step_cases hs (show k < π.length by omega) with hr | hu
    · exfalso
      have h3 := Path.vertex_succ_of_right hr
      rw [hvk] at h3
      have h4 := congrArg Prod.fst h3
      have h5 := congrArg Prod.snd h3
      simp only at h4 h5
      exact hnotleft (vertex π k).1 h4 ⟨k, by omega, rfl, by omega⟩
    · exact hu
  · rintro ⟨i, hi, hv⟩
    obtain ⟨hilen, -⟩ := List.getElem?_eq_some_iff.1 hi
    have h3 := Path.vertex_succ_of_up hi
    rw [hv] at h3
    have h4 := congrArg Prod.fst h3
    have h5 := congrArg Prod.snd h3
    simp only at h4 h5
    refine ⟨(toNat_level_mem_levelSet_iff hmn hsum hp hl).2 ⟨i + 1, hilen, by rw [hv], by rw [hv]⟩,
      ?_⟩
    rcases Nat.eq_zero_or_pos p.1 with hx0 | hxpos
    · exact hzero hx0
    · obtain ⟨x', hx'⟩ : ∃ x', p.1 = x' + 1 := ⟨p.1 - 1, by omega⟩
      rw [hleft x' hx']
      rintro ⟨i', -, hi'x, hi'y⟩
      rcases Nat.lt_or_ge i i' with hlt | hge
      · have := (Path.vertex_mono π (Nat.succ_le_of_lt hlt)).1
        rw [hv] at this
        omega
      · have := (Path.vertex_mono π hge).2
        omega


/-- Two Dyck paths with the same set of levels under them leave a common vertex in the same
direction: if one of them leaves it by a horizontal step, so does the other. -/
theorem right_step_of_levelSet_eq (hn : 0 < n) (hmn : Nat.Coprime m n) {π' : List (ℕ × ℕ)}
    (hπ : π ∈ dyckPaths m n) (hπ' : π' ∈ dyckPaths m n) (h : levelSet m n π = levelSet m n π')
    {i : ℕ} (hv : vertex π i = vertex π' i) (hi : π[i]? = some (1, 0)) :
    π'[i]? = some (1, 0) := by
  obtain ⟨hs, hsum, hlev⟩ := (Path.mem_dyckPaths_iff m n π).1 hπ
  obtain ⟨hs', -, -⟩ := (Path.mem_dyckPaths_iff m n π').1 hπ'
  obtain ⟨hilen, -⟩ := List.getElem?_eq_some_iff.1 hi
  have hlen := Path.length_of_mem hπ
  have hlen' := Path.length_of_mem hπ'
  have hnext := Path.vertex_succ_of_right hi
  have hp : (vertex π i).1 < m := by
    have h1 := (Path.vertex_le_sum π (i + 1)).1
    rw [hnext, hsum] at h1
    exact h1
  have hl : 0 < level m n (vertex π i) := by
    have h1 := hlev (i + 1)
    rw [hnext, level_right] at h1
    have : level m n ((vertex π i).1, (vertex π i).2) = level m n (vertex π i) := rfl
    omega
  have h2 := (mem_levelSet_and_add_left_not_mem_iff hmn hπ hp hl).2 ⟨i, hi, rfl⟩
  rw [h] at h2
  obtain ⟨i', hi', hv'⟩ := (mem_levelSet_and_add_left_not_mem_iff hmn hπ' hp hl).1 h2
  obtain ⟨hi'len, -⟩ := List.getElem?_eq_some_iff.1 hi'
  have heq : i' = i := eq_of_vertex_eq hs' hi'len.le (by omega) (hv'.trans hv)
  rw [← heq]
  exact hi'

/-- **A Dyck path is determined by the set of levels under it**, for coprime `m` and `n`. -/
theorem levelSet_injOn (hn : 0 < n) (hmn : Nat.Coprime m n) :
    Set.InjOn (levelSet m n) (dyckPaths m n : Set (List (ℕ × ℕ))) := by
  intro π hπ π' hπ' h
  rw [Finset.mem_coe] at hπ hπ'
  have hlen := Path.length_of_mem hπ
  have hlen' := Path.length_of_mem hπ'
  obtain ⟨hs, -, -⟩ := (Path.mem_dyckPaths_iff m n π).1 hπ
  obtain ⟨hs', -, -⟩ := (Path.mem_dyckPaths_iff m n π').1 hπ'
  have key : ∀ i, i ≤ m + n → vertex π i = vertex π' i := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [Path.vertex_zero, Path.vertex_zero]
    | succ i ih =>
      intro hi
      have hv := ih (by omega)
      rcases Path.step_cases hs (i := i) (by omega) with hr | hu
      · have hr' := right_step_of_levelSet_eq hn hmn hπ hπ' h hv hr
        rw [Path.vertex_succ_of_right hr, Path.vertex_succ_of_right hr', hv]
      · rcases Path.step_cases hs' (i := i) (by omega) with hr' | hu'
        · have hr := right_step_of_levelSet_eq hn hmn hπ' hπ h.symm hv.symm hr'
          rw [hu] at hr
          simp at hr
        · rw [Path.vertex_succ_of_up hu, Path.vertex_succ_of_up hu', hv]
  refine List.ext_getElem (by omega) fun i h1 h2 => ?_
  have e1 := Path.vertex_succ π h1
  have e2 := Path.vertex_succ π' h2
  rw [key (i + 1) (by omega), key i (by omega), e2] at e1
  exact (add_left_cancel e1).symm

/-- **The columns of a Dyck set.** In every column `x < m` the points of positive level whose
level belongs to a Dyck set are those up to a height `h x ≤ n`, and the point `(x + 1, h x)` is
on or above the diagonal. -/
theorem IsDyckSet.exists_column_tops (hm : 0 < m) (hn : 0 < n) {S : Finset ℕ}
    (hS : IsDyckSet m n S) :
    ∃ h : ℕ → ℕ, ∀ x < m, h x ≤ n ∧ n * (x + 1) ≤ m * h x ∧
      ∀ y, 0 < level m n (x, y) → ((level m n (x, y)).toNat ∈ S ↔ y ≤ h x) := by
  classical
  let C : ℕ → Finset ℕ := fun x => (Finset.Icc 1 n).filter fun y =>
    0 < level m n (x, y) ∧ (level m n (x, y)).toNat ∈ S
  have hC : ∀ x y, y ∈ C x ↔
      (1 ≤ y ∧ y ≤ n) ∧ 0 < level m n (x, y) ∧ (level m n (x, y)).toNat ∈ S := by
    intro x y
    simp only [C, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun x => (C x).sup id, fun x hx => ?_⟩
  -- the lowest point of positive level in the column
  have hy₀ : n * x / m + 1 ∈ C x := by
    have hdm := Nat.div_add_mod (n * x) m
    have hmod := Nat.mod_lt (n * x) hm
    have hlev : level m n (x, n * x / m + 1) = ((m - n * x % m : ℕ) : ℤ) := by
      unfold level
      have h1 : (n : ℤ) * x = m * ((n * x / m : ℕ) : ℤ) + ((n * x % m : ℕ) : ℤ) := by
        exact_mod_cast hdm.symm
      push_cast [Nat.cast_sub hmod.le]
      linarith
    rw [hC, hlev]
    refine ⟨⟨Nat.le_add_left 1 _, ?_⟩, by omega, ?_⟩
    · have h2 : n * x / m < n := by
        rw [Nat.div_lt_iff_lt_mul hm]
        exact Nat.mul_lt_mul_of_pos_left hx hn
      omega
    · rw [Int.toNat_natCast]
      exact hS.2.1 _ (by omega) (by omega)
  obtain ⟨t, ht, hsup⟩ := Finset.exists_mem_eq_sup (C x) ⟨_, hy₀⟩ id
  have hmax : ∀ y ∈ C x, y ≤ t := by
    intro y hy
    have := Finset.le_sup (f := id) hy
    rw [hsup] at this
    exact this
  have hsup' : (fun x => (C x).sup id) x = t := hsup
  rw [hsup']
  obtain ⟨⟨ht1, htn⟩, htl, htS⟩ := (hC x t).1 ht
  -- levels of the column are in arithmetic progression
  have hdiff : ∀ y e, level m n (x, y + e) = level m n (x, y) + (m : ℤ) * e := by
    intro y e
    unfold level
    push_cast
    ring
  refine ⟨htn, ?_, fun y hy => ⟨fun hyS => ?_, fun hyt => ?_⟩⟩
  · by_contra hlt
    have hlt' : m * t < n * (x + 1) := Nat.lt_of_not_ge hlt
    have htn' : t < n := by
      have h1 : n * (x + 1) ≤ n * m := Nat.mul_le_mul_left n hx
      have h2 : m * t < m * n := by
        rw [Nat.mul_comm m n]
        omega
      exact Nat.lt_of_mul_lt_mul_left h2
    have hlev1 : level m n (x, t) < n := by
      unfold level
      have : ((m * t : ℕ) : ℤ) < ((n * (x + 1) : ℕ) : ℤ) := by exact_mod_cast hlt'
      push_cast at this
      simp only
      linarith
    have hlev2 := hdiff t 1
    have hmem : t + 1 ∈ C x := by
      rw [hC]
      refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
      exact hS.2.1 _ (by omega) (by omega)
    have := hmax _ hmem
    omega
  · refine hmax y ((hC x y).2 ⟨⟨one_le_snd_of_level_pos hy, ?_⟩, hy, hyS⟩)
    by_contra hyn
    obtain ⟨e, he⟩ : ∃ e, y = n + 1 + e := ⟨y - (n + 1), by omega⟩
    obtain ⟨d, hd⟩ : ∃ d, m = x + 1 + d := ⟨m - (x + 1), by omega⟩
    have hlev : level m n (x, y) = ((n * (d + 1) + m + m * e : ℕ) : ℤ) := by
      unfold level
      have h1 : (m : ℤ) = x + 1 + d := by exact_mod_cast hd
      rw [he]
      push_cast
      linear_combination (n : ℤ) * h1
    rw [hlev, Int.toNat_natCast] at hyS
    exact hS.mul_add_not_mem' d (hS.sub_mul_left e (by omega) hyS)
  · obtain ⟨e, he⟩ : ∃ e, t = y + e := ⟨t - y, by omega⟩
    have hlev := hdiff y e
    rw [← he] at hlev
    have h1 : (level m n (x, y)).toNat + m * e = (level m n (x, t)).toNat := by
      have : (((level m n (x, y)).toNat + m * e : ℕ) : ℤ) = ((level m n (x, t)).toNat : ℤ) := by
        push_cast
        rw [Int.toNat_of_nonneg hy.le, Int.toNat_of_nonneg htl.le]
        linarith
      exact_mod_cast this
    refine hS.sub_mul_left e (by omega) ?_
    rw [h1]
    exact htS

/-- A path of `N` unit steps with prescribed horizontal steps. -/
theorem exists_path_of_right_steps (N : ℕ) (R : Finset ℕ) (hR : ∀ i ∈ R, i < N) :
    ∃ π : List (ℕ × ℕ), (∀ s ∈ π, s = (1, 0) ∨ s = (0, 1)) ∧ π.length = N ∧
      ∀ i, π[i]? = some (1, 0) ↔ i ∈ R := by
  refine ⟨(List.range N).map fun i => if i ∈ R then (1, 0) else (0, 1), ?_, by simp, fun i => ?_⟩
  · intro s hs
    rw [List.mem_map] at hs
    obtain ⟨i, -, rfl⟩ := hs
    split_ifs <;> simp
  · rcases Nat.lt_or_ge i N with hi | hi
    · rw [List.getElem?_eq_getElem (by simpa using hi), List.getElem_map, List.getElem_range]
      split_ifs with h <;> simp [h]
    · rw [List.getElem?_eq_none (by simpa using hi)]
      constructor
      · intro h
        simp at h
      · intro h
        exact absurd (hR i h) (by omega)

/-- On a path of unit steps whose horizontal steps are the steps number `g x` for `x < m`, with
`g` increasing, the step number `g x` leaves the column `x`. -/
theorem vertex_fst_of_right_steps (hs : ∀ s ∈ π, s = (1, 0) ∨ s = (0, 1)) {g : ℕ → ℕ}
    (hg : ∀ x x', x < x' → x' < m → g x < g x')
    (hπ : ∀ i, π[i]? = some (1, 0) ↔ ∃ x < m, g x = i) {x : ℕ} (hx : x < m) :
    (vertex π (g x)).1 = x := by
  have hlen : g x < π.length := (List.getElem?_eq_some_iff.1 ((hπ (g x)).2 ⟨x, hx, rfl⟩)).1
  rw [← Path.card_right_before hs hlen.le]
  have hset : ((Finset.range (g x)).filter fun j => π[j]? = some (1, 0)) =
      (Finset.range x).image g := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hj, hjr⟩
      obtain ⟨x', hx', rfl⟩ := (hπ j).1 hjr
      refine ⟨x', ?_, rfl⟩
      by_contra hge
      rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hlt
      · rw [heq] at hj
        exact lt_irrefl _ hj
      · have := hg x x' hlt hx'
        omega
    · rintro ⟨x', hx', rfl⟩
      exact ⟨hg x' x hx' hx, (hπ _).2 ⟨x', by omega, rfl⟩⟩
  rw [hset, Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  rcases Nat.lt_trichotomy a b with h | h | h
  · have := hg a b h (by omega)
    omega
  · exact h
  · have := hg b a h (by omega)
    omega

/-- **Every Dyck set is the set of levels under a Dyck path**, for coprime positive `m` and
`n`: the path leaves the column `x` at the height of the highest point of the column whose level
belongs to the set. -/
theorem exists_levelSet_eq (hm : 0 < m) (hn : 0 < n) (hmn : Nat.Coprime m n) {S : Finset ℕ}
    (hS : IsDyckSet m n S) : ∃ π ∈ dyckPaths m n, levelSet m n π = S := by
  obtain ⟨h, hh⟩ := hS.exists_column_tops hm hn
  -- the column tops increase
  have hstep : ∀ x, x + 1 < m → h x ≤ h (x + 1) := by
    intro x hx
    obtain ⟨-, hdiag, hmemx⟩ := hh x (by omega)
    obtain ⟨-, -, hmemx'⟩ := hh (x + 1) hx
    have hne : m * h x ≠ n * (x + 1) := fun heq => by
      have := (eq_of_mul_eq_mul_succ hmn (show x < m by omega) heq).1
      omega
    have hlev : 0 < level m n (x + 1, h x) := by
      unfold level
      have : ((n * (x + 1) : ℕ) : ℤ) < ((m * h x : ℕ) : ℤ) := by
        exact_mod_cast lt_of_le_of_ne hdiag hne.symm
      push_cast at this ⊢
      linarith
    have hr := level_right m n x (h x)
    have hlev0 : 0 < level m n (x, h x) := by omega
    have hin := (hmemx (h x) hlev0).2 le_rfl
    refine (hmemx' (h x) hlev).1 (hS.2.2.2.2 _ (by omega) ?_)
    have : (level m n (x + 1, h x)).toNat + n = (level m n (x, h x)).toNat := by omega
    rw [this]
    exact hin
  have hmono : ∀ x x', x < x' → x' < m → x + h x < x' + h x' := by
    intro x x' hxx'
    induction x' with
    | zero => omega
    | succ x' ih =>
      intro hx'
      have h1 := hstep x' hx'
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.1 hxx') with heq | hlt
      · rw [heq]
        omega
      · have := ih hlt (by omega)
        omega
  obtain ⟨π, hs, hlen, hπR⟩ := exists_path_of_right_steps (m + n)
    ((Finset.range m).image fun x => x + h x) (by
      intro i hi
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hi
      have h1 := (hh x (Finset.mem_range.1 hx)).1
      have h2 := Finset.mem_range.1 hx
      omega)
  have hπ : ∀ i, π[i]? = some (1, 0) ↔ ∃ x < m, x + h x = i := by
    intro i
    rw [hπR, Finset.mem_image]
    simp only [Finset.mem_range]
  have hF1 : ∀ x < m, π[x + h x]? = some (1, 0) ∧ vertex π (x + h x) = (x, h x) := by
    intro x hx
    have h1 := (hπ (x + h x)).2 ⟨x, hx, rfl⟩
    have h2 := vertex_fst_of_right_steps hs (g := fun x => x + h x) hmono hπ hx
    have h3 := Path.vertex_fst_add_snd hs (List.getElem?_eq_some_iff.1 h1).1.le
    have h2' : (vertex π (x + h x)).1 = x := h2
    exact ⟨h1, Prod.ext h2' (by simp only; omega)⟩
  have hlast : h (m - 1) = n := by
    obtain ⟨h1, h2, -⟩ := hh (m - 1) (by omega)
    have h3 : m - 1 + 1 = m := by omega
    rw [h3, Nat.mul_comm n m] at h2
    have := Nat.le_of_mul_le_mul_left h2 hm
    omega
  have hsum : π.sum = (m, n) := by
    obtain ⟨h1, h2⟩ := hF1 (m - 1) (by omega)
    have h3 := Path.vertex_succ_of_right h1
    rw [h2, hlast] at h3
    have h4 : m - 1 + n + 1 = m + n := by omega
    have h5 : m - 1 + 1 = m := by omega
    rw [h4, h5, Path.vertex_of_length_le π (by omega)] at h3
    exact h3
  have hmem : π ∈ dyckPaths m n := by
    refine (Path.mem_dyckPaths_iff m n π).2 ⟨hs, hsum, fun i => ?_⟩
    rcases Nat.eq_zero_or_pos (vertex π i).1 with h0 | hpos
    · unfold level
      rw [h0]
      simp only [Nat.cast_zero, mul_zero, sub_zero]
      positivity
    · obtain ⟨a, ha⟩ : ∃ a, (vertex π i).1 = a + 1 := ⟨(vertex π i).1 - 1, by omega⟩
      have ham : a < m := by
        have := (Path.vertex_le_sum π i).1
        rw [hsum] at this
        simp only at this
        omega
      obtain ⟨h1, h2⟩ := hF1 a ham
      obtain ⟨-, hdiag, -⟩ := hh a ham
      have hi : a + h a < i := by
        by_contra hle
        have := (Path.vertex_mono π (Nat.le_of_not_lt hle)).1
        rw [h2] at this
        simp only at this
        omega
      have h3 := (Path.vertex_mono π (Nat.succ_le_of_lt hi)).2
      rw [Path.vertex_succ_of_right h1, h2] at h3
      simp only at h3
      unfold level
      rw [ha]
      have h4 : ((n * (a + 1) : ℕ) : ℤ) ≤ ((m * h a : ℕ) : ℤ) := by exact_mod_cast hdiag
      have h5 : (m : ℤ) * (h a : ℤ) ≤ (m : ℤ) * ((vertex π i).2 : ℤ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast h3) (by positivity)
      push_cast at h4 ⊢
      linarith
  refine ⟨π, hmem, ?_⟩
  have hunder : ∀ x < m, ∀ y, Under π x y ↔ y ≤ h x := by
    intro x hx y
    obtain ⟨h1, h2⟩ := hF1 x hx
    have := under_iff_of_right h1 y
    rw [h2] at this
    exact this
  ext j
  constructor
  · intro hj
    obtain ⟨p, h1, -, -, h4, h5, h6⟩ := mem_levelSet_iff.1 hj
    rw [← h6]
    exact ((hh p.1 h1).2.2 p.2 h4).2 ((hunder p.1 h1 p.2).1 h5)
  · intro hj
    have hj0 := hS.pos hj
    obtain ⟨x, hx, y, hy⟩ := exists_lt_dvd_add_mul hm hmn j
    have hlevel : level m n (x, y) = j := by
      unfold level
      have : ((j + n * x : ℕ) : ℤ) = ((m * y : ℕ) : ℤ) := by rw [hy]
      push_cast at this
      simp only
      linarith
    have hl : 0 < level m n (x, y) := by omega
    have hjS : (level m n (x, y)).toNat ∈ S := by
      rw [hlevel]
      simpa using hj
    have hyh := ((hh x hx).2.2 y hl).1 hjS
    have := (toNat_level_mem_levelSet_iff hmn hsum (p := (x, y)) hx hl).2 ((hunder x hx y).2 hyh)
    rw [hlevel] at this
    simpa using this

/-- **The sets of levels under the `(m, n)`-Dyck paths are the `(m, n)`-Dyck sets**, for coprime
positive `m` and `n`. -/
theorem image_levelSet_dyckPaths (hm : 0 < m) (hn : 0 < n) (hmn : Nat.Coprime m n) :
    (dyckPaths m n).image (levelSet m n) = dyckSets m n := by
  ext S
  rw [Finset.mem_image]
  constructor
  · rintro ⟨π, hπ, rfl⟩
    exact levelSet_mem_dyckSets hm hmn hπ
  · intro hS
    exact exists_levelSet_eq hm hn hmn (mem_dyckSets_iff.1 hS).2

/-- **The levels of the outer vertices** of a Dyck path, in terms of the set `S` of levels under
it, for coprime `m` and `n`: they are the `j` in `S` with neither `j + m` nor `j + n` in `S`. -/
theorem image_level_outerVertices (hn : 0 < n) (hmn : Nat.Coprime m n)
    (hπ : π ∈ dyckPaths m n) :
    (outerVertices π).image (fun v => (level m n v).toNat) =
      (levelSet m n π).filter fun j => j + m ∉ levelSet m n π ∧ j + n ∉ levelSet m n π := by
  obtain ⟨hs, hsum, hlev⟩ := (Path.mem_dyckPaths_iff m n π).1 hπ
  ext j
  rw [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hv1 := Path.outerVertex_fst_lt hπ hv
    obtain ⟨i, hi1, hi2, hiv⟩ := (Path.mem_outerVertices_iff π v).1 hv
    have hl : 0 < level m n v := by
      have h1 := hlev (i + 1 + 1)
      rw [Path.level_vertex_succ_of_right m n hi2, hiv] at h1
      omega
    have h2 := (mem_levelSet_and_add_right_not_mem_iff hmn hπ hv1 hl).2 ⟨i, hi1, hiv⟩
    have h3 := (mem_levelSet_and_add_left_not_mem_iff hmn hπ hv1 hl).2 ⟨i + 1, hi2, hiv⟩
    exact ⟨h2.1, h3.2, h2.2⟩
  · rintro ⟨hj, hjm, hjn⟩
    obtain ⟨p, h1, -, -, h4, -, h6⟩ := mem_levelSet_iff.1 hj
    rw [← h6] at hj hjm hjn
    obtain ⟨i, hi, hiv⟩ := (mem_levelSet_and_add_right_not_mem_iff hmn hπ h1 h4).1 ⟨hj, hjn⟩
    obtain ⟨i', hi', hiv'⟩ := (mem_levelSet_and_add_left_not_mem_iff hmn hπ h1 h4).1 ⟨hj, hjm⟩
    have hilen := (List.getElem?_eq_some_iff.1 hi).1
    have hi'len := (List.getElem?_eq_some_iff.1 hi').1
    have heq : i' = i + 1 := eq_of_vertex_eq hs hi'len.le (by omega) (hiv'.trans hiv.symm)
    rw [heq] at hi'
    exact ⟨p, (Path.mem_outerVertices_iff π p).2 ⟨i, hi, hi', hiv⟩, h6⟩

/-- **The crossing number of a lattice point** with respect to a Dyck path, in terms of the set
`S` of levels under the path, for coprime `m` and `n`: for a point of level `j ≥ 0` it is the
number of the `l` in `S` with `j < l < j + m` and `l + n` not in `S`, these being the levels of
the upper ends of the vertical steps that the line of level `j` crosses. -/
theorem kLine_eq_card_levelSet (hm : 0 < m) (hmn : Nat.Coprime m n) (hπ : π ∈ dyckPaths m n)
    {p : ℕ × ℕ} (hl : 0 ≤ level m n p) :
    kLine m n π p = ((Finset.Ioo (level m n p).toNat ((level m n p).toNat + m)).filter fun l =>
      l ∈ levelSet m n π ∧ l + n ∉ levelSet m n π).card := by
  obtain ⟨hs, hsum, hlev⟩ := (Path.mem_dyckPaths_iff m n π).1 hπ
  unfold kLine
  -- the upper end of a vertical step lies in the strip and has positive level
  have hup : ∀ i, π[i]? = some (0, 1) → (vertex π (i + 1)).1 < m ∧
      level m n (vertex π (i + 1)) = level m n (vertex π i) + m := by
    intro i hi
    refine ⟨?_, Path.level_vertex_succ_of_up m n hi⟩
    rw [Path.vertex_succ_of_up hi]
    exact Path.vertex_fst_lt_of_up hm hπ hi
  refine Finset.card_bij (fun i _ => (level m n (vertex π (i + 1))).toNat) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter] at hi
    obtain ⟨-, hi1, hi2, hi3⟩ := hi
    obtain ⟨hu1, hu2⟩ := hup i hi1
    have h0 := hlev i
    have h1 := (mem_levelSet_and_add_right_not_mem_iff hmn hπ hu1 (by omega)).2 ⟨i, hi1, rfl⟩
    rw [Finset.mem_filter, Finset.mem_Ioo]
    exact ⟨⟨by omega, by omega⟩, h1⟩
  · intro i hi i' hi' heq
    rw [Finset.mem_filter, Finset.mem_range] at hi hi'
    obtain ⟨hu1, hu2⟩ := hup i hi.2.1
    obtain ⟨hu1', hu2'⟩ := hup i' hi'.2.1
    have h0 := hlev i
    have h0' := hlev i'
    have h1 : level m n (vertex π (i + 1)) = level m n (vertex π (i' + 1)) := by omega
    have h2 := eq_of_vertex_eq hs (show i + 1 ≤ π.length by omega)
      (show i' + 1 ≤ π.length by omega) (Path.level_injective hmn hu1 hu1' h1)
    omega
  · intro l hl'
    rw [Finset.mem_filter, Finset.mem_Ioo] at hl'
    obtain ⟨⟨hl2, hl3⟩, hl1, hl4⟩ := hl'
    obtain ⟨q, h1, -, -, h4, -, h6⟩ := mem_levelSet_iff.1 hl1
    rw [← h6] at hl1 hl4
    obtain ⟨i, hi, hiv⟩ := (mem_levelSet_and_add_right_not_mem_iff hmn hπ h1 h4).1 ⟨hl1, hl4⟩
    have hilen := (List.getElem?_eq_some_iff.1 hi).1
    obtain ⟨-, hu2⟩ := hup i hi
    rw [hiv] at hu2
    refine ⟨i, ?_, by rw [hiv]; exact h6⟩
    rw [Finset.mem_filter, Finset.mem_range, hiv]
    exact ⟨hilen, hi, by omega, by omega⟩

end RationalDyck
