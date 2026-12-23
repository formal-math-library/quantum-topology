/-
Joint colours of two disjoint curves of a chain, carried down by the curve between them.
-/
import Canon.Lemmas.WRT.LarsenWang.IntColour
import Canon.Lemmas.WRT.LarsenWang.TorusSeed
import Mathlib.Tactic.LinearCombination

/-!
# Stepping down along a chain of three curves

Two commuting curve operators `x`, `w`, each forming a pair of curves crossing once with `y`, and
a vector `u` of the top colour of `x` and of the colour `1` of `w`.  The steps by `y` towards the
lower colours of `x` give at the level `j` vectors of the `w`-colours `1 + j - 2k`, `k ≤ j`, and
the steps back upwards stay in their span.

## Main definitions

* `WRT.LarsenWang.levelProj`, `WRT.LarsenWang.chainVector`, `WRT.LarsenWang.levelSpan`.

## Main results

* `WRT.LarsenWang.IsCommutingPair.step_back_mem`: the steps back;
* `WRT.LarsenWang.IsCommutingPair.chainVector_ne_zero`: no vector of a level is zero.
-/

noncomputable section

open Finset
open scoped InnerProductSpace

namespace WRT.LarsenWang

variable {A : ℂˣ} {m : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {x y w : Module.End ℂ V}

/-- Two commuting curves, each crossing a third one once. -/
structure IsCommutingPair (A : ℂˣ) (m : ℕ) (x y w : Module.End ℂ V) : Prop where
  /-- The first and the third cross once. -/
  first : IsTorusPair A m x y
  /-- The second and the third cross once. -/
  second : IsTorusPair A m w y
  /-- The two commute. -/
  commute : Commute x w

/-- The projection to the level `j`: the colour `m - 1 - j`. -/
def levelProj (A : ℂˣ) (m : ℕ) (x : Module.End ℂ V) (j : ℤ) : Module.End ℂ V :=
  intProj A m x ((m : ℤ) - 1 - j)

/-- The vector of the level `j` and the colour `1 + j - 2k`. -/
def chainVector (A : ℂˣ) (m : ℕ) (x y w : Module.End ℂ V) (u : V) : ℕ → ℕ → V
  | 0, k => if k = 0 then u else 0
  | j + 1, k => levelProj A m x (j + 1)
      (intProj A m w (1 + (j + 1) - 2 * k) (y (chainVector A m x y w u j (min k j))))

/-- The span of a level. -/
def levelSpan (A : ℂˣ) (m : ℕ) (x y w : Module.End ℂ V) (u : V) (j : ℕ) : Submodule ℂ V :=
  Submodule.span ℂ (Set.range fun k : Fin (j + 1) => chainVector A m x y w u j k)

/-- The ratio along the two edges of the levels, `q` the first exponent of the edge. -/
def edgeRatio (A : ℂˣ) (q : ℤ) (j : ℕ) : ℂ :=
  powerDiff A (2 * j) * powerDiff A (q + 2 * j) /
    (powerDiff A (2 * j + 2) * powerDiff A (q + 2 * j - 2))

/-- The identity which carries the ratio one level down. -/
theorem edge_identity (A : ℂˣ) (a q : ℤ) :
    powerDiff A 2 *
          (powerDiff A (a + 2) * powerValue A q + powerDiff A (q - 2) * powerValue A a) +
        powerValue A 2 * (powerDiff A (a - 2) * powerDiff A q) =
      powerValue A 2 * (powerDiff A a * powerDiff A (q + 2)) := by
  have h := A.ne_zero
  simp only [powerValue, powerDiff, zpow_add₀ h, zpow_sub₀ h]
  field_simp
  ring

/-- Exponents at distance two from one have differences adding up to a multiple of its own. -/
theorem powerDiff_add_powerDiff (A : ℂˣ) (a : ℤ) :
    powerDiff A (a + 2) + powerDiff A (a - 2) = powerValue A 2 * powerDiff A a := by
  have h := A.ne_zero
  simp only [powerValue, powerDiff, zpow_add₀ h, zpow_sub₀ h]
  field_simp
  ring

/-- Two integers of one colour give one projection. -/
theorem intProj_congr {l l' : ℤ} (h : colourIndex l = colourIndex l') :
    intProj A m x l = intProj A m x l' := by rw [intProj, intProj, h]

/-- The colours outside the range give zero. -/
theorem intProj_eq_zero {l : ℤ} (h : m ≤ colourIndex l) (v : V) : intProj A m x l v = 0 := by
  rw [intProj, colourProj, if_neg (by omega), LinearMap.zero_apply]

namespace IsCommutingPair

variable (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1))) (h : IsCommutingPair A m x y w)
include hA h

omit hA in
/-- The projections commute. -/
theorem level_colour_comm (j l : ℤ) (v : V) : levelProj A m x j (intProj A m w l v) =
    intProj A m w l (levelProj A m x j v) :=
  colourProj_comm h.commute _ _ v

/-- The image of a level lies in the two neighbouring levels. -/
theorem apply_split {j : ℤ} {v : V} (hj : colourIndex ((m : ℤ) - 1 - j) < m)
    (hv : x v = colourValue A ((m : ℤ) - 1 - j) • v) :
    y v = levelProj A m x (j + 1) (y v) + levelProj A m x (j - 1) (y v) := by
  rw [levelProj, levelProj, show (m : ℤ) - 1 - (j + 1) = (m : ℤ) - 1 - j - 1 by ring,
    show (m : ℤ) - 1 - (j - 1) = (m : ℤ) - 1 - j + 1 by ring, add_comm]
  exact h.first.left.apply_eq_add_int hA h.first.serre_left hj hv

/-- A level reaches only the neighbouring ones. -/
theorem step_eq_zero {i j : ℤ} (hne : colourIndex ((m : ℤ) - 1 - i) ≠
      colourIndex ((m : ℤ) - 1 - j + 1))
    (hne' : colourIndex ((m : ℤ) - 1 - i) ≠ colourIndex ((m : ℤ) - 1 - j - 1)) (v : V) :
    levelProj A m x i (y (levelProj A m x j v)) = 0 := by
  rcases le_or_gt m (colourIndex ((m : ℤ) - 1 - j)) with hj | hj
  · rw [levelProj, levelProj, intProj_eq_zero hj, map_zero, map_zero]
  · exact h.first.left.intProj_apply_eq_zero hA h.first.serre_left hj
      (h.first.left.apply_intProj hA _ v) hne hne'

variable {u : V} (hux : x u = colourValue A ((m : ℤ) - 1) • u)
  (huw : w u = colourValue A (1 : ℤ) • u) (hm : 3 ≤ m)

include hux in
/-- The level of a vector. -/
theorem apply_first (j k : ℕ) :
    x (chainVector A m x y w u j k) = colourValue A ((m : ℤ) - 1 - j) •
        chainVector A m x y w u j k := by
  rcases j with - | j
  · simp only [chainVector]
    split_ifs
    · rw [Nat.cast_zero, sub_zero]; exact hux
    · simp
  · simp only [chainVector, Nat.cast_succ]
    exact h.first.left.apply_intProj hA _ _

include huw in
/-- The colour of a vector. -/
theorem apply_second (j k : ℕ) :
    w (chainVector A m x y w u j k) = colourValue A (1 + (j : ℤ) - 2 * k) •
        chainVector A m x y w u j k := by
  rcases j with - | j
  · simp only [chainVector]
    split_ifs with hk
    · subst hk
      simpa using huw
    · simp
  · simp only [chainVector, Nat.cast_succ, h.level_colour_comm]
    exact h.second.left.apply_intProj hA _ _

omit hA h in
/-- The colours of a level are in range. -/
theorem colourIndex_lt {j k : ℕ} (hj : j + 2 ≤ m) (hk : k ≤ j) :
    colourIndex (1 + (j : ℤ) - 2 * k) < m := by
  unfold colourIndex; split_ifs <;> omega

omit hA h in
/-- The levels are colours in range. -/
theorem levelIndex_lt {j : ℕ} (hj : j + 1 ≤ m) : colourIndex ((m : ℤ) - 1 - j) < m := by
  unfold colourIndex; split_ifs <;> omega

omit hA h in
/-- A member of a level. -/
theorem chainVector_mem (j : ℕ) {k : ℕ} (hk : k ≤ j) : chainVector A m x y w u j k ∈
    levelSpan A m x y w u j :=
  Submodule.subset_span ⟨⟨k, by omega⟩, rfl⟩

include huw in
/-- A projection on a member. -/
theorem intProj_chainVector {j k : ℕ} (hj : j + 2 ≤ m) (hk : k ≤ j) (t : ℤ) :
    intProj A m w t (chainVector A m x y w u j k) = if colourIndex t =
        colourIndex (1 + (j : ℤ) - 2 * k) then (chainVector A m x y w u) j k else 0 :=
  h.second.left.intProj_of_eigen hA (colourIndex_lt hj hk).le (apply_second hA h huw j k) t

include huw in
/-- The levels are stable under the projections to the colours. -/
theorem intProj_mem {j : ℕ} (hj : j + 2 ≤ m) (t : ℤ) {v : V} (hv : v ∈ levelSpan A m x y w u j) :
    intProj A m w t v ∈ levelSpan A m x y w u j := by
  refine (Submodule.span_le.2 ?_ :
      levelSpan A m x y w u j ≤ (levelSpan A m x y w u j).comap (intProj A m w t)) hv
  rintro _ ⟨k, rfl⟩
  show intProj A m w t (chainVector A m x y w u j k) ∈ levelSpan A m x y w u j
  rw [intProj_chainVector hA h huw hj (Nat.le_of_lt_succ k.2)]
  split_ifs
  · exact chainVector_mem j (Nat.le_of_lt_succ k.2)
  · exact Submodule.zero_mem _

include huw in
/-- A colour of a level is a line. -/
theorem exists_eq_smul {j k : ℕ} (hj : j + 2 ≤ m) {v : V} (hv : v ∈ levelSpan A m x y w u j) :
    ∃ a : ℂ, intProj A m w (1 + (j : ℤ) - 2 * k) v = a • chainVector A m x y w u j k := by
  have : intProj A m w (1 + (j : ℤ) - 2 * k) v ∈
      Submodule.span ℂ {chainVector A m x y w u j k} := by
    refine (Submodule.span_le.2 ?_ :
      levelSpan A m x y w u j ≤ (Submodule.span ℂ {chainVector A m x y w u j k}).comap
          (intProj A m w (1 + (j : ℤ) - 2 * k))) hv
    rintro _ ⟨i, rfl⟩
    show intProj A m w _ (chainVector A m x y w u j i) ∈
        Submodule.span ℂ {chainVector A m x y w u j k}
    rw [intProj_chainVector hA h huw hj (Nat.le_of_lt_succ i.2)]
    split_ifs with hi
    · rw [colourIndex_eq_iff] at hi
      rw [show (i : ℕ) = k by omega]
      exact Submodule.mem_span_singleton_self _
    · exact Submodule.zero_mem _
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 this
  exact ⟨a, ha.symm⟩

include huw in
/-- A colour absent from a level. -/
theorem intProj_eq_zero_of_absent {j : ℕ} (hj : j + 2 ≤ m) {t : ℤ}
    (ht : ∀ k ≤ j, colourIndex t ≠ colourIndex (1 + (j : ℤ) - 2 * k)) {v : V}
        (hv : v ∈ levelSpan A m x y w u j) :
    intProj A m w t v = 0 := by
  refine (Submodule.span_le.2 ?_ : levelSpan A m x y w u j ≤ (Submodule.comap (intProj A m w t) ⊥))
      hv
  rintro _ ⟨i, rfl⟩
  show intProj A m w t (chainVector A m x y w u j i) ∈ (⊥ : Submodule ℂ V)
  rw [Submodule.mem_bot, intProj_chainVector hA h huw hj (Nat.le_of_lt_succ i.2),
    if_neg (ht i (Nat.le_of_lt_succ i.2))]

include hux huw in
/-- The step down to the colour below is a non-zero multiple of the next member. -/
theorem step_down_below (j : ℕ) (hj : j + 3 ≤ m) : ∀ k ≤ j, ∃ a : ℂ, a ≠ 0 ∧
    intProj A m w (1 + (j : ℤ) - 2 * k - 1)
        (levelProj A m x ((j : ℤ) + 1) (y (chainVector A m x y w u j k))) = a •
            chainVector A m x y w u (j + 1) (k + 1) := by
  induction j with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by omega
    refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul, ← h.level_colour_comm]
    simp [chainVector]
  | succ j ih =>
    intro k hk
    rcases eq_or_lt_of_le hk with rfl | hlt
    · refine ⟨1, one_ne_zero, ?_⟩
      rw [one_smul, ← h.level_colour_comm]
      simp only [chainVector, Nat.cast_succ, min_eq_right (Nat.le_succ (j + 1))]
      congr 3
      ring
    have hkj : k ≤ j := by omega
    obtain ⟨a, ha0, ha⟩ := ih (by omega) k hkj
    set l : ℤ := 1 + (j : ℤ) - 2 * k with hl
    have hlt' : colourIndex l < m := colourIndex_lt (show j + 2 ≤ m by omega) hkj
    have hw' : w (chainVector A m x y w u j k) = colourValue A l •
        chainVector A m x y w u j k := apply_second hA h huw j k
    have hx' := apply_first hA h hux j k
    have hrel := congrArg (levelProj A m x ((j : ℤ) + 2))
        (h.second.left.int_path hA h.second.serre_left hlt'
      hw' h.second.serre_right l)
    rw [map_add, map_smul, map_smul, map_smul, h.level_colour_comm, h.level_colour_comm,
      h.level_colour_comm] at hrel
    have hsp := h.apply_split hA (levelIndex_lt (m := m) (show j + 1 ≤ m by omega)) hx'
    have hmid : ∀ t : ℤ,
        levelProj A m x ((j : ℤ) + 2) (y (intProj A m w t (y (chainVector A m x y w u j k)))) =
        levelProj A m x ((j : ℤ) + 2)
            (y (intProj A m w t (levelProj A m x ((j : ℤ) + 1) (y (chainVector A m x y w u j k)))))
                := fun t => by
      conv_lhs => rw [hsp]
      rw [map_add (intProj A m w t), map_add y, map_add, ← h.level_colour_comm ((j : ℤ) - 1),
        h.step_eq_zero hA (i := (j : ℤ) + 2) (j := (j : ℤ) - 1)
          (by unfold colourIndex; split_ifs <;> omega)
          (by unfold colourIndex; split_ifs <;> omega), add_zero]
    rw [hmid, hmid, show levelProj A m x ((j : ℤ) + 2) (chainVector A m x y w u j k) = 0 from
      (h.first.left.intProj_of_eigen hA (levelIndex_lt (by omega)).le hx' _).trans
        (if_neg (by rw [colourIndex_eq_iff]; omega)), map_zero, smul_zero] at hrel
    have hk1 :
        intProj A m w (l + 1) (levelProj A m x ((j : ℤ) + 1) (y (chainVector A m x y w u j k))) =
            chainVector A m x y w u (j + 1) k := by
      rw [← h.level_colour_comm]
      simp only [chainVector, min_eq_left hkj]
      rw [show 1 + ((j : ℤ) + 1) - 2 * (k : ℤ) = l + 1 by rw [hl]; ring]
    have hk2 :
        intProj A m w l (levelProj A m x ((j : ℤ) + 2)
            (y (chainVector A m x y w u (j + 1) (k + 1)))) =
                chainVector A m x y w u (j + 2) (k + 1) := by
      rw [← h.level_colour_comm]
      simp only [chainVector, min_eq_left (show k + 1 ≤ j + 1 by omega)]
      rw [show ((j + 1 : ℕ) : ℤ) + 1 = (j : ℤ) + 2 by push_cast; ring,
        show 1 + ((j : ℤ) + 2) - 2 * ((k + 1 : ℕ) : ℤ) = l by rw [hl]; push_cast; ring]
    rw [hk1, ha, map_smul, map_smul, map_smul, hk2, ← two_mul, weight_up, weight_down,
      smul_smul] at hrel
    have hd := powerDiff_ne_zero_of_bound hA (n := (2 : ℤ)) (by norm_num) (by omega) (by omega)
    have hc := powerDiff_ne_zero_of_bound hA (n := 2 * l + 3) (by omega) (by omega) (by omega)
    have hc' := powerDiff_ne_zero_of_bound hA (n := 2 * l - 1) (by omega) (by omega) (by omega)
    refine ⟨powerDiff A (2 * l - 1) * a / powerDiff A (2 * l + 3),
      div_ne_zero (mul_ne_zero hc' ha0) hc, ?_⟩
    rw [show (1 : ℤ) + ((j + 1 : ℕ) : ℤ) - 2 * k - 1 = l by push_cast; rw [hl]; ring,
      show ((j + 1 : ℕ) : ℤ) + 1 = (j : ℤ) + 2 by push_cast; ring]
    rw [neg_smul, neg_add_eq_zero] at hrel
    refine smul_right_injective V (mul_ne_zero hd hc) ?_
    show (powerDiff A 2 * powerDiff A (2 * l + 3)) • _ =
      (powerDiff A 2 * powerDiff A (2 * l + 3)) • _
    rw [hrel, smul_smul]
    congr 1
    field_simp

include hux huw in
/-- The steps down stay in the levels. -/
theorem step_down_mem {j : ℕ} (hj : j + 3 ≤ m) {v : V} (hv : v ∈ levelSpan A m x y w u j) :
    levelProj A m x ((j : ℤ) + 1) (y v) ∈ levelSpan A m x y w u (j + 1) := by
  refine (Submodule.span_le.2 ?_ :
      levelSpan A m x y w u j ≤ (levelSpan A m x y w u (j + 1)).comap
          ((levelProj A m x ((j : ℤ) + 1)).comp y)) hv
  rintro _ ⟨i, rfl⟩
  show levelProj A m x ((j : ℤ) + 1) (y (chainVector A m x y w u j i)) ∈
      levelSpan A m x y w u (j + 1)
  obtain ⟨a, -, ha⟩ := step_down_below hA h hux huw j hj i (Nat.le_of_lt_succ i.2)
  rw [h.second.left.apply_eq_add_int hA h.second.serre_left
    (colourIndex_lt (by omega) (Nat.le_of_lt_succ i.2)) (apply_second hA h huw j i), map_add]
  refine add_mem ?_ ?_
  · have h1 := chainVector_mem (A := A) (m := m) (x := x) (y := y) (w := w) (u := u) (j + 1)
      (k := i) (by have := i.2; omega)
    simp only [chainVector, min_eq_left (Nat.le_of_lt_succ i.2)] at h1
    convert h1 using 4
    ring
  · rw [h.level_colour_comm, ha]
    exact Submodule.smul_mem _ _ (chainVector_mem (j + 1) (by have := i.2; omega))

include hux huw in
/-- The two steps back from a member, in one colour, add up to one in the level. -/
theorem step_back_sum_mem {j k : ℕ} (hj : j + 3 ≤ m) (hk : k ≤ j)
    (hup : ∀ v ∈ levelSpan A m x y w u j,
        levelProj A m x j (y (levelProj A m x ((j : ℤ) - 1) (y v))) ∈ levelSpan A m x y w u j)
            (t : ℤ) :
    intProj A m w t (levelProj A m x j (y
        (levelProj A m x ((j : ℤ) + 1) (y (chainVector A m x y w u j k))))) ∈
            levelSpan A m x y w u j := by
  have hx' := apply_first hA h hux j k
  have hvm := chainVector_mem (A := A) (m := m) (x := x) (y := y) (w := w) (u := u) j hk
  have hrel := congrArg (intProj A m w t) (h.first.left.int_path hA h.first.serre_left
    (levelIndex_lt (m := m) (show j + 1 ≤ m by omega)) hx' h.first.serre_right
    ((m : ℤ) - 1 - j))
  rw [map_add, map_smul, map_smul, map_smul, ← two_mul, weight_up, weight_down,
    show (m : ℤ) - 1 - j + 1 = (m : ℤ) - 1 - ((j : ℤ) - 1) by ring,
    show (m : ℤ) - 1 - j - 1 = (m : ℤ) - 1 - ((j : ℤ) + 1) by ring,
    h.first.left.intProj_self hA (levelIndex_lt (by omega)).le hx'] at hrel
  refine (Submodule.smul_mem_iff _ (mul_ne_zero
    (powerDiff_ne_zero_of_bound hA (n := (2 : ℤ)) (by norm_num) (by omega) (by omega))
    (powerDiff_ne_zero_of_bound hA (n := 2 * ((m : ℤ) - 1 - j) - 1) (by omega) (by omega)
      (by omega)))).1 ?_
  simp only [levelProj]
  rw [eq_sub_of_add_eq' hrel]
  exact sub_mem (Submodule.smul_mem _ _ (intProj_mem hA h huw (by omega) t hvm))
    (Submodule.smul_mem _ _ (intProj_mem hA h huw (by omega) t (hup _ hvm)))

include hux huw in
/-- The two steps back from a member, weighted for one colour, add up to one in the level. -/
theorem step_back_weight_mem {j k : ℕ} (hj : j + 3 ≤ m) (hk : k ≤ j)
    (hup : ∀ a : ℤ,
        levelProj A m x j (y
            (intProj A m w a (levelProj A m x ((j : ℤ) - 1) (y (chainVector A m x y w u j k))))) ∈
                levelSpan A m x y w u j) (t : ℤ) {l : ℤ}
    (hl : l = 1 + (j : ℤ) - 2 * k) :
    (colourValue A t + colourValue A l - powerValue A 2 * colourValue A (l + 1)) •
          intProj A m w t (levelProj A m x j (y
              (intProj A m w (l + 1)
                  (levelProj A m x ((j : ℤ) + 1) (y (chainVector A m x y w u j k)))))) +
        (colourValue A t + colourValue A l - powerValue A 2 * colourValue A (l - 1)) •
          intProj A m w t (levelProj A m x j (y
              (intProj A m w (l - 1)
                  (levelProj A m x ((j : ℤ) + 1) (y (chainVector A m x y w u j k)))))) ∈
                      levelSpan A m x y w u j := by
  subst hl
  have hx' := apply_first hA h hux j k
  have hrel := congrArg (levelProj A m x j) (h.second.left.int_path hA h.second.serre_left
    (colourIndex_lt (show j + 2 ≤ m by omega) hk) (apply_second hA h huw j k)
    h.second.serre_right t)
  rw [map_add, map_smul, map_smul, map_smul, h.level_colour_comm, h.level_colour_comm,
    h.level_colour_comm] at hrel
  have hmid : ∀ a : ℤ,
      intProj A m w t (levelProj A m x j (y (intProj A m w a (y (chainVector A m x y w u j k))))) =
      intProj A m w t (levelProj A m x j (y
          (intProj A m w a (levelProj A m x ((j : ℤ) + 1) (y (chainVector A m x y w u j k)))))) +
        intProj A m w t (levelProj A m x j (y
            (intProj A m w a (levelProj A m x ((j : ℤ) - 1) (y (chainVector A m x y w u j k))))))
                := fun a => by
    conv_lhs => rw [h.apply_split hA (levelIndex_lt (m := m) (by omega)) hx']
    simp only [map_add]
  rw [hmid, hmid, smul_add, smul_add, add_add_add_comm] at hrel
  rw [eq_sub_of_add_eq hrel, show levelProj A m x (j : ℤ) (chainVector A m x y w u j k) =
      chainVector A m x y w u j k from
    h.first.left.intProj_self hA (levelIndex_lt (by omega)).le hx']
  exact sub_mem (Submodule.smul_mem _ _ (intProj_mem hA h huw (by omega) t (chainVector_mem j hk)))
    (add_mem (Submodule.smul_mem _ _ (intProj_mem hA h huw (by omega) t (hup _)))
      (Submodule.smul_mem _ _ (intProj_mem hA h huw (by omega) t (hup _))))

include hux huw in
/-- A step back through one colour stays in the level, if the steps up and down again do. -/
theorem step_back_colour_mem {j k : ℕ} (hj : j + 3 ≤ m) (hk : k ≤ j)
    (hup : ∀ v ∈ levelSpan A m x y w u j,
        levelProj A m x j (y (levelProj A m x ((j : ℤ) - 1) (y v))) ∈ levelSpan A m x y w u j)
    (hup' : ∀ a : ℤ,
        levelProj A m x j (y
            (intProj A m w a (levelProj A m x ((j : ℤ) - 1) (y (chainVector A m x y w u j k))))) ∈
                levelSpan A m x y w u j) (t : ℤ) {l : ℤ}
    (hl : l = 1 + (j : ℤ) - 2 * k) :
    intProj A m w t (levelProj A m x j (y
        (intProj A m w (l + 1) (levelProj A m x ((j : ℤ) + 1) (y (chainVector A m x y w u j k))))))
            ∈ levelSpan A m x y w u j ∧
      intProj A m w t (levelProj A m x j (y
          (intProj A m w (l - 1)
              (levelProj A m x ((j : ℤ) + 1) (y (chainVector A m x y w u j k)))))) ∈
                  levelSpan A m x y w u j := by
  have hsum :
      intProj A m w t (levelProj A m x j (y
          (intProj A m w (l + 1)
              (levelProj A m x ((j : ℤ) + 1) (y (chainVector A m x y w u j k)))))) +
      intProj A m w t (levelProj A m x j (y
          (intProj A m w (l - 1)
              (levelProj A m x ((j : ℤ) + 1) (y (chainVector A m x y w u j k)))))) ∈
                  levelSpan A m x y w u j := by
    rw [← map_add (intProj A m w t), ← map_add (levelProj A m x j), ← map_add y,
      ← h.level_colour_comm ((j : ℤ) + 1) (l + 1), ← h.level_colour_comm ((j : ℤ) + 1) (l - 1),
      ← map_add (levelProj A m x ((j : ℤ) + 1)), hl,
          ← h.second.left.apply_eq_add_int hA h.second.serre_left
        (colourIndex_lt (show j + 2 ≤ m by omega) hk) (apply_second hA h huw j k)]
    exact step_back_sum_mem hA h hux huw hj hk hup t
  have hw2 := step_back_weight_mem hA h hux huw hj hk hup' t hl
  set cp := colourValue A t + colourValue A l - powerValue A 2 * colourValue A (l + 1)
  set cm := colourValue A t + colourValue A l - powerValue A 2 * colourValue A (l - 1)
  have hdet : cp - cm ≠ 0 := by
    have : cp - cm = -(powerValue A 2 * (powerDiff A (2 * l + 1) * powerDiff A 2)) := by
      rw [← neighbour_sub]; ring
    rw [this]
    exact neg_ne_zero.2 (mul_ne_zero (powerValue_two_ne_zero hA (by omega)) (mul_ne_zero
      (powerDiff_ne_zero_of_bound hA (by omega) (by omega) (by omega))
      (powerDiff_ne_zero_of_bound hA (by omega) (by omega) (by omega))))
  have hplus :
      intProj A m w t (levelProj A m x j (y
          (intProj A m w (l + 1)
              (levelProj A m x ((j : ℤ) + 1) (y (chainVector A m x y w u j k)))))) ∈
                  levelSpan A m x y w u j :=
    (Submodule.smul_mem_iff _ hdet).1 (by
      convert sub_mem hw2 ((levelSpan A m x y w u j).smul_mem cm hsum) using 1
      rw [sub_smul, smul_add]
      abel)
  exact ⟨hplus, by simpa using sub_mem hsum hplus⟩

include hux huw in
/-- A step back from a member of the next level stays in the level. -/
theorem step_back_generator {j : ℕ} (hj : j + 3 ≤ m)
    (hup : ∀ v ∈ levelSpan A m x y w u j,
        levelProj A m x j (y (levelProj A m x ((j : ℤ) - 1) (y v))) ∈ levelSpan A m x y w u j)
    (hup' : ∀ k ≤ j, ∀ a : ℤ,
        levelProj A m x j (y
            (intProj A m w a (levelProj A m x ((j : ℤ) - 1) (y (chainVector A m x y w u j k))))) ∈
                levelSpan A m x y w u j)
    {i : ℕ} (hi : i ≤ j + 1) : levelProj A m x j (y (chainVector A m x y w u (j + 1) i)) ∈
        levelSpan A m x y w u j := by
  have hk : min i j ≤ j := min_le_right _ _
  have he : chainVector A m x y w u (j + 1) i =
      intProj A m w (1 + ((j : ℤ) + 1) - 2 * i)
          (levelProj A m x ((j : ℤ) + 1) (y (chainVector A m x y w u j (min i j)))) := by
    rw [← h.level_colour_comm]
    simp [chainVector]
  have ha : 1 + ((j : ℤ) + 1) - 2 * i = 1 + (j : ℤ) - 2 * (min i j : ℕ) + 1 ∨
      1 + ((j : ℤ) + 1) - 2 * i = 1 + (j : ℤ) - 2 * (min i j : ℕ) - 1 := by
    rcases le_or_gt i j with hij | hij
    · left; rw [min_eq_left hij]; ring
    · right; rw [min_eq_right hij.le]; omega
  have hall : ∀ t, intProj A m w t (levelProj A m x j (y (chainVector A m x y w u (j + 1) i))) ∈
      levelSpan A m x y w u j := fun t => by
    have hR := step_back_colour_mem hA h hux huw hj hk hup (hup' _ hk) t rfl
    rw [he]
    rcases ha with ha | ha <;> rw [ha]
    · exact hR.1
    · exact hR.2
  rw [h.second.left.apply_eq_add_int hA h.second.serre_left
    (colourIndex_lt (by omega) hi) (apply_second hA h huw (j + 1) i),
    map_add, h.level_colour_comm, h.level_colour_comm]
  exact add_mem (hall _) (hall _)

include hux huw in
/-- A step back from the next level stays in the level. -/
theorem step_back_span {j : ℕ} (hj : j + 3 ≤ m)
    (hup : ∀ v ∈ levelSpan A m x y w u j,
        levelProj A m x j (y (levelProj A m x ((j : ℤ) - 1) (y v))) ∈ levelSpan A m x y w u j)
    (hup' : ∀ k ≤ j, ∀ a : ℤ,
        levelProj A m x j (y
            (intProj A m w a (levelProj A m x ((j : ℤ) - 1) (y (chainVector A m x y w u j k))))) ∈
                levelSpan A m x y w u j)
    {v : V} (hv : v ∈ levelSpan A m x y w u (j + 1)) : levelProj A m x j (y v) ∈
        levelSpan A m x y w u j := by
  induction hv using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    exact step_back_generator hA h hux huw hj hup hup' (Nat.le_of_lt_succ i.2)
  | zero =>
    rw [map_zero, map_zero]
    exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    rw [map_add, map_add]
    exact add_mem ha hb
  | smul c z _ hz =>
    rw [map_smul, map_smul]
    exact Submodule.smul_mem _ c hz

include hux huw in
/-- **The steps back stay in the levels.** -/
theorem step_back_mem (j : ℕ) (hj : j + 3 ≤ m) :
    ∀ v ∈ levelSpan A m x y w u (j + 1), levelProj A m x j (y v) ∈ levelSpan A m x y w u j := by
  induction j with
  | zero =>
    intro v hv
    have h0 : ∀ v : V, levelProj A m x (((0 : ℕ) : ℤ) - 1) v = 0 := fun v =>
      intProj_eq_zero (by unfold colourIndex; split_ifs <;> omega) v
    refine step_back_span hA h hux huw hj (fun v _ => ?_) (fun k _ a => ?_) hv
    · rw [h0, map_zero, map_zero]
      exact Submodule.zero_mem _
    · rw [h0, map_zero, map_zero, map_zero]
      exact Submodule.zero_mem _
  | succ j ih =>
    intro v hv
    have e : ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) := by push_cast; ring
    have hd : ∀ z ∈ levelSpan A m x y w u j, levelProj A m x ((j + 1 : ℕ) : ℤ) (y z) ∈
        levelSpan A m x y w u (j + 1) := fun z hz => by
      rw [Nat.cast_succ]
      exact step_down_mem hA h hux huw (j := j) (by omega) hz
    exact step_back_span hA h hux huw hj
      (fun z hz => by rw [e]; exact hd _ (ih (by omega) z hz))
      (fun k hk a => by
        rw [e]
        exact hd _ (intProj_mem hA h huw (by omega) a (ih (by omega) _ (chainVector_mem _ hk))))
      hv

end IsCommutingPair

end WRT.LarsenWang

end
