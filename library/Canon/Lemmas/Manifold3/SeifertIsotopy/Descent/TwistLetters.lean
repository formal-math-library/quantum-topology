/-
The letters of passages under the twist of a part of multiplicity two.
-/
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Letters under the twist

After the twist of a part `q` of multiplicity two the two tori of the parts see four loops as
`w K`, `K⁻¹ w⁻¹ e`, `e⁻¹ rho` and `w`, with `K`, `e` in the factor `Q` of `q` and `w`, `rho` in the
factor `R` of the other part. Measured from suitable potentials at the points of the edges, a
passage in one cell of the strip of `q`, cut by two halves from a spot to the levels `d - 1`, `d`,
is then one letter of `Q`, the two halves together are trivial, and a passage of the other strip
is one letter of `R`, but for a factor `e` at a spot on its left. So a cyclic word of pieces in
the parts in turn, one of them such a pair, is conjugate to one with two letters fewer.

## Main definitions

* `Manifold3.SeifertIsotopy.TwistTable`, `Manifold3.SeifertIsotopy.EdgePoint`

## Main results

* `Manifold3.SeifertIsotopy.TwistTable.qStep_mem`: a passage in a cell.
* `Manifold3.SeifertIsotopy.TwistTable.qStep_pair`: the pair.
* `Manifold3.SeifertIsotopy.TwistTable.rStep_mem`, `Manifold3.SeifertIsotopy.TwistTable.rStep_spot`
* `Manifold3.SeifertIsotopy.exists_short_of_pieces`

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- A point of an edge of a blown-up strip: a point of a side (`spot = false`) or of a slit, the
height of the slit or gap, and whether it lies above the threshold there. -/
structure EdgePoint where
  /-- The right edge. -/
  right : Bool
  /-- A point of a slit. -/
  spot : Bool
  /-- The index of the slit, or of the gap above it. -/
  floor : ℤ
  /-- Above the threshold. -/
  upper : Bool

/-- The cells of a strip cut by the two halves at the shift `d`: the lower and the upper ones. -/
def EdgePoint.InCell (d : ℤ) (high : Bool) (m : ℤ) (p : EdgePoint) : Prop :=
  if high then
    p = ⟨false, false, m, true⟩ ∨ p = ⟨false, true, m + 1, false⟩ ∨
      p = ⟨true, false, m + d, false⟩ ∨ p = ⟨true, true, m + d, true⟩
  else
    p = ⟨false, false, m, false⟩ ∨ p = ⟨false, true, m, true⟩ ∨
      p = ⟨true, false, m + d - 1, true⟩ ∨ p = ⟨true, true, m + d, false⟩

variable {H : Type*} [Group H] {Q R : Subgroup H}

/-- The values of the four loops under the twist. -/
structure TwistTable (Q R : Subgroup H) where
  /-- The value of a turn in the other part. -/
  w : H
  /-- The value of a crossing at the level. -/
  K : H
  /-- The value of a passage through the bottom circle. -/
  e : H
  /-- The value of a crossing of the other strip. -/
  rho : H
  w_mem : w ∈ R
  rho_mem : rho ∈ R
  K_mem : K ∈ Q
  e_mem : e ∈ Q

namespace TwistTable

variable (T : TwistTable Q R) (d : ℤ)

/-- The crossing at the level `d`. -/
def C : H :=
  T.w * T.K

/-- The turn on the left of the strip of `q`: the crossing at `d` and back at `d - 1`. -/
def turn : H :=
  T.C * (T.K⁻¹ * T.w⁻¹ * T.e)⁻¹

/-- The gauge of a point of an edge of the strip of `q`. -/
def qGauge (p : EdgePoint) : H :=
  if p.spot then (if p.upper then 1 else T.K⁻¹ * T.w⁻¹)
  else (if p.right then T.e⁻¹ else 1) * (if p.upper then T.w else 1)

/-- The potential of a point of an edge of the strip of `q`. -/
def qPot (p : EdgePoint) : H :=
  (if p.right then T.turn ^ (p.floor - d) * T.C else T.turn ^ p.floor) * T.qGauge p

/-- The gauge of a point of an edge of the other strip. -/
def rGauge (p : EdgePoint) : H :=
  if p.spot then 1 else (if p.right then 1 else T.e⁻¹) * (if p.upper then T.w else 1)

/-- The potential of a point of an edge of the other strip, whose right edge is the left one of
the strip of `q`. -/
def rPot (p : EdgePoint) : H :=
  (if p.right then T.e⁻¹ * T.rho * T.w ^ p.floor else T.e⁻¹ * T.w ^ p.floor * T.e) * T.rGauge p

/-- The value of a passage in the strip of `q`. -/
def qStep (p p' : EdgePoint) : H :=
  (T.qPot d p)⁻¹ * T.qPot d p'

/-- The value of a passage in the other strip. -/
def rStep (p p' : EdgePoint) : H :=
  (T.rPot p)⁻¹ * T.rPot p'

theorem turn_eq : T.turn = T.w * (T.K * T.e⁻¹) * T.w * T.K := by
  rw [turn, C]
  group

theorem exists_qPot_of_inCell {high : Bool} {m : ℤ} {p : EdgePoint} (h : p.InCell d high m) :
    ∃ x ∈ Q, T.qPot d p = T.turn ^ m * (if high then T.w else 1) * x := by
  have hlow : T.turn⁻¹ * T.C * T.e⁻¹ * T.w = T.K⁻¹ := by
    rw [turn_eq, C]
    group
  cases high <;> simp only [EdgePoint.InCell, if_true, Bool.false_eq_true, if_false] at h ⊢ <;>
    rcases h with rfl | rfl | rfl | rfl <;>
    simp only [qPot, qGauge, if_true, Bool.false_eq_true, if_false]
  · exact ⟨1, one_mem _, by group⟩
  · exact ⟨1, one_mem _, by group⟩
  · refine ⟨T.K⁻¹, inv_mem T.K_mem, ?_⟩
    rw [show m + d - 1 - d = m + -1 by ring, zpow_add, zpow_neg_one, ← hlow]
    group
  · refine ⟨1, one_mem _, ?_⟩
    rw [show m + d - d = m by ring, C]
    group
  · exact ⟨1, one_mem _, by group⟩
  · refine ⟨T.K * T.e⁻¹, mul_mem T.K_mem (inv_mem T.e_mem), ?_⟩
    rw [zpow_add_one, turn_eq]
    group
  · refine ⟨T.K * T.e⁻¹, mul_mem T.K_mem (inv_mem T.e_mem), ?_⟩
    rw [show m + d - d = m by ring, C]
    group
  · refine ⟨T.K, T.K_mem, ?_⟩
    rw [show m + d - d = m by ring, C]
    group

/-- **A passage in a cell is a letter of `Q`.** -/
theorem qStep_mem {high : Bool} {m : ℤ} {p p' : EdgePoint} (h : p.InCell d high m)
    (h' : p'.InCell d high m) : T.qStep d p p' ∈ Q := by
  obtain ⟨x, hx, hp⟩ := T.exists_qPot_of_inCell d h
  obtain ⟨x', hx', hp'⟩ := T.exists_qPot_of_inCell d h'
  rw [qStep, hp, hp', show (T.turn ^ m * (if high then T.w else 1) * x)⁻¹ *
    (T.turn ^ m * (if high then T.w else 1) * x') = x⁻¹ * x' by group]
  exact mul_mem (inv_mem hx) hx'

/-- **The pair is trivial**: from the left gap through the slit of the level to the right gap. -/
theorem qStep_pair : T.qStep d ⟨false, false, 0, false⟩ ⟨true, true, d, true⟩ *
    T.qStep d ⟨false, true, 0, true⟩ ⟨true, false, d - 1, false⟩ = 1 := by
  simp only [qStep, qPot, qGauge, if_true, Bool.false_eq_true, if_false, sub_self, zpow_zero]
  rw [show d - 1 - d = -1 by ring, zpow_neg_one, turn_eq, C]
  group

theorem exists_rPot {p : EdgePoint} (h : p.spot = false ∨ p.right = true) :
    ∃ x ∈ R, T.rPot p = T.e⁻¹ * x := by
  obtain ⟨right, spot, n, upper⟩ := p
  refine ⟨(if right then T.rho else 1) * T.w ^ n *
    (if spot then 1 else if upper then T.w else 1), ?_, ?_⟩
  · refine mul_mem (mul_mem ?_ (zpow_mem T.w_mem n)) ?_ <;>
      split_ifs <;> first | exact one_mem _ | exact T.rho_mem | exact T.w_mem
  · cases right <;> cases spot <;> cases upper <;> simp at h <;> simp [rPot, rGauge] <;> group

/-- **A passage of the other strip** off its left slits is a letter of `R`. -/
theorem rStep_mem {p p' : EdgePoint} (h : p.spot = false ∨ p.right = true)
    (h' : p'.spot = false ∨ p'.right = true) : T.rStep p p' ∈ R := by
  obtain ⟨x, hx, hp⟩ := T.exists_rPot h
  obtain ⟨x', hx', hp'⟩ := T.exists_rPot h'
  rw [rStep, hp, hp', show (T.e⁻¹ * x)⁻¹ * (T.e⁻¹ * x') = x⁻¹ * x' by group]
  exact mul_mem (inv_mem hx) hx'

/-- At a slit on the left a passage is a letter of `R` and `e`. -/
theorem rStep_spot {p : EdgePoint} (h : p.spot = false ∨ p.right = true) (n : ℤ) (b : Bool) :
    ∃ x ∈ R, T.rStep p ⟨false, true, n, b⟩ = x * T.e ∧
      T.rStep ⟨false, true, n, b⟩ p = T.e⁻¹ * x⁻¹ := by
  obtain ⟨x, hx, hp⟩ := T.exists_rPot h
  refine ⟨x⁻¹ * T.w ^ n, mul_mem (inv_mem hx) (zpow_mem T.w_mem n), ?_⟩
  rw [rStep, rStep, hp]
  simp only [rPot, rGauge, if_true, Bool.false_eq_true, if_false]
  constructor <;> group

/-- A turn from a slit to the side beside it that does not pass the threshold. -/
theorem rStep_turn {n f : ℤ} {b u right : Bool} (h : f + (if u then 1 else 0) = n) :
    T.rStep ⟨right, true, n, b⟩ ⟨right, false, f, u⟩ = if right then 1 else T.e⁻¹ := by
  subst h
  cases right <;> cases u <;> simp [rStep, rPot, rGauge, zpow_add_one] <;> group

end TwistTable

/-- **Merging the pieces.** A cyclic word of pieces in the two factors in turn, the first one
trivial and those beside it clean on that side, is conjugate to a short product of letters. -/
theorem exists_short_of_pieces (m : ℕ) (p : ℕ → H) (h0 : p 0 = 1)
    (heven : ∀ j, p (2 * j) ∈ Q) (a r b : ℕ → H)
    (ha : ∀ j, a j ∈ Q) (hr : ∀ j, r j ∈ R) (hb : ∀ j, b j ∈ Q)
    (hodd : ∀ j, j < m + 1 → p (2 * j + 1) = a j * r j * b j) (ha0 : a 0 = 1) (hbm : b m = 1) :
    ∃ L : List H, L.length ≤ max (2 * m) 1 ∧ (∀ x ∈ L, x ∈ Q ∨ x ∈ R) ∧
      IsConj ((List.range (2 * (m + 1))).map p).prod L.prod := by
  -- the prefix with its last half step cut off
  have hpre : ∀ j ≤ m, ((List.range (2 * j + 2)).map p).prod =
      r 0 * ((List.range j).map fun l =>
        (b l * p (2 * (l + 1)) * a (l + 1)) * r (l + 1)).prod * b j := by
    intro j hj
    induction j with
    | zero => simp [List.range_succ, h0, hodd 0 (by omega), ha0]
    | succ j ih =>
      rw [show 2 * (j + 1) + 2 = 2 * j + 2 + 1 + 1 by ring, List.range_succ, List.map_append,
        List.prod_append, List.range_succ, List.map_append, List.prod_append, ih (by omega),
        List.range_succ (n := j), List.map_append, List.prod_append]
      simp only [List.map_cons, List.map_nil, List.prod_singleton]
      rw [show 2 * j + 2 + 1 = 2 * (j + 1) + 1 by ring, hodd (j + 1) (by omega),
        show 2 * j + 2 = 2 * (j + 1) by ring]
      group
  have hw : ((List.range (2 * (m + 1))).map p).prod =
      r 0 * ((List.range m).map fun l =>
        (b l * p (2 * (l + 1)) * a (l + 1)) * r (l + 1)).prod := by
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, hpre m le_rfl, hbm, mul_one]
  rcases m with _ | m
  · exact ⟨[r 0], by simp, by simp [hr 0], by rw [hw]; simpa using IsConj.refl (r 0)⟩
  set x : ℕ → H := fun l => b l * p (2 * (l + 1)) * a (l + 1)
  refine ⟨(r (m + 1) * r 0) :: ((List.range m).flatMap fun l => [x l, r (l + 1)]) ++ [x m],
    ?_, ?_, ?_⟩
  · simp only [List.cons_append, List.length_cons, List.length_append, List.length_flatMap,
      List.length_nil, zero_add]
    simp
    omega
  · intro y hy
    have hx : ∀ l, x l ∈ Q := fun l => mul_mem (mul_mem (hb l) (heven _)) (ha _)
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_flatMap,
      List.not_mem_nil, or_false] at hy
    rcases hy with rfl | ⟨l, -, rfl | rfl⟩ | rfl
    exacts [Or.inr (mul_mem (hr _) (hr _)), Or.inl (hx l), Or.inr (hr _), Or.inl (hx m)]
  · rw [hw, List.range_succ, List.map_append, List.prod_append]
    refine isConj_iff.2 ⟨r (m + 1), ?_⟩
    have hflat : ∀ M : List ℕ, (M.flatMap fun l => [x l, r (l + 1)]).prod =
        (M.map fun l => x l * r (l + 1)).prod := fun M => by
      induction M with
      | nil => simp
      | cons y M ih => simp [ih, mul_assoc]
    simp only [List.cons_append, List.prod_cons, List.prod_append, hflat, List.map_cons,
      List.map_nil, List.prod_nil]
    simp only [x]
    group

end Manifold3.SeifertIsotopy

end
