import Canon.Other.Proofs.Lemmas.Braid.Braiding.Ramp
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Closed curves made of hinges

A closed polygon with vertices `p 0, …, p m = p 0` run through at the times `τ 0 = 0, …, τ m = 1`
is the sum of an affine motion and one hinge at each vertex. Replacing the hinge `max x 0` by a
function `r` that differs from it only for `|x| < δ` changes the curve only near the vertices,
where it stays a combination of the two neighbouring edges.
-/

noncomputable section

open Finset
open scoped RealInnerProductSpace

namespace Canon.Polygon

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The velocity on the edge that leaves vertex `k`, counted modulo `m`. -/
def velocity (m : ℕ) (p : ℕ → E) (τ : ℕ → ℝ) (k : ℕ) : E :=
  (τ (k % m + 1) - τ (k % m))⁻¹ • (p (k % m + 1) - p (k % m))

/-- The jump of the velocity at vertex `k`. -/
def bend (m : ℕ) (p : ℕ → E) (τ : ℕ → ℝ) (k : ℕ) : E :=
  velocity m p τ k - velocity m p τ (k + (m - 1))

/-- The affine motion along the last edge, corrected by a hinge of shape `r` at each time. -/
def hinged (m : ℕ) (p : ℕ → E) (τ : ℕ → ℝ) (r : ℝ → ℝ) (s : ℝ) : E :=
  p 0 + s • velocity m p τ (m - 1) + ∑ k ∈ range (m + 1), r (s - τ k) • bend m p τ k

/-- The closed curve of period one made of the hinges of shape `r`. -/
def curve (m : ℕ) (p : ℕ → E) (τ : ℕ → ℝ) (r : ℝ → ℝ) (t : ℝ) : E :=
  hinged m p τ r (Int.fract t)

/-- The motion at the time `x` from vertex `j` when only the hinge at `j` is felt. -/
def corner (m : ℕ) (p : ℕ → E) (τ : ℕ → ℝ) (r : ℝ → ℝ) (j : ℕ) (x : ℝ) : E :=
  p j + x • velocity m p τ (j + (m - 1)) + r x • bend m p τ j

/-- A closed polygon together with times at which it passes its vertices. -/
structure IsTimed (m : ℕ) (p : ℕ → E) (τ : ℕ → ℝ) : Prop where
  pos : 0 < m
  closed : p m = p 0
  time_zero : τ 0 = 0
  time_last : τ m = 1
  time_lt : ∀ k < m, τ k < τ (k + 1)

/-- The time of the vertex before `j`, which is negative for `j = 0`. -/
def prevTime (m : ℕ) (τ : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then τ (m - 1) - 1 else τ (j - 1)

/-- The time `x` from vertex `j` is after the hinge before it and before the hinge after it, both
of half-width `δ`. -/
def InDomain (m : ℕ) (τ : ℕ → ℝ) (δ : ℝ) (j : ℕ) (x : ℝ) : Prop :=
  prevTime m τ j + δ < τ j + x ∧ τ j + x < τ (j + 1) - δ

/-- A shape of hinge which agrees with `max x 0` for `δ ≤ |x|`. -/
structure IsHinge (r : ℝ → ℝ) (δ : ℝ) : Prop where
  nonneg : 0 ≤ δ
  eq_zero : ∀ x ≤ -δ, r x = 0
  eq_self : ∀ x, δ ≤ x → r x = x

variable {m : ℕ} {p : ℕ → E} {τ : ℕ → ℝ}

/-- Below `m` no reduction takes place in the velocity. -/
theorem velocity_of_lt {k : ℕ} (hk : k < m) :
    velocity m p τ k = (τ (k + 1) - τ k)⁻¹ • (p (k + 1) - p k) := by
  simp only [velocity, Nat.mod_eq_of_lt hk]

/-- The velocities repeat after `m` vertices. -/
theorem velocity_add_self (k : ℕ) : velocity m p τ (k + m) = velocity m p τ k := by
  simp only [velocity, Nat.add_mod_right]

/-- The bends at the two names of the first vertex agree. -/
theorem bend_self : bend m p τ m = bend m p τ 0 := by
  have h1 := velocity_add_self (m := m) (p := p) (τ := τ) 0
  have h2 := velocity_add_self (m := m) (p := p) (τ := τ) (m - 1)
  simp only [Nat.zero_add] at h1
  simp only [bend, Nat.zero_add, h1, add_comm m (m - 1), h2]

namespace IsTimed

variable (h : IsTimed m p τ)
include h

/-- An edge is its velocity times its duration. -/
theorem edge_eq {k : ℕ} (hk : k < m) :
    p (k + 1) = p k + (τ (k + 1) - τ k) • velocity m p τ k := by
  rw [velocity_of_lt hk, smul_inv_smul₀ (sub_pos.2 (h.time_lt k hk)).ne']
  abel

omit [AddCommGroup E] [Module ℝ E] in
/-- The times increase. -/
theorem time_le {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) : τ i ≤ τ j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (h.time_lt j (by omega)).le

omit [AddCommGroup E] [Module ℝ E] in
/-- The times lie in the unit interval. -/
theorem time_mem {j : ℕ} (hj : j ≤ m) : 0 ≤ τ j ∧ τ j ≤ 1 :=
  ⟨h.time_zero ▸ h.time_le (Nat.zero_le j) hj, h.time_last ▸ h.time_le hj le_rfl⟩

/-- The hinges passed so far bend the first motion into the one that arrives at vertex `j`. -/
theorem sum_passed {j : ℕ} (hj : j ≤ m) (s : ℝ) :
    p 0 + s • velocity m p τ (m - 1) + ∑ k ∈ range j, (s - τ k) • bend m p τ k =
      p j + (s - τ j) • velocity m p τ (j + (m - 1)) := by
  induction j with
  | zero => simp [h.time_zero]
  | succ j ih =>
    have hm := h.pos
    rw [sum_range_succ, ← add_assoc, ih (by omega), h.edge_eq (by omega), bend,
      show j + 1 + (m - 1) = j + m by omega, velocity_add_self]
    module

/-- Between the hinges next to `j` the sum of all hinges is the motion at the corner `j`. -/
theorem hinged_eq_corner {r : ℝ → ℝ} {δ : ℝ} (hr : IsHinge r δ) {j : ℕ} (hj : j ≤ m) {s : ℝ}
    (hlo : ∀ k < j, τ k + δ ≤ s) (hhi : ∀ k, j < k → k ≤ m → s ≤ τ k - δ) :
    hinged m p τ r s = corner m p τ r j (s - τ j) := by
  have hsum : ∑ k ∈ range (m + 1), r (s - τ k) • bend m p τ k =
      (∑ k ∈ range j, (s - τ k) • bend m p τ k) + r (s - τ j) • bend m p τ j := by
    rw [← sum_range_add_sum_Ico (fun k => r (s - τ k) • bend m p τ k) (show j + 1 ≤ m + 1 by omega),
      sum_range_succ]
    have hz : ∑ k ∈ Ico (j + 1) (m + 1), r (s - τ k) • bend m p τ k = 0 :=
      sum_eq_zero fun k hk => by
        obtain ⟨hk₁, hk₂⟩ := mem_Ico.1 hk
        rw [hr.eq_zero _ (by linarith [hhi k (by omega) (by omega)]), zero_smul]
    rw [hz, add_zero]
    congr 1
    exact sum_congr rfl fun k hk => by
      rw [hr.eq_self _ (by linarith [hlo k (mem_range.1 hk)])]
  rw [hinged, hsum, ← add_assoc, h.sum_passed hj, corner]

/-- The closed curve is the motion at the corner `j` throughout the domain of that corner. -/
theorem curve_eq_corner {r : ℝ → ℝ} {δ : ℝ} (hr : IsHinge r δ) {j : ℕ} (hj : j < m) {x : ℝ}
    (hx : InDomain m τ δ j x) (n : ℤ) :
    curve m p τ r (n + (τ j + x)) = corner m p τ r j x := by
  obtain ⟨h1, h2⟩ := hx
  have hδ := hr.nonneg
  have hlt : τ j + x < 1 := by linarith [(h.time_mem (j := j + 1) hj).2]
  rw [curve, Int.fract_intCast_add]
  rcases le_or_gt 0 (τ j + x) with h0 | h0
  · rw [Int.fract_eq_self.2 ⟨h0, hlt⟩, h.hinged_eq_corner hr hj.le ?_ ?_]
    · ring_nf
    · intro k hk
      rw [prevTime, if_neg (by omega)] at h1
      linarith [h.time_le (show k ≤ j - 1 by omega) (by omega)]
    · intro k hk hk'
      linarith [h.time_le (show j + 1 ≤ k by omega) hk']
  · obtain rfl : j = 0 := by
      by_contra hne
      rw [prevTime, if_neg hne] at h1
      linarith [(h.time_mem (j := j - 1) (by omega)).1]
    rw [prevTime, if_pos rfl, h.time_zero, zero_add] at h1
    rw [h.time_zero, zero_add] at h0 hlt ⊢
    have hfr : Int.fract x = x + 1 := Int.fract_eq_iff.2
      ⟨by linarith [(h.time_mem (j := m - 1) (Nat.sub_le m 1)).1], by linarith,
        -1, by push_cast; ring⟩
    rw [hfr, h.hinged_eq_corner hr le_rfl ?_ (fun k hk hk' => by omega)]
    · have hv := velocity_add_self (m := m) (p := p) (τ := τ) (m - 1)
      rw [corner, corner, h.time_last, bend_self, h.closed, Nat.zero_add,
        show m + (m - 1) = m - 1 + m by omega, hv]
      ring_nf
    · intro k hk
      linarith [h.time_le (show k ≤ m - 1 by omega) (Nat.sub_le m 1)]

omit [AddCommGroup E] [Module ℝ E] in
/-- The edge into a vertex lasts as long as one of the edges `0, …, m - 1`. -/
theorem exists_prev_gap {j : ℕ} (hj : j < m) :
    ∃ i < m, τ j - prevTime m τ j = τ (i + 1) - τ i := by
  rcases Nat.eq_zero_or_pos j with rfl | h0
  · refine ⟨m - 1, by omega, ?_⟩
    rw [prevTime, if_pos rfl, h.time_zero, show m - 1 + 1 = m by omega, h.time_last]
    ring
  · refine ⟨j - 1, by omega, ?_⟩
    rw [prevTime, if_neg (by omega), Nat.sub_add_cancel h0]

omit [AddCommGroup E] [Module ℝ E] in
/-- The vertex before is passed earlier. -/
theorem prevTime_lt {j : ℕ} (hj : j < m) : prevTime m τ j < τ j := by
  obtain ⟨i, hi, e⟩ := h.exists_prev_gap hj
  linarith [h.time_lt i hi]

omit [AddCommGroup E] [Module ℝ E] in
/-- Every time lies nearer to some vertex than the midpoints of the two edges there. -/
theorem exists_near_vertex (t : ℝ) :
    ∃ (j : ℕ) (n : ℤ) (x : ℝ), j < m ∧ t = n + (τ j + x) ∧
      prevTime m τ j - τ j ≤ 2 * x ∧ 2 * x ≤ τ (j + 1) - τ j := by
  classical
  set s := Int.fract t with hs
  have hs0 := Int.fract_nonneg t
  have hs1 := Int.fract_lt_one t
  have hex : ∃ k, s < τ (k + 1) := ⟨m - 1, by rw [Nat.sub_add_cancel h.pos, h.time_last]; exact hs1⟩
  set k := Nat.find hex
  have hk : k < m := (Nat.find_min' hex (show s < τ (m - 1 + 1) by
    rw [Nat.sub_add_cancel h.pos, h.time_last]; exact hs1)).trans_lt (Nat.sub_lt h.pos one_pos)
  have hk1 : s < τ (k + 1) := Nat.find_spec hex
  have hk0 : τ k ≤ s := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, h.time_zero]; exact hs0
    · have := Nat.find_min hex (show k - 1 < k by omega)
      rw [Nat.sub_add_cancel h0] at this
      exact not_lt.1 this
  have ht : t = ⌊t⌋ + s := (Int.floor_add_fract t).symm
  have hprev : ∀ i, i < m → prevTime m τ i < τ i := fun i hi => h.prevTime_lt hi
  rcases le_or_gt (2 * (s - τ k)) (τ (k + 1) - τ k) with hc | hc
  · exact ⟨k, ⌊t⌋, s - τ k, hk, by linarith, by linarith [hprev k hk], hc⟩
  · rcases Nat.lt_or_ge (k + 1) m with hlt | hge
    · refine ⟨k + 1, ⌊t⌋, s - τ (k + 1), hlt, by linarith, ?_, ?_⟩
      · simp only [prevTime, if_neg (Nat.succ_ne_zero k), Nat.add_sub_cancel]
        linarith
      · linarith [h.time_lt (k + 1) hlt]
    · obtain rfl : m = k + 1 := by omega
      refine ⟨0, ⌊t⌋ + 1, s - 1, Nat.succ_pos k, by push_cast; linarith [h.time_zero], ?_, ?_⟩
      · simp only [prevTime, if_pos, Nat.add_sub_cancel, h.time_zero]
        linarith [h.time_last]
      · linarith [h.time_lt 0 (Nat.succ_pos k)]

omit [AddCommGroup E] [Module ℝ E] in
/-- If no edge is shorter than `g` in time, a time within `ρ` of one near vertex `j` is in the
domain of that corner as soon as `ρ + δ < g / 2`. -/
theorem inDomain_of_near {g δ ρ : ℝ} (hg : ∀ k < m, g ≤ τ (k + 1) - τ k) (hsum : ρ + δ < g / 2)
    {j : ℕ} (hj : j < m) {x y : ℝ} (hlo : prevTime m τ j - τ j ≤ 2 * x)
    (hhi : 2 * x ≤ τ (j + 1) - τ j) (hy : |y - x| ≤ ρ) : InDomain m τ δ j y := by
  obtain ⟨h1, h2⟩ := abs_le.1 hy
  have hp : g ≤ τ j - prevTime m τ j := by
    obtain ⟨i, hi, e⟩ := h.exists_prev_gap hj
    linarith [hg i hi]
  constructor <;> linarith [hg j hj]

omit [AddCommGroup E] [Module ℝ E] in
/-- Every edge has a positive minimal duration, and the hinges of half-width below half of it
leave every vertex a domain. -/
theorem exists_inDomain {δ : ℝ} (hδ : ∀ k < m, 2 * δ < τ (k + 1) - τ k) (t : ℝ) :
    ∃ (j : ℕ) (n : ℤ) (x : ℝ), j < m ∧ t = n + (τ j + x) ∧ InDomain m τ δ j x := by
  obtain ⟨j, n, x, hj, ht, hlo, hhi⟩ := h.exists_near_vertex t
  let g := (range m).inf' ⟨j, mem_range.2 hj⟩ fun k => τ (k + 1) - τ k
  have hg : ∀ k < m, g ≤ τ (k + 1) - τ k := fun k hk =>
    inf'_le (fun k => τ (k + 1) - τ k) (mem_range.2 hk)
  have hlt : 2 * δ < g := (lt_inf'_iff _).2 fun k hk => hδ k (mem_range.1 hk)
  exact ⟨j, n, x, hj, ht, h.inDomain_of_near hg (ρ := 0) (by linarith) hj hlo hhi (by simp)⟩

/-- The plain hinge carries the curve linearly along each edge. -/
theorem curve_max_eq {k : ℕ} (hk : k < m) {x : ℝ} (hx : 0 ≤ x) (hx' : x < τ (k + 1) - τ k)
    (n : ℤ) : curve m p τ (max · 0) (n + (τ k + x)) = p k + x • velocity m p τ k := by
  have hr : IsHinge (max · 0 : ℝ → ℝ) 0 :=
    ⟨le_rfl, fun y hy => max_eq_right (by linarith), fun y hy => max_eq_left hy⟩
  have hdom : InDomain m τ 0 k x := ⟨by linarith [h.prevTime_lt hk], by linarith⟩
  rw [h.curve_eq_corner hr hk hdom, corner, bend]
  simp only [max_eq_left hx]
  module

end IsTimed

/-- The curve of a polygon has period one. -/
theorem curve_periodic (r : ℝ → ℝ) : Function.Periodic (curve m p τ r) 1 := fun t => by
  simp [curve]

end Canon.Polygon
