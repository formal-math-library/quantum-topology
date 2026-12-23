import Canon.Lemmas.PlaneMap.Cross
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.GroupTheory.Perm.Basic

/-!
# Counting the crossings of a vertical ray with the edges of a plane map

A map drawn in the plane with straight edges is given here by a finite type `X` of darts, an
involution `α` of the darts (the two directions of every edge) and the position `pos d` of the
tail of every dart `d`; the dart `d` runs along the straight segment from `pos d` to
`pos (α d)`.  An integer weight `z` on the darts changes sign under `α`.

For a point `p` of the plane the number `PlaneMap.rayCount α pos z p` is the sum of the weights
of the darts that run from left to right across the vertical ray going up from `p`.  The main
result of this file, `PlaneMap.rayCount_eq_of_disjoint`, says that this number is the same at the
two end points of a segment that does not meet the edges, as soon as the weights of the darts
leaving every vertex add up to zero.
-/

namespace PlaneMap

/-- The vertical ray going up from the point `p` crosses the segment from `A` to `B`, where `A`
lies to the left of `p` and `B` to the right of `p`. -/
def HitR (p A B : ℝ × ℝ) : Prop :=
  A.1 < p.1 ∧ p.1 < B.1 ∧ cross (B - A) (p - A) < 0

/-- The point `Y` lies above the segment from `a` to `b`, strictly between the vertical lines
through `a` and `b`. -/
def InStrip (a b Y : ℝ × ℝ) : Prop :=
  a.1 < Y.1 ∧ Y.1 < b.1 ∧ 0 < cross (b - a) (Y - a)

/-- The height at the abscissa `x` of the line through the points `P` and `Q`. -/
noncomputable def lineY (P Q : ℝ × ℝ) (x : ℝ) : ℝ :=
  P.2 + (x - P.1) * (Q.2 - P.2) / (Q.1 - P.1)

theorem continuous_lineY (P Q : ℝ × ℝ) : Continuous (lineY P Q) := by
  unfold lineY
  fun_prop

theorem lineY_left (P Q : ℝ × ℝ) : lineY P Q P.1 = P.2 := by
  unfold lineY
  rw [sub_self, zero_mul, zero_div, add_zero]

/-- The point of abscissa `x` of the line through `P` and `Q` lies on the segment from `P` to `Q`
when `x` lies between the abscissas of `P` and `Q`. -/
theorem lineY_mem_segment {P Q : ℝ × ℝ} (h : P.1 < Q.1) {x : ℝ} (h1 : P.1 ≤ x) (h2 : x ≤ Q.1) :
    (x, lineY P Q x) ∈ segment ℝ P Q := by
  have hpos : 0 < Q.1 - P.1 := sub_pos.2 h
  refine ⟨1 - (x - P.1) / (Q.1 - P.1), (x - P.1) / (Q.1 - P.1), ?_, ?_, ?_, ?_⟩
  · rw [sub_nonneg, div_le_one hpos]
    linarith
  · exact div_nonneg (sub_nonneg.2 h1) hpos.le
  · ring
  · refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      field_simp
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, lineY]
      field_simp
      ring

/-- The side of the line through `P` and `Q` on which a point `p` lies, in terms of the height of
the line. -/
theorem cross_eq_mul_lineY {P Q : ℝ × ℝ} (h : P.1 < Q.1) (p : ℝ × ℝ) :
    cross (Q - P) (p - P) = (Q.1 - P.1) * (p.2 - lineY P Q p.1) := by
  have hpos : Q.1 - P.1 ≠ 0 := (sub_pos.2 h).ne'
  simp only [cross, lineY, Prod.fst_sub, Prod.snd_sub]
  field_simp
  ring

/-- A point of the line through `A` and `B` whose abscissa lies between those of `A` and `B` lies
on the segment from `A` to `B`. -/
theorem mem_segment_of_cross_eq_zero {A B p : ℝ × ℝ} (h : A.1 < B.1)
    (hc : cross (B - A) (p - A) = 0) (h1 : A.1 ≤ p.1) (h2 : p.1 ≤ B.1) : p ∈ segment ℝ A B := by
  rw [cross_eq_mul_lineY h] at hc
  have h3 : p.2 = lineY A B p.1 := by
    rcases mul_eq_zero.1 hc with h4 | h4
    · exact absurd h4 (sub_pos.2 h).ne'
    · exact sub_eq_zero.1 h4
  have h5 : p = (p.1, lineY A B p.1) := Prod.ext rfl h3
  rw [h5]
  exact lineY_mem_segment h h1 h2

/-- Two disjoint segments, neither of them vertical: over the common part of their shadows on the
horizontal axis, the same one of the two lies above the other. -/
theorem lineY_lt_iff_of_disjoint {a b A B : ℝ × ℝ} (hab : a.1 < b.1) (hAB : A.1 < B.1)
    (hd : ∀ p ∈ segment ℝ a b, p ∉ segment ℝ A B) {x x' : ℝ}
    (hx : a.1 ≤ x ∧ x ≤ b.1 ∧ A.1 ≤ x ∧ x ≤ B.1)
    (hx' : a.1 ≤ x' ∧ x' ≤ b.1 ∧ A.1 ≤ x' ∧ x' ≤ B.1) :
    lineY a b x < lineY A B x ↔ lineY a b x' < lineY A B x' := by
  have key : ∀ y y' : ℝ, (a.1 ≤ y ∧ y ≤ b.1 ∧ A.1 ≤ y ∧ y ≤ B.1) →
      (a.1 ≤ y' ∧ y' ≤ b.1 ∧ A.1 ≤ y' ∧ y' ≤ B.1) →
      lineY a b y < lineY A B y → lineY a b y' < lineY A B y' := by
    intro y y' hy hy' h1
    by_contra h2
    have hcont : ContinuousOn (fun t => lineY A B t - lineY a b t) (Set.uIcc y y') :=
      ((continuous_lineY A B).sub (continuous_lineY a b)).continuousOn
    have h0 : (0 : ℝ) ∈ Set.uIcc (lineY A B y - lineY a b y) (lineY A B y' - lineY a b y') := by
      rw [Set.mem_uIcc]
      right
      constructor <;> linarith
    obtain ⟨t, ht, ht0⟩ := intermediate_value_uIcc hcont h0
    rw [Set.mem_uIcc] at ht
    have ht1 : a.1 ≤ t ∧ t ≤ b.1 ∧ A.1 ≤ t ∧ t ≤ B.1 := by
      rcases ht with ht | ht
      · exact ⟨by linarith [hy.1], by linarith [hy'.2.1], by linarith [hy.2.2.1],
          by linarith [hy'.2.2.2]⟩
      · exact ⟨by linarith [hy'.1], by linarith [hy.2.1], by linarith [hy'.2.2.1],
          by linarith [hy.2.2.2]⟩
    have h3 : lineY A B t = lineY a b t := sub_eq_zero.1 ht0
    have h4 : (t, lineY a b t) ∈ segment ℝ a b := lineY_mem_segment hab ht1.1 ht1.2.1
    have h5 : (t, lineY a b t) ∈ segment ℝ A B := by
      rw [← h3]
      exact lineY_mem_segment hAB ht1.2.2.1 ht1.2.2.2
    exact hd _ h4 h5
  exact ⟨key x x' hx hx', key x' x hx' hx⟩

open Classical in
/-- The change of the crossing count of one edge along a segment that does not meet it: the case
of an edge that runs from left to right. -/
theorem hitR_sub_of_lt {a b A B : ℝ × ℝ} (hab : a.1 < b.1) (hAB : A.1 < B.1) (hAa : A.1 ≠ a.1)
    (hAb : A.1 ≠ b.1) (hBa : B.1 ≠ a.1) (hBb : B.1 ≠ b.1)
    (hd : ∀ p ∈ segment ℝ a b, p ∉ segment ℝ A B) :
    ((if HitR a A B then 1 else 0 : ℤ) - (if HitR b A B then 1 else 0)) =
      (if InStrip a b B then 1 else 0) - (if InStrip a b A then 1 else 0) := by
  have hAB' : 0 < B.1 - A.1 := sub_pos.2 hAB
  have hab' : 0 < b.1 - a.1 := sub_pos.2 hab
  have e1 : HitR a A B ↔ A.1 < a.1 ∧ a.1 < B.1 ∧ lineY a b a.1 < lineY A B a.1 := by
    unfold HitR
    rw [cross_eq_mul_lineY hAB, lineY_left, mul_neg_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases h3 with h3 | h3
      · exact ⟨h1, h2, by linarith [h3.2]⟩
      · linarith [h3.1]
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, Or.inl ⟨hAB', by linarith⟩⟩
  have e2 : HitR b A B ↔ A.1 < b.1 ∧ b.1 < B.1 ∧ lineY a b b.1 < lineY A B b.1 := by
    have hb2 : lineY a b b.1 = b.2 := by
      unfold lineY
      field_simp
      ring
    unfold HitR
    rw [cross_eq_mul_lineY hAB, hb2, mul_neg_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases h3 with h3 | h3
      · exact ⟨h1, h2, by linarith [h3.2]⟩
      · linarith [h3.1]
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, Or.inl ⟨hAB', by linarith⟩⟩
  have e3 : InStrip a b A ↔ a.1 < A.1 ∧ A.1 < b.1 ∧ lineY a b A.1 < lineY A B A.1 := by
    unfold InStrip
    rw [cross_eq_mul_lineY hab, lineY_left, mul_pos_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases h3 with h3 | h3
      · exact ⟨h1, h2, by linarith [h3.2]⟩
      · linarith [h3.1]
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, Or.inl ⟨hab', by linarith⟩⟩
  have e4 : InStrip a b B ↔ a.1 < B.1 ∧ B.1 < b.1 ∧ lineY a b B.1 < lineY A B B.1 := by
    have hB2 : lineY A B B.1 = B.2 := by
      unfold lineY
      field_simp
      ring
    unfold InStrip
    rw [cross_eq_mul_lineY hab, hB2, mul_pos_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases h3 with h3 | h3
      · exact ⟨h1, h2, by linarith [h3.2]⟩
      · linarith [h3.1]
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, Or.inl ⟨hab', by linarith⟩⟩
  have K := fun (x x' : ℝ) hx hx' => lineY_lt_iff_of_disjoint hab hAB hd (x := x) (x' := x') hx hx'
  rw [if_congr e1 rfl rfl, if_congr e2 rfl rfl, if_congr e3 rfl rfl, if_congr e4 rfl rfl]
  rcases lt_or_gt_of_ne hBa with h3 | h3
  · have h1 : A.1 < a.1 := by linarith
    have h2 : A.1 < b.1 := by linarith
    have h4 : B.1 < b.1 := by linarith
    simp only [h1, not_lt_of_gt h1, not_lt_of_gt h3, not_lt_of_gt h4, false_and,
      and_false, if_false, sub_self]
  rcases lt_or_gt_of_ne hAb with h2 | h2
  swap
  · have h1 : a.1 < A.1 := by linarith
    have h4 : b.1 < B.1 := by linarith
    simp only [not_lt_of_gt h1, not_lt_of_gt h2, not_lt_of_gt h4, false_and,
      and_false, if_false, sub_self]
  rcases lt_or_gt_of_ne hAa with h1 | h1 <;> rcases lt_or_gt_of_ne hBb with h4 | h4
  · simp only [h1, h2, h3, h4, not_lt_of_gt h1, not_lt_of_gt h4, true_and, false_and, if_false,
      sub_zero]
    exact if_congr (K a.1 B.1 ⟨le_rfl, hab.le, h1.le, h3.le⟩ ⟨h3.le, h4.le, hAB.le, le_rfl⟩)
      rfl rfl
  · simp only [h1, h2, h3, h4, not_lt_of_gt h1, not_lt_of_gt h4, true_and, false_and, if_false,
      sub_self]
    rw [if_congr (K a.1 b.1 ⟨le_rfl, hab.le, h1.le, h3.le⟩ ⟨hab.le, le_rfl, h2.le, h4.le⟩)
      rfl rfl, sub_self]
  · simp only [h1, h2, h3, h4, not_lt_of_gt h1, not_lt_of_gt h4, true_and, false_and, if_false,
      sub_self]
    rw [if_congr (K B.1 A.1 ⟨h3.le, h4.le, hAB.le, le_rfl⟩ ⟨h1.le, h2.le, le_rfl, hAB.le⟩)
      rfl rfl, sub_self]
  · simp only [h1, h2, h3, h4, not_lt_of_gt h1, not_lt_of_gt h4, true_and, false_and, if_false,
      zero_sub, neg_inj]
    exact if_congr (K b.1 A.1 ⟨hab.le, le_rfl, h2.le, h4.le⟩ ⟨h1.le, h2.le, le_rfl, hAB.le⟩)
      rfl rfl

open Classical in
/-- The change of the signed crossing count of one edge, not vertical, along a segment that does
not meet it. -/
theorem hitR_sub {a b A B : ℝ × ℝ} (hab : a.1 < b.1) (hAB : A.1 ≠ B.1) (hAa : A.1 ≠ a.1)
    (hAb : A.1 ≠ b.1) (hBa : B.1 ≠ a.1) (hBb : B.1 ≠ b.1)
    (hd : ∀ p ∈ segment ℝ a b, p ∉ segment ℝ A B) :
    ((if HitR a A B then 1 else 0 : ℤ) - (if HitR a B A then 1 else 0)) -
        ((if HitR b A B then 1 else 0) - (if HitR b B A then 1 else 0)) =
      (if InStrip a b B then 1 else 0) - (if InStrip a b A then 1 else 0) := by
  rcases lt_or_gt_of_ne hAB with h | h
  · have h1 : ¬ HitR a B A := fun h' => by linarith [h'.1, h'.2.1]
    have h2 : ¬ HitR b B A := fun h' => by linarith [h'.1, h'.2.1]
    rw [if_neg h1, if_neg h2, sub_zero, sub_zero]
    exact hitR_sub_of_lt hab h hAa hAb hBa hBb hd
  · have h1 : ¬ HitR a A B := fun h' => by linarith [h'.1, h'.2.1]
    have h2 : ¬ HitR b A B := fun h' => by linarith [h'.1, h'.2.1]
    rw [if_neg h1, if_neg h2, zero_sub, zero_sub]
    have h3 := hitR_sub_of_lt hab h hBa hBb hAa hAb
      (fun p hp => by rw [segment_symm]; exact hd p hp)
    linarith

variable {X : Type*} [Fintype X]

open Classical in
/-- The signed number of crossings of the vertical ray going up from the point `p` with the edges
of the map: the sum of the weights `z d` of the darts `d` that cross the ray from left to
right. -/
noncomputable def rayCount (α : Equiv.Perm X) (pos : X → ℝ × ℝ) (z : X → ℤ) (p : ℝ × ℝ) : ℤ :=
  ∑ d, if HitR p (pos d) (pos (α d)) then z d else 0

open Classical in
/-- **The crossing count is constant off the edges.** Let the weights of the darts change sign
under `α` and add up to zero over the darts whose tails lie in any given set.  If no edge is
vertical, the abscissas of the points `a` and `b` differ from each other and from those of all
vertices, and the segment from `a` to `b` meets no edge, then the vertical rays going up from `a`
and from `b` have the same signed number of crossings with the edges. -/
theorem rayCount_eq_of_disjoint {α : Equiv.Perm X} {pos : X → ℝ × ℝ} {z : X → ℤ}
    (hα : ∀ d, α (α d) = d) (hz : ∀ d, z (α d) = -z d)
    (hflow : ∀ s : Set (ℝ × ℝ), ∑ d, (if pos d ∈ s then z d else 0) = 0)
    (hvert : ∀ d, (pos d).1 ≠ (pos (α d)).1) {a b : ℝ × ℝ} (hab : a.1 < b.1)
    (ha : ∀ d, (pos d).1 ≠ a.1) (hb : ∀ d, (pos d).1 ≠ b.1)
    (hd : ∀ d, ∀ p ∈ segment ℝ a b, p ∉ segment ℝ (pos d) (pos (α d))) :
    rayCount α pos z a = rayCount α pos z b := by
  obtain ⟨e, he⟩ : ∃ e : X → ℤ, ∀ d, e d = (if HitR a (pos d) (pos (α d)) then 1 else 0) -
      (if HitR b (pos d) (pos (α d)) then 1 else 0) := ⟨_, fun _ => rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : X → ℤ, ∀ d, s d = if InStrip a b (pos d) then 1 else 0 :=
    ⟨_, fun _ => rfl⟩
  have h1 : rayCount α pos z a - rayCount α pos z b = ∑ d, e d * z d := by
    unfold rayCount
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [he]
    by_cases h : HitR a (pos d) (pos (α d)) <;> by_cases h' : HitR b (pos d) (pos (α d)) <;>
      simp [h, h']
  have h2 : ∀ d, e d - e (α d) = s (α d) - s d := by
    intro d
    have h := hitR_sub hab (hvert d) (ha d) (hb d) (ha (α d)) (hb (α d)) (hd d)
    rw [he, he, hs, hs, hα d]
    linarith
  have h3 : ∑ d, e (α d) * z (α d) = ∑ d, e d * z d := Equiv.sum_comp α fun d => e d * z d
  have h4 : ∑ d, s d * z d = 0 := by
    have h := hflow {Y | InStrip a b Y}
    rw [← h]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hs, Set.mem_ofPred_eq]
    by_cases h' : InStrip a b (pos d) <;> simp [h']
  have h5 : ∑ d, s (α d) * z (α d) = ∑ d, s d * z d := Equiv.sum_comp α fun d => s d * z d
  have h6 : ∑ d, e d * z d + ∑ d, e d * z d = 0 := by
    nth_rewrite 2 [← h3]
    rw [← Finset.sum_add_distrib]
    have h7 : ∀ d, e d * z d + e (α d) * z (α d) = -(s (α d) * z (α d)) - s d * z d := by
      intro d
      have h8 := h2 d
      rw [hz d]
      linear_combination z d * h8
    rw [Finset.sum_congr rfl fun d _ => h7 d, Finset.sum_sub_distrib, Finset.sum_neg_distrib, h5,
      h4]
    ring
  have h9 : ∑ d, e d * z d = 0 := by omega
  omega

end PlaneMap
