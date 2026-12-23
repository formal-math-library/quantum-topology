import Canon.Lemmas.PlaneMap.RayCount

/-!
# The crossing count near a vertex of a plane map

In the setting of `Canon.Lemmas.PlaneMap.RayCount`, this file computes the signed number of
crossings of the vertical ray going up from a point `v + w` close to a vertex `v` of the map.
The edges that do not end at `v` are crossed as they are by the ray going up from `v`, and an edge
leaving `v` in the direction `u` is crossed or not according to the cyclic order of the directions
`w`, `u` and straight down.

The main result, `PlaneMap.rayCount_add_sub`, says that the crossing counts at two points
`v + w` and `v + w'` close to `v` differ by the sum of the weights of the darts that leave `v`
in a direction between `w` and `w'`, counterclockwise.
-/

open Filter Topology

namespace PlaneMap

/-- The vertical ray going up from a point `p` close to `v` crosses a segment exactly when the
ray going up from `v` does, provided that `v` does not lie on the segment and the end points of
the segment do not lie on the vertical line through `v`. -/
theorem eventually_hitR_iff {v A B : ℝ × ℝ} (hA : A.1 ≠ v.1) (hB : B.1 ≠ v.1)
    (hv : v ∉ segment ℝ A B) : ∀ᶠ p in 𝓝 v, (HitR p A B ↔ HitR v A B) := by
  have c1 : Continuous fun p : ℝ × ℝ => p.1 := continuous_fst
  have c3 : Continuous fun p : ℝ × ℝ => cross (B - A) (p - A) := by
    unfold cross
    fun_prop
  by_cases h : HitR v A B
  · obtain ⟨h1, h2, h3⟩ := h
    filter_upwards [c1.continuousAt.eventually (lt_mem_nhds h1),
      c1.continuousAt.eventually (gt_mem_nhds h2),
      c3.continuousAt.eventually (gt_mem_nhds h3)] with p p1 p2 p3
    exact iff_of_true ⟨p1, p2, p3⟩ ⟨h1, h2, h3⟩
  · rcases lt_or_gt_of_ne hA with h1 | h1
    · rcases lt_or_gt_of_ne hB with h2 | h2
      · filter_upwards [c1.continuousAt.eventually (lt_mem_nhds h2)] with p p2
        exact iff_of_false (fun hp => by linarith [hp.2.1]) h
      · have h3 : 0 < cross (B - A) (v - A) := by
          have h4 : ¬ cross (B - A) (v - A) < 0 := fun h4 => h ⟨h1, h2, h4⟩
          have h5 : cross (B - A) (v - A) ≠ 0 := fun h5 =>
            hv (mem_segment_of_cross_eq_zero (h1.trans h2) h5 h1.le h2.le)
          exact lt_of_le_of_ne (not_lt.1 h4) (Ne.symm h5)
        filter_upwards [c3.continuousAt.eventually (lt_mem_nhds h3)] with p p3
        exact iff_of_false (fun hp => by linarith [hp.2.2]) h
    · filter_upwards [c1.continuousAt.eventually (gt_mem_nhds h1)] with p p1
      exact iff_of_false (fun hp => by linarith [hp.1]) h

/-- The ray going up from `v + w` and the edge that leaves `v` in the direction `u`. -/
theorem hitR_add_left {v u w : ℝ × ℝ} :
    HitR (v + w) v (v + u) ↔ 0 < w.1 ∧ w.1 < u.1 ∧ cross u w < 0 := by
  unfold HitR
  rw [add_sub_cancel_left, add_sub_cancel_left, Prod.fst_add, Prod.fst_add, lt_add_iff_pos_right,
    add_lt_add_iff_left]

/-- The ray going up from `v + w` and the edge that arrives at `v` in the direction opposite to
`u`. -/
theorem hitR_add_right {v u w : ℝ × ℝ} :
    HitR (v + w) (v + u) v ↔ u.1 < w.1 ∧ w.1 < 0 ∧ 0 < cross u w := by
  unfold HitR
  have h1 : v - (v + u) = -u := by abel
  have h2 : v + w - (v + u) = w - u := by abel
  rw [h1, h2, cross_neg_left, cross_sub_right, cross_self, sub_zero, neg_neg_iff_pos, Prod.fst_add,
    Prod.fst_add, add_lt_add_iff_left, add_lt_iff_neg_left]

variable {X : Type*} [Fintype X]

/-- The displacement `w` is small with respect to the vertex `v` of the map: the vertical ray
going up from `v + w` crosses the edges that do not end at `v` exactly when the ray going up from
`v` does, and `w` is horizontally shorter than all the edges that leave `v`. -/
def IsNear (α : Equiv.Perm X) (pos : X → ℝ × ℝ) (v w : ℝ × ℝ) : Prop :=
  (∀ d, pos d ≠ v → pos (α d) ≠ v →
      (HitR (v + w) (pos d) (pos (α d)) ↔ HitR v (pos d) (pos (α d)))) ∧
    ∀ d, pos d = v → |w.1| < |(pos (α d) - pos d).1|

/-- All sufficiently small displacements are small with respect to a vertex `v`, if no other
vertex lies on the vertical line through `v` and `v` lies on no edge that does not end at `v`. -/
theorem eventually_isNear {α : Equiv.Perm X} {pos : X → ℝ × ℝ} {v : ℝ × ℝ}
    (hpos : ∀ d, pos (α d) ≠ pos d) (hgen : ∀ d, pos d ≠ v → (pos d).1 ≠ v.1)
    (hseg : ∀ d, pos d ≠ v → pos (α d) ≠ v → v ∉ segment ℝ (pos d) (pos (α d))) :
    ∀ᶠ w in 𝓝 (0 : ℝ × ℝ), IsNear α pos v w := by
  have ht : Tendsto (fun w : ℝ × ℝ => v + w) (𝓝 0) (𝓝 v) :=
    (continuous_const.add continuous_id).tendsto' 0 v (add_zero v)
  unfold IsNear
  refine Filter.Eventually.and ?_ ?_
  · rw [eventually_all]
    intro d
    by_cases h1 : pos d = v
    · exact Eventually.of_forall fun w h => absurd h1 h
    by_cases h2 : pos (α d) = v
    · exact Eventually.of_forall fun w _ h => absurd h2 h
    have h3 := ht.eventually (eventually_hitR_iff (hgen d h1) (hgen (α d) h2) (hseg d h1 h2))
    filter_upwards [h3] with w hw _ _ using hw
  · rw [eventually_all]
    intro d
    by_cases h1 : pos d = v
    swap
    · exact Eventually.of_forall fun w h => absurd h h1
    have h2 : pos (α d) ≠ v := fun h2 => hpos d (h2.trans h1.symm)
    have h3 : (0 : ℝ) < |(pos (α d) - pos d).1| := by
      rw [abs_pos, Prod.fst_sub, sub_ne_zero, h1]
      exact hgen (α d) h2
    have c1 : Continuous fun w : ℝ × ℝ => |w.1| := continuous_fst.abs
    have h4 : |(0 : ℝ × ℝ).1| < |(pos (α d) - pos d).1| := by
      rw [Prod.fst_zero, abs_zero]
      exact h3
    filter_upwards [c1.continuousAt.eventually (gt_mem_nhds h4)] with w hw _ using hw

open Classical in
/-- **The crossing count near a vertex.** For a small displacement `w` from the vertex `v`, not
vertical and not parallel to an edge at `v`, the signed number of crossings of the ray going up
from `v + w` is the contribution of the edges that do not end at `v`, which does not depend on
`w`, plus the sum over the darts `d` leaving `v` of the weight of `d` times a number that depends
on the cyclic order of `w`, the direction of `d` and the direction straight down. -/
theorem rayCount_add_eq {α : Equiv.Perm X} {pos : X → ℝ × ℝ} {z : X → ℤ}
    (hα : ∀ d, α (α d) = d) (hz : ∀ d, z (α d) = -z d) (hpos : ∀ d, pos (α d) ≠ pos d)
    {v w : ℝ × ℝ} (hnear : IsNear α pos v w) (hw : w.1 ≠ 0)
    (hgen : ∀ d, pos d = v → cross (pos (α d) - pos d) w ≠ 0) :
    rayCount α pos z (v + w) =
      (∑ d, if pos d ≠ v ∧ pos (α d) ≠ v ∧ HitR v (pos d) (pos (α d)) then z d else 0) +
        ∑ d, if pos d = v then
          z d * ((if Ccw3 w (pos (α d) - pos d) down then 1 else 0) -
            (if (pos (α d) - pos d).1 < 0 then 1 else 0)) else 0 := by
  have key : ∀ d, (if HitR (v + w) (pos d) (pos (α d)) then z d else 0) =
      (if pos d ≠ v ∧ pos (α d) ≠ v ∧ HitR v (pos d) (pos (α d)) then z d else 0) +
      ((if pos d = v ∧ HitR (v + w) (pos d) (pos (α d)) then z d else 0) +
      (if pos (α d) = v ∧ HitR (v + w) (pos d) (pos (α d)) then z d else 0)) := by
    intro d
    by_cases h1 : pos d = v
    · have h2 : pos (α d) ≠ v := fun h2 => hpos d (h2.trans h1.symm)
      simp [h1, h2]
    · by_cases h2 : pos (α d) = v
      · simp [h1, h2]
      · have h3 := hnear.1 d h1 h2
        simp [h1, h2, h3]
  have hin : ∑ d, (if pos (α d) = v ∧ HitR (v + w) (pos d) (pos (α d)) then z d else 0) =
      ∑ d, (if pos d = v ∧ HitR (v + w) (pos (α d)) (pos d) then -z d else 0) := by
    rw [← Equiv.sum_comp α]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hα d, hz d]
  unfold rayCount
  rw [Finset.sum_congr rfl fun d _ => key d, Finset.sum_add_distrib, Finset.sum_add_distrib, hin,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases h1 : pos d = v
  swap
  · simp [h1]
  obtain ⟨u, hu⟩ : ∃ u, pos (α d) = v + u := ⟨pos (α d) - v, by abel⟩
  have hn := hnear.2 d h1
  have hg := hgen d h1
  rw [h1, hu, add_sub_cancel_left] at hn hg
  rw [h1, hu, add_sub_cancel_left]
  have hu1 : u.1 ≠ 0 := by
    intro h
    rw [h, abs_zero] at hn
    exact absurd hn (not_lt.2 (abs_nonneg _))
  have e1 : HitR (v + w) v (v + u) ↔ 0 < u.1 ∧ 0 < w.1 ∧ cross u w < 0 := by
    rw [hitR_add_left]
    constructor
    · rintro ⟨a, b, c⟩
      exact ⟨a.trans b, a, c⟩
    · rintro ⟨a, b, c⟩
      rw [abs_of_pos a, abs_of_pos b] at hn
      exact ⟨b, hn, c⟩
  have e2 : HitR (v + w) (v + u) v ↔ u.1 < 0 ∧ w.1 < 0 ∧ 0 < cross u w := by
    rw [hitR_add_right]
    constructor
    · rintro ⟨a, b, c⟩
      exact ⟨a.trans b, b, c⟩
    · rintro ⟨a, b, c⟩
      rw [abs_of_neg a, abs_of_neg b] at hn
      exact ⟨by linarith, b, c⟩
  have e3 := hitInd_eq hu1 hw hg
  rw [← e3]
  by_cases h2 : 0 < u.1 ∧ 0 < w.1 ∧ cross u w < 0 <;>
    by_cases h3 : u.1 < 0 ∧ w.1 < 0 ∧ 0 < cross u w <;>
    simp [e1, e2, h2, h3]

open Classical in
/-- **The crossing counts at two points near a vertex.** Let the weights of the darts change sign
under `α` and add up to zero over the darts leaving the vertex `v`.  For two small displacements
`w` and `w'` from `v`, not vertical, not parallel to each other and not parallel to an edge at
`v`, the signed numbers of crossings of the rays going up from `v + w` and from `v + w'` differ by
the sum of the weights of the darts that leave `v` in a direction between `w` and `w'`,
counterclockwise. -/
theorem rayCount_add_sub {α : Equiv.Perm X} {pos : X → ℝ × ℝ} {z : X → ℤ}
    (hα : ∀ d, α (α d) = d) (hz : ∀ d, z (α d) = -z d) (hpos : ∀ d, pos (α d) ≠ pos d)
    {v w w' : ℝ × ℝ} (hflow : ∑ d, (if pos d = v then z d else 0) = 0)
    (hnear : IsNear α pos v w) (hnear' : IsNear α pos v w') (hw : w.1 ≠ 0) (hw' : w'.1 ≠ 0)
    (hww' : cross w w' ≠ 0) (hgen : ∀ d, pos d = v → cross (pos (α d) - pos d) w ≠ 0)
    (hgen' : ∀ d, pos d = v → cross (pos (α d) - pos d) w' ≠ 0) :
    rayCount α pos z (v + w) - rayCount α pos z (v + w') =
      ∑ d, if pos d = v ∧ Ccw3 w (pos (α d) - pos d) w' then z d else 0 := by
  rw [rayCount_add_eq hα hz hpos hnear hw hgen, rayCount_add_eq hα hz hpos hnear' hw' hgen',
    add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  have key : ∀ d, ((if pos d = v then
        z d * ((if Ccw3 w (pos (α d) - pos d) down then 1 else 0) -
          (if (pos (α d) - pos d).1 < 0 then 1 else 0)) else 0) -
      (if pos d = v then
        z d * ((if Ccw3 w' (pos (α d) - pos d) down then 1 else 0) -
          (if (pos (α d) - pos d).1 < 0 then 1 else 0)) else 0)) =
      (if pos d = v ∧ Ccw3 w (pos (α d) - pos d) w' then z d else 0) -
        (if Ccw3 w down w' then 1 else 0) * (if pos d = v then z d else 0) := by
    intro d
    by_cases h1 : pos d = v
    swap
    · simp [h1]
    have hn := hnear.2 d h1
    have hu1 : (pos (α d) - pos d).1 ≠ 0 := by
      intro h
      rw [h, abs_zero] at hn
      exact absurd hn (not_lt.2 (abs_nonneg _))
    have hg : cross w (pos (α d) - pos d) ≠ 0 := by
      rw [cross_comm, neg_ne_zero]
      exact hgen d h1
    have hg' : cross w' (pos (α d) - pos d) ≠ 0 := by
      rw [cross_comm, neg_ne_zero]
      exact hgen' d h1
    have e := indCcw3_sub hw hw' hu1 hg hg' hww'
    rw [if_pos h1, if_pos h1, if_pos h1, if_congr (and_iff_right h1) rfl rfl]
    by_cases h2 : Ccw3 w (pos (α d) - pos d) w'
    · rw [if_pos h2] at e ⊢
      linear_combination z d * e
    · rw [if_neg h2] at e ⊢
      linear_combination z d * e
  rw [Finset.sum_congr rfl fun d _ => key d, Finset.sum_sub_distrib, ← Finset.mul_sum, hflow,
    mul_zero, sub_zero]

open Classical in
/-- The crossing counts at two points near a vertex, the displacements being small multiples of
two given directions. -/
theorem rayCount_add_smul_sub {α : Equiv.Perm X} {pos : X → ℝ × ℝ} {z : X → ℤ}
    (hα : ∀ d, α (α d) = d) (hz : ∀ d, z (α d) = -z d) (hpos : ∀ d, pos (α d) ≠ pos d)
    {v q q' : ℝ × ℝ} {ε : ℝ} (hε : 0 < ε) (hflow : ∑ d, (if pos d = v then z d else 0) = 0)
    (hnear : IsNear α pos v (ε • q)) (hnear' : IsNear α pos v (ε • q')) (hq : q.1 ≠ 0)
    (hq' : q'.1 ≠ 0) (hqq' : cross q q' ≠ 0)
    (hgen : ∀ d, pos d = v → cross (pos (α d) - pos d) q ≠ 0)
    (hgen' : ∀ d, pos d = v → cross (pos (α d) - pos d) q' ≠ 0) :
    rayCount α pos z (v + ε • q) - rayCount α pos z (v + ε • q') =
      ∑ d, if pos d = v ∧ Ccw3 q (pos (α d) - pos d) q' then z d else 0 := by
  have h1 : (ε • q).1 ≠ 0 := by
    rw [Prod.smul_fst, smul_eq_mul]
    exact mul_ne_zero hε.ne' hq
  have h2 : (ε • q').1 ≠ 0 := by
    rw [Prod.smul_fst, smul_eq_mul]
    exact mul_ne_zero hε.ne' hq'
  have h3 : cross (ε • q) (ε • q') ≠ 0 := by
    rw [cross_smul_left, cross_smul_right]
    exact mul_ne_zero hε.ne' (mul_ne_zero hε.ne' hqq')
  have h4 : ∀ d, pos d = v → cross (pos (α d) - pos d) (ε • q) ≠ 0 := by
    intro d hd
    rw [cross_smul_right]
    exact mul_ne_zero hε.ne' (hgen d hd)
  have h5 : ∀ d, pos d = v → cross (pos (α d) - pos d) (ε • q') ≠ 0 := by
    intro d hd
    rw [cross_smul_right]
    exact mul_ne_zero hε.ne' (hgen' d hd)
  rw [rayCount_add_sub hα hz hpos hflow hnear hnear' h1 h2 h3 h4 h5]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [ccw3_smul_left hε, ccw3_smul_right hε]

end PlaneMap
