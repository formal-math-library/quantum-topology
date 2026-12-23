import Canon.Lemmas.Published5.StringNet.SquareCollar

/-!
# The circles of the square ring

Each circle of the square ring runs once round the rim of a smaller square. Counterclockwise and
from the middle of the upper side on, it is the rim up to a change of the time.

## Main definitions

* `Published5.StringNet.ringTime`: the change of the time.

## Main results

* `Published5.StringNet.squareRing_neg`: the circles as rims.
* `Published5.StringNet.strictMonoOn_ringTime`: the change of the time is increasing.
-/

open Set BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets

namespace Published5.StringNet

variable {t x : ℝ}

/-- The time at which the rim is where the circle of the ring at the height `t`, in the other
direction, is at the time `x`. -/
noncomputable def ringTime (t x : ℝ) : ℝ :=
  1 / 2 + ∑ j : Fin 5, ringPoint (8 * x - 2 * j) (ringRadius t) / (8 * ringRadius t)

/-- The change of the time on a side. -/
theorem ringTime_eq (n : Fin 5) (hx : |x - n / 4| ≤ 1 / 8) :
    ringTime t x = n / 4 + sidePoint (8 * (x - n / 4)) (ringRadius t) / (8 * ringRadius t) := by
  have hr := ringRadius_mem_Icc t
  have hr0 : ringRadius t ≠ 0 := by linarith [hr.1]
  have hx := abs_le.1 hx
  have hlt : ∀ j : Fin 5, j < n → ringPoint (8 * x - 2 * j) (ringRadius t) = ringRadius t :=
    fun j hj => ringPoint_of_le hr (by
      have : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
      linarith [hx.1])
  have hgt : ∀ j : Fin 5, n < j → ringPoint (8 * x - 2 * j) (ringRadius t) = -ringRadius t :=
    fun j hj => ringPoint_of_le_neg hr (by
      have : (n : ℝ) + 1 ≤ j := by exact_mod_cast hj
      linarith [hx.2])
  have heq : ringPoint (8 * x - 2 * n) (ringRadius t) =
      sidePoint (8 * (x - n / 4)) (ringRadius t) := by
    rw [show 8 * x - 2 * n = 8 * (x - n / 4) by ring]
    exact ringPoint_of_mem hr ⟨by linarith, by linarith⟩
  have e : ∀ j : Fin 5, ringPoint (8 * x - 2 * j) (ringRadius t) = if j < n then ringRadius t else
      if n < j then -ringRadius t else sidePoint (8 * (x - n / 4)) (ringRadius t) := fun j => by
    split_ifs with h1 h2
    · exact hlt j h1
    · exact hgt j h2
    · rw [le_antisymm (not_lt.1 h2) (not_lt.1 h1), heq]
  rw [ringTime, Finset.sum_congr rfl fun j _ => congrArg (· / _) (e j)]
  generalize sidePoint (8 * (x - n / 4)) (ringRadius t) = p
  generalize ringRadius t = r at hr0
  fin_cases n <;> simp [Fin.sum_univ_succ] <;> field_simp <;> ring

/-- Every time belongs to a side. -/
theorem exists_side (hx : x ∈ Icc (0 : ℝ) 1) : ∃ n : Fin 5, |x - n / 4| ≤ 1 / 8 := by
  have key : ∀ n : Fin 5, (n : ℝ) / 4 - 1 / 8 ≤ x → x ≤ n / 4 + 1 / 8 → |x - n / 4| ≤ 1 / 8 :=
    fun n h h' => abs_le.2 ⟨by linarith, by linarith⟩
  rcases le_total x (1 / 8) with h1 | h1
  · exact ⟨0, key 0 (by norm_num; linarith [hx.1]) (by norm_num; linarith)⟩
  rcases le_total x (3 / 8) with h2 | h2
  · exact ⟨1, key 1 (by norm_num; linarith) (by norm_num; linarith)⟩
  rcases le_total x (5 / 8) with h3 | h3
  · exact ⟨2, key 2 (by norm_num; linarith) (by norm_num; linarith)⟩
  rcases le_total x (7 / 8) with h4 | h4
  · exact ⟨3, key 3 (by norm_num; linarith) (by norm_num; linarith)⟩
  · exact ⟨4, key 4 (by norm_num; linarith) (by norm_num; linarith [hx.2])⟩

/-- The sides of the rim. -/
theorem rim_side (s : ℝ) : (s ∈ Icc (0 : ℝ) (1 / 4) → rim s = ⟨4 * s, 0⟩) ∧
    (s ∈ Icc (1 / 4 : ℝ) (1 / 2) → rim s = ⟨1, 4 * s - 1⟩) ∧
    (s ∈ Icc (1 / 2 : ℝ) (3 / 4) → rim s = ⟨3 - 4 * s, 1⟩) ∧
    (s ∈ Icc (3 / 4 : ℝ) 1 → rim s = ⟨0, 4 - 4 * s⟩) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> unfold rim <;> split_ifs <;>
    apply Complex.ext <;> simp only <;> linarith [h.1, h.2]

/-- The rim after one turn at most. -/
theorem rim_fract_of_le {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : rim (Int.fract s) = rim s := by
  rcases hs.2.eq_or_lt with rfl | h
  · rw [Int.fract_one, (rim_side 0).1 (by norm_num), (rim_side 1).2.2.2 (by norm_num)]
    norm_num
  · rw [Int.fract_eq_self.2 ⟨hs.1, h⟩]

/-- The rim in the second turn. -/
theorem rim_fract_of_ge {s : ℝ} (hs : s ∈ Ico (1 : ℝ) 2) : rim (Int.fract s) = rim (s - 1) := by
  rw [show Int.fract s = s - 1 from Int.fract_eq_iff.2
    ⟨by linarith [hs.1], by linarith [hs.2], 1, by simp⟩]

/-- **The circles of the ring are rims**: the circle at the height `t`, run through
counterclockwise from the middle of the upper side on. -/
theorem squareRing_neg (hx : x ∈ Icc (0 : ℝ) 1) : squareRing (proj ⟨-x, t⟩) =
    AffineMap.homothety squareCentre (ringRadius t) (rim (Int.fract (5 / 8 + ringTime t x))) := by
  obtain ⟨n, hn⟩ := exists_side hx
  have hr := ringRadius_mem_Icc t
  have hr0 : 0 < ringRadius t := by linarith [hr.1]
  have hp := abs_le.1 (abs_sidePoint_le hr hn)
  have hneg := sidePoint_neg (u := 8 * (x - n / 4)) hr.1
  -- the place on the side
  obtain ⟨q, hq, hqp⟩ : ∃ q, q ∈ Icc (-(1 / 8) : ℝ) (1 / 8) ∧
      sidePoint (8 * (x - n / 4)) (ringRadius t) = 8 * ringRadius t * q := by
    refine ⟨sidePoint (8 * (x - n / 4)) (ringRadius t) / (8 * ringRadius t), ⟨?_, ?_⟩, by
      field_simp⟩
    · rw [le_div_iff₀ (by positivity)]
      linarith [hp.1]
    · rw [div_le_iff₀ (by positivity)]
      linarith [hp.2]
  have hT : ringTime t x = n / 4 + q := by
    rw [ringTime_eq n hn, hqp]
    field_simp
  have key : ∀ (j : Fin 4) (m : ℤ), -(n : ℝ) / 4 = m + j / 4 → squareRing (proj ⟨-x, t⟩) =
      squareCentre + (-Complex.I) ^ (j : ℕ) / 2 * ⟨-(8 * ringRadius t * q), ringRadius t⟩ :=
    fun j m h => by
      have e : -x - (m + j / 4) = -(x - n / 4) := by linarith
      rw [squareRing_proj j m t (by rwa [e, abs_neg]), e, mul_neg, hneg, hqp]
  rw [hT, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
  generalize ringRadius t = r at key
  obtain ⟨h1, h2⟩ := hq
  fin_cases n
  · rw [key 0 0 (by simp), rim_fract_of_le ⟨by simp; linarith, by simp; linarith⟩,
      (rim_side _).2.2.1 ⟨by simp; linarith, by simp; linarith⟩]
    apply Complex.ext <;> simp [squareCentre] <;> ring
  · rw [key 3 (-1) (by norm_num), rim_fract_of_le ⟨by simp; linarith, by simp; linarith⟩,
      (rim_side _).2.2.2 ⟨by simp; linarith, by simp; linarith⟩]
    apply Complex.ext <;> simp [squareCentre, pow_succ] <;> ring
  · rw [key 2 (-1) (by norm_num), rim_fract_of_ge ⟨by simp; linarith, by simp; linarith⟩,
      (rim_side _).1 ⟨by simp; linarith, by simp; linarith⟩]
    apply Complex.ext <;> simp [squareCentre, pow_succ] <;> ring
  · rw [key 1 (-1) (by norm_num), rim_fract_of_ge ⟨by simp; linarith, by simp; linarith⟩,
      (rim_side _).2.1 ⟨by simp; linarith, by simp; linarith⟩]
    apply Complex.ext <;> simp [squareCentre, pow_succ] <;> ring
  · rw [key 0 (-1) (by norm_num), rim_fract_of_ge ⟨by simp; linarith, by simp; linarith⟩,
      (rim_side _).2.2.1 ⟨by simp; linarith, by simp; linarith⟩]
    apply Complex.ext <;> simp [squareCentre] <;> ring

/-- The change of the time is continuous. -/
theorem continuous_ringTime : Continuous (ringTime t) := by
  refine continuous_const.add (continuous_finsetSum _ fun j _ => ?_)
  exact (continuous_ringPoint.comp (((continuous_const.mul continuous_id).sub
    continuous_const).prodMk continuous_const)).div_const _

/-- The change of the time starts at zero. -/
theorem ringTime_zero : ringTime t 0 = 0 := by
  have h := sidePoint_neg (u := 0) (ringRadius_mem_Icc t).1
  rw [neg_zero] at h
  rw [ringTime_eq 0 (by norm_num)]
  simp
  left
  linarith

/-- The change of the time ends at one. -/
theorem ringTime_one : ringTime t 1 = 1 := by
  have h := sidePoint_neg (u := 0) (ringRadius_mem_Icc t).1
  rw [neg_zero] at h
  have h0 : sidePoint 0 (ringRadius t) = 0 := by linarith
  rw [ringTime_eq 4 (by norm_num)]
  norm_num [h0]

/-- **The change of the time is increasing.** -/
theorem strictMonoOn_ringTime : StrictMonoOn (ringTime t) (Icc 0 1) := by
  have hr := ringRadius_mem_Icc t
  have hm : Monotone (ringTime t) := fun x y h => by
    refine add_le_add_right (Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_right ?_ ?_) _
    · exact max_le_max_left _ (min_le_min_left _ ((strictMono_sidePoint _).monotone (by linarith)))
    · linarith [hr.1]
  refine (hm.monotoneOn _).strictMonoOn_iff_injOn.2 fun x hx y hy h => ?_
  have e : squareRing (proj ⟨-x, t⟩) = squareRing (proj ⟨-y, t⟩) := by
    rw [squareRing_neg hx, squareRing_neg hy, h]
  obtain ⟨⟨m, hm⟩, -⟩ := proj_eq_iff.1 (injective_squareRing e)
  simp only at hm
  have h1 : (m : ℝ) ≤ 1 := by linarith [hx.1, hy.2]
  have h2 : (-1 : ℝ) ≤ m := by linarith [hx.2, hy.1]
  have h1 : m ≤ 1 := by exact_mod_cast h1
  have h2 : -1 ≤ m := by exact_mod_cast h2
  obtain rfl | rfl | rfl : m = -1 ∨ m = 0 ∨ m = 1 := by omega
  · obtain rfl : x = 1 := by push_cast at hm; linarith [hx.2, hy.1]
    obtain rfl : y = 0 := by push_cast at hm; linarith
    rw [ringTime_zero, ringTime_one] at h
    norm_num at h
  · push_cast at hm
    linarith
  · obtain rfl : y = 1 := by push_cast at hm; linarith [hy.2, hx.1]
    obtain rfl : x = 0 := by push_cast at hm; linarith
    rw [ringTime_zero, ringTime_one] at h
    norm_num at h

end Published5.StringNet
