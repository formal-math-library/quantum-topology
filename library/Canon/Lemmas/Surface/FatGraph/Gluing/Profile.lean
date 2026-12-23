/-
Contours read along a line in which every corner has room for the end of a tree.
-/
import Canon.Lemmas.Surface.Collar.TreeCone
import Canon.Lemmas.Surface.FatGraph.Gluing.ContourGerm

/-!
# Profiles

A contour on the circles of a permutation is read along a line on which every arc has the length
`2` and the corners are the even points.  Round a corner which is no peak half a unit on each
side stands for the corner alone.  The profile is the height there, raised near each corner to
one common top, so that every corner is a leaf of the tree of the profile, and apart from the
new edges which this grows at the corners that are no peaks it is the tree of the contour.

These are auxiliary definitions for the proof of the classification of mapping classes; none of
them is a notion of a source.

## Main definitions

* `Surface.Contour.Tips`: a radius of the tips and a common top.
* `Surface.Contour.profilePos`, `Surface.Contour.Tips.profile`: the place on the arcs and the
  height of a point of the line.

## Main results

* `Surface.Contour.Tips.isHeight_profile`.
* `Surface.Contour.Tips.lineRel_of_tie`, `Surface.Contour.Tips.tie_of_lineRel`.
-/

noncomputable section

open Set Filter Function
open scoped Topology Classical

namespace Surface

namespace Contour

variable {D : Type} {π : Equiv.Perm D} {ℓ : D → ℝ}

/-- The place of the start of the arc `k` steps away, forwards or backwards. -/
def arcStart (π : Equiv.Perm D) (ℓ : D → ℝ) (d : D) (k : ℤ) : ℝ :=
  arcSum π ℓ d (k % orderOf π).toNat + (k / orderOf π : ℤ) * linePeriod π ℓ d

/-- `0` up to `c`, then linear up to `1` at `1`. -/
def ramp (c v : ℝ) : ℝ :=
  max 0 ((v - c) / (1 - c))

variable (c : Contour π ℓ)

/-- The share of half an arc which stands for the corner at its end alone. -/
def collapse (e : D) : ℝ :=
  if c.IsPeak e then 0 else 1 / 2

/-- The place of the point `v` of the block of a corner, seen from the corner. -/
def cornerShift (e : D) (v : ℝ) : ℝ :=
  ℓ e / 2 * ramp (c.collapse e) v - ℓ (π⁻¹ e) / 2 * ramp (c.collapse e) (-v)

/-- The corner of the block of a point of the line. -/
def blockIndex (U : ℝ) : ℤ :=
  ⌊(U + 1) / 2⌋

/-- The place on the arcs of a point of the line. -/
def profilePos (d : D) (U : ℝ) : ℝ :=
  arcStart π ℓ d (blockIndex U) +
    c.cornerShift ((π ^ blockIndex U) d) (U - 2 * blockIndex U)

/-- A radius on which every peak is a tent, less than half an arc, and a height above all. -/
structure Tips where
  /-- The radius of the tips. -/
  radius : ℝ
  /-- The common top. -/
  top : ℝ
  radius_pos : 0 < radius
  two_radius_lt : ∀ d, 2 * radius < ℓ d
  tent : ∀ d, c.IsPeak d → ∀ t, |t| ≤ radius → c.height d t = c.height d 0 - |t|
  height_lt : ∀ d t, c.height d t < top

variable {c}

/-- How far the point of a block is lifted towards the top. -/
def Tips.lift (T : c.Tips) (e : D) (v : ℝ) : ℝ :=
  if c.IsPeak e then max 0 (1 - |c.cornerShift e v| / T.radius) else max 0 (1 - 2 * |v|)

/-- The height in the block of a corner. -/
def Tips.blockHeight (T : c.Tips) (e : D) (v : ℝ) : ℝ :=
  c.height e (c.cornerShift e v) + (T.top - c.height e 0) * T.lift e v

/-- The height along the line. -/
def Tips.profile (T : c.Tips) (d : D) (U : ℝ) : ℝ :=
  T.blockHeight ((π ^ blockIndex U) d) (U - 2 * blockIndex U)

/-- A point of the line is in the tip of its block. -/
def Tips.InTip (T : c.Tips) (d : D) (U : ℝ) : Prop :=
  0 < T.lift ((π ^ blockIndex U) d) (U - 2 * blockIndex U)

/-! ### Ramps and blocks -/

theorem ramp_one {c : ℝ} (hc : c < 1) : ramp c 1 = 1 := by
  rw [ramp, div_self (by linarith), max_eq_right zero_le_one]

theorem ramp_of_le {c v : ℝ} (hc : c < 1) (hv : v ≤ c) : ramp c v = 0 :=
  max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem ramp_mono {c : ℝ} (hc : c < 1) {v w : ℝ} (h : v ≤ w) : ramp c v ≤ ramp c w :=
  max_le_max le_rfl (div_le_div_of_nonneg_right (by linarith) (by linarith))

theorem ramp_pos_iff {c v : ℝ} (hc : c < 1) : 0 < ramp c v ↔ c < v := by
  simp [ramp, hc, sub_pos]

variable (c)

theorem collapse_mem (e : D) : c.collapse e ∈ Icc (0 : ℝ) (1 / 2) := by
  unfold collapse
  split_ifs <;> norm_num

theorem collapse_lt_one (e : D) : c.collapse e < 1 :=
  (c.collapse_mem e).2.trans_lt (by norm_num)

theorem cornerShift_one (e : D) : c.cornerShift e 1 = ℓ e / 2 := by
  rw [cornerShift, ramp_one (c.collapse_lt_one e),
    ramp_of_le (c.collapse_lt_one e) (by linarith [(c.collapse_mem e).1])]
  ring

theorem cornerShift_neg_one (e : D) : c.cornerShift e (-1) = -(ℓ (π⁻¹ e) / 2) := by
  rw [cornerShift, neg_neg, ramp_one (c.collapse_lt_one e),
    ramp_of_le (c.collapse_lt_one e) (by linarith [(c.collapse_mem e).1])]
  ring

theorem cornerShift_zero (e : D) : c.cornerShift e 0 = 0 := by
  rw [cornerShift, neg_zero, ramp_of_le (c.collapse_lt_one e) (c.collapse_mem e).1]
  ring

theorem cornerShift_of_collapsed {e : D} (hp : ¬ c.IsPeak e) {v : ℝ} (hv : |v| ≤ 1 / 2) :
    c.cornerShift e v = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hv
  rw [cornerShift, show c.collapse e = 1 / 2 from if_neg hp, ramp_of_le (by norm_num) h2,
    ramp_of_le (by norm_num) (by linarith)]
  ring

theorem cornerShift_mono (hℓ : ∀ d, 0 < ℓ d) (e : D) : Monotone (c.cornerShift e) := by
  intro v w h
  have := mul_le_mul_of_nonneg_left (ramp_mono (c.collapse_lt_one e) h) (half_pos (hℓ e)).le
  have := mul_le_mul_of_nonneg_left (ramp_mono (c.collapse_lt_one e) (neg_le_neg h))
    (half_pos (hℓ (π⁻¹ e))).le
  simp only [cornerShift]
  linarith

theorem cornerShift_eq_zero_iff (hℓ : ∀ d, 0 < ℓ d) (e : D) (v : ℝ) :
    c.cornerShift e v = 0 ↔ |v| ≤ c.collapse e := by
  have hc := c.collapse_lt_one e
  have hc0 := (c.collapse_mem e).1
  constructor
  · intro h
    rw [abs_le]
    constructor <;> by_contra hlt <;> rw [not_le] at hlt
    · have := (ramp_pos_iff (v := -v) hc).2 (by linarith)
      rw [cornerShift, ramp_of_le hc (show v ≤ c.collapse e by linarith)] at h
      linarith [mul_pos (half_pos (hℓ (π⁻¹ e))) this]
    · have := (ramp_pos_iff (v := v) hc).2 hlt
      rw [cornerShift, ramp_of_le hc (show -v ≤ c.collapse e by linarith)] at h
      linarith [mul_pos (half_pos (hℓ e)) this]
  · intro h
    obtain ⟨h1, h2⟩ := abs_le.1 h
    rw [cornerShift, ramp_of_le hc h2, ramp_of_le hc (by linarith)]
    ring

theorem continuous_cornerShift (e : D) : Continuous (c.cornerShift e) := by
  unfold cornerShift ramp
  fun_prop

theorem blockIndex_eq {k : ℤ} {v : ℝ} (hv : v ∈ Ico (-1 : ℝ) 1) :
    blockIndex (2 * k + v) = k :=
  Int.floor_eq_iff.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩

theorem blockIndex_spec (U : ℝ) : U - 2 * blockIndex U ∈ Ico (-1 : ℝ) 1 := by
  have h1 := Int.floor_le ((U + 1) / 2)
  have h2 := Int.lt_floor_add_one ((U + 1) / 2)
  constructor <;> simp only [blockIndex] <;> linarith

variable [Finite D]

theorem exists_mod_div (π : Equiv.Perm D) (k : ℤ) : ∃ (r : ℕ) (q : ℤ),
    r < orderOf π ∧ k = r + q * orderOf π ∧ r = (k % orderOf π).toNat ∧ q = k / orderOf π := by
  have hN := orderOf_pos π
  have h0 : 0 ≤ k % (orderOf π : ℤ) := Int.emod_nonneg _ (by omega)
  have h1 : k % (orderOf π : ℤ) < orderOf π := Int.emod_lt_of_pos _ (by omega)
  have h2 := Int.emod_add_mul_ediv k (orderOf π : ℤ)
  exact ⟨_, _, by omega, by rw [Int.toNat_of_nonneg h0, mul_comm]; linarith, rfl, rfl⟩

theorem zpow_apply_eq (π : Equiv.Perm D) (d : D) (k : ℤ) :
    (π ^ k) d = (π ^ (k % orderOf π).toNat) d := by
  rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by
    have := orderOf_pos π; omega)), zpow_mod_orderOf]

theorem arcStart_eq (d : D) (r : ℕ) (q : ℤ) (hr : r < orderOf π) :
    arcStart π ℓ d (r + q * orderOf π) = arcSum π ℓ d r + q * linePeriod π ℓ d := by
  have hN : (orderOf π : ℤ) ≠ 0 := by have := orderOf_pos π; omega
  rw [arcStart, Int.add_mul_emod_self_right, Int.add_mul_ediv_right _ _ hN,
    Int.emod_eq_of_lt (by omega) (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega)]
  simp

omit [Finite D] in
theorem arcStart_zero (d : D) : arcStart π ℓ d 0 = 0 := by
  simp [arcStart, arcSum]

theorem arcStart_add_one (d : D) (k : ℤ) :
    arcStart π ℓ d (k + 1) = arcStart π ℓ d k + ℓ ((π ^ k) d) := by
  obtain ⟨r, q, hr, rfl, hr', -⟩ := exists_mod_div π k
  rw [arcStart_eq d r q hr, zpow_apply_eq π d, ← hr']
  rcases (Nat.succ_le_of_lt hr).lt_or_eq with h | h
  · rw [show (r : ℤ) + q * orderOf π + 1 = ((r + 1 : ℕ) : ℤ) + q * orderOf π by push_cast; ring,
      arcStart_eq d (r + 1) q h, arcSum_succ]
    ring
  · have e : (r : ℤ) + 1 = orderOf π := by exact_mod_cast h
    rw [show (r : ℤ) + q * orderOf π + 1 = ((0 : ℕ) : ℤ) + (q + 1) * orderOf π by
      push_cast; linarith, arcStart_eq d 0 (q + 1) (orderOf_pos π)]
    have h2 : arcSum π ℓ d (r + 1) = linePeriod π ℓ d := by
      rw [linePeriod, ← h]
    rw [arcSum_succ] at h2
    simp only [arcSum, Finset.range_zero, Finset.sum_empty, Int.cast_add, Int.cast_one] at *
    linarith

theorem arcStart_add (d : D) (m k : ℤ) :
    arcStart π ℓ d (m + k) = arcStart π ℓ d m + arcStart π ℓ ((π ^ m) d) k := by
  induction k using Int.induction_on with
  | zero => simp [arcStart_zero]
  | succ k ih =>
    rw [← add_assoc, arcStart_add_one, arcStart_add_one, ih, ← Equiv.Perm.mul_apply, ← zpow_add,
      add_comm (k : ℤ) m]
    ring
  | pred k ih =>
    have h1 := arcStart_add_one (π := π) (ℓ := ℓ) d (m + (-(k : ℤ) - 1))
    have h2 := arcStart_add_one (π := π) (ℓ := ℓ) ((π ^ m) d) (-(k : ℤ) - 1)
    rw [← Equiv.Perm.mul_apply, ← zpow_add, add_comm (-(k : ℤ) - 1) m] at h2
    rw [show m + (-(k : ℤ) - 1) + 1 = m + -k by ring] at h1
    rw [show -(k : ℤ) - 1 + 1 = -k by ring] at h2
    linarith

theorem arcStart_orderOf (d : D) (j : ℤ) :
    arcStart π ℓ d (j * orderOf π) = j * linePeriod π ℓ d := by
  have := arcStart_eq (π := π) (ℓ := ℓ) d 0 j (orderOf_pos π)
  simpa [arcSum] using this

theorem strictMono_arcStart (hℓ : ∀ d, 0 < ℓ d) (d : D) : StrictMono (arcStart π ℓ d) :=
  strictMono_int_of_lt_succ fun k => by
    rw [arcStart_add_one]
    linarith [hℓ ((π ^ k) d)]

theorem height_zpow (d : D) (k : ℤ) (t : ℝ) :
    c.height ((π ^ k) d) t = c.height d (arcStart π ℓ d k + t) := by
  rw [zpow_apply_eq π d k, ← c.height_lift d (k % orderOf π).toNat (k / orderOf π) t, arcStart,
    add_right_comm]

omit [Finite D] in
theorem zpow_inv_apply (d : D) (k : ℤ) : π⁻¹ ((π ^ k) d) = (π ^ (k - 1)) d := by
  rw [sub_eq_neg_add, zpow_add, zpow_neg_one]
  rfl

theorem profilePos_eq {d : D} {k : ℤ} {v : ℝ} (hv : v ∈ Icc (-1 : ℝ) 1) :
    c.profilePos d (2 * k + v) = arcStart π ℓ d k + c.cornerShift ((π ^ k) d) v := by
  rcases hv.2.eq_or_lt with rfl | hlt
  · rw [profilePos, show (2 : ℝ) * k + 1 = 2 * (k + 1 : ℤ) + (-1) by push_cast; ring,
      blockIndex_eq ⟨le_rfl, by norm_num⟩, add_sub_cancel_left, cornerShift_neg_one,
      zpow_inv_apply, add_sub_cancel_right, cornerShift_one, arcStart_add_one]
    ring
  · rw [profilePos, blockIndex_eq ⟨hv.1, hlt⟩, add_sub_cancel_left]

theorem profilePos_add_period (d : D) (U : ℝ) (j : ℤ) :
    c.profilePos d (U + j * (2 * orderOf π)) =
      c.profilePos d U + j * linePeriod π ℓ d := by
  have hv := blockIndex_spec U
  have e : U + j * (2 * orderOf π) =
      2 * (blockIndex U + j * orderOf π : ℤ) + (U - 2 * blockIndex U) := by
    push_cast; ring
  rw [e, c.profilePos_eq ⟨hv.1, hv.2.le⟩, profilePos, add_comm (blockIndex U), arcStart_add,
    arcStart_orderOf]
  have hpow : π ^ (j * (orderOf π : ℤ)) = 1 := by
    rw [mul_comm, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
  rw [zpow_add, hpow, one_mul]
  simp only [Equiv.Perm.one_apply]
  ring

/-- Continuity on the line from continuity on the blocks. -/
theorem continuous_of_blocks {X : Type*} [TopologicalSpace X] {f : ℝ → X}
    (h : ∀ k : ℤ, ContinuousOn f (Icc (2 * k - 1 : ℝ) (2 * k + 1))) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have h1 := Int.floor_le (x / 2)
  have h2 := Int.lt_floor_add_one (x / 2)
  have := (h ⌊x / 2⌋).union_of_isClosed (h (⌊x / 2⌋ + 1)) isClosed_Icc isClosed_Icc
  refine this.continuousAt (mem_of_superset
    (Icc_mem_nhds (a := 2 * (⌊x / 2⌋ : ℝ) - 1) (b := 2 * (⌊x / 2⌋ : ℝ) + 3) (by linarith)
      (by linarith)) fun y hy => ?_)
  push_cast
  rcases le_or_gt y (2 * (⌊x / 2⌋ : ℝ) + 1) with h' | h'
  · exact .inl ⟨hy.1, h'⟩
  · exact .inr ⟨by linarith, by linarith [hy.2]⟩

theorem continuous_profilePos (d : D) : Continuous (c.profilePos d) := by
  refine continuous_of_blocks fun k => ?_
  refine ((continuous_const (y := arcStart π ℓ d k)).add
    ((c.continuous_cornerShift ((π ^ k) d)).comp
      (continuous_id.sub (continuous_const (y := 2 * (k : ℝ)))))).continuousOn.congr
    fun U hU => ?_
  rw [show U = 2 * k + (U - 2 * k) by ring,
    c.profilePos_eq ⟨by linarith [hU.1], by linarith [hU.2]⟩]
  simp

omit [Finite D] in
theorem profilePos_mem_block (hℓ : ∀ d, 0 < ℓ d) (d : D) (U : ℝ) :
    c.profilePos d U ∈ Icc (arcStart π ℓ d (blockIndex U) - ℓ ((π ^ (blockIndex U - 1)) d) / 2)
      (arcStart π ℓ d (blockIndex U) + ℓ ((π ^ blockIndex U) d) / 2) := by
  obtain ⟨h1, h2⟩ := blockIndex_spec U
  have m1 := c.cornerShift_mono hℓ ((π ^ blockIndex U) d) h1
  have m2 := c.cornerShift_mono hℓ ((π ^ blockIndex U) d) h2.le
  rw [cornerShift_neg_one, zpow_inv_apply] at m1
  rw [cornerShift_one] at m2
  simp only [profilePos, mem_Icc]
  constructor <;> linarith

theorem monotone_profilePos (hℓ : ∀ d, 0 < ℓ d) (d : D) : Monotone (c.profilePos d) := by
  intro U V hUV
  have hk : blockIndex U ≤ blockIndex V := Int.floor_le_floor (by linarith)
  rcases hk.eq_or_lt with e | hlt
  · simp only [profilePos, e]
    linarith [c.cornerShift_mono hℓ ((π ^ blockIndex V) d)
      (sub_le_sub_right hUV (2 * (blockIndex V : ℝ)))]
  · have a1 := (c.profilePos_mem_block hℓ d U).2
    have a2 := (c.profilePos_mem_block hℓ d V).1
    have m := (strictMono_arcStart (π := π) hℓ d).monotone
      (show blockIndex U + 1 ≤ blockIndex V from hlt)
    have m' := (strictMono_arcStart (π := π) hℓ d).monotone
      (show blockIndex U ≤ blockIndex V - 1 by omega)
    have s1 := arcStart_add_one (π := π) (ℓ := ℓ) d (blockIndex U)
    have s2 := arcStart_add_one (π := π) (ℓ := ℓ) d (blockIndex V - 1)
    rw [sub_add_cancel] at s2
    linarith

theorem exists_profilePos_eq (hℓ : ∀ d, 0 < ℓ d) (d : D) (x : ℝ) :
    ∃ U, c.profilePos d U = x := by
  have hL := linePeriod_pos hℓ (π := π) d
  set j := ⌊(x - c.profilePos d 0) / linePeriod π ℓ d⌋
  have h1 := (le_div_iff₀ hL).1 (Int.floor_le ((x - c.profilePos d 0) / linePeriod π ℓ d))
  have h2 := (div_lt_iff₀ hL).1
    (Int.lt_floor_add_one ((x - c.profilePos d 0) / linePeriod π ℓ d))
  have e := fun i : ℤ => by simpa using c.profilePos_add_period d 0 i
  obtain ⟨U, -, hU⟩ := intermediate_value_Icc (a := (j : ℝ) * (2 * orderOf π))
    (b := ((j + 1 : ℤ) : ℝ) * (2 * orderOf π))
    (mul_le_mul_of_nonneg_right (by simp) (by positivity))
    (c.continuous_profilePos d).continuousOn
    (show x ∈ Icc _ _ by rw [e, e]; push_cast; constructor <;> linarith)
  exact ⟨U, hU⟩

/-- A radius of tips and a top exist. -/
theorem exists_tips (hℓ : ∀ d, 0 < ℓ d) : Nonempty c.Tips := by
  have key : ∀ d, ∃ ε > 0, c.IsPeak d → ∀ t, |t| ≤ ε → c.height d t = c.height d 0 - |t| := by
    intro d
    by_cases hp : c.IsPeak d
    · obtain ⟨a, ha, s, hs, hr⟩ := c.exists_slope_right hℓ d 0
      obtain ⟨b, hb, s', hs', hl⟩ := c.exists_slope_left hℓ d 0
      obtain ⟨e, he, hmax⟩ := Metric.eventually_nhds_iff.1 hp
      set t₀ := min (min a b) (e / 2)
      have ht₀ : 0 < t₀ := lt_min (lt_min ha hb) (half_pos he)
      have hta : t₀ ≤ a := (min_le_left _ _).trans (min_le_left _ _)
      have htb : t₀ ≤ b := (min_le_left _ _).trans (min_le_right _ _)
      have hte : t₀ < e := (min_le_right _ _).trans_lt (half_lt_self he)
      obtain rfl : s = -1 := hs.resolve_left fun h => by
        have h1 := hmax (y := 0 + t₀) (by simpa [abs_of_pos ht₀] using hte)
        rw [hr t₀ ⟨ht₀.le, hta⟩, h] at h1
        linarith
      obtain rfl : s' = -1 := hs'.resolve_left fun h => by
        have h1 := hmax (y := 0 - t₀) (by simpa [abs_of_pos ht₀] using hte)
        rw [hl t₀ ⟨ht₀.le, htb⟩, h] at h1
        linarith
      refine ⟨min a b, lt_min ha hb, fun _ t ht => ?_⟩
      rcases le_total 0 t with h | h
      · have := hr t ⟨h, (le_abs_self t).trans (ht.trans (min_le_left _ _))⟩
        rw [zero_add] at this
        rw [this, abs_of_nonneg h]
        ring
      · have := hl (-t) ⟨by linarith, (neg_le_abs t).trans (ht.trans (min_le_right _ _))⟩
        rw [zero_sub, neg_neg] at this
        rw [this, abs_of_nonpos h]
        ring
    · exact ⟨1, one_pos, fun h => absurd h hp⟩
  choose ε hε hεt using key
  cases nonempty_fintype D
  set A : Finset ℝ := insert 1 ((Finset.univ.image ε) ∪ (Finset.univ.image fun d => ℓ d / 3))
  have hA : ∀ x ∈ A, 0 < x := by
    simp only [A, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    rintro x (rfl | ⟨d, rfl⟩ | ⟨d, rfl⟩)
    exacts [one_pos, hε d, div_pos (hℓ d) three_pos]
  obtain ⟨M, hM⟩ : ∃ M, ∀ d t, c.height d t < M := by
    have : ∀ d, BddAbove (range (c.height d)) := fun d =>
      ((c.periodic_height d).compact_of_continuous (linePeriod_pos hℓ d).ne'
        (c.line hℓ d).continuous_f).bddAbove
    choose B hB using this
    obtain ⟨M, hM⟩ := Finset.bddAbove (Finset.univ.image B)
    exact ⟨M + 1, fun d t => ((hB d ⟨t, rfl⟩).trans
      (hM (Finset.mem_image_of_mem B (Finset.mem_univ d)))).trans_lt (lt_add_one M)⟩
  refine ⟨⟨A.min' (Finset.insert_nonempty _ _), M, hA _ (Finset.min'_mem _ _), fun d => ?_,
    fun d hd t ht => hεt d hd t (ht.trans (Finset.min'_le _ _ ?_)), hM⟩⟩
  · have := Finset.min'_le A (ℓ d / 3) (by simp [A])
    linarith [hℓ d]
  · simp [A]

/-! ### The profile -/

variable {c} (T : c.Tips) (hℓ : ∀ d, 0 < ℓ d)

namespace Tips

omit [Finite D] in
theorem lift_nonneg (e : D) (v : ℝ) : 0 ≤ T.lift e v := by
  unfold lift
  split_ifs <;> exact le_max_left _ _

omit [Finite D] in
theorem lift_one (e : D) : T.lift e 1 = 0 ∧ T.lift e (-1) = 0 := by
  have h1 := T.two_radius_lt e
  have h2 := T.two_radius_lt (π⁻¹ e)
  have hr := T.radius_pos
  unfold lift
  split_ifs
  · rw [cornerShift_one, cornerShift_neg_one, abs_neg, abs_of_pos (by linarith),
      abs_of_pos (by linarith)]
    constructor <;> refine max_eq_left (sub_nonpos.2 ?_) <;> rw [le_div_iff₀ hr] <;> linarith
  · norm_num

omit [Finite D] in
theorem lift_zero (e : D) : T.lift e 0 = 1 := by
  unfold lift
  split_ifs <;> simp [cornerShift_zero]

omit [Finite D] in
theorem top_sub_pos (e : D) : 0 < T.top - c.height e 0 :=
  sub_pos.2 (T.height_lt e 0)

theorem profile_eq {d : D} {k : ℤ} {v : ℝ} (hv : v ∈ Icc (-1 : ℝ) 1) :
    T.profile d (2 * k + v) = T.blockHeight ((π ^ k) d) v := by
  rcases hv.2.eq_or_lt with rfl | hlt
  · rw [profile, show (2 : ℝ) * k + 1 = 2 * (k + 1 : ℤ) + (-1) by push_cast; ring,
      blockIndex_eq ⟨le_rfl, by norm_num⟩, add_sub_cancel_left]
    simp only [blockHeight, (T.lift_one _).1, (T.lift_one _).2, mul_zero, add_zero,
      cornerShift_one, cornerShift_neg_one, zpow_inv_apply, add_sub_cancel_right, c.height_zpow,
      arcStart_add_one]
    ring_nf
  · rw [profile, blockIndex_eq ⟨hv.1, hlt⟩, add_sub_cancel_left]

theorem profile_zpow (d : D) (n : ℤ) (U : ℝ) :
    T.profile ((π ^ n) d) U = T.profile d (U + 2 * n) := by
  obtain ⟨h1, h2⟩ := blockIndex_spec U
  rw [show U + 2 * n = 2 * (blockIndex U + n : ℤ) + (U - 2 * blockIndex U) by push_cast; ring,
    T.profile_eq ⟨h1, h2.le⟩, profile, ← Equiv.Perm.mul_apply, ← zpow_add]

theorem profilePos_zpow (c : Contour π ℓ) (d : D) (n : ℤ) (U : ℝ) :
    c.profilePos d (U + 2 * n) = arcStart π ℓ d n + c.profilePos ((π ^ n) d) U := by
  obtain ⟨h1, h2⟩ := blockIndex_spec U
  rw [show U + 2 * n = 2 * (n + blockIndex U : ℤ) + (U - 2 * blockIndex U) by push_cast; ring,
    c.profilePos_eq ⟨h1, h2.le⟩, profilePos, arcStart_add, ← Equiv.Perm.mul_apply, ← zpow_add,
    add_comm (blockIndex U) n]
  ring

theorem profile_eq_height_add (d : D) (U : ℝ) : T.profile d U =
    c.height d (c.profilePos d U) + (T.top - c.height ((π ^ blockIndex U) d) 0) *
      T.lift ((π ^ blockIndex U) d) (U - 2 * blockIndex U) := by
  simp only [profile, blockHeight, profilePos, c.height_zpow]

theorem height_le_profile (d : D) (U : ℝ) : c.height d (c.profilePos d U) ≤ T.profile d U := by
  rw [T.profile_eq_height_add]
  exact le_add_of_nonneg_right (mul_nonneg (T.top_sub_pos _).le (T.lift_nonneg _ _))

theorem profile_of_not_inTip {d : D} {U : ℝ} (h : ¬ T.InTip d U) :
    T.profile d U = c.height d (c.profilePos d U) := by
  rw [T.profile_eq_height_add, le_antisymm (not_lt.1 h) (T.lift_nonneg _ _), mul_zero, add_zero]

omit [Finite D] in
/-- Only the corners reach the top. -/
theorem profile_lt_top (d : D) {U : ℝ} (h : ∀ k : ℤ, U ≠ 2 * k) (hℓ : ∀ d, 0 < ℓ d) :
    T.profile d U < T.top := by
  set e := (π ^ blockIndex U) d
  set v := U - 2 * blockIndex U
  have hv : v ≠ 0 := sub_ne_zero.2 (h _)
  show T.blockHeight e v < T.top
  rcases (T.lift_nonneg e v).eq_or_lt with h0 | h0
  · rw [blockHeight, ← h0, mul_zero, add_zero]
    exact T.height_lt _ _
  have hlt : T.lift e v < 1 := by
    by_cases hp : c.IsPeak e
    · have hne : c.cornerShift e v ≠ 0 := fun h' => by
        have := (c.cornerShift_eq_zero_iff hℓ e v).1 h'
        rw [show c.collapse e = 0 from if_pos hp] at this
        exact hv (abs_nonpos_iff.1 this)
      rw [lift, if_pos hp]
      exact max_lt one_pos (sub_lt_self _ (div_pos (abs_pos.2 hne) T.radius_pos))
    · rw [lift, if_neg hp]
      exact max_lt one_pos (sub_lt_self _ (mul_pos two_pos (abs_pos.2 hv)))
  have hh : c.height e (c.cornerShift e v) ≤ c.height e 0 := by
    by_cases hp : c.IsPeak e
    · rw [lift, if_pos hp, lt_max_iff] at h0
      have := h0.resolve_left (lt_irrefl 0)
      rw [sub_pos, div_lt_one T.radius_pos] at this
      rw [T.tent e hp _ this.le]
      linarith [abs_nonneg (c.cornerShift e v)]
    · rw [lift, if_neg hp, lt_max_iff] at h0
      have := h0.resolve_left (lt_irrefl 0)
      rw [c.cornerShift_of_collapsed hp (by linarith)]
  rw [blockHeight]
  nlinarith [T.top_sub_pos e, T.lift_nonneg e v]

theorem profile_corner (d : D) (k : ℤ) : T.profile d (2 * k) = T.top := by
  rw [← add_zero (2 * (k : ℝ)), T.profile_eq ⟨by norm_num, zero_le_one⟩, blockHeight,
    cornerShift_zero, T.lift_zero]
  ring

omit [Finite D] in
theorem continuous_lift (e : D) : Continuous (T.lift e) := by
  unfold lift
  have := c.continuous_cornerShift e
  split_ifs <;> fun_prop

include hℓ in
/-- The profile is a height on the circle of the line. -/
theorem isHeight_profile (d : D) :
    Collar.IsHeight (2 * orderOf π) (T.profile d) where
  pos := mul_pos two_pos (by exact_mod_cast orderOf_pos π)
  continuous := by
    refine continuous_of_blocks fun k => ?_
    have hc : Continuous (T.blockHeight ((π ^ k) d)) :=
      (((c.line hℓ ((π ^ k) d)).continuous_f).comp (c.continuous_cornerShift _)).add
        (continuous_const.mul (T.continuous_lift _))
    refine (hc.comp (continuous_id.sub (continuous_const (y := 2 * (k : ℝ))))).continuousOn.congr
      fun U hU => ?_
    rw [show U = 2 * k + (U - 2 * k) by ring,
      T.profile_eq ⟨by linarith [hU.1], by linarith [hU.2]⟩]
    simp
  periodic U := by
    obtain ⟨h1, h2⟩ := blockIndex_spec U
    rw [show U + 2 * (orderOf π : ℝ) =
      2 * (blockIndex U + (orderOf π : ℕ) : ℤ) + (U - 2 * blockIndex U) by push_cast; ring,
      T.profile_eq ⟨h1, h2.le⟩, profile, zpow_add, zpow_natCast, pow_orderOf_eq_one, mul_one]
  nonneg U := (c.height_nonneg _ _).trans (T.height_le_profile d U)
  exists_zero := by
    obtain ⟨x, hx⟩ := c.exists_height_eq_zero d
    obtain ⟨U, rfl⟩ := c.exists_profilePos_eq hℓ d x
    by_cases h : T.InTip d U
    · -- an end of the tip is as low
      have hv := blockIndex_spec U
      set k := blockIndex U with hk
      set e := (π ^ k) d
      rw [InTip, lift] at h
      by_cases hp : c.IsPeak e
      · rw [if_pos hp, lt_max_iff] at h
        have := h.resolve_left (lt_irrefl 0)
        rw [sub_pos, div_lt_one T.radius_pos] at this
        have hx' : c.height e (c.cornerShift e (U - 2 * k)) = 0 := by
          rw [c.height_zpow]; exact hx
        rw [T.tent e hp _ this.le] at hx'
        have := c.height_nonneg e T.radius
        rw [T.tent e hp _ (abs_of_pos T.radius_pos).le, abs_of_pos T.radius_pos] at this
        linarith
      · rw [if_neg hp, lt_max_iff] at h
        have h' := h.resolve_left (lt_irrefl 0)
        refine ⟨2 * k + 1 / 2, ?_⟩
        have hx' : c.height e (c.cornerShift e (U - 2 * k)) = 0 := by
          rw [c.height_zpow]; exact hx
        rw [c.cornerShift_of_collapsed hp (by linarith)] at hx'
        rw [T.profile_eq ⟨by norm_num, by norm_num⟩, blockHeight, lift, if_neg hp,
          c.cornerShift_of_collapsed hp (by norm_num), hx']
        norm_num
    · exact ⟨U, (T.profile_of_not_inTip h).trans hx⟩

/-! ### Tips -/

omit [Finite D] in
theorem blockHeight_anti {e : D} {v w : ℝ} (hv : 0 < T.lift e v)
    (hp : c.IsPeak e → |c.cornerShift e w| ≤ |c.cornerShift e v|)
    (hnp : ¬ c.IsPeak e → |w| ≤ |v|) : T.blockHeight e v ≤ T.blockHeight e w := by
  have hl : T.lift e v ≤ T.lift e w := by
    unfold lift
    split_ifs with h
    · exact max_le_max le_rfl (sub_le_sub_left
        (div_le_div_of_nonneg_right (hp h) T.radius_pos.le) 1)
    · exact max_le_max le_rfl (by linarith [hnp h])
  have := mul_le_mul_of_nonneg_left hl (T.top_sub_pos e).le
  simp only [blockHeight]
  by_cases h : c.IsPeak e
  · rw [lift, if_pos h, lt_max_iff] at hv
    have h' := hv.resolve_left (lt_irrefl 0)
    rw [sub_pos, div_lt_one T.radius_pos] at h'
    rw [T.tent e h _ h'.le, T.tent e h _ ((hp h).trans h'.le)]
    linarith [hp h]
  · rw [lift, if_neg h, lt_max_iff] at hv
    have h' := hv.resolve_left (lt_irrefl 0)
    rw [c.cornerShift_of_collapsed h (by linarith),
      c.cornerShift_of_collapsed h (by linarith [hnp h])]
    linarith

/-- A point in a tip lies strictly between two lower ends which are not in tips, where the
height of the contour is at most the one at the point. -/
theorem exists_ends (hℓ : ∀ d, 0 < ℓ d) {d : D} {U : ℝ} (h : T.InTip d U) :
    ∃ a b : ℝ, a < U ∧ U < b ∧ (∀ E, E = a ∨ E = b → T.profile d E < T.profile d U ∧
      ¬ T.InTip d E ∧ c.height d (c.profilePos d E) ≤ c.height d (c.profilePos d U)) ∧
      ∀ W ∈ Ioo a b, blockIndex W = blockIndex U ∧ T.InTip d W := by
  have hv := blockIndex_spec U
  set k := blockIndex U with hk
  set e := (π ^ k) d
  set v := U - 2 * k with hvdef
  change 0 < T.lift e v at h
  -- the ends in the block
  obtain ⟨a, b, hab, hin, hend⟩ : ∃ a b : ℝ, (-1 < a ∧ a < v ∧ v < b ∧ b < 1) ∧
      (∀ w ∈ Ioo a b, 0 < T.lift e w) ∧
      ∀ w, w = a ∨ w = b → T.lift e w = 0 ∧
        c.height e (c.cornerShift e w) ≤ c.height e (c.cornerShift e v) := by
    by_cases hp : c.IsPeak e
    · have hc : c.collapse e = 0 := if_pos hp
      have hr := T.radius_pos
      have h1 := T.two_radius_lt e
      have h2 := T.two_radius_lt (π⁻¹ e)
      have hshift : ∀ w, c.cornerShift e w =
          ℓ e / 2 * max 0 w - ℓ (π⁻¹ e) / 2 * max 0 (-w) := fun w => by
        simp [cornerShift, ramp, hc]
      have hlift : ∀ w, 0 < T.lift e w ↔
          -(2 * T.radius / ℓ (π⁻¹ e)) < w ∧ w < 2 * T.radius / ℓ e := by
        intro w
        rw [lift, if_pos hp, lt_max_iff, or_iff_right (lt_irrefl 0), sub_pos, div_lt_one hr,
          hshift, abs_lt]
        rcases le_total 0 w with hw | hw
        · rw [max_eq_right hw, max_eq_left (by linarith : -w ≤ 0), mul_zero, sub_zero]
          have := hℓ e
          have : 0 < 2 * T.radius / ℓ (π⁻¹ e) := div_pos (by linarith) (hℓ _)
          have : (0 : ℝ) ≤ ℓ e / 2 * w := mul_nonneg (by linarith) hw
          constructor
          · intro hh
            exact ⟨by linarith, by rw [lt_div_iff₀ (hℓ e)]; linarith [hh.2]⟩
          · intro hh
            have := (lt_div_iff₀ (hℓ e)).1 hh.2
            exact ⟨by linarith, by linarith⟩
        · rw [max_eq_left hw, max_eq_right (by linarith : 0 ≤ -w), mul_zero, zero_sub]
          have := hℓ (π⁻¹ e)
          have : 0 < 2 * T.radius / ℓ e := div_pos (by linarith) (hℓ _)
          have : (0 : ℝ) ≤ ℓ (π⁻¹ e) / 2 * -w := mul_nonneg (by linarith) (by linarith)
          constructor
          · intro hh
            exact ⟨by rw [neg_lt, lt_div_iff₀ (hℓ _)]; linarith [hh.1], by linarith⟩
          · intro hh
            have := (lt_div_iff₀ (hℓ (π⁻¹ e))).1 (neg_lt.1 hh.1)
            exact ⟨by linarith, by linarith⟩
      have hvv := (hlift v).1 h
      have ht : |c.cornerShift e v| ≤ T.radius := by
        rw [lift, if_pos hp, lt_max_iff, or_iff_right (lt_irrefl 0), sub_pos, div_lt_one hr] at h
        exact h.le
      refine ⟨-(2 * T.radius / ℓ (π⁻¹ e)), 2 * T.radius / ℓ e, ⟨?_, hvv.1, hvv.2, ?_⟩,
        fun w hw => (hlift w).2 hw, fun w hw => ?_⟩
      · rw [neg_lt_neg_iff, div_lt_one (hℓ _)]
        exact h2
      · rw [div_lt_one (hℓ _)]
        exact h1
      · have hs : |c.cornerShift e w| = T.radius := by
          rcases hw with rfl | rfl
          · rw [hshift, max_eq_left (neg_nonpos.2 (div_pos (by linarith) (hℓ _)).le), neg_neg,
              max_eq_right (div_pos (by linarith) (hℓ _)).le, mul_zero, zero_sub, abs_neg]
            rw [show ℓ (π⁻¹ e) / 2 * (2 * T.radius / ℓ (π⁻¹ e)) = T.radius by
              have := (hℓ (π⁻¹ e)).ne'; field_simp, abs_of_pos hr]
          · rw [hshift, max_eq_right (div_pos (by linarith) (hℓ _)).le,
              max_eq_left (neg_nonpos.2 (div_pos (by linarith) (hℓ _)).le), mul_zero, sub_zero,
              show ℓ e / 2 * (2 * T.radius / ℓ e) = T.radius by have := (hℓ e).ne'; field_simp,
              abs_of_pos hr]
        refine ⟨?_, ?_⟩
        · rw [lift, if_pos hp, hs, div_self hr.ne', sub_self, max_self]
        · rw [T.tent e hp _ hs.le, T.tent e hp _ ht, hs]
          linarith
    · have h' : |v| < 1 / 2 := by
        rw [lift, if_neg hp, lt_max_iff, or_iff_right (lt_irrefl 0)] at h
        linarith
      obtain ⟨g1, g2⟩ := abs_lt.1 h'
      refine ⟨-(1 / 2), 1 / 2, ⟨by norm_num, g1, g2, by norm_num⟩, fun w hw => ?_, fun w hw => ?_⟩
      · rw [lift, if_neg hp, lt_max_iff, or_iff_right (lt_irrefl 0)]
        linarith [abs_lt.2 ⟨hw.1, hw.2⟩]
      · have hs : |w| = 1 / 2 := by rcases hw with rfl | rfl <;> norm_num
        rw [lift, if_neg hp, hs, c.cornerShift_of_collapsed hp hs.le,
          c.cornerShift_of_collapsed hp h'.le]
        norm_num
  obtain ⟨ha1, hav, hvb, hb1⟩ := hab
  refine ⟨2 * k + a, 2 * k + b, by linarith, by linarith, fun E hE => ?_, fun W hW => ?_⟩
  · obtain ⟨w, hw, rfl⟩ : ∃ w, (w = a ∨ w = b) ∧ 2 * (k : ℝ) + w = E :=
      hE.elim (fun h => ⟨a, .inl rfl, h.symm⟩) fun h => ⟨b, .inr rfl, h.symm⟩
    have hwI : w ∈ Ico (-1 : ℝ) 1 := by rcases hw with rfl | rfl <;> constructor <;> linarith
    obtain ⟨l0, l1⟩ := hend w hw
    refine ⟨?_, ?_, ?_⟩
    · rw [T.profile_eq ⟨hwI.1, hwI.2.le⟩, show T.profile d U = T.blockHeight e v from rfl]
      simp only [blockHeight]
      rw [l0, mul_zero, add_zero]
      linarith [mul_pos (T.top_sub_pos e) h]
    · rw [InTip, blockIndex_eq hwI, add_sub_cancel_left]
      exact l0.le.not_gt
    · rw [c.profilePos_eq ⟨hwI.1, hwI.2.le⟩, ← c.height_zpow]
      refine l1.trans_eq ?_
      rw [c.height_zpow]
      rfl
  · have hWI : W - 2 * k ∈ Ico (-1 : ℝ) 1 := ⟨by linarith [hW.1], by linarith [hW.2]⟩
    have hk' : blockIndex W = k := by
      rw [show W = 2 * k + (W - 2 * k) by ring]; exact blockIndex_eq hWI
    exact ⟨hk', by rw [InTip, hk']; exact hin _ ⟨by linarith [hW.1], by linarith [hW.2]⟩⟩

include hℓ in
/-- Points of the tree of the profile are points of the tree of the contour. -/
theorem lineRel_of_tie {d : D} {U V : ℝ} (hUV : T.profile d U = T.profile d V)
    (hbet : ∀ W ∈ uIcc U V, T.profile d U ≤ T.profile d W) :
    (c.line hℓ d).LineRel (c.profilePos d U) (c.profilePos d V) := by
  -- a point in a tip is matched inside the tip
  have tip : ∀ {U V : ℝ}, T.InTip d U → T.profile d U = T.profile d V →
      (∀ W ∈ uIcc U V, T.profile d U ≤ T.profile d W) →
      (c.line hℓ d).LineRel (c.profilePos d U) (c.profilePos d V) := by
    intro U V h heq hbet
    obtain ⟨a, b, haU, hUb, hends, hin⟩ := T.exists_ends hℓ h
    have hV : V ∈ Ioo a b := by
      constructor <;> by_contra hh <;> rw [not_lt] at hh
      · exact (hbet a (mem_uIcc.2 (.inr ⟨hh, haU.le⟩))).not_gt (hends a (.inl rfl)).1
      · exact (hbet b (mem_uIcc.2 (.inl ⟨hUb.le, hh⟩))).not_gt (hends b (.inr rfl)).1
    obtain ⟨hkV, hVt⟩ := hin V hV
    set k := blockIndex U with hk
    set e := (π ^ k) d
    have hposV : c.profilePos d V = arcStart π ℓ d k + c.cornerShift e (V - 2 * k) := by
      rw [profilePos, hkV]
    have hposU : c.profilePos d U = arcStart π ℓ d k + c.cornerShift e (U - 2 * k) := rfl
    by_cases hp : c.IsPeak e
    · have small : ∀ {w}, 0 < T.lift e w → |c.cornerShift e w| < T.radius := by
        intro w hw
        rw [lift, if_pos hp, lt_max_iff, or_iff_right (lt_irrefl 0), sub_pos,
          div_lt_one T.radius_pos] at hw
        exact hw
      have hU' : |c.cornerShift e (U - 2 * k)| < T.radius := small h
      have hV' : |c.cornerShift e (V - 2 * k)| < T.radius := small (by
        rw [InTip, hkV] at hVt; exact hVt)
      have heq' : |c.cornerShift e (U - 2 * k)| = |c.cornerShift e (V - 2 * k)| := by
        have e1 : T.blockHeight e (U - 2 * k) = T.blockHeight e (V - 2 * k) := by
          rw [show T.blockHeight e (U - 2 * k) = T.profile d U from rfl, heq, profile, hkV]
        rw [InTip, hkV] at hVt
        change 0 < T.lift e (V - 2 * k) at hVt
        have hUt : 0 < T.lift e (U - 2 * k) := h
        rw [lift, if_pos hp, lt_max_iff, or_iff_right (lt_irrefl 0)] at hUt hVt
        simp only [blockHeight, lift, if_pos hp, max_eq_right hUt.le, max_eq_right hVt.le,
          T.tent e hp _ hU'.le, T.tent e hp _ hV'.le] at e1
        have e2 : (1 + (T.top - c.height e 0) / T.radius) *
            (|c.cornerShift e (U - 2 * k)| - |c.cornerShift e (V - 2 * k)|) = 0 := by
          linear_combination -e1
        have : 0 < 1 + (T.top - c.height e 0) / T.radius :=
          add_pos one_pos (div_pos (T.top_sub_pos e) T.radius_pos)
        linarith [(mul_eq_zero.1 e2).resolve_left this.ne']
      rw [hposU, hposV]
      refine ⟨?_, fun x hx => ?_⟩ <;> simp only [line]
      · rw [← c.height_zpow, ← c.height_zpow, T.tent e hp _ hU'.le, T.tent e hp _ hV'.le, heq']
      · rw [show x = arcStart π ℓ d k + (x - arcStart π ℓ d k) by ring, ← c.height_zpow,
          ← c.height_zpow, T.tent e hp _ hU'.le]
        have hb : |x - arcStart π ℓ d k| ≤ |c.cornerShift e (U - 2 * k)| := by
          rw [abs_le]
          rcases mem_uIcc.1 hx with ⟨x1, x2⟩ | ⟨x1, x2⟩ <;> constructor <;>
            cases abs_cases (c.cornerShift e (U - 2 * k)) <;>
            cases abs_cases (c.cornerShift e (V - 2 * k)) <;> linarith
        rw [T.tent e hp _ (hb.trans hU'.le)]
        linarith
    · have zero : ∀ {w}, 0 < T.lift e w → c.cornerShift e w = 0 := by
        intro w hw
        rw [lift, if_neg hp, lt_max_iff, or_iff_right (lt_irrefl 0)] at hw
        exact c.cornerShift_of_collapsed hp (by linarith)
      rw [hposU, hposV, zero h, zero (by rw [InTip, hkV] at hVt; exact hVt)]
      exact (c.line hℓ d).lineRel_refl _
  by_cases hU : T.InTip d U
  · exact tip hU hUV hbet
  by_cases hV : T.InTip d V
  · exact TreeLine.LineRel.symm _
      (tip hV hUV.symm fun W hW => hUV ▸ hbet W (uIcc_comm V U ▸ hW))
  rw [T.profile_of_not_inTip hU] at hUV hbet
  rw [T.profile_of_not_inTip hV] at hUV
  refine ⟨hUV, fun x hx => ?_⟩
  obtain ⟨W, hW, rfl⟩ := intermediate_value_uIcc (c.continuous_profilePos d).continuousOn hx
  by_cases hWt : T.InTip d W
  · obtain ⟨a, b, haW, hWb, hends, hin⟩ := T.exists_ends hℓ hWt
    -- the end on the side of `U` is between and no higher
    have hUout : U ≤ a ∨ b ≤ U := by
      by_contra hh
      push Not at hh
      exact hU (hin U hh).2
    have key : ∀ E, (E = a ∨ E = b) → E ∈ uIcc U V →
        c.height d (c.profilePos d U) ≤ c.height d (c.profilePos d W) := fun E hE hm =>
      ((hbet E hm).trans_eq (T.profile_of_not_inTip (hends E hE).2.1)).trans (hends E hE).2.2
    rcases hUout with h | h
    · refine key a (.inl rfl) (mem_uIcc.2 (.inl ⟨h, ?_⟩))
      rcases mem_uIcc.1 hW with ⟨-, h'⟩ | ⟨-, h'⟩ <;> linarith
    · refine key b (.inr rfl) (mem_uIcc.2 (.inr ⟨?_, h⟩))
      rcases mem_uIcc.1 hW with ⟨h', -⟩ | ⟨h', -⟩ <;> linarith
  · exact (hbet W hW).trans_eq (T.profile_of_not_inTip hWt)

/-- A point of the line which stands for its place: off the collapsed room of a corner. -/
def IsChief (c : Contour π ℓ) (d : D) (U : ℝ) : Prop :=
  c.collapse ((π ^ blockIndex U) d) ≤ |U - 2 * blockIndex U|

include hℓ in
/-- Every place on the arcs has a chief point. -/
theorem exists_isChief (c : Contour π ℓ) (d : D) (x : ℝ) :
    ∃ U, c.profilePos d U = x ∧ IsChief c d U := by
  obtain ⟨U, rfl⟩ := c.exists_profilePos_eq hℓ d x
  by_cases h : IsChief c d U
  · exact ⟨U, rfl, h⟩
  · rw [IsChief, not_le] at h
    set k := blockIndex U with hk
    set e := (π ^ k) d
    obtain ⟨h0, h1⟩ := c.collapse_mem e
    have hm : c.collapse e ∈ Ico (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    refine ⟨2 * k + c.collapse e, ?_, ?_⟩
    · rw [c.profilePos_eq ⟨hm.1, hm.2.le⟩, (c.cornerShift_eq_zero_iff hℓ e _).2
        (abs_of_nonneg h0).le]
      show _ = arcStart π ℓ d k + c.cornerShift e (U - 2 * k)
      rw [(c.cornerShift_eq_zero_iff hℓ e _).2 h.le]
    · rw [IsChief, blockIndex_eq hm, add_sub_cancel_left, abs_of_nonneg h0]

include hℓ in
/-- Chief points of one point of the tree of the contour are one point of the tree of the
profile. -/
theorem tie_of_lineRel {d : D} {U V : ℝ} (hU : IsChief c d U) (hV : IsChief c d V)
    (h : (c.line hℓ d).LineRel (c.profilePos d U) (c.profilePos d V)) :
    T.profile d U = T.profile d V ∧ ∀ W ∈ uIcc U V, T.profile d U ≤ T.profile d W := by
  have low : ∀ W ∈ uIcc U V, c.height d (c.profilePos d U) ≤ c.height d (c.profilePos d W) :=
    fun W hW => h.2 _ ((c.monotone_profilePos hℓ d).mapsTo_uIcc hW)
  -- a chief point in a tip is at a peak
  have peak : ∀ {U}, IsChief c d U → T.InTip d U → c.IsPeak ((π ^ blockIndex U) d) := by
    intro U hU ht
    by_contra hp
    rw [InTip, lift, if_neg hp, lt_max_iff, or_iff_right (lt_irrefl 0)] at ht
    rw [IsChief, show c.collapse ((π ^ blockIndex U) d) = 1 / 2 from if_neg hp] at hU
    linarith
  -- partners of a point in a tip are in the same tip
  have tip : ∀ {U V}, IsChief c d U → T.InTip d U →
      (c.line hℓ d).LineRel (c.profilePos d U) (c.profilePos d V) →
      T.InTip d V ∧ blockIndex V = blockIndex U ∧
        |c.cornerShift ((π ^ blockIndex U) d) (V - 2 * blockIndex U)| =
          |c.cornerShift ((π ^ blockIndex U) d) (U - 2 * blockIndex U)| := by
    intro U V hU ht h
    have hp := peak hU ht
    set k := blockIndex U with hk
    set e := (π ^ k) d
    set S := arcStart π ℓ d k
    set t := c.cornerShift e (U - 2 * k)
    have ht' : |t| < T.radius := by
      rw [InTip, lift, if_pos hp, lt_max_iff, or_iff_right (lt_irrefl 0), sub_pos,
        div_lt_one T.radius_pos] at ht
      exact ht
    have hpU : c.profilePos d U = S + t := rfl
    have hh : c.height d (S + t) = c.height e 0 - |t| := by
      rw [← c.height_zpow, T.tent e hp _ ht'.le]
    have hend : ∀ s, |s| = T.radius → c.height d (S + s) < c.height d (S + t) := fun s hs => by
      rw [hh, ← c.height_zpow, T.tent e hp _ hs.le, hs]; linarith
    have hy : |c.profilePos d V - S| < T.radius := by
      obtain ⟨t1, t2⟩ := abs_lt.1 ht'
      rw [hpU] at h
      rw [abs_lt]
      constructor <;> by_contra hh' <;> rw [not_lt] at hh'
      · exact (h.2 (S + -T.radius) (mem_uIcc.2 (.inr ⟨by linarith, by linarith⟩))).not_gt
          (hend _ (by rw [abs_neg, abs_of_pos T.radius_pos]))
      · exact (h.2 (S + T.radius) (mem_uIcc.2 (.inl ⟨by linarith, by linarith⟩))).not_gt
          (hend _ (abs_of_pos T.radius_pos))
    have eh : c.height d (c.profilePos d V) = c.height e 0 - |t| := by
      rw [← hh, ← hpU]; exact h.1.symm
    obtain ⟨y1, y2⟩ := abs_lt.1 hy
    have a1 := T.two_radius_lt e
    have a2 := T.two_radius_lt ((π ^ (k - 1)) d)
    have hkV : blockIndex V = k := by
      have mono := c.monotone_profilePos hℓ d
      have hend1 : c.profilePos d (2 * k + 1) = S + ℓ e / 2 := by
        rw [c.profilePos_eq ⟨by norm_num, le_rfl⟩, cornerShift_one]
      have hend2 : c.profilePos d (2 * k + (-1)) = S - ℓ ((π ^ (k - 1)) d) / 2 := by
        rw [c.profilePos_eq ⟨le_rfl, by norm_num⟩, cornerShift_neg_one, zpow_inv_apply]
        ring
      have v1 : 2 * (k : ℝ) + (-1) < V := by
        by_contra hh'
        linarith [mono (not_lt.1 hh')]
      have v2 : V < 2 * (k : ℝ) + 1 := by
        by_contra hh'
        linarith [mono (not_lt.1 hh')]
      exact Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
    have hpV : c.profilePos d V = S + c.cornerShift e (V - 2 * k) := by rw [profilePos, hkV]
    rw [hpV, add_sub_cancel_left] at hy
    rw [hpV, ← c.height_zpow, T.tent e hp _ hy.le] at eh
    refine ⟨?_, hkV, by linarith⟩
    rw [InTip, hkV, lift, if_pos hp, lt_max_iff, or_iff_right (lt_irrefl 0), sub_pos,
      div_lt_one T.radius_pos]
    exact hy
  by_cases hUt : T.InTip d U
  · obtain ⟨hVt, hk, habs⟩ := tip hU hUt h
    have hp := peak hU hUt
    set k := blockIndex U with hkdef
    set e := (π ^ k) d
    have prof : ∀ W, blockIndex W = k → T.profile d W = T.blockHeight e (W - 2 * k) :=
        fun W hW => by
      rw [profile, hW]
    refine ⟨?_, fun W hW => ?_⟩
    · rw [prof U rfl, prof V hk]
      have hVt' : 0 < T.lift e (V - 2 * k) := by rw [InTip, hk] at hVt; exact hVt
      exact le_antisymm (T.blockHeight_anti hUt (fun _ => habs.le) fun h => absurd hp h)
        (T.blockHeight_anti hVt' (fun _ => habs.ge) fun h => absurd hp h)
    · have hkW : blockIndex W = k := by
        have mono : ∀ {x y : ℝ}, x ≤ y → blockIndex x ≤ blockIndex y := fun hxy =>
          Int.floor_le_floor (by linarith)
        rcases mem_uIcc.1 hW with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact le_antisymm ((mono h2).trans_eq hk) (mono h1)
        · exact le_antisymm (mono h2) (hk.ge.trans (mono h1))
      rw [prof U rfl, prof W hkW]
      refine T.blockHeight_anti hUt (fun _ => ?_) fun h => absurd hp h
      have mono := c.cornerShift_mono hℓ e
      rw [abs_le]
      rcases mem_uIcc.1 hW with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        have m1 := mono (sub_le_sub_right h1 (2 * (k : ℝ))) <;>
        have m2 := mono (sub_le_sub_right h2 (2 * (k : ℝ))) <;>
        constructor <;> cases abs_cases (c.cornerShift e (U - 2 * k)) <;>
        cases abs_cases (c.cornerShift e (V - 2 * k)) <;> linarith
  · have hVt : ¬ T.InTip d V := fun hVt => hUt (tip hV hVt (TreeLine.LineRel.symm _ h)).1
    rw [T.profile_of_not_inTip hUt, T.profile_of_not_inTip hVt]
    exact ⟨h.1, fun W hW => (low W hW).trans (T.height_le_profile d W)⟩

end Tips

end Contour

end Surface

end
