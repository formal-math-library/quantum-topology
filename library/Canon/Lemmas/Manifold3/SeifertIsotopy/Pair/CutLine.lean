/-
A lifted closed curve cut at its crossings with the levels, and the word that it reads.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Pair.Algebra
import Canon.Lemmas.Manifold3.SeifertIsotopy.Pair.RowLog

/-!
# A lifted curve cut at the levels

A closed curve on the torus of the plane modulo `(2, 0)` and `(0, 1)`, off the two marked points,
lifts to a line of the plane that is periodic up to a period. If it crosses the level lines, from
one side to the other, at the times `s i`, then the arc from `s i` to `s (i + 1)` stays in one row,
and the lift reads a word: `x` to the number of crossings of the arc with the slits, then `b` or
its inverse as the next arc is higher or lower. The word is the value of a local cocycle of the
plane with values in the free group on `b` and `x`.

## Main definitions

* `Manifold3.SeifertIsotopy.gridShift`: the periods.
* `Manifold3.SeifertIsotopy.CutLine`: the lift and its crossings.
* `Manifold3.SeifertIsotopy.CutLine.count`, `CutLine.word`: the crossings of an arc and the word.
* `Manifold3.SeifertIsotopy.freeJump`: the cocycle.

## Main results

* `Manifold3.SeifertIsotopy.isLocalCocycle_freeJump`
* `Manifold3.SeifertIsotopy.CutLine.exists_follow_word`: the cocycle along the line is the word.
-/

open Complex Set Filter Topology

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The period with the coordinates `v`. -/
def gridShift (v : ℤ × ℤ) : ℂ := ⟨2 * v.1, v.2⟩

@[simp] theorem gridShift_re (v : ℤ × ℤ) : (gridShift v).re = 2 * v.1 := rfl

@[simp] theorem gridShift_im (v : ℤ × ℤ) : (gridShift v).im = v.2 := rfl

theorem gridShift_add (v w : ℤ × ℤ) : gridShift (v + w) = gridShift v + gridShift w := by
  refine Complex.ext ?_ ?_ <;> simp [mul_add]

@[simp] theorem gridShift_zero : gridShift 0 = 0 := by
  refine Complex.ext ?_ ?_ <;> simp

theorem cos_re_add_gridShift (v : ℤ × ℤ) (z : ℂ) :
    Real.cos (Real.pi * (z + gridShift v).re) = Real.cos (Real.pi * z.re) := by
  simp [mul_add, show Real.pi * (2 * (v.1 : ℝ)) = v.1 * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi]

theorem isCentre_add_gridShift {v : ℤ × ℤ} {z : ℂ} :
    IsCentre (z + gridShift v) ↔ IsCentre z := by
  rw [IsCentre, IsCentre, cos_re_add_gridShift]
  simp only [add_im, gridShift_im, and_congr_right_iff]
  exact fun _ => ⟨fun ⟨k, hk⟩ => ⟨k - v.2, by push_cast; linarith⟩,
    fun ⟨k, hk⟩ => ⟨k + v.2, by push_cast; linarith⟩⟩

theorem floor_im_add_gridShift (v : ℤ × ℤ) (z : ℂ) : ⌊(z + gridShift v).im⌋ = ⌊z.im⌋ + v.2 := by
  simp

theorem floor_half_add_gridShift (v : ℤ × ℤ) (z : ℂ) :
    ⌊(z + gridShift v).im + 1 / 2⌋ = ⌊z.im + 1 / 2⌋ + v.2 := by
  rw [add_im, gridShift_im, add_right_comm, Int.floor_add_intCast]

@[simp] theorem slitJump_add_gridShift (v : ℤ × ℤ) (z w : ℂ) :
    slitJump (z + gridShift v) (w + gridShift v) = slitJump z w := by
  simp only [slitJump, cos_re_add_gridShift, floor_half_add_gridShift, add_sub_add_right_eq_sub]

/-- The cocycle: `b` for a level line crossed upwards and `x` for a slit. -/
def freeJump (z w : ℂ) : FreeGroup Bool :=
  FreeGroup.of false ^ (⌊w.im⌋ - ⌊z.im⌋) * FreeGroup.of true ^ slitJump z w

@[simp] theorem freeJump_self (z : ℂ) : freeJump z z = 1 := by simp [freeJump]

@[simp] theorem freeJump_add_gridShift (v : ℤ × ℤ) (z w : ℂ) :
    freeJump (z + gridShift v) (w + gridShift v) = freeJump z w := by
  simp only [freeJump, slitJump_add_gridShift, floor_im_add_gridShift, add_sub_add_right_eq_sub]

/-- Near a level line no slit is crossed. -/
theorem eventually_slitJump_eq_zero {z : ℂ} {k : ℤ} (hk : z.im = k) :
    ∀ᶠ w in 𝓝 z, slitJump z w = 0 ∧ ⌊w.im + 1 / 2⌋ = k := by
  filter_upwards [(continuous_im.tendsto z).eventually
    (Ioo_mem_nhds (show z.im - 1 / 2 < z.im by linarith) (show z.im < z.im + 1 / 2 by linarith))]
    with w hw
  have h1 : ⌊w.im + 1 / 2⌋ = k := Int.floor_eq_iff.2 ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have h2 : ⌊z.im + 1 / 2⌋ = k := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
  exact ⟨by simp only [slitJump, h1, h2, sub_self, ite_self], h1⟩

/-- The cocycle identity. -/
theorem eventually_freeJump_mul {z : ℂ} (hz : ¬ IsCentre z) :
    ∀ᶠ y in 𝓝 z, ∀ᶠ w in 𝓝 y, freeJump z w = freeJump z y * freeJump y w := by
  by_cases hk : (⌊z.im⌋ : ℝ) = z.im
  · filter_upwards [(eventually_slitJump_eq_zero hk.symm).eventually_nhds] with y hy
    filter_upwards [hy] with w hw
    have h0 : slitJump y w = 0 := by simp only [slitJump, hw.2, hy.self_of_nhds.2, sub_self, ite_self]
    simp only [freeJump, hw.1, hy.self_of_nhds.1, h0, zpow_zero, mul_one, ← zpow_add]
    congr 1
    ring
  · have h := ((continuous_im.tendsto z).eventually (eventually_floor_eq hk)).eventually_nhds
    filter_upwards [h, eventually_slitJump_add hz] with y hy hy'
    filter_upwards [hy, hy'] with w hw hw'
    simp only [freeJump, hw, hy.self_of_nhds, sub_self, zpow_zero, one_mul, hw', zpow_add]

theorem isLocalCocycle_freeJump : IsLocalCocycle fun z w : CutPlane => freeJump z.1 w.1 where
  self z := by simp
  trans z := by
    have hc := continuous_subtype_val (p := fun y : ℂ => ¬ IsCentre y)
    filter_upwards [(hc.tendsto z).eventually (eventually_freeJump_mul z.2)] with y hy
    exact (hc.tendsto y).eventually hy

/-- A lifted closed curve off the centres, cut at its crossings `s i` with the level lines; the
arc after `s i` runs in the row `row i`. -/
structure CutLine (ℓ : ℝ → ℂ) (s : ℤ → ℝ) (row : ℤ → ℤ) (N : ℕ) (v : ℤ × ℤ) : Prop where
  /-- The lift is continuous. -/
  continuous : Continuous ℓ
  /-- It avoids the centres. -/
  off : ∀ t, ¬ IsCentre (ℓ t)
  /-- It closes up to a period. -/
  apply_add_one : ∀ t, ℓ (t + 1) = ℓ t + gridShift v
  /-- It is simple modulo the periods. -/
  eq_add_shift : ∀ t u w, ℓ t = ℓ u + gridShift w → ∃ n : ℤ, t = u + n
  /-- There is a crossing. -/
  pos : 0 < N
  /-- The crossings are listed in order. -/
  strictMono : StrictMono s
  /-- There are `N` in a period. -/
  time_add : ∀ i, s (i + N) = s i + 1
  /-- They lie on level lines. -/
  time_mem : ∀ i, ∃ k : ℤ, (ℓ (s i)).im = k
  /-- An arc stays in its row. -/
  between : ∀ i, ∀ t ∈ Ioo (s i) (s (i + 1)), (row i : ℝ) < (ℓ t).im ∧ (ℓ t).im < row i + 1
  /-- The line changes the row at each crossing. -/
  row_ne : ∀ i, row i ≠ row (i + 1)

/-- Whether the row after the crossing `i + 1` is higher than the one before. -/
def rowRises (row : ℤ → ℤ) (i : ℤ) : Bool := decide (row i < row (i + 1))

namespace CutLine

variable {ℓ : ℝ → ℂ} {s : ℤ → ℝ} {row : ℤ → ℤ} {N : ℕ} {v : ℤ × ℤ}
variable (h : CutLine ℓ s row N v)
include h

theorem time_lt (i : ℤ) : s i < s (i + 1) := h.strictMono (lt_add_one i)

theorem time_add_mul (i k : ℤ) : s (i + k * N) = s i + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [add_mul, one_mul, ← add_assoc, h.time_add, ih]
    push_cast
    ring
  | pred k ih =>
    have := h.time_add (i + ((-k : ℤ) - 1) * N)
    rw [show i + ((-k : ℤ) - 1) * N + N = i + (-k : ℤ) * N by ring, ih] at this
    push_cast at this ⊢
    linarith

/-- Every time lies on one arc. -/
theorem exists_mem_arc (t : ℝ) : ∃ i, s i ≤ t ∧ t < s (i + 1) := by
  obtain ⟨lo, hlo⟩ : ∃ k : ℤ, s (0 + k * N) ≤ t :=
    ⟨⌊t - s 0⌋, by rw [h.time_add_mul]; linarith [Int.floor_le (t - s 0)]⟩
  obtain ⟨i, hi, hmax⟩ := Int.exists_greatest_of_bdd (P := fun i => s i ≤ t)
    ⟨0 + (⌊t - s 0⌋ + 1) * N, fun i hi => by
      by_contra hlt
      have := h.strictMono.monotone (not_le.1 hlt).le
      rw [h.time_add_mul] at this
      push_cast at this
      linarith [Int.lt_floor_add_one (t - s 0)]⟩ ⟨_, hlo⟩
  exact ⟨i, hi, lt_of_not_ge fun hle => (lt_add_one i).not_ge (hmax _ hle)⟩

theorem im_mem (i : ℤ) {t : ℝ} (ht : t ∈ Icc (s i) (s (i + 1))) :
    (row i : ℝ) ≤ (ℓ t).im ∧ (ℓ t).im ≤ row i + 1 := by
  have hc : ContinuousWithinAt (fun u => (ℓ u).im) (Ioo (s i) (s (i + 1))) t :=
    (continuous_im.comp h.continuous).continuousWithinAt
  have hmem : t ∈ closure (Ioo (s i) (s (i + 1))) := by rwa [closure_Ioo (h.time_lt i).ne]
  have : (ℓ t).im ∈ closure (Icc (row i : ℝ) (row i + 1)) :=
    hc.mem_closure hmem fun u hu => ⟨(h.between i u hu).1.le, (h.between i u hu).2.le⟩
  rwa [closure_Icc] at this

/-- Neighbouring rows differ by one, and the crossing between them is on their common line. -/
theorem row_succ (i : ℤ) :
    (row (i + 1) = row i + 1 ∧ (ℓ (s (i + 1))).im = row i + 1) ∨
      (row (i + 1) = row i - 1 ∧ (ℓ (s (i + 1))).im = row i) := by
  obtain ⟨k, hk⟩ := h.time_mem (i + 1)
  have h1 := h.im_mem i ⟨(h.time_lt i).le, le_rfl⟩
  have h2 := h.im_mem (i + 1) ⟨le_rfl, (h.time_lt (i + 1)).le⟩
  rw [hk] at h1 h2 ⊢
  have a1 : row i ≤ k := by exact_mod_cast h1.1
  have a2 : k ≤ row i + 1 := by exact_mod_cast h1.2
  have a3 : row (i + 1) ≤ k := by exact_mod_cast h2.1
  have a4 : k ≤ row (i + 1) + 1 := by exact_mod_cast h2.2
  have := h.row_ne i
  rcases (show row (i + 1) = row i + 1 ∧ k = row i + 1 ∨ row (i + 1) = row i - 1 ∧ k = row i by
    omega) with ⟨e, rfl⟩ | ⟨e, rfl⟩
  · exact Or.inl ⟨e, by push_cast; rfl⟩
  · exact Or.inr ⟨e, rfl⟩

theorem row_add (i : ℤ) : row (i + N) = row i + v.2 := by
  obtain ⟨t, ht⟩ := exists_between (h.time_lt i)
  have h1 := h.between i t ht
  have h2 := h.between (i + N) (t + 1) ⟨by rw [h.time_add]; linarith [ht.1], by
    rw [add_right_comm, h.time_add]; linarith [ht.2]⟩
  rw [h.apply_add_one, add_im, gridShift_im] at h2
  have e1 : ⌊(ℓ t).im⌋ = row i := Int.floor_eq_iff.2 ⟨h1.1.le, h1.2⟩
  have e2 : ⌊(ℓ t).im + v.2⌋ = row (i + N) := Int.floor_eq_iff.2 ⟨h2.1.le, h2.2⟩
  rw [Int.floor_add_intCast, e1] at e2
  exact e2.symm

/-- A count of the crossings with the slits along the line. -/
theorem exists_crossings : ∃ K : ℝ → ℤ, ∀ t, ∀ᶠ u in 𝓝 t, K u = K t + slitJump (ℓ t) (ℓ u) :=
  exists_follow h.continuous h.off

/-- The chosen count. -/
def crossings : ℝ → ℤ := h.exists_crossings.choose

theorem crossings_spec (t : ℝ) :
    ∀ᶠ u in 𝓝 t, h.crossings u = h.crossings t + slitJump (ℓ t) (ℓ u) :=
  h.exists_crossings.choose_spec t

theorem crossings_add_one (t : ℝ) :
    h.crossings (t + 1) - h.crossings t = h.crossings 1 - h.crossings 0 := by
  have hlc : IsLocallyConstant fun t => h.crossings (t + 1) - h.crossings t :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun t => by
      filter_upwards [h.crossings_spec t, ((continuous_add_const 1).tendsto t).eventually
        (h.crossings_spec (t + 1))] with u hu hu'
      rw [hu, hu', h.apply_add_one, h.apply_add_one, slitJump_add_gridShift]
      ring
  simpa using hlc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ t) (mem_univ 0)

/-- The crossings of the arc after `s i` with the slits. -/
def count (i : ℤ) : ℤ := h.crossings (s (i + 1)) - h.crossings (s i)

theorem count_add (i : ℤ) : h.count (i + N) = h.count i := by
  have h1 := h.crossings_add_one (s i)
  have h2 := h.crossings_add_one (s (i + 1))
  rw [count, count, add_right_comm, h.time_add, h.time_add]
  linarith

theorem row_succ_eq (i : ℤ) : row (i + 1) = row i + signExp (rowRises row i) := by
  rcases h.row_succ i with ⟨e, -⟩ | ⟨e, -⟩ <;> simp [rowRises, signExp, e]
  split_ifs <;> omega

theorem rises_add (i : ℤ) : rowRises row (i + N) = rowRises row i := by
  simp [rowRises, show i + (N : ℤ) + 1 = i + 1 + N by ring, h.row_add]

/-- The word of one period. -/
def word : FreeGroup Bool := crossingWord N (fun i => h.count i) fun i => rowRises row i

/-- The word up to the arc `i`. -/
def prefixWord (i : ℤ) : FreeGroup Bool :=
  h.word ^ (i / N) * crossingWord (i % N).toNat (fun i => h.count i) fun i => rowRises row i

theorem prefixWord_succ (i : ℤ) : h.prefixWord (i + 1) = h.prefixWord i *
    (FreeGroup.of true ^ h.count i * FreeGroup.of false ^ (row (i + 1) - row i)) := by
  have hN : (0 : ℤ) < N := by exact_mod_cast h.pos
  obtain ⟨r, q, hr, rfl⟩ : ∃ (r : ℕ) (q : ℤ), r < N ∧ i = r + q * N := by
    refine ⟨(i % N).toNat, i / N, ?_, ?_⟩
    · have := Int.emod_lt_of_pos i hN
      have := Int.emod_nonneg i hN.ne'
      omega
    · rw [Int.toNat_of_nonneg (Int.emod_nonneg i hN.ne')]
      exact (Int.emod_add_mul_ediv i N).symm.trans (by ring)
  have hcount : ∀ q : ℤ, h.count (r + q * N) = h.count r ∧
      rowRises row (r + q * N) = rowRises row r := fun q => by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show (r : ℤ) + (q + 1) * N = r + q * N + N by ring, h.count_add, h.rises_add]
      exact ih
    | pred q ih =>
      have h1 := h.count_add ((r : ℤ) + (-q - 1) * N)
      have h2 := h.rises_add ((r : ℤ) + (-q - 1) * N)
      rw [show (r : ℤ) + (-q - 1) * N + N = r + (-q) * N by ring] at h1 h2
      exact ⟨h1.symm.trans ih.1, h2.symm.trans ih.2⟩
  have hmk : FreeGroup.of false ^ (row (r + q * N + 1) - row (r + q * N)) =
      FreeGroup.mk [(false, rowRises row r)] := by
    rw [h.row_succ_eq, add_sub_cancel_left, (hcount q).2, mk_false_eq]
  have hdiv : ∀ m : ℕ, m < N → ((m : ℤ) + q * N) / N = q ∧ ((m : ℤ) + q * N) % N = m :=
    fun m hm => ⟨by rw [Int.add_mul_ediv_right _ _ hN.ne',
      Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast hm), zero_add],
      by rw [Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hm)]⟩
  rw [hmk, (hcount q).1, prefixWord, prefixWord, (hdiv r hr).1, (hdiv r hr).2, Int.toNat_natCast,
    mul_assoc, ← crossingWord_succ]
  rcases (Nat.succ_le_of_lt hr).lt_or_eq with hlt | heq
  · rw [show (r : ℤ) + q * N + 1 = ((r + 1 : ℕ) : ℤ) + q * N by push_cast; ring,
      (hdiv _ hlt).1, (hdiv _ hlt).2, Int.toNat_natCast]
  · rw [show (r : ℤ) + q * N + 1 = (q + 1) * N by
        rw [← heq]; push_cast; ring, Int.mul_ediv_cancel _ hN.ne', Int.mul_emod_left,
      zpow_add_one, word, Int.toNat_zero, crossingWord_zero, mul_one, show r + 1 = N from heq]

theorem prefixWord_add (i : ℤ) : h.prefixWord (i + N) = h.word * h.prefixWord i := by
  have hN : (N : ℤ) ≠ 0 := by exact_mod_cast h.pos.ne'
  rw [prefixWord, prefixWord, Int.add_emod_right, Int.add_ediv_of_dvd_right dvd_rfl,
    Int.ediv_self hN, zpow_add, zpow_one, ← mul_assoc]
  congr 1
  exact (Commute.self_zpow h.word (i / N)).eq.symm

/-- The value of the cocycle along the line, read on the arc `i`. -/
def arcValue (i : ℤ) (t : ℝ) : FreeGroup Bool :=
  h.prefixWord i * (FreeGroup.of true ^ (h.crossings t - h.crossings (s i)) *
    FreeGroup.of false ^ (⌊(ℓ t).im⌋ - row i))

theorem arcValue_eq (i : ℤ) : h.arcValue i (s (i + 1)) = h.arcValue (i + 1) (s (i + 1)) := by
  rw [arcValue, arcValue, h.prefixWord_succ, count, sub_self, zpow_zero, one_mul]
  simp only [mul_assoc, ← zpow_add]
  congr 3
  ring

/-- **The cocycle along the line is the word.** -/
theorem exists_follow_word : ∃ H : ℝ → FreeGroup Bool,
    (∀ t, ∀ᶠ u in 𝓝 t, H u = H t * freeJump (ℓ t) (ℓ u)) ∧ ∀ t, H (t + 1) = h.word * H t := by
  choose idx hidx using h.exists_mem_arc
  have hidx_eq : ∀ t i, s i ≤ t → t < s (i + 1) → idx t = i := fun t i h1 h2 => by
    have a := h.strictMono.lt_iff_lt.1 ((hidx t).1.trans_lt h2)
    have b := h.strictMono.lt_iff_lt.1 (h1.trans_lt (hidx t).2)
    omega
  -- the value may be read on either arc at a crossing
  have hval : ∀ t i, t ∈ Icc (s i) (s (i + 1)) →
      h.arcValue (idx t) t = h.arcValue i t := fun t i ht => by
    rcases ht.2.lt_or_eq with hlt | heq
    · rw [hidx_eq t i ht.1 hlt]
    · rw [hidx_eq t (i + 1) heq.ge (heq ▸ h.time_lt (i + 1)), heq, h.arcValue_eq]
  refine ⟨fun t => h.arcValue (idx t) t, fun t => ?_, fun t => ?_⟩
  · -- nearby times share an arc with `t`
    obtain ⟨h1, h2⟩ := hidx t
    have hshare : ∀ᶠ u in 𝓝 t, ∃ j, t ∈ Icc (s j) (s (j + 1)) ∧ u ∈ Icc (s j) (s (j + 1)) := by
      rcases h1.lt_or_eq with hlt | heq
      · filter_upwards [Ioo_mem_nhds hlt h2] with u hu
        exact ⟨idx t, ⟨h1, h2.le⟩, Ioo_subset_Icc_self hu⟩
      · have hp := h.time_lt (idx t - 1)
        rw [sub_add_cancel] at hp
        filter_upwards [Ioo_mem_nhds (hp.trans_eq heq) h2] with u hu
        rcases le_or_gt (s (idx t)) u with hle | hlt
        · exact ⟨idx t, ⟨h1, h2.le⟩, hle, hu.2.le⟩
        · exact ⟨idx t - 1, ⟨(hp.trans_eq heq).le, by rw [sub_add_cancel, heq]⟩,
            hu.1.le, by rw [sub_add_cancel]; exact hlt.le⟩
    by_cases hk : (⌊(ℓ t).im⌋ : ℝ) = (ℓ t).im
    · filter_upwards [hshare, h.crossings_spec t,
        (h.continuous.tendsto t).eventually (eventually_slitJump_eq_zero hk.symm)]
        with u ⟨j, hjt, hju⟩ hu hu'
      rw [hval t j hjt, hval u j hju, arcValue, arcValue, hu, hu'.1, add_zero, freeJump, hu'.1,
        zpow_zero, mul_one]
      simp only [mul_assoc, ← zpow_add]
      congr 3
      ring
    · filter_upwards [hshare, h.crossings_spec t, ((continuous_im.comp h.continuous).tendsto
        t).eventually (eventually_floor_eq hk)] with u ⟨j, hjt, hju⟩ hu hu'
      have hu'' : ⌊(ℓ u).im⌋ = ⌊(ℓ t).im⌋ := hu'
      have hrow : ⌊(ℓ t).im⌋ = row j := by
        obtain ⟨a, b⟩ := h.im_mem j hjt
        refine Int.floor_eq_iff.2 ⟨a, b.lt_of_ne fun e => hk ?_⟩
        rw [e, show (row j : ℝ) + 1 = ((row j + 1 : ℤ) : ℝ) by push_cast; rfl, Int.floor_intCast]
      rw [hval t j hjt, hval u j hju, arcValue, arcValue, hu, freeJump, hu'', hrow, sub_self,
        zpow_zero, mul_one, mul_one, one_mul, mul_assoc, ← zpow_add]
      congr 2
      ring
  · obtain ⟨h1, h2⟩ := hidx t
    have he : idx (t + 1) = idx t + N := hidx_eq _ _ (by rw [h.time_add]; linarith)
      (by rw [add_right_comm, h.time_add]; linarith)
    have hK := h.crossings_add_one t
    have hKs := h.crossings_add_one (s (idx t))
    simp only [arcValue, he, h.prefixWord_add, h.time_add, h.apply_add_one, h.row_add,
      floor_im_add_gridShift, mul_assoc, add_sub_add_right_eq_sub]
    congr 4
    linarith

end CutLine

end Manifold3.SeifertIsotopy

end
