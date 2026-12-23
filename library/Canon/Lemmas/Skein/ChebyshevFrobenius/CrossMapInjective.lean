/-
The model map of a crossing of two components is injective modulo the lattice of the plane over
the cross.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.CrossModel

/-!
# The model map of a crossing is injective modulo the lattice

Let a ball and two tubes be as in `Skein.KCF.IsCrossData`.  The model map `Skein.KCF.crossMap`
is given by one of three formulas: the ball after `Skein.KCF.slabPoint` over the window, and off
the window the first tube or the second tube.  This file proves that it takes the same value at
two points exactly when they have the same height and their plane parts differ by a vector of
the integer lattice; the points need not lie over the cross.

* Two points of the window: the ball is injective, and the height `Skein.KCF.slabHeight` of the
  slab is strictly increasing in the height of the model.
* Two points of one tube: the fibres of a tube are the classes modulo the translation by `1`
  along it, and `Skein.KCF.level` is strictly increasing.
* Points of different tubes: the two tubes are disjoint.
* A point of the window and a point of a tube: the window goes to the image of the inner cube,
  which the tubes miss off the window.

## Main results

* `Skein.KCF.strictMono_level`, `Skein.KCF.strictMono_slabHeight`: the heights of the model are
  strictly increasing.
* `Skein.KCF.IsCrossData.crossMap_eq_iff`: the model map is invariant under the lattice and
  injective modulo it.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.KCF

open Skein.Punctured

/-! ### The heights of the model -/

/-- For positive `r` the function `level r` is strictly increasing. -/
theorem strictMono_level {r : ℝ} (hr : 0 < r) : StrictMono (level r) := by
  intro s t hst
  have h : s / Real.sqrt (1 + s ^ 2) < t / Real.sqrt (1 + t ^ 2) := by
    have := Real.sin_arctan_strictMono hst
    simpa only [Real.sin_arctan] using this
  unfold level
  rw [mul_div_assoc, mul_div_assoc, ← sq, ← sq]
  exact mul_lt_mul_of_pos_left h hr

/-- For positive `r` the values of `level r` lie in the open interval `(-r, r)`. -/
theorem abs_level_lt {r : ℝ} (hr : 0 < r) (t : ℝ) : |level r t| < r := by
  have h1 : |t| < Real.sqrt (1 + t * t) := by
    rw [← Real.sqrt_sq (abs_nonneg t)]
    refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
    rw [sq_abs]
    nlinarith
  have h2 : 0 < Real.sqrt (1 + t * t) := lt_of_le_of_lt (abs_nonneg t) h1
  unfold level
  rw [abs_div, abs_mul, abs_of_pos hr, abs_of_pos h2, div_lt_iff₀ h2]
  exact mul_lt_mul_of_pos_left h1 hr

/-- The function `tilt` is nondecreasing. -/
theorem monotone_tilt : Monotone tilt := by
  intro s t hst
  have h1 := Real.smoothTransition.monotone (show 3 * s + 2 ≤ 3 * t + 2 by linarith)
  have h2 := Real.smoothTransition.monotone (show 3 * s - 1 ≤ 3 * t - 1 by linarith)
  unfold tilt
  linarith

/-- The values of `tilt` lie in `[-1, 1]`. -/
theorem abs_tilt_le (t : ℝ) : |tilt t| ≤ 1 := by
  have h1 := Real.smoothTransition.nonneg (3 * t + 2)
  have h2 := Real.smoothTransition.le_one (3 * t + 2)
  have h3 := Real.smoothTransition.nonneg (3 * t - 1)
  have h4 := Real.smoothTransition.le_one (3 * t - 1)
  unfold tilt
  rw [abs_le]
  constructor <;> linarith

/-- For positive `r` the height of the slab over a point of the plane is strictly increasing in
the height of the model. -/
theorem strictMono_slabHeight {r : ℝ} (hr : 0 < r) (X Y : ℝ) : StrictMono (slabHeight r X Y) := by
  intro s t hst
  have h1 := strictMono_level hr hst
  have h2 := mul_le_mul_of_nonneg_right (monotone_tilt hst.le)
    (mul_nonneg (hill_nonneg X) (hill_nonneg Y))
  unfold slabHeight
  linarith

/-- For positive `r` the height of the slab is at most `r + 1` in absolute value. -/
theorem abs_slabHeight_le {r : ℝ} (hr : 0 < r) (X Y t : ℝ) : |slabHeight r X Y t| ≤ r + 1 := by
  have h1 := abs_level_lt hr t
  have h2 : |tilt t * (hill X * hill Y)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (hill_nonneg X) (hill_nonneg Y))]
    exact mul_le_one₀ (abs_tilt_le t) (mul_nonneg (hill_nonneg X) (hill_nonneg Y))
      (mul_le_one₀ (hill_le_one X) (hill_nonneg Y) (hill_le_one Y))
  unfold slabHeight
  exact (abs_add_le _ _).trans (by linarith)

/-! ### Differences from the nearest half-integer -/

/-- Two real numbers which differ by an integer have the same difference from the nearest
half-integer. -/
theorem sub_half_sub_round_eq_of_sub_eq {a b : ℝ} {k : ℤ} (h : a - b = k) :
    a - 1 / 2 - round (a - 1 / 2) = b - 1 / 2 - round (b - 1 / 2) := by
  have ha : a - 1 / 2 = b - 1 / 2 + k := by linarith
  rw [ha, round_add_intCast]
  push_cast
  ring

/-- Two real numbers with the same difference from the nearest half-integer differ by an
integer. -/
theorem exists_sub_eq_of_sub_half_sub_round_eq {a b : ℝ}
    (h : a - 1 / 2 - round (a - 1 / 2) = b - 1 / 2 - round (b - 1 / 2)) :
    ∃ k : ℤ, a - b = k := by
  refine ⟨round (a - 1 / 2) - round (b - 1 / 2), ?_⟩
  push_cast
  linarith

/-- A pair of integers is a vector of the lattice of the plane. -/
theorem mem_lattice_of_eq_intCast {a b : ℝ} {m n : ℤ} (ha : a = m) (hb : b = n) :
    ((a, b) : ℝ × ℝ) ∈ lattice :=
  ⟨(m, n), by rw [ha, hb]; rfl⟩

/-- The coordinates of a vector of the lattice of the plane are integers. -/
theorem exists_eq_intCast_of_mem_lattice {a b : ℝ} (h : ((a, b) : ℝ × ℝ) ∈ lattice) :
    ∃ m n : ℤ, a = m ∧ b = n := by
  obtain ⟨⟨m, n⟩, hmn⟩ := h
  exact ⟨m, n, (congrArg Prod.fst hmn).symm, (congrArg Prod.snd hmn).symm⟩

/-! ### Fibres of a tube -/

/-- Two points of `ℝ³` differ by a multiple of the first vector of the basis exactly when their
first coordinates differ by an integer and their other coordinates agree. -/
theorem sub_mem_zmultiples_single_iff {a b c a' b' c' : ℝ} :
    (!₂[a, b, c] - !₂[a', b', c'] : EuclideanSpace ℝ (Fin 3)) ∈
        AddSubgroup.zmultiples (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) ↔
      (∃ k : ℤ, a - a' = k) ∧ b = b' ∧ c = c' := by
  rw [AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, hk⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hk
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hk
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hk
    simp at h0 h1 h2
    exact ⟨⟨k, h0.symm⟩, by linarith, by linarith⟩
  · rintro ⟨⟨k, hk⟩, rfl, rfl⟩
    refine ⟨k, ?_⟩
    ext i
    fin_cases i <;> simp [hk]

/-! ### The model map -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M}
  {c₁ c₂ : ℝ × ℝ → M} {S₁ S₂ : ℝ → ℝ} {e₁ e₂ r : ℝ} {π₁ π₂ : EuclideanSpace ℝ (Fin 3) → M}

/-- The radius of the data of a cross is positive. -/
theorem IsCrossData.radius_pos (h : IsCrossData o φ c₁ c₂ S₁ S₂ e₁ e₂ r π₁ π₂) : 0 < r := by
  have := h.tube₁.radius_pos
  linarith

/-- The radius of the data of a cross is at most `1/192`. -/
theorem IsCrossData.radius_le (h : IsCrossData o φ c₁ c₂ S₁ S₂ e₁ e₂ r π₁ π₂) : r ≤ 1 / 192 := by
  have h1 := h.tube₁.radius_le
  rw [abs_mul, h.side₁, abs_of_pos (by norm_num : (0 : ℝ) < 32)] at h1
  linarith

/-- The inner cube lies in the standard ball. -/
theorem innerCube_subset_standardBall : innerCube ⊆ standardBall := fun _ hq k =>
  (hq k).trans (by norm_num)

/-- At every point the model map is given by one of its three formulas: over the window it is
the ball at a point of the inner cube; elsewhere it is the first tube or the second tube, and
there its value lies outside the image of the inner cube. -/
theorem IsCrossData.crossMap_cases (h : IsCrossData o φ c₁ c₂ S₁ S₂ e₁ e₂ r π₁ π₂)
    (p : EuclideanSpace ℝ (Fin 3)) :
    (!₂[8 * (p 0 - 1 / 2 - round (p 0 - 1 / 2)), 8 * (p 1 - 1 / 2 - round (p 1 - 1 / 2)),
        slabHeight r (8 * (p 0 - 1 / 2 - round (p 0 - 1 / 2)))
          (8 * (p 1 - 1 / 2 - round (p 1 - 1 / 2))) (p 2)] ∈ innerCube ∧
      crossMap φ π₁ π₂ r p =
        φ !₂[8 * (p 0 - 1 / 2 - round (p 0 - 1 / 2)), 8 * (p 1 - 1 / 2 - round (p 1 - 1 / 2)),
          slabHeight r (8 * (p 0 - 1 / 2 - round (p 0 - 1 / 2)))
            (8 * (p 1 - 1 / 2 - round (p 1 - 1 / 2))) (p 2)]) ∨
    (crossMap φ π₁ π₂ r p ∉ φ '' innerCube ∧
      crossMap φ π₁ π₂ r p = π₁ !₂[p 0, p 1 - 1 / 2 - round (p 1 - 1 / 2), level r (p 2)]) ∨
    (crossMap φ π₁ π₂ r p ∉ φ '' innerCube ∧
      crossMap φ π₁ π₂ r p = π₂ !₂[p 1, -(p 0 - 1 / 2 - round (p 0 - 1 / 2)), level r (p 2)]) := by
  have hr := h.radius_pos
  have hr' := h.radius_le
  have hx2 := abs_sub_round (p 0 - 1 / 2)
  have hy2 := abs_sub_round (p 1 - 1 / 2)
  by_cases hw : |p 0 - 1 / 2 - round (p 0 - 1 / 2)| ≤ 5 / 16 ∧
      |p 1 - 1 / 2 - round (p 1 - 1 / 2)| ≤ 5 / 16
  · left
    refine ⟨fun k => ?_, ?_⟩
    · fin_cases k
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, abs_mul]
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        linarith [hw.1]
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, abs_mul]
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        linarith [hw.2]
      · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
        exact (abs_slabHeight_le hr _ _ _).trans (by linarith)
    · unfold crossMap
      rw [if_pos hw]
      unfold slabPoint
      rw [add_sub_cancel_left, add_sub_cancel_left]
  · right
    by_cases hlt : |p 1 - 1 / 2 - round (p 1 - 1 / 2)| < |p 0 - 1 / 2 - round (p 0 - 1 / 2)|
    · left
      have hx : 5 / 16 < |p 0 - 1 / 2 - round (p 0 - 1 / 2)| := by
        by_contra hcon
        exact hw ⟨not_lt.1 hcon, (hlt.trans_le (not_lt.1 hcon)).le⟩
      have hval : crossMap φ π₁ π₂ r p
          = π₁ !₂[p 0, p 1 - 1 / 2 - round (p 1 - 1 / 2), level r (p 2)] := by
        unfold crossMap
        rw [if_neg hw, if_pos hlt]
      refine ⟨?_, hval⟩
      have hshift : π₁ !₂[p 0, p 1 - 1 / 2 - round (p 1 - 1 / 2), level r (p 2)]
          = π₁ !₂[p 0 - round (p 0 - 1 / 2), p 1 - 1 / 2 - round (p 1 - 1 / 2), level r (p 2)] :=
        (h.tube₁.cover.2.2.2 _ _).2
          (sub_mem_zmultiples_single_iff.2 ⟨⟨round (p 0 - 1 / 2), by ring⟩, rfl, rfl⟩)
      have e : p 0 - round (p 0 - 1 / 2) - 1 / 2 = p 0 - 1 / 2 - round (p 0 - 1 / 2) := by ring
      rw [hval, hshift]
      exact h.tube₁.notMem_innerCube _ _ _ (by rw [e]; exact hx) (by rw [e]; exact hx2)
    · right
      have hy : 5 / 16 < |p 1 - 1 / 2 - round (p 1 - 1 / 2)| := by
        by_contra hcon
        exact hw ⟨(not_lt.1 hlt).trans (not_lt.1 hcon), not_lt.1 hcon⟩
      have hval : crossMap φ π₁ π₂ r p
          = π₂ !₂[p 1, -(p 0 - 1 / 2 - round (p 0 - 1 / 2)), level r (p 2)] := by
        unfold crossMap
        rw [if_neg hw, if_neg hlt]
      refine ⟨?_, hval⟩
      have hshift : π₂ !₂[p 1, -(p 0 - 1 / 2 - round (p 0 - 1 / 2)), level r (p 2)]
          = π₂ !₂[p 1 - round (p 1 - 1 / 2), -(p 0 - 1 / 2 - round (p 0 - 1 / 2)),
            level r (p 2)] :=
        (h.tube₂.cover.2.2.2 _ _).2
          (sub_mem_zmultiples_single_iff.2 ⟨⟨round (p 1 - 1 / 2), by ring⟩, rfl, rfl⟩)
      have e : p 1 - round (p 1 - 1 / 2) - 1 / 2 = p 1 - 1 / 2 - round (p 1 - 1 / 2) := by ring
      rw [hval, hshift]
      exact h.tube₂.notMem_innerCube _ _ _ (by rw [e]; exact hy) (by rw [e]; exact hy2)

/-- The model map is invariant under the translations by the vectors of the lattice of the
plane. -/
theorem IsCrossData.crossMap_eq_of_sub_mem_lattice
    (h : IsCrossData o φ c₁ c₂ S₁ S₂ e₁ e₂ r π₁ π₂) {p p' : EuclideanSpace ℝ (Fin 3)}
    (hl : ((p 0 - p' 0, p 1 - p' 1) : ℝ × ℝ) ∈ lattice) (h2 : p 2 = p' 2) :
    crossMap φ π₁ π₂ r p = crossMap φ π₁ π₂ r p' := by
  obtain ⟨m, n, hm, hn⟩ := exists_eq_intCast_of_mem_lattice hl
  have hx := sub_half_sub_round_eq_of_sub_eq hm
  have hy := sub_half_sub_round_eq_of_sub_eq hn
  unfold crossMap
  rw [hx, hy, h2]
  split_ifs
  · rfl
  · exact (h.tube₁.cover.2.2.2 _ _).2 (sub_mem_zmultiples_single_iff.2 ⟨⟨m, hm⟩, rfl, rfl⟩)
  · exact (h.tube₂.cover.2.2.2 _ _).2 (sub_mem_zmultiples_single_iff.2 ⟨⟨n, hn⟩, rfl, rfl⟩)

/-- The model map takes the same value at two points exactly when they have the same height and
their plane parts differ by a vector of the lattice: two points of the window by the injectivity
of the ball and the monotonicity of the height of the slab, two points of one tube by the fibres
of the tube, points of different tubes by the disjointness of the tubes, and a point of a tube
and a point of the window because the tubes miss the image of the inner cube off the window. -/
theorem IsCrossData.crossMap_eq_iff (h : IsCrossData o φ c₁ c₂ S₁ S₂ e₁ e₂ r π₁ π₂)
    (p p' : EuclideanSpace ℝ (Fin 3)) :
    crossMap φ π₁ π₂ r p = crossMap φ π₁ π₂ r p' ↔
      ((p 0 - p' 0, p 1 - p' 1) : ℝ × ℝ) ∈ lattice ∧ p 2 = p' 2 := by
  have hr := h.radius_pos
  refine ⟨fun heq => ?_, fun hl => h.crossMap_eq_of_sub_mem_lattice hl.1 hl.2⟩
  rcases h.crossMap_cases p with ⟨hq, hv⟩ | ⟨hn, hv⟩ | ⟨hn, hv⟩ <;>
    rcases h.crossMap_cases p' with ⟨hq', hv'⟩ | ⟨hn', hv'⟩ | ⟨hn', hv'⟩
  · -- two points of the window
    have hpt := h.ball.2.2 (innerCube_subset_standardBall hq) (innerCube_subset_standardBall hq')
      (hv.symm.trans (heq.trans hv'))
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hpt
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hpt
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hpt
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      at h0 h1 h2
    have hx : p 0 - 1 / 2 - round (p 0 - 1 / 2) = p' 0 - 1 / 2 - round (p' 0 - 1 / 2) := by
      linarith
    have hy : p 1 - 1 / 2 - round (p 1 - 1 / 2) = p' 1 - 1 / 2 - round (p' 1 - 1 / 2) := by
      linarith
    rw [hx, hy] at h2
    obtain ⟨m, hm⟩ := exists_sub_eq_of_sub_half_sub_round_eq hx
    obtain ⟨n, hn⟩ := exists_sub_eq_of_sub_half_sub_round_eq hy
    exact ⟨mem_lattice_of_eq_intCast hm hn, (strictMono_slabHeight hr _ _).injective h2⟩
  · exact absurd ⟨_, hq, (heq.symm.trans hv).symm⟩ hn'
  · exact absurd ⟨_, hq, (heq.symm.trans hv).symm⟩ hn'
  · exact absurd ⟨_, hq', (heq.trans hv').symm⟩ hn
  · -- two points of the arms of the first tube
    obtain ⟨⟨m, hm⟩, hy, hl⟩ := sub_mem_zmultiples_single_iff.1
      ((h.tube₁.cover.2.2.2 _ _).1 (hv.symm.trans (heq.trans hv')))
    obtain ⟨n, hn⟩ := exists_sub_eq_of_sub_half_sub_round_eq hy
    exact ⟨mem_lattice_of_eq_intCast hm hn, (strictMono_level hr).injective hl⟩
  · exact absurd (hv.symm.trans (heq.trans hv'))
      (fun hc => Set.disjoint_left.1 h.disjoint_tubes ⟨_, rfl⟩ ⟨_, hc.symm⟩)
  · exact absurd ⟨_, hq', (heq.trans hv').symm⟩ hn
  · exact absurd (hv'.symm.trans (heq.symm.trans hv))
      (fun hc => Set.disjoint_left.1 h.disjoint_tubes ⟨_, rfl⟩ ⟨_, hc.symm⟩)
  · -- two points of the arms of the second tube
    obtain ⟨⟨n, hn⟩, hx, hl⟩ := sub_mem_zmultiples_single_iff.1
      ((h.tube₂.cover.2.2.2 _ _).1 (hv.symm.trans (heq.trans hv')))
    obtain ⟨m, hm⟩ := exists_sub_eq_of_sub_half_sub_round_eq (neg_inj.1 hx)
    exact ⟨mem_lattice_of_eq_intCast hm hn, (strictMono_level hr).injective hl⟩

end Skein.KCF
