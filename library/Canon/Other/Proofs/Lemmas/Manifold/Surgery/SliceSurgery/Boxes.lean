import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SliceSurgery.BoxMove
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SliceSurgery.BoxTube
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SliceSurgery.Forget
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding

/-!
# The slice model of a family of boxes

Disjoint positively embedded boxes which a compact set crosses only near their axes give a slice
model: the tubes go round the middle slices, and outside a given open set which contains the rest
of the set and of the axes every point is read.

## Main results

* `Canon.SliceBox.exists_sliceModel`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.SliceBox

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The disc coordinate of a point at positive distance from the core, in polar form. -/
theorem exists_squeeze_mul_unitPoint (r : ℝ) (hr : 0 < r) : ∃ m : ℝ, 0 < m ∧ m < 1 / 2 ∧
    ∀ t, squeeze (1 / 2) (r * unitPoint t) = m * unitPoint t := by
  refine ⟨1 / 2 * (√(1 + r ^ 2))⁻¹ * r, by positivity, ?_, fun t => ?_⟩
  · have h := norm_squeeze_lt (δ := 1 / 2) (by norm_num) ((r : ℂ) * unitPoint 0)
    rw [squeeze_eq (by norm_num), norm_smul, Real.norm_of_nonneg (by positivity), norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hr.le, unitPoint, Circle.norm_coe, mul_one] at h
    exact h
  · rw [squeeze_eq (by norm_num), norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
      unitPoint, Circle.norm_coe, mul_one, Complex.real_smul]
    push_cast
    ring

theorem coe_unitPoint (t : ℝ) : unitPoint t =
    (Real.cos (2 * Real.pi * t) : ℂ) + (Real.sin (2 * Real.pi * t) : ℂ) * Complex.I := by
  rw [unitPoint, Circle.coe_exp, Complex.exp_mul_I]
  push_cast
  rfl

/-- The tube in polar form of the disc coordinate. -/
theorem tube_polar {r : ℝ} (hr : 0 < r) (t u : ℝ) : ∃ m, 0 < m ∧ m < 1 / 2 ∧
    tube (u, r * unitPoint t) = WithLp.toLp 2 ![m * Real.sin (2 * Real.pi * t),
      (1 + m * Real.cos (2 * Real.pi * t)) * Real.cos (2 * Real.pi * u),
      (1 + m * Real.cos (2 * Real.pi * t)) * Real.sin (2 * Real.pi * u)] ∧
    cap (t, r * unitPoint u) = WithLp.toLp 2 ![Real.sin (2 * Real.pi * t) / 2,
      Real.cos (2 * Real.pi * t) * (m * Real.cos (2 * Real.pi * u)),
      Real.cos (2 * Real.pi * t) * (m * Real.sin (2 * Real.pi * u))] := by
  obtain ⟨m, hm, hm', h⟩ := exists_squeeze_mul_unitPoint r hr
  refine ⟨m, hm, hm', ?_, ?_⟩
  · show cylinder (u, squeeze (1 / 2) ((r : ℂ) * unitPoint t)) = _
    rw [h, coe_unitPoint]
    simp [cylinder, -Complex.ofReal_cos, -Complex.ofReal_sin]
  · show capCoord (t, squeeze (1 / 2) ((r : ℂ) * unitPoint u)) = _
    rw [h, coe_unitPoint]
    simp [capCoord, -Complex.ofReal_cos, -Complex.ofReal_sin]

theorem abs_mul_trig_lt {m : ℝ} (hm : 0 < m) (hm' : m < 1 / 2) (x : ℝ) :
    |m * Real.sin x| < 1 / 2 ∧ |m * Real.cos x| < 1 / 2 := by
  rw [abs_mul, abs_mul, abs_of_pos hm]
  exact ⟨(mul_le_of_le_one_right hm.le (Real.abs_sin_le_one x)).trans_lt hm',
    (mul_le_of_le_one_right hm.le (Real.abs_cos_le_one x)).trans_lt hm'⟩

theorem radius_tube {m c : ℝ} (hm : |m * c| < 1 / 2) (u a : ℝ) :
    radius (WithLp.toLp 2 ![a, (1 + m * c) * Real.cos u, (1 + m * c) * Real.sin u] : E3) =
      1 + m * c := by
  rw [radius]
  simp only [Matrix.cons_val]
  rw [show ((1 + m * c) * Real.cos u) ^ 2 + ((1 + m * c) * Real.sin u) ^ 2 = (1 + m * c) ^ 2 by
    linear_combination (1 + m * c) ^ 2 * Real.cos_sq_add_sin_sq u,
    Real.sqrt_sq (by linarith [(abs_lt.1 hm).1])]

theorem height_tube {m : ℝ} (hm : 0 < m) (hm' : m < 1 / 2) (t : ℝ) :
    window (m * Real.sin (2 * Real.pi * t)) = 1 ∧
      height (m * Real.sin (2 * Real.pi * t)) (1 + m * Real.cos (2 * Real.pi * t)) =
        m * Real.cos (2 * Real.pi * t) := by
  obtain ⟨h1, h2⟩ := abs_mul_trig_lt hm hm' (2 * Real.pi * t)
  have hw : window (m * Real.sin (2 * Real.pi * t)) = 1 :=
    window_eq_one (by nlinarith [abs_lt.1 h1])
  refine ⟨hw, ?_⟩
  rw [height, hw, drop_eq_one (by linarith [(abs_lt.1 h2).2])]
  ring

theorem tube_mem_boxCore_iff {r : ℝ} (hr : 0 < r) (t u : ℝ) :
    tube (u, r * unitPoint t) ∈ boxCore ↔ Real.cos (2 * Real.pi * t) ≤ 0 := by
  obtain ⟨m, hm, hm', he, -⟩ := tube_polar hr t u
  obtain ⟨h1, h2⟩ := abs_mul_trig_lt hm hm' (2 * Real.pi * t)
  obtain ⟨hw, hh⟩ := height_tube hm hm' t
  rw [he, boxCore, mem_ofPred_eq, radius_tube h2]
  simp only [Matrix.cons_val, hw, hh, sub_self, zero_div]
  refine ⟨fun h => nonpos_of_mul_nonpos_right h.2 hm, fun h => ⟨?_, ?_⟩⟩
  · nlinarith [abs_lt.1 h1]
  · exact mul_nonpos_of_nonneg_of_nonpos hm.le h

theorem move_tube {r : ℝ} (hr : 0 < r) {t : ℝ} (u : ℝ) (ht : 0 < Real.cos (2 * Real.pi * t)) :
    move (tube (u, r * unitPoint t)) = cap (t, r * unitPoint u) := by
  obtain ⟨m, hm, hm', he, he'⟩ := tube_polar hr t u
  obtain ⟨h1, h2⟩ := abs_mul_trig_lt hm hm' (2 * Real.pi * t)
  obtain ⟨hw, hh⟩ := height_tube hm hm' t
  have hpos : 0 < 1 + m * Real.cos (2 * Real.pi * t) := by linarith [(abs_lt.1 h2).1]
  have hf : factor (m * Real.sin (2 * Real.pi * t)) (1 + m * Real.cos (2 * Real.pi * t)) *
      (1 + m * Real.cos (2 * Real.pi * t)) = m * Real.cos (2 * Real.pi * t) := by
    rw [height_eq_factor_mul hpos.ne', hh]
  have hs : shrink (tube (u, r * unitPoint t)) = WithLp.toLp 2 ![m * Real.sin (2 * Real.pi * t),
      m * Real.cos (2 * Real.pi * t) * Real.cos (2 * Real.pi * u),
      m * Real.cos (2 * Real.pi * t) * Real.sin (2 * Real.pi * u)] := by
    rw [he, shrink, radius_tube h2]
    simp only [Matrix.cons_val, ← mul_assoc, hf]
  have hsq : (m * Real.sin (2 * Real.pi * t)) ^ 2 +
      ((m * Real.cos (2 * Real.pi * t) * Real.cos (2 * Real.pi * u)) ^ 2 +
        (m * Real.cos (2 * Real.pi * t) * Real.sin (2 * Real.pi * u)) ^ 2) = m ^ 2 := by
    linear_combination (m * Real.cos (2 * Real.pi * t)) ^ 2 *
      Real.cos_sq_add_sin_sq (2 * Real.pi * u) +
      m ^ 2 * Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  rw [move, hs, he', spread]
  simp only [Matrix.cons_val, spreadCoord, hsq, Real.sqrt_sq hm.le,
    pinch_eq_half (show m ≤ 4 by linarith)]
  ext i
  fin_cases i <;> simp <;> field_simp

theorem tube_mem_boxSupp (p : ℝ × ℂ) : tube p ∈ boxSupp := by
  obtain ⟨hre, him⟩ := squeeze_re_abs_lt p.2
  refine ⟨?_, ?_⟩
  · simp only [tube, cylinder, Matrix.cons_val]
    nlinarith [abs_lt.1 him]
  · rw [tube, sq_add_sq_cylinder]
    nlinarith [abs_lt.1 hre]

theorem tube_zero (t : ℝ) : tube (t, 0) 0 = 0 ∧ tube (t, 0) 1 ^ 2 + tube (t, 0) 2 ^ 2 = 1 := by
  refine ⟨by simp [tube, cylinder, squeeze_zero], ?_⟩
  rw [tube, sq_add_sq_cylinder, squeeze_zero]
  simp

theorem tube_zero_mem_boxCore (t : ℝ) : tube (t, 0) ∈ boxCore := by
  obtain ⟨h0, hr⟩ := tube_zero t
  have hw := window_eq_one (u := 0) (by norm_num)
  refine ⟨by rw [h0]; norm_num, ?_⟩
  rw [h0, radius, hr, Real.sqrt_one, height, hw, drop_eq_one (by norm_num)]
  norm_num

theorem cap_zero (t : ℝ) :
    cap (t, 0) 1 ^ 2 + cap (t, 0) 2 ^ 2 = 0 ∧ cap (t, 0) 0 ^ 2 ≤ 1 / 4 := by
  have := Real.sin_sq_le_one (2 * Real.pi * t)
  simp [cap, capCoord, squeeze_zero]
  nlinarith

theorem cap_mem_boxSupp (p : ℝ × ℂ) : cap p ∈ boxSupp := by
  obtain ⟨hre, him⟩ := squeeze_re_abs_lt p.2
  have := Real.sin_sq_le_one (2 * Real.pi * p.1)
  have := Real.cos_sq_le_one (2 * Real.pi * p.1)
  have h1 : (squeeze (1 / 2) p.2).re ^ 2 ≤ 1 := by nlinarith [abs_lt.1 hre]
  have h2 : (squeeze (1 / 2) p.2).im ^ 2 ≤ 1 := by nlinarith [abs_lt.1 him]
  refine ⟨?_, ?_⟩ <;> simp [cap, capCoord, mul_pow, div_pow] <;> nlinarith

theorem move_ne_cap {x : E3} (hx : x ∉ boxCore) (t : ℝ) : move x ≠ cap (t, 0) := by
  intro he
  obtain ⟨h12, h0⟩ := cap_zero t
  rw [← he, radial_move] at h12
  rcases notMem_boxCore hx with h | ⟨hr, hh, -⟩
  · rw [← he, move_eq_self_of_far h] at h0
    linarith
  · rw [height_eq_factor_mul hr.ne'] at h12
    exact pow_ne_zero 2 hh.ne' h12

theorem move_mem_boxSupp {x : E3} (hx : x ∈ boxSupp) (hc : x ∉ boxCore) :
    move x ∈ boxSupp := by
  rcases notMem_boxCore hc with h | ⟨hr, hh, -⟩
  · rwa [move_eq_self_of_far h]
  refine ⟨?_, ?_⟩
  · have h0 : move x 0 = spreadCoord (shrink x 1 ^ 2 + shrink x 2 ^ 2) (x 0) := by
      simp [move, spread, shrink]
    rw [h0, spreadCoord]
    set q := shrink x 1 ^ 2 + shrink x 2 ^ 2
    set s := √(x 0 ^ 2 + q)
    have hq : 0 ≤ q := by positivity
    have hs : x 0 ^ 2 ≤ s ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      linarith
    rcases le_total (1 / 2) s with h | h
    · have h1 : 0 ≤ pinch s / s :=
        div_nonneg (by linarith [half_le_pinch s]) (by linarith)
      have h2 : pinch s / s ≤ 1 := (div_le_one (by linarith)).2 (pinch_le h)
      rw [mul_pow]
      exact (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ h1 h2)).trans hx.1
    · rw [pinch_eq_half (by linarith), mul_pow, div_pow, mul_div_left_comm]
      rcases (Real.sqrt_nonneg (x 0 ^ 2 + q)).eq_or_lt with h' | h'
      · simp [s, ← h']
      · calc (1 / 2 : ℝ) ^ 2 * (x 0 ^ 2 / s ^ 2) ≤ (1 / 2) ^ 2 * 1 := by
              gcongr
              exact (div_le_one (pow_pos h' 2)).2 hs
          _ ≤ 36 := by norm_num
  · rw [radial_move, height_eq_factor_mul hr.ne']
    exact (pow_le_pow_left₀ hh.le (height_le _ _) 2).trans ((radius_sq x).le.trans hx.2)

theorem boxSlab_subset {x : E3} (h0 : x 0 ^ 2 ≤ 25) (h12 : x 1 ^ 2 + x 2 ^ 2 ≤ 1 / 9) :
    x ∈ boxCore := by
  have hr : radius x ≤ 1 / 3 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  refine ⟨h0, ?_⟩
  rw [height, drop_eq_one (by linarith)]
  linarith [window_nonneg (x 0)]

theorem boxCore_subset : boxCore ⊆ {x | x 0 ^ 2 < 36 ∧ x 1 ^ 2 + x 2 ^ 2 < 36} := fun x hx => by
  refine ⟨hx.1.trans_lt (by norm_num), ?_⟩
  have h : radius x ≤ 4 / 3 := by
    linarith [sub_one_le_height (x 0) (radius x), hx.2, window_nonneg (x 0)]
  rw [← radius_sq]
  nlinarith [radius_nonneg x]

theorem isCompact_boxSupp : IsCompact boxSupp := by
  refine Metric.isCompact_of_isClosed_isBounded
    ((isClosed_le (f := fun x : E3 => x 0 ^ 2) (by fun_prop) continuous_const).inter
    (isClosed_le (f := fun x : E3 => x 1 ^ 2 + x 2 ^ 2) (by fun_prop) continuous_const))
      ((Metric.isBounded_closedBall
      (x := (0 : E3)) (r := 9)).subset fun x hx => ?_)
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  linarith [hx.1, hx.2]

/-- Every point is read, is in the slab about the axis away from the middle slice, or is on the
kept part of the axis. -/
theorem exists_move_eq (y : E3) :
    (y 0 ^ 2 ≤ 25 ∧ y 1 ^ 2 + y 2 ^ 2 ≤ 1 / 9 ∧ 1 / 16 ≤ y 0 ^ 2) ∨
      (∃ x, x ∉ boxCore ∧ move x = y) ∨
      ∃ t, 0 < Real.cos (2 * Real.pi * t) ∧ cap (t, 0) = y := by
  rcases lt_or_ge 25 (y 0 ^ 2) with hfar | hfar
  · exact .inr (.inl ⟨y, fun h => absurd h.1 (not_le.2 hfar), move_eq_self_of_far hfar⟩)
  rcases (add_nonneg (sq_nonneg (y 1)) (sq_nonneg (y 2))).eq_or_lt with h12 | h12
  · rcases lt_or_ge (y 0 ^ 2) (1 / 16) with h | h
    · refine .inr (.inr (exists_cap_eq ?_ ?_ ?_))
      · exact pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (y 1), sq_nonneg (y 2)])
      · exact pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (y 1), sq_nonneg (y 2)])
      · exact abs_lt.2 ⟨by nlinarith, by nlinarith⟩
    · exact .inl ⟨hfar, by rw [← h12]; norm_num, h⟩
  -- the height and the radius are found by the intermediate value theorem
  set q := y 1 ^ 2 + y 2 ^ 2
  set h' := √q
  have hq : h' ^ 2 = q := Real.sq_sqrt h12.le
  have hh' : 0 < h' := Real.sqrt_pos.2 h12
  have hfix : ∀ u : ℝ, 25 ≤ u ^ 2 → spreadCoord q u = u := fun u hu => by
    have hs : 5 ≤ √(u ^ 2 + q) := Real.le_sqrt_of_sq_le (by linarith)
    rw [spreadCoord, pinch_eq_self hs, div_self (by linarith), mul_one]
  have hcont : Continuous (spreadCoord q) := continuous_iff_continuousAt.2 fun u =>
    (exists_hasDerivAt_spreadCoord h12 u).elim fun d hd => hd.2.continuousAt
  obtain ⟨u, -, hu⟩ := intermediate_value_Icc (by linarith [abs_nonneg (y 0)] :
    -(|y 0| + 5) ≤ |y 0| + 5) hcont.continuousOn
    (show y 0 ∈ Icc (spreadCoord q (-(|y 0| + 5))) (spreadCoord q (|y 0| + 5)) by
      rw [hfix _ (by nlinarith [abs_nonneg (y 0)]), hfix _ (by nlinarith [abs_nonneg (y 0)])]
      exact ⟨by linarith [neg_abs_le (y 0)], by linarith [le_abs_self (y 0)]⟩)
  obtain ⟨r, hr, hru⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ h' + 3)
    (continuous_height.comp (continuous_const.prodMk continuous_id) :
      Continuous fun r => height u r).continuousOn
    (show h' ∈ Icc (height u 0) (height u (h' + 3)) from
      ⟨(height_le u 0).trans hh'.le, by rw [height, drop_eq_zero (by linarith)]; linarith⟩)
  replace hru : height u r = h' := hru
  have hr0 : 0 < r := lt_of_lt_of_le (hru ▸ hh') (height_le u r)
  set x : E3 := WithLp.toLp 2 ![u, r / h' * y 1, r / h' * y 2]
  have hrad : radius x = r := by
    rw [radius]
    simp only [x, Matrix.cons_val]
    rw [show (r / h' * y 1) ^ 2 + (r / h' * y 2) ^ 2 = (r / h') ^ 2 * h' ^ 2 by rw [hq]; ring,
      ← mul_pow, div_mul_cancel₀ _ hh'.ne', Real.sqrt_sq hr0.le]
  have hmx : move x = y := by
    have hl : factor u r * (r / h') = 1 := by
      rw [mul_div, height_eq_factor_mul hr0.ne', hru, div_self hh'.ne']
    have hs : shrink x = WithLp.toLp 2 ![u, y 1, y 2] := by
      rw [shrink, hrad]
      simp only [x, Matrix.cons_val, ← mul_assoc, hl, one_mul]
    rw [move, hs, spread]
    ext i
    fin_cases i <;> simp [← hu, q]
  by_cases hxc : x ∈ boxCore
  swap
  · exact .inr (.inl ⟨x, hxc, hmx⟩)
  obtain ⟨hx0, hxh⟩ := hxc
  simp only [hrad] at hxh
  simp only [x, Matrix.cons_val, hru] at hx0 hxh
  refine .inl ⟨hfar, ?_, ?_⟩
  · rw [← hq]
    nlinarith [window_nonneg u]
  · have hu1 : 1 < u ^ 2 := by
      by_contra hu1
      rw [window_eq_one (not_lt.1 hu1)] at hxh
      linarith
    set s := √(u ^ 2 + q)
    have hs : 0 < s := Real.sqrt_pos.2 (by linarith)
    have hs2 : s ^ 2 = u ^ 2 + q := Real.sq_sqrt (by linarith)
    have hq9 : h' ≤ 1 / 3 := by linarith [window_nonneg u]
    rw [← hu, spreadCoord, mul_pow, div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hs 2), hs2]
    have hq' : q ≤ 1 / 9 := by nlinarith
    nlinarith [half_le_pinch s, mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) (half_le_pinch s) 2) (sq_nonneg u)]

section Family

variable {m : ℕ} (b : Fin m → E3 → E3)

open scoped Classical in
/-- The reading maps in all boxes. -/
def moveBoxes (p : E3) : E3 :=
  if h : ∃ w : Fin m × E3, b w.1 w.2 = p then b h.choose.1 (move h.choose.2) else p

variable {b}

theorem moveBoxes_apply (hinj : ∀ i, Injective (b i))
    (hdis : Pairwise (Disjoint on fun i => range (b i))) (i : Fin m) (x : E3) :
    moveBoxes b (b i x) = b i (move x) := by
  have h : ∃ w : Fin m × E3, b w.1 w.2 = b i x := ⟨(i, x), rfl⟩
  rw [moveBoxes, dif_pos h]
  have hs := h.choose_spec
  obtain hi : h.choose.1 = i := by
    by_contra hne
    exact disjoint_left.1 (hdis hne) (mem_range_self _) ⟨x, hs.symm⟩
  rw [hi] at hs ⊢
  rw [hinj i hs]

theorem moveBoxes_of_notMem {p : E3} (hp : ∀ i, p ∉ range (b i)) : moveBoxes b p = p :=
  dif_neg fun ⟨w, hw⟩ => hp w.1 ⟨w.2, hw⟩

/-- The slice model of a family of boxes. -/
theorem exists_sliceModel {U N S : Set E3}
    (hb : ∀ i, Skein.IsPositiveEmbedding (standardOrientation 3) (b i))
    (hdis : Pairwise (Disjoint on fun i => range (b i))) (hbU : ∀ i, b i '' boxSupp ⊆ U)
    (hS : IsCompact S) (hSb : ∀ i, S ∩ range (b i) ⊆ b i '' {x | x 1 ^ 2 + x 2 ^ 2 ≤ 1 / 9})
    (hSN : (S ∪ ⋃ i, b i '' {x | x 0 ^ 2 ≤ 25 ∧ x 1 ^ 2 + x 2 ^ 2 ≤ 1 / 9}) \
      (⋃ i, b i '' {x | x 0 ^ 2 < 1 / 16}) ⊆ N) :
    ∃ A : SliceModel U N, S ⊆ A.core ∧ Disjoint S (tubeCores A.tube) := by
  classical
  have hinj : ∀ i, Injective (b i) := fun i => (hb i).1.injective
  have hsame : ∀ {i j x y}, b i x = b j y → i = j := fun {i j x y} e => by
    by_contra h
    exact disjoint_left.1 (hdis h) (mem_range_self x) (e ▸ mem_range_self y)
  have hbd : ∀ i x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (b i) x := fun i x =>
    isLocalDiffeomorphAt_of_injOn isOpen_univ ((hb i).2.1.contMDiffOn) (hinj i).injOn
      (fun y _ => (hb i).bijective_mfderiv y) (mem_univ x)
  have hbo : ∀ i x, PreservesOrientationAt (standardOrientation 3) (standardOrientation 3)
    (b i) x :=
    fun i x => (hb i).isOrientationPreserving x
  set T : Fin m → ℝ × ℂ → E3 := fun i => b i ∘ tube
  set core := S ∪ ⋃ i, b i '' boxCore with hcore
  set supp := ⋃ i, b i '' boxSupp with hsupp
  have hint : ∀ i, b i '' {x : E3 | x 0 ^ 2 < 36 ∧ x 1 ^ 2 + x 2 ^ 2 < 36} ⊆ interior supp :=
    fun i => interior_maximal ((image_mono fun (x : E3)
      (hx : x 0 ^ 2 < 36 ∧ x 1 ^ 2 + x 2 ^ 2 < 36) => (⟨hx.1.le, hx.2.le⟩ : x ∈ boxSupp)).trans
      (subset_iUnion (fun i => b i '' boxSupp) i))
      ((hb i).1.isOpenMap _
        ((isOpen_lt (f := fun x : E3 => x 0 ^ 2) (by fun_prop) continuous_const).inter
          (isOpen_lt (f := fun x : E3 => x 1 ^ 2 + x 2 ^ 2) (by fun_prop) continuous_const)))
  have hmem : ∀ i x, b i x ∈ core ↔ b i x ∈ S ∨ x ∈ boxCore := fun i x => by
    refine or_congr Iff.rfl ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨i, x, h, rfl⟩⟩
    obtain ⟨j, y, hy, he⟩ := mem_iUnion.1 h
    obtain rfl := hsame he
    exact hinj j he ▸ hy
  have hcores : tubeCores T ⊆ core := fun p hp => by
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
    exact (hmem i _).2 (.inr (tube_zero_mem_boxCore t))
  have hN' : ∀ p ∈ S, (∀ i, p ∉ b i '' {x | x 0 ^ 2 < 1 / 16}) → p ∈ N := fun p hp h =>
    hSN ⟨.inl hp, fun hm => (mem_iUnion.1 hm).elim h⟩
  have hScompact : IsCompact core := hS.union (isCompact_iUnion fun i =>
    (isCompact_boxSupp.of_isClosed_subset isClosed_boxCore fun x hx =>
      ⟨(boxCore_subset hx).1.le, (boxCore_subset hx).2.le⟩).image (hb i).1.continuous)
  have hsc : IsCompact supp := isCompact_iUnion fun i => isCompact_boxSupp.image (hb i).1.continuous
  have hout : ∀ p ∉ supp, moveBoxes b p = p := fun p hp => by
    by_cases h : ∃ w : Fin m × E3, b w.1 w.2 = p
    · obtain ⟨⟨i, x⟩, rfl⟩ := h
      rw [moveBoxes_apply hinj hdis, move_eq_self fun hx => hp (mem_iUnion.2 ⟨i, x, hx, rfl⟩)]
    · exact moveBoxes_of_notMem fun i ⟨x, hx⟩ => h ⟨(i, x), hx⟩
  refine ⟨{
    numTubes := m
    tube := T
    core := core
    supp := supp
    move := moveBoxes b
    cap := fun i => b i ∘ cap
    isTubeSystem := ⟨fun i p => ((isTubeSystem_single.isLocalDiffeomorph 0 p).comp _ _ (hbd i _)),
      fun i t z => congrArg (b i) (isTubeSystem_single.periodic 0 t z), fun i j p q e => by
        obtain rfl := hsame e
        exact ⟨rfl, (isTubeSystem_single.eq_imp 0 0 p q (hinj i e)).2⟩⟩
    tube_mem := fun i p => mem_iUnion.2 ⟨i, _, tube_mem_boxSupp p, rfl⟩
    isCompact_supp := hsc
    supp_subset := iUnion_subset hbU
    isCompact_core := hScompact
    core_subset := ?_
    move_eq := hout
    move_mem := ?_
    move_local := ?_
    injOn_move := ?_
    tube_mem_core_iff := fun i t u r hr => ?_
    move_tube := fun i t u r hr ht => by
      show moveBoxes b (b i _) = _
      rw [moveBoxes_apply hinj hdis, move_tube hr u ht]
      rfl
    cap_periodic := fun i t z => congrArg (b i) (cap_periodic t z)
    cap_local := fun i p hp => (isLocalDiffeomorphAt_cap hp).comp _ _ (hbd i _)
    cap_mem := fun i p _ => mem_iUnion.2 ⟨i, _, cap_mem_boxSupp p, rfl⟩
    cap_eq_imp := fun i j s t hs ht e => by
      obtain rfl := hsame e
      exact ⟨rfl, exists_int_of_cap_eq hs ht (hinj i e)⟩
    move_ne_cap := ?_
    cover := ?_ }, subset_union_left, ?_⟩
  · rintro p (hp | hp)
    · by_cases h : ∀ i, p ∉ b i '' {x | x 0 ^ 2 < 1 / 16}
      · exact .inl (hN' p hp h)
      · push Not at h
        obtain ⟨i, x, hx, rfl⟩ := h
        obtain ⟨y, hy, hye⟩ := hSb i ⟨hp, mem_range_self x⟩
        obtain rfl := hinj i hye
        exact .inr (hint i ⟨y, ⟨by linarith [show y 0 ^ 2 < 1 / 16 from hx],
          by linarith [show y 1 ^ 2 + y 2 ^ 2 ≤ 1 / 9 from hy]⟩, rfl⟩)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
      exact .inr (hint i (image_mono boxCore_subset hi))
  · rintro p hp hpc -
    obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hp
    rw [moveBoxes_apply hinj hdis]
    exact mem_iUnion.2 ⟨i, _, move_mem_boxSupp hx fun h => hpc ((hmem i x).2 (.inr h)), rfl⟩
  · intro p hpc _
    by_cases h : ∃ w : Fin m × E3, b w.1 w.2 = p
    · obtain ⟨⟨i, x⟩, rfl⟩ := h
      obtain ⟨hl, ho⟩ := move_local (x := x) fun hx => hpc ((hmem i x).2 (.inr hx))
      have he : moveBoxes b ∘ b i = b i ∘ move := funext (moveBoxes_apply hinj hdis i)
      have hd : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (moveBoxes b) (b i x) :=
        (hbd i x).of_comp_right ((hl.comp _ _ (hbd i _)).congr_of_eventuallyEq
          (.of_eq he))
      exact ⟨hd, (hbo i x).of_comp_right (((hbo i _).comp ho
        ((hbd i _).mdifferentiableAt (by simp)) (hl.mdifferentiableAt (by simp))).congr (.of_eq he))
        (hd.mdifferentiableAt (by simp)) ((hbd i x).mdifferentiableAt (by simp))⟩
    · have he : moveBoxes b =ᶠ[𝓝 p] id := by
        filter_upwards [hsc.isClosed.isOpen_compl.mem_nhds
          (show p ∈ suppᶜ from fun hp => h (by
            obtain ⟨i, x, -, hx⟩ := mem_iUnion.1 hp
            exact ⟨(i, x), hx⟩))] with z hz using hout z hz
      exact ⟨((Diffeomorph.refl (𝓡 3) E3 ∞).isLocalDiffeomorph p).congr_of_eventuallyEq he,
        (preservesOrientationAt_id p).congr he⟩
  · intro p hp q hq e
    simp only [mem_compl_iff, mem_union, not_or] at hp hq
    have key : ∀ p ∉ core, (∀ i, p ∉ range (b i)) ∨ ∃ i x, x ∉ boxCore ∧ b i x = p :=
      fun p hp => by
        by_cases h : ∀ i, p ∉ range (b i)
        · exact .inl h
        · push Not at h
          obtain ⟨i, x, rfl⟩ := h
          exact .inr ⟨i, x, fun hx => hp ((hmem i x).2 (.inr hx)), rfl⟩
    rcases key p hp.1 with h | ⟨i, x, hx, rfl⟩ <;> rcases key q hq.1 with h' | ⟨j, y, hy, rfl⟩
    · rwa [moveBoxes_of_notMem h, moveBoxes_of_notMem h'] at e
    · rw [moveBoxes_of_notMem h, moveBoxes_apply hinj hdis] at e
      exact absurd ⟨_, e.symm⟩ (h j)
    · rw [moveBoxes_of_notMem h', moveBoxes_apply hinj hdis] at e
      exact absurd ⟨_, e⟩ (h' i)
    · rw [moveBoxes_apply hinj hdis, moveBoxes_apply hinj hdis] at e
      obtain rfl := hsame e
      rw [injOn_move hx hy (hinj i e)]
  · refine (hmem i _).trans ⟨fun h => ?_, fun h => .inr ((tube_mem_boxCore_iff hr t u).2 h)⟩
    rcases h with h | h
    · obtain ⟨y, hy, hye⟩ := hSb i ⟨h, mem_range_self _⟩
      obtain rfl := hinj i hye
      refine (tube_mem_boxCore_iff hr t u).1 (boxSlab_subset ?_ hy)
      have := (squeeze_re_abs_lt ((r : ℂ) * unitPoint t)).2
      simp only [tube, cylinder, Matrix.cons_val]
      nlinarith [abs_lt.1 this]
    · exact (tube_mem_boxCore_iff hr t u).1 h
  · intro p hpc _ i t _ e
    by_cases h : ∀ j, p ∉ range (b j)
    · rw [moveBoxes_of_notMem h] at e
      exact h i ⟨_, e.symm⟩
    · push Not at h
      obtain ⟨j, x, rfl⟩ := h
      rw [moveBoxes_apply hinj hdis] at e
      obtain rfl := hsame e
      exact move_ne_cap (fun hx => hpc ((hmem j x).2 (.inr hx))) t (hinj j e)
  · intro w hw
    obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hw
    have hmid : ∀ {x : E3}, 1 / 16 ≤ x 0 ^ 2 →
        b i x ∉ ⋃ j, b j '' {x | x 0 ^ 2 < 1 / 16} := fun {x} hx hm => by
      obtain ⟨j, z, hz, he⟩ := mem_iUnion.1 hm
      obtain rfl := hsame he
      exact absurd (hinj j he ▸ hz : x 0 ^ 2 < 1 / 16) (not_lt.2 hx)
    rcases exists_move_eq y with ⟨h1, h2, h3⟩ | ⟨x, hx, rfl⟩ | ⟨t, ht, rfl⟩
    · exact .inl (hSN ⟨.inr (mem_iUnion.2 ⟨i, y, ⟨h1, h2⟩, rfl⟩), hmid h3⟩)
    · by_cases hc : b i x ∈ core
      · have hxS : b i x ∈ S := ((hmem i x).1 hc).resolve_right hx
        obtain ⟨z, hz, hze⟩ := hSb i ⟨hxS, mem_range_self x⟩
        obtain rfl := hinj i hze
        have h25 : 25 < z 0 ^ 2 := not_le.1 fun h => hx (boxSlab_subset h hz)
        rw [move_eq_self_of_far h25]
        exact .inl (hSN ⟨.inl hxS, hmid (by linarith)⟩)
      · exact .inr (.inl ⟨b i x, hc, fun h => hc (hcores h), moveBoxes_apply hinj hdis i x⟩)
    · exact .inr (.inr ⟨i, t, ht, rfl⟩)
  · refine disjoint_left.2 fun p hp hc => ?_
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hc
    obtain ⟨y, hy, hye⟩ := hSb i ⟨hp, mem_range_self _⟩
    obtain rfl := hinj i hye
    linarith [(tube_zero t).2, show tube (t, 0) 1 ^ 2 + tube (t, 0) 2 ^ 2 ≤ 1 / 9 from hy]

end Family

end Canon.SliceBox
