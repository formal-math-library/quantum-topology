/-
Polar interpolation between two rows of plane vectors without zeros.
-/
import Canon.Lemmas.RibbonGraph.SmoothStep
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlaneAngle

/-!
# Polar interpolation of rows

A row of plane vectors without zeros along a line is given in polar coordinates by a positive
length `r t` and an angle `θ t`.  Two such rows `(r, θ)` and `(r', θ')` are joined by the family
of rows whose lengths and angles are the convex combinations of the two, with a weight that
runs from `0` to `1` with the parameter of the family: the vectors of the family have no zeros,
they are those of the first row for parameters up to `0` and those of the second row for
parameters from `1`, and at the points of the line where the two rows have the same length and
the same angle the family is constant.

* `RibbonGraphB.polarRow`: the family of rows.
* `RibbonGraphB.contDiff_polarRow`: it is jointly smooth.
* `RibbonGraphB.polarRow_of_le`, `RibbonGraphB.polarRow_of_ge`, `RibbonGraphB.polarRow_of_eq`:
  its values at the ends, and where the two rows agree.
* `RibbonGraphB.polarRow_sq_add_sq`, `RibbonGraphB.polarRow_ne_zero`: the lengths of its vectors.
* `RibbonGraphB.IsRowAngle`: an angle function of a row of plane vectors;
  `RibbonGraphB.exists_contDiff_isRowAngle`: a smooth row without zeros has a smooth angle;
  `RibbonGraphB.IsRowAngle.exists_int_forall_eq_add`, `RibbonGraphB.IsRowAngle.contDiff`: two
  continuous angles differ by a constant multiple of `2π`, and a continuous angle is smooth;
  `RibbonGraphB.IsRowAngle.eqOn_of_eqOn`: continuous angles of two rows that agree on an
  interval agree there as soon as they agree at one of its points.
* `RibbonGraphB.rowFamily`: the family of rows between two rows with given angles, with
  `contDiff_rowFamily`, `rowFamily_of_le`, `rowFamily_of_ge`, `rowFamily_of_eq`,
  `rowFamily_ne_zero` and `sqrt_rowFamily_le`.
* `RibbonGraphB.exists_rowHomotopy`: two smooth rows that agree near both ends of an interval
  of heights, have no zeros up to a height above the interval, and have continuous angles on
  the interval with the same values at its two ends, are joined by a jointly smooth family of
  rows that is constant near both ends, has no zeros on the interval, and whose vectors are
  not longer than those of the two rows.
-/

open scoped ContDiff

noncomputable section

namespace RibbonGraphB

/-- The length of the vector at the point `p.2` of the row with the parameter `p.1` of the polar
interpolation between the lengths `r` and `r'`. -/
def polarLength (r r' : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 - smoothStep 0 1 p.1) * r p.2 + smoothStep 0 1 p.1 * r' p.2

/-- The angle of the vector at the point `p.2` of the row with the parameter `p.1` of the polar
interpolation between the angles `θ` and `θ'`. -/
def polarAngle (θ θ' : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 - smoothStep 0 1 p.1) * θ p.2 + smoothStep 0 1 p.1 * θ' p.2

/-- The polar interpolation between the row of the vectors with the lengths `r` and the angles
`θ` and the row of the vectors with the lengths `r'` and the angles `θ'`: the vector at the
point `p.2` of the row with the parameter `p.1`. -/
def polarRow (r r' θ θ' : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (polarLength r r' p * Real.cos (polarAngle θ θ' p),
    polarLength r r' p * Real.sin (polarAngle θ θ' p))

variable {r r' θ θ' : ℝ → ℝ}

/-- The lengths of the polar interpolation between smooth lengths are jointly smooth. -/
theorem contDiff_polarLength (hr : ContDiff ℝ ∞ r) (hr' : ContDiff ℝ ∞ r') :
    ContDiff ℝ ∞ (polarLength r r') := by
  have hσ : ContDiff ℝ ∞ fun p : ℝ × ℝ => smoothStep 0 1 p.1 :=
    (contDiff_smoothStep 0 1).comp contDiff_fst
  exact ((contDiff_const.sub hσ).mul (hr.comp contDiff_snd)).add (hσ.mul (hr'.comp contDiff_snd))

/-- The angles of the polar interpolation between smooth angles are jointly smooth. -/
theorem contDiff_polarAngle (hθ : ContDiff ℝ ∞ θ) (hθ' : ContDiff ℝ ∞ θ') :
    ContDiff ℝ ∞ (polarAngle θ θ') :=
  contDiff_polarLength hθ hθ'

/-- The polar interpolation between two smooth rows is jointly smooth in the parameter and the
point of the row. -/
theorem contDiff_polarRow (hr : ContDiff ℝ ∞ r) (hr' : ContDiff ℝ ∞ r') (hθ : ContDiff ℝ ∞ θ)
    (hθ' : ContDiff ℝ ∞ θ') : ContDiff ℝ ∞ (polarRow r r' θ θ') :=
  ((contDiff_polarLength hr hr').mul (Real.contDiff_cos.comp (contDiff_polarAngle hθ hθ'))).prodMk
    ((contDiff_polarLength hr hr').mul (Real.contDiff_sin.comp (contDiff_polarAngle hθ hθ')))

/-- For parameters up to `0` the polar interpolation is the first row. -/
theorem polarRow_of_le {p : ℝ × ℝ} (h : p.1 ≤ 0) :
    polarRow r r' θ θ' p = (r p.2 * Real.cos (θ p.2), r p.2 * Real.sin (θ p.2)) := by
  unfold polarRow polarLength polarAngle
  rw [smoothStep_of_le zero_lt_one h]
  simp

/-- For parameters from `1` the polar interpolation is the second row. -/
theorem polarRow_of_ge {p : ℝ × ℝ} (h : 1 ≤ p.1) :
    polarRow r r' θ θ' p = (r' p.2 * Real.cos (θ' p.2), r' p.2 * Real.sin (θ' p.2)) := by
  unfold polarRow polarLength polarAngle
  rw [smoothStep_of_ge zero_lt_one h]
  simp

/-- At a point of the row where the two rows have the same length and the same angle, the
polar interpolation does not depend on the parameter. -/
theorem polarRow_of_eq {p : ℝ × ℝ} (hr : r p.2 = r' p.2) (hθ : θ p.2 = θ' p.2) :
    polarRow r r' θ θ' p = (r p.2 * Real.cos (θ p.2), r p.2 * Real.sin (θ p.2)) := by
  have h1 : polarLength r r' p = r p.2 := by
    unfold polarLength
    rw [← hr]
    ring
  have h2 : polarAngle θ θ' p = θ p.2 := by
    unfold polarAngle
    rw [← hθ]
    ring
  unfold polarRow
  rw [h1, h2]

/-- The squared length of a vector of the polar interpolation. -/
theorem polarRow_sq_add_sq (p : ℝ × ℝ) :
    (polarRow r r' θ θ' p).1 ^ 2 + (polarRow r r' θ θ' p).2 ^ 2 = polarLength r r' p ^ 2 := by
  unfold polarRow
  have h := Real.cos_sq_add_sin_sq (polarAngle θ θ' p)
  calc (polarLength r r' p * Real.cos (polarAngle θ θ' p)) ^ 2 +
        (polarLength r r' p * Real.sin (polarAngle θ θ' p)) ^ 2 =
      polarLength r r' p ^ 2 *
        (Real.cos (polarAngle θ θ' p) ^ 2 + Real.sin (polarAngle θ θ' p) ^ 2) := by ring
    _ = polarLength r r' p ^ 2 := by rw [h, mul_one]

/-- The lengths of the polar interpolation between positive lengths are positive. -/
theorem polarLength_pos (hr : ∀ t, 0 < r t) (hr' : ∀ t, 0 < r' t) (p : ℝ × ℝ) :
    0 < polarLength r r' p := by
  unfold polarLength
  have h0 := smoothStep_nonneg 0 1 p.1
  have h1 := smoothStep_le_one 0 1 p.1
  rcases h0.eq_or_lt with h | h
  · rw [← h]
    simpa using hr p.2
  · have h2 : 0 ≤ (1 - smoothStep 0 1 p.1) * r p.2 :=
      mul_nonneg (by linarith) (hr p.2).le
    have h3 : 0 < smoothStep 0 1 p.1 * r' p.2 := mul_pos h (hr' p.2)
    linarith

/-- The lengths of the polar interpolation lie between the lengths of the two rows. -/
theorem polarLength_le_max (p : ℝ × ℝ) : polarLength r r' p ≤ max (r p.2) (r' p.2) := by
  unfold polarLength
  have h0 := smoothStep_nonneg 0 1 p.1
  have h1 := smoothStep_le_one 0 1 p.1
  have h2 : (1 - smoothStep 0 1 p.1) * r p.2 ≤ (1 - smoothStep 0 1 p.1) * max (r p.2) (r' p.2) :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
  have h3 : smoothStep 0 1 p.1 * r' p.2 ≤ smoothStep 0 1 p.1 * max (r p.2) (r' p.2) :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) h0
  calc (1 - smoothStep 0 1 p.1) * r p.2 + smoothStep 0 1 p.1 * r' p.2 ≤
      (1 - smoothStep 0 1 p.1) * max (r p.2) (r' p.2) +
        smoothStep 0 1 p.1 * max (r p.2) (r' p.2) := add_le_add h2 h3
    _ = max (r p.2) (r' p.2) := by ring

/-- The vectors of the polar interpolation between rows of positive lengths are not zero. -/
theorem polarRow_ne_zero (hr : ∀ t, 0 < r t) (hr' : ∀ t, 0 < r' t) (p : ℝ × ℝ) :
    polarRow r r' θ θ' p ≠ 0 := by
  intro h
  have h1 := polarRow_sq_add_sq (r := r) (r' := r') (θ := θ) (θ' := θ') p
  rw [h] at h1
  have h2 := polarLength_pos hr hr' p
  have h3 : polarLength r r' p ^ 2 = 0 := by
    rw [← h1]
    simp
  exact h2.ne' (pow_eq_zero_iff (by norm_num) |>.1 h3)

/-! ### Rows of plane vectors and their angles -/

/-- The Euclidean length of the vector at the point `t` of a row of plane vectors. -/
def rowLength (w : ℝ → ℝ × ℝ) (t : ℝ) : ℝ :=
  √((w t).1 ^ 2 + (w t).2 ^ 2)

/-- The function `θ` is an angle of the row `w` of plane vectors: the vector at `t` has the
direction `(cos (θ t), sin (θ t))`. -/
def IsRowAngle (w : ℝ → ℝ × ℝ) (θ : ℝ → ℝ) : Prop :=
  ∀ t, w t = (rowLength w t * Real.cos (θ t), rowLength w t * Real.sin (θ t))

variable {w w' : ℝ → ℝ × ℝ}

/-- The squared Euclidean length of a plane vector other than zero is positive. -/
theorem sq_add_sq_pos_of_ne_zero {v : ℝ × ℝ} (h : v ≠ 0) : 0 < v.1 ^ 2 + v.2 ^ 2 := by
  rcases eq_or_ne v.1 0 with h1 | h1
  · have h2 : v.2 ≠ 0 := fun h2 => h (Prod.ext h1 h2)
    positivity
  · positivity

/-- The vectors of a row without zeros have positive lengths. -/
theorem rowLength_pos (h0 : ∀ t, w t ≠ 0) (t : ℝ) : 0 < rowLength w t :=
  Real.sqrt_pos.2 (sq_add_sq_pos_of_ne_zero (h0 t))

/-- The length of the vectors of a smooth row without zeros is smooth. -/
theorem contDiff_rowLength (hw : ContDiff ℝ ∞ w) (h0 : ∀ t, w t ≠ 0) :
    ContDiff ℝ ∞ (rowLength w) :=
  (((contDiff_fst.comp hw).pow 2).add ((contDiff_snd.comp hw).pow 2)).sqrt fun t =>
    (sq_add_sq_pos_of_ne_zero (h0 t)).ne'

/-- A smooth row of plane vectors without zeros has a smooth angle. -/
theorem exists_contDiff_isRowAngle (hw : ContDiff ℝ ∞ w) (h0 : ∀ t, w t ≠ 0) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ IsRowAngle w θ := by
  obtain ⟨θ, hθ, -, h⟩ := Skein.TwicePuncturedDisc.exists_angle (X := fun t => (w t).1)
    (Y := fun t => (w t).2) (contDiff_fst.comp hw) (contDiff_snd.comp hw)
    fun t => sq_add_sq_pos_of_ne_zero (h0 t)
  exact ⟨θ, hθ, fun t => Prod.ext (h t).1 (h t).2⟩

/-- Two angles of one row of plane vectors without zeros differ at every point by a multiple of
`2π`. -/
theorem IsRowAngle.exists_int_eq_add {θ φ : ℝ → ℝ} (hθ : IsRowAngle w θ) (hφ : IsRowAngle w φ)
    (h0 : ∀ t, w t ≠ 0) (t : ℝ) : ∃ k : ℤ, θ t - φ t = 2 * Real.pi * k := by
  have hr := (rowLength_pos h0 t).ne'
  have h1 := hθ t
  rw [hφ t, Prod.mk.injEq] at h1
  have hc : Real.cos (θ t) = Real.cos (φ t) := (mul_left_cancel₀ hr h1.1).symm
  have hs : Real.sin (θ t) = Real.sin (φ t) := (mul_left_cancel₀ hr h1.2).symm
  exact Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)

/-- A function that is continuous on an interval and whose values there are integers has the
same value at the two ends of the interval. -/
theorem eq_of_continuousOn_of_forall_exists_int {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Set.Icc a b)) (h : ∀ t ∈ Set.Icc a b, ∃ k : ℤ, g t = k) :
    g a = g b := by
  obtain ⟨m, hm⟩ := h a (Set.left_mem_Icc.2 hab)
  obtain ⟨n, hn⟩ := h b (Set.right_mem_Icc.2 hab)
  have key : ∀ c : ℝ, (c ∈ Set.Icc (g a) (g b) ∨ c ∈ Set.Icc (g b) (g a)) →
      ∃ k : ℤ, c = k := by
    intro c hc
    rcases hc with hc | hc
    · obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc hab hg hc
      exact h x hx
    · obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc' hab hg hc
      exact h x hx
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hmn : m < n := by
      rw [hm, hn] at hlt
      exact_mod_cast hlt
    have hmn' : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
    obtain ⟨k, hk⟩ := key ((m : ℝ) + 1 / 2)
      (Or.inl ⟨by rw [hm]; linarith, by rw [hn]; linarith⟩)
    have h1 : (m : ℝ) < k := by linarith
    have h2 : (k : ℝ) < m + 1 := by linarith
    have h3 : m < k := by exact_mod_cast h1
    have h4 : k < m + 1 := by exact_mod_cast h2
    omega
  · have hmn : n < m := by
      rw [hm, hn] at hlt
      exact_mod_cast hlt
    have hmn' : (n : ℝ) + 1 ≤ m := by exact_mod_cast hmn
    obtain ⟨k, hk⟩ := key ((n : ℝ) + 1 / 2)
      (Or.inr ⟨by rw [hn]; linarith, by rw [hm]; linarith⟩)
    have h1 : (n : ℝ) < k := by linarith
    have h2 : (k : ℝ) < n + 1 := by linarith
    have h3 : n < k := by exact_mod_cast h1
    have h4 : k < n + 1 := by exact_mod_cast h2
    omega

/-- A continuous function on the line whose values are integers is constant. -/
theorem eq_of_continuous_of_forall_exists_int {g : ℝ → ℝ} (hg : Continuous g)
    (h : ∀ t, ∃ k : ℤ, g t = k) (a b : ℝ) : g a = g b := by
  rcases le_total a b with hab | hab
  · exact eq_of_continuousOn_of_forall_exists_int hab hg.continuousOn fun t _ => h t
  · exact (eq_of_continuousOn_of_forall_exists_int hab hg.continuousOn fun t _ => h t).symm

/-- Two continuous angles of one row of plane vectors without zeros differ by a constant
multiple of `2π`. -/
theorem IsRowAngle.exists_int_forall_eq_add {θ φ : ℝ → ℝ} (hθ : IsRowAngle w θ)
    (hφ : IsRowAngle w φ) (h0 : ∀ t, w t ≠ 0) (hθc : Continuous θ) (hφc : Continuous φ) :
    ∃ k : ℤ, ∀ t, θ t = φ t + 2 * Real.pi * k := by
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  have hg : Continuous fun t => (θ t - φ t) / (2 * Real.pi) :=
    (hθc.sub hφc).div_const _
  have hint : ∀ t, ∃ k : ℤ, (θ t - φ t) / (2 * Real.pi) = k := fun t => by
    obtain ⟨k, hk⟩ := hθ.exists_int_eq_add hφ h0 t
    exact ⟨k, by rw [hk]; field_simp⟩
  obtain ⟨k, hk⟩ := hint 0
  refine ⟨k, fun t => ?_⟩
  have h1 := eq_of_continuous_of_forall_exists_int hg hint t 0
  rw [hk] at h1
  field_simp at h1
  linarith

/-- A continuous angle of a smooth row of plane vectors without zeros is smooth. -/
theorem IsRowAngle.contDiff {θ : ℝ → ℝ} (hθ : IsRowAngle w θ) (hw : ContDiff ℝ ∞ w)
    (h0 : ∀ t, w t ≠ 0) (hθc : Continuous θ) : ContDiff ℝ ∞ θ := by
  obtain ⟨φ, hφ, hφw⟩ := exists_contDiff_isRowAngle hw h0
  obtain ⟨k, hk⟩ := hθ.exists_int_forall_eq_add hφw h0 hθc hφ.continuous
  have e : θ = fun t => φ t + 2 * Real.pi * k := funext hk
  rw [e]
  exact hφ.add contDiff_const

/-- Continuous angles of two rows that agree on an interval and have the same value at one
point of the interval agree on the interval. -/
theorem IsRowAngle.eqOn_of_eqOn {θ θ' : ℝ → ℝ} (hθ : IsRowAngle w θ) (hθ' : IsRowAngle w' θ')
    (h0 : ∀ t, w t ≠ 0) (hθc : Continuous θ) (hθc' : Continuous θ') {J : Set ℝ}
    (hJ : J.OrdConnected) (hJw : Set.EqOn w w' J) {t₁ : ℝ} (ht₁ : t₁ ∈ J)
    (h1 : θ t₁ = θ' t₁) : Set.EqOn θ θ' J := by
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  have hg : Continuous fun t => (θ' t - θ t) / (2 * Real.pi) := (hθc'.sub hθc).div_const _
  have hint : ∀ t ∈ J, ∃ k : ℤ, (θ' t - θ t) / (2 * Real.pi) = k := fun t ht => by
    have hr := (rowLength_pos h0 t).ne'
    have e : rowLength w' t = rowLength w t := by
      unfold rowLength
      rw [hJw ht]
    have h2 := hθ' t
    rw [← hJw ht, hθ t, e, Prod.mk.injEq] at h2
    have hc : Real.cos (θ' t) = Real.cos (θ t) := (mul_left_cancel₀ hr h2.1).symm
    have hs : Real.sin (θ' t) = Real.sin (θ t) := (mul_left_cancel₀ hr h2.2).symm
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
    exact ⟨k, by rw [hk]; field_simp⟩
  intro t ht
  have hsub : Set.Icc (min t t₁) (max t t₁) ⊆ J :=
    hJ.out (by rcases min_choice t t₁ with h | h <;> rw [h] <;> assumption)
      (by rcases max_choice t t₁ with h | h <;> rw [h] <;> assumption)
  have h3 := eq_of_continuousOn_of_forall_exists_int (min_le_max (a := t) (b := t₁))
    hg.continuousOn fun x hx => hint x (hsub hx)
  have h4 : (θ' t - θ t) / (2 * Real.pi) = (θ' t₁ - θ t₁) / (2 * Real.pi) := by
    rcases le_total t t₁ with h | h
    · rwa [min_eq_left h, max_eq_right h] at h3
    · rw [min_eq_right h, max_eq_left h] at h3
      exact h3.symm
  rw [h1, sub_self, zero_div, div_eq_zero_iff] at h4
  have h5 := h4.resolve_right hπ
  linarith

/-! ### The family of rows between two rows -/

/-- The family of rows between two rows `w` and `w'` of plane vectors with the angles `θ` and
`θ'`: the polar interpolation of their lengths and angles. -/
def rowFamily (w w' : ℝ → ℝ × ℝ) (θ θ' : ℝ → ℝ) : ℝ × ℝ → ℝ × ℝ :=
  polarRow (rowLength w) (rowLength w') θ θ'

variable {θ θ' : ℝ → ℝ}

/-- The family of rows between two smooth rows without zeros is jointly smooth. -/
theorem contDiff_rowFamily (hw : ContDiff ℝ ∞ w) (hw' : ContDiff ℝ ∞ w') (h0 : ∀ t, w t ≠ 0)
    (h0' : ∀ t, w' t ≠ 0) (hθ : ContDiff ℝ ∞ θ) (hθ' : ContDiff ℝ ∞ θ') :
    ContDiff ℝ ∞ (rowFamily w w' θ θ') :=
  contDiff_polarRow (contDiff_rowLength hw h0) (contDiff_rowLength hw' h0') hθ hθ'

/-- For parameters up to `0` the family is the first row. -/
theorem rowFamily_of_le (hθ : IsRowAngle w θ) {p : ℝ × ℝ} (h : p.1 ≤ 0) :
    rowFamily w w' θ θ' p = w p.2 := by
  unfold rowFamily
  rw [polarRow_of_le h, ← hθ p.2]

/-- For parameters from `1` the family is the second row. -/
theorem rowFamily_of_ge (hθ' : IsRowAngle w' θ') {p : ℝ × ℝ} (h : 1 ≤ p.1) :
    rowFamily w w' θ θ' p = w' p.2 := by
  unfold rowFamily
  rw [polarRow_of_ge h, ← hθ' p.2]

/-- Where the two rows have the same vector and the same angle, the family is constant. -/
theorem rowFamily_of_eq (hθ : IsRowAngle w θ) {p : ℝ × ℝ} (hw : w p.2 = w' p.2)
    (hθθ' : θ p.2 = θ' p.2) : rowFamily w w' θ θ' p = w p.2 := by
  unfold rowFamily
  rw [polarRow_of_eq (by unfold rowLength; rw [hw]) hθθ', ← hθ p.2]

/-- The vectors of the family between two rows without zeros are not zero. -/
theorem rowFamily_ne_zero (h0 : ∀ t, w t ≠ 0) (h0' : ∀ t, w' t ≠ 0) (p : ℝ × ℝ) :
    rowFamily w w' θ θ' p ≠ 0 :=
  polarRow_ne_zero (rowLength_pos h0) (rowLength_pos h0') p

/-- The Euclidean length of a vector of the family between two rows without zeros is at most
the greater of the lengths of the vectors of the two rows at that point. -/
theorem sqrt_rowFamily_le (h0 : ∀ t, w t ≠ 0) (h0' : ∀ t, w' t ≠ 0) (p : ℝ × ℝ) :
    √((rowFamily w w' θ θ' p).1 ^ 2 + (rowFamily w w' θ θ' p).2 ^ 2) ≤
      max (rowLength w p.2) (rowLength w' p.2) := by
  unfold rowFamily
  rw [polarRow_sq_add_sq,
    Real.sqrt_sq (polarLength_pos (rowLength_pos h0) (rowLength_pos h0') p).le]
  exact polarLength_le_max p

/-! ### Rows that agree at both ends -/

/-- The height `z` held back below `b`: the height itself up to `a`, and a height between `a`
and `b` from there on. -/
def heldHeight (a b z : ℝ) : ℝ :=
  z - (z - a) * smoothStep a b z

theorem contDiff_heldHeight (a b : ℝ) : ContDiff ℝ ∞ (heldHeight a b) :=
  contDiff_id.sub ((contDiff_id.sub contDiff_const).mul (contDiff_smoothStep a b))

theorem heldHeight_of_le {a b z : ℝ} (hab : a < b) (h : z ≤ a) : heldHeight a b z = z := by
  unfold heldHeight
  rw [smoothStep_of_le hab h, mul_zero, sub_zero]

theorem le_heldHeight {a b z : ℝ} (h : a ≤ z) : a ≤ heldHeight a b z := by
  have h1 := smoothStep_le_one a b z
  have h2 : (z - a) * smoothStep a b z ≤ (z - a) * 1 :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  unfold heldHeight
  linarith

theorem heldHeight_le {a b : ℝ} (hab : a < b) (z : ℝ) : heldHeight a b z ≤ b := by
  rcases le_total z a with h | h
  · rw [heldHeight_of_le hab h]
    linarith
  · rcases le_total b z with hb | hb
    · unfold heldHeight
      rw [smoothStep_of_ge hab hb]
      linarith
    · have h0 := smoothStep_nonneg a b z
      have h2 : 0 ≤ (z - a) * smoothStep a b z := mul_nonneg (by linarith) h0
      unfold heldHeight
      linarith

/-- Two angles of one plane vector other than zero differ by a multiple of `2π`. -/
theorem exists_int_of_polar_eq {r a b : ℝ} (hr : r ≠ 0)
    (h : (r * Real.cos a, r * Real.sin a) = (r * Real.cos b, r * Real.sin b)) :
    ∃ k : ℤ, a - b = 2 * Real.pi * k := by
  rw [Prod.mk.injEq] at h
  exact Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj (mul_left_cancel₀ hr h.1) (mul_left_cancel₀ hr h.2))

/-- **A family of rows between two rows with the same angles at both ends.** Let `w₀` and `w₁`
be smooth rows of plane vectors that have no zeros up to a height `b`, and that agree below a
height `m > 0` and from a height `z₁ < b`. If they have angles on `[0, z₁]` that are continuous
and agree at `0` and at `z₁`, there is a jointly smooth family `W (s, ·)` of rows that is `w₀`
for `s ≤ 0` and `w₁` for `1 ≤ s`, agrees with both below the height `m` and from the height
`z₁`, has no zeros up to the height `z₁`, and whose vectors are nowhere longer than the longer
of the vectors of `w₀` and `w₁` at the same height; at a height of `[0, z₁]` where the two
rows have the same vector and the same angle, the family is constant. -/
theorem exists_rowHomotopy {w₀ w₁ : ℝ → ℝ × ℝ} (hw₀ : ContDiff ℝ ∞ w₀) (hw₁ : ContDiff ℝ ∞ w₁)
    {m z₁ b : ℝ} (hm : 0 < m) (hz₁ : z₁ < b) (h0 : ∀ z, z ≤ b → w₀ z ≠ 0)
    (h1 : ∀ z, z ≤ b → w₁ z ≠ 0) (htop : ∀ z, z₁ ≤ z → w₀ z = w₁ z)
    (hfoot : ∀ z, z < m → w₀ z = w₁ z) {θ₀ θ₁ : ℝ → ℝ}
    (hθ₀ : ContinuousOn θ₀ (Set.Icc 0 z₁)) (hθ₁ : ContinuousOn θ₁ (Set.Icc 0 z₁))
    (ha₀ : ∀ z ∈ Set.Icc 0 z₁,
      w₀ z = (rowLength w₀ z * Real.cos (θ₀ z), rowLength w₀ z * Real.sin (θ₀ z)))
    (ha₁ : ∀ z ∈ Set.Icc 0 z₁,
      w₁ z = (rowLength w₁ z * Real.cos (θ₁ z), rowLength w₁ z * Real.sin (θ₁ z)))
    (he0 : θ₀ 0 = θ₁ 0) (he1 : θ₀ z₁ = θ₁ z₁) :
    ∃ W : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ W ∧ (∀ p : ℝ × ℝ, p.1 ≤ 0 → W p = w₀ p.2) ∧
      (∀ p : ℝ × ℝ, 1 ≤ p.1 → W p = w₁ p.2) ∧ (∀ p : ℝ × ℝ, z₁ ≤ p.2 → W p = w₀ p.2) ∧
      (∀ p : ℝ × ℝ, p.2 < m → W p = w₀ p.2) ∧ (∀ p : ℝ × ℝ, p.2 ≤ z₁ → W p ≠ 0) ∧
      (∀ p : ℝ × ℝ, √((W p).1 ^ 2 + (W p).2 ^ 2) ≤ max (rowLength w₀ p.2) (rowLength w₁ p.2)) ∧
      ∀ p : ℝ × ℝ, p.2 ∈ Set.Icc 0 z₁ → w₀ p.2 = w₁ p.2 → θ₀ p.2 = θ₁ p.2 → W p = w₀ p.2 := by
  rcases lt_or_ge z₁ m with hlt | hge
  · -- the rows agree everywhere
    have hall : ∀ z, w₀ z = w₁ z := fun z => by
      rcases lt_or_ge z m with h | h
      · exact hfoot z h
      · exact htop z (by linarith)
    refine ⟨fun p => w₀ p.2, hw₀.comp contDiff_snd, fun _ _ => rfl, fun p _ => hall p.2,
      fun _ _ => rfl, fun _ _ => rfl, fun p hp => h0 p.2 (by linarith), fun p => le_max_left _ _,
      fun _ _ _ _ => rfl⟩
  -- the rows held back below `b`, which have no zeros at all
  set v₀ : ℝ → ℝ × ℝ := fun z => w₀ (heldHeight z₁ b z) with hv₀
  set v₁ : ℝ → ℝ × ℝ := fun z => w₁ (heldHeight z₁ b z) with hv₁
  have hv₀c : ContDiff ℝ ∞ v₀ := hw₀.comp (contDiff_heldHeight z₁ b)
  have hv₁c : ContDiff ℝ ∞ v₁ := hw₁.comp (contDiff_heldHeight z₁ b)
  have hv₀0 : ∀ z, v₀ z ≠ 0 := fun z => h0 _ (heldHeight_le hz₁ z)
  have hv₁0 : ∀ z, v₁ z ≠ 0 := fun z => h1 _ (heldHeight_le hz₁ z)
  have hv₀e : ∀ z, z ≤ z₁ → v₀ z = w₀ z := fun z hz => by
    simp only [hv₀, heldHeight_of_le hz₁ hz]
  have hv₁e : ∀ z, z ≤ z₁ → v₁ z = w₁ z := fun z hz => by
    simp only [hv₁, heldHeight_of_le hz₁ hz]
  have hvtop : ∀ z, z₁ ≤ z → v₀ z = v₁ z := fun z hz => htop _ (le_heldHeight hz)
  have hvfoot : ∀ z, z < m → v₀ z = v₁ z := fun z hz => by
    rcases le_total z z₁ with h | h
    · rw [hv₀e z h, hv₁e z h]
      exact hfoot z hz
    · exact hvtop z h
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  -- a smooth angle of a held row that continues a given angle on `[0, z₁]`
  have angle : ∀ (w v : ℝ → ℝ × ℝ) (θ : ℝ → ℝ), ContDiff ℝ ∞ v → (∀ z, v z ≠ 0) →
      (∀ z, z ≤ z₁ → v z = w z) → ContinuousOn θ (Set.Icc 0 z₁) →
      (∀ z ∈ Set.Icc 0 z₁,
        w z = (rowLength w z * Real.cos (θ z), rowLength w z * Real.sin (θ z))) →
      ∃ Θ : ℝ → ℝ, ContDiff ℝ ∞ Θ ∧ IsRowAngle v Θ ∧ ∀ z ∈ Set.Icc 0 z₁, Θ z = θ z := by
    intro w v θ hvc hv0 hve hθ ha
    obtain ⟨φ, hφ, hφv⟩ := exists_contDiff_isRowAngle hvc hv0
    have hint : ∀ z ∈ Set.Icc 0 z₁, ∃ k : ℤ, (θ z - φ z) / (2 * Real.pi) = k := fun z hz => by
      have e : rowLength w z = rowLength v z := by
        unfold rowLength
        rw [hve z hz.2]
      have h2 := ha z hz
      rw [← hve z hz.2, e, hφv z] at h2
      obtain ⟨k, hk⟩ := exists_int_of_polar_eq (rowLength_pos hv0 z).ne' h2
      exact ⟨-k, by rw [show θ z - φ z = -(φ z - θ z) by ring, hk]; push_cast; field_simp⟩
    have hg : ContinuousOn (fun z => (θ z - φ z) / (2 * Real.pi)) (Set.Icc 0 z₁) :=
      (hθ.sub hφ.continuous.continuousOn).div_const _
    obtain ⟨k, hk⟩ := hint 0 ⟨le_rfl, by linarith⟩
    refine ⟨fun z => φ z + 2 * Real.pi * k, hφ.add contDiff_const, fun z => ?_, fun z hz => ?_⟩
    · show v z = (rowLength v z * Real.cos (φ z + 2 * Real.pi * k),
        rowLength v z * Real.sin (φ z + 2 * Real.pi * k))
      rw [show φ z + 2 * Real.pi * k = φ z + k * (2 * Real.pi) by ring,
        Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
      exact hφv z
    · have h3 := eq_of_continuousOn_of_forall_exists_int hz.1
        (hg.mono (Set.Icc_subset_Icc_right hz.2))
        fun x hx => hint x ⟨hx.1, hx.2.trans hz.2⟩
      rw [hk] at h3
      have h4 : θ z - φ z = 2 * Real.pi * k := by
        rw [h3]
        field_simp
      linarith
  obtain ⟨Θ₀, hΘ₀, hΘ₀v, hΘ₀e⟩ := angle w₀ v₀ θ₀ hv₀c hv₀0 hv₀e hθ₀ ha₀
  obtain ⟨Θ₁, hΘ₁, hΘ₁v, hΘ₁e⟩ := angle w₁ v₁ θ₁ hv₁c hv₁0 hv₁e hθ₁ ha₁
  have hz₁0 : (0 : ℝ) ≤ z₁ := by linarith
  have hΘfoot : Set.EqOn Θ₀ Θ₁ (Set.Iio m) :=
    hΘ₀v.eqOn_of_eqOn hΘ₁v hv₀0 hΘ₀.continuous hΘ₁.continuous Set.ordConnected_Iio
      (fun z hz => hvfoot z hz) (t₁ := 0) hm
      (by rw [hΘ₀e 0 ⟨le_rfl, hz₁0⟩, hΘ₁e 0 ⟨le_rfl, hz₁0⟩, he0])
  have hΘtop : Set.EqOn Θ₀ Θ₁ (Set.Ici z₁) :=
    hΘ₀v.eqOn_of_eqOn hΘ₁v hv₀0 hΘ₀.continuous hΘ₁.continuous Set.ordConnected_Ici
      (fun z hz => hvtop z hz) (t₁ := z₁) Set.self_mem_Ici
      (by rw [hΘ₀e z₁ ⟨hz₁0, le_rfl⟩, hΘ₁e z₁ ⟨hz₁0, le_rfl⟩, he1])
  have hlow : ∀ p : ℝ × ℝ, p.2 ≤ z₁ →
      w₀ p.2 + (rowFamily v₀ v₁ Θ₀ Θ₁ p - v₀ p.2) = rowFamily v₀ v₁ Θ₀ Θ₁ p := fun p hp => by
    rw [hv₀e p.2 hp]
    abel
  refine ⟨fun p => w₀ p.2 + (rowFamily v₀ v₁ Θ₀ Θ₁ p - v₀ p.2),
    (hw₀.comp contDiff_snd).add ((contDiff_rowFamily hv₀c hv₁c hv₀0 hv₁0 hΘ₀ hΘ₁).sub
      (hv₀c.comp contDiff_snd)), fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_,
    fun p hp => ?_, fun p => ?_, fun p hp hw hθ => ?_⟩
  · simp only [rowFamily_of_le hΘ₀v hp, sub_self, add_zero]
  · simp only [rowFamily_of_ge hΘ₁v hp]
    rcases le_total p.2 z₁ with h | h
    · rw [hv₀e p.2 h, hv₁e p.2 h]
      abel
    · rw [hvtop p.2 h, sub_self, add_zero]
      exact htop p.2 h
  · simp only [rowFamily_of_eq hΘ₀v (hvtop p.2 hp) (hΘtop hp), sub_self, add_zero]
  · simp only [rowFamily_of_eq hΘ₀v (hvfoot p.2 hp) (hΘfoot hp), sub_self, add_zero]
  · simp only [hlow p hp]
    exact rowFamily_ne_zero hv₀0 hv₁0 p
  · rcases le_total p.2 z₁ with h | h
    · simp only [hlow p h]
      have e₀ : rowLength v₀ p.2 = rowLength w₀ p.2 := by
        unfold rowLength
        rw [hv₀e p.2 h]
      have e₁ : rowLength v₁ p.2 = rowLength w₁ p.2 := by
        unfold rowLength
        rw [hv₁e p.2 h]
      rw [← e₀, ← e₁]
      exact sqrt_rowFamily_le hv₀0 hv₁0 p
    · simp only [rowFamily_of_eq hΘ₀v (hvtop p.2 h) (hΘtop h), sub_self, add_zero]
      exact le_max_left _ _
  · have hv : v₀ p.2 = v₁ p.2 := by rw [hv₀e p.2 hp.2, hv₁e p.2 hp.2, hw]
    have hΘ : Θ₀ p.2 = Θ₁ p.2 := by rw [hΘ₀e p.2 hp, hΘ₁e p.2 hp, hθ]
    simp only [rowFamily_of_eq hΘ₀v hv hΘ, sub_self, add_zero]

end RibbonGraphB

end
