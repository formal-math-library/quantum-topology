/-
A splitting of genus two of the round three-sphere that is cut out by linear forms.
-/
import Canon.Lemmas.Manifold3.HeegaardSphere

/-!
# A Heegaard splitting of genus two of the three-sphere cut out by linear forms

The triangle over which `Manifold3.SphereSplitting.body 2` stands is carried to a hexagon by the
map that preserves the rays from an inner point, the six vertices of the hexagon lying on the
rays through the six end points of the arcs of the two kinds.  With coordinates `X`, `Y`, `a`, `b`
of four-space the hexagon is `max u₁ u₂ ≤ 1`, for two maxima `u₁`, `u₂` of three linear forms in
`X`, `Y` each, and the two pieces of the boundary of the body go to the parts of the sphere where
`max |b| u₂ ≤ max |a| u₁` and where the opposite inequality holds.  Near every point of the
common surface each of the two maxima is that of two linear forms only, and some vector is
negative on the first two and positive on the other two.

## Main results

* `Manifold3.exists_isHeegaardSplitting_two_forms`: the splitting and the local forms.
-/

noncomputable section

open Set Metric Filter Topology

namespace Manifold3

namespace HexagonSplitting

open SphereSplitting

/-- A linear form on four-space with given coefficients. -/
def form (c₀ c₁ c₂ c₃ : ℝ) : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℝ where
  toFun v := c₀ * v 0 + c₁ * v 1 + c₂ * v 2 + c₃ * v 3
  map_add' v w := by simp only [PiLp.add_apply]; ring
  map_smul' t v := by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The value of a linear form. -/
theorem form_apply (c₀ c₁ c₂ c₃ : ℝ) (v : EuclideanSpace ℝ (Fin 4)) :
    form c₀ c₁ c₂ c₃ v = c₀ * v 0 + c₁ * v 1 + c₂ * v 2 + c₃ * v 3 :=
  rfl

/-- The gauge of the triangle about its inner point, in the coordinates `X`, `Y`. -/
def triGauge (X Y : ℝ) : ℝ := max (max (-Y / 2) (-(X + Y) / 10)) ((X + 2 * Y) / 4)

/-- The largest of the forms of the three sides of the hexagon over the arcs of the first kind. -/
def first (X Y : ℝ) : ℝ := max (max (-(X + Y) / 10) (-(X + 6 * Y) / 24)) ((X - 2 * Y) / 12)

/-- The largest of the forms of the three sides of the hexagon over the arcs of the second
kind. -/
def second (X Y : ℝ) : ℝ := max (max (-(X + 2 * Y) / 12) ((X - 6 * Y) / 24)) ((X + 2 * Y) / 4)

/-- The gauge of the hexagon. -/
def hexGauge (X Y : ℝ) : ℝ := max (first X Y) (second X Y)

/-- The gauge of the triangle is positively homogeneous. -/
theorem triGauge_mul {c : ℝ} (hc : 0 ≤ c) (X Y : ℝ) :
    triGauge (c * X) (c * Y) = c * triGauge X Y := by
  simp only [triGauge, mul_max_of_nonneg _ _ hc]
  ring_nf

/-- The maximum over the sides of the first kind is positively homogeneous. -/
theorem first_mul {c : ℝ} (hc : 0 ≤ c) (X Y : ℝ) : first (c * X) (c * Y) = c * first X Y := by
  simp only [first, mul_max_of_nonneg _ _ hc]
  ring_nf

/-- The maximum over the sides of the second kind is positively homogeneous. -/
theorem second_mul {c : ℝ} (hc : 0 ≤ c) (X Y : ℝ) : second (c * X) (c * Y) = c * second X Y := by
  simp only [second, mul_max_of_nonneg _ _ hc]
  ring_nf

/-- The gauge of the hexagon is positively homogeneous. -/
theorem hexGauge_mul {c : ℝ} (hc : 0 ≤ c) (X Y : ℝ) :
    hexGauge (c * X) (c * Y) = c * hexGauge X Y := by
  rw [hexGauge, first_mul hc, second_mul hc, hexGauge, mul_max_of_nonneg _ _ hc]

/-- The gauge of the triangle bounds the coordinates. -/
theorem abs_le_triGauge (X Y : ℝ) : |X| ≤ 24 * triGauge X Y ∧ |Y| ≤ 24 * triGauge X Y := by
  have h1 : -Y / 2 ≤ triGauge X Y := (le_max_left _ _).trans (le_max_left _ _)
  have h2 : -(X + Y) / 10 ≤ triGauge X Y := (le_max_right _ _).trans (le_max_left _ _)
  have h3 : (X + 2 * Y) / 4 ≤ triGauge X Y := le_max_right _ _
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- The gauge of the triangle is nonnegative. -/
theorem triGauge_nonneg (X Y : ℝ) : 0 ≤ triGauge X Y := by
  linarith [(abs_le_triGauge X Y).1, abs_nonneg X]

/-- The gauge of the triangle vanishes at the inner point alone. -/
theorem triGauge_eq_zero {X Y : ℝ} : triGauge X Y = 0 ↔ X = 0 ∧ Y = 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := abs_le_triGauge X Y
    rw [h, mul_zero] at h1 h2
    exact ⟨abs_nonpos_iff.1 h1, abs_nonpos_iff.1 h2⟩
  · rintro ⟨rfl, rfl⟩
    simp [triGauge]

/-- The gauge of the hexagon is nonnegative, and vanishes at the inner point alone. -/
theorem hexGauge_nonneg_eq_zero (X Y : ℝ) :
    0 ≤ hexGauge X Y ∧ (hexGauge X Y = 0 ↔ X = 0 ∧ Y = 0) := by
  have h1 : -(X + Y) / 10 ≤ hexGauge X Y :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have h2 : -(X + 6 * Y) / 24 ≤ hexGauge X Y :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have h3 : (X - 2 * Y) / 12 ≤ hexGauge X Y := (le_max_right _ _).trans (le_max_left _ _)
  have h4 : -(X + 2 * Y) / 12 ≤ hexGauge X Y :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have h5 : (X - 6 * Y) / 24 ≤ hexGauge X Y :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have h6 : (X + 2 * Y) / 4 ≤ hexGauge X Y := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨by linarith, fun h => ⟨by linarith, by linarith⟩, ?_⟩
  rintro ⟨rfl, rfl⟩
  simp [hexGauge, first, second]

/-- The gauge of the hexagon is nonnegative. -/
theorem hexGauge_nonneg (X Y : ℝ) : 0 ≤ hexGauge X Y := (hexGauge_nonneg_eq_zero X Y).1

/-- The gauge of the hexagon vanishes at the inner point alone. -/
theorem hexGauge_eq_zero {X Y : ℝ} : hexGauge X Y = 0 ↔ X = 0 ∧ Y = 0 :=
  (hexGauge_nonneg_eq_zero X Y).2

/-- The point of the plane with the coordinates `X`, `Y` about the inner point of the
triangle. -/
def point (X Y : ℝ) : ℂ := ⟨X / 8 + 3 / 4, Y / 8 + 1 / 2⟩

/-- The triangle is the unit ball of its gauge. -/
theorem point_mem_triangle {X Y : ℝ} : point X Y ∈ triangle 2 ↔ triGauge X Y ≤ 1 := by
  simp only [point, triangle, triGauge, mem_ofPred_eq, max_le_iff]
  push_cast
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  · rintro ⟨⟨h1, h3⟩, h2⟩
    exact ⟨by linarith, by linarith, by linarith⟩

/-- The arcs of the first kind are the boundary points at which the first maximum is the larger
one. -/
theorem point_mem_side₁ {X Y : ℝ} :
    point X Y ∈ side₁ 2 ↔ triGauge X Y = 1 ∧ second X Y ≤ first X Y := by
  constructor
  · rintro ⟨ht, hs⟩
    have hle := point_mem_triangle.1 ht
    obtain ⟨h1, h2, h3⟩ := ht
    simp only [point] at h1 h2 h3 hs
    push_cast at h2
    rcases hs with h | ⟨h, j, hj, hjx⟩
    · refine ⟨le_antisymm hle (le_trans (le_of_eq ?_)
        ((le_max_right _ _).trans (le_max_left _ _))), ?_⟩
      · linarith
      · refine le_trans ?_ ((le_max_left _ _).trans (le_max_left _ _) :
          -(X + Y) / 10 ≤ first X Y)
        refine max_le (max_le ?_ ?_) ?_ <;> linarith
    · refine ⟨le_antisymm hle (le_trans (le_of_eq ?_)
        ((le_max_left _ _).trans (le_max_left _ _))), ?_⟩
      · linarith
      · rw [abs_le] at hjx
        interval_cases j
        · push_cast at hjx
          refine le_trans ?_ ((le_max_right _ _).trans (le_max_left _ _) :
            -(X + 6 * Y) / 24 ≤ first X Y)
          refine max_le (max_le ?_ ?_) ?_ <;> linarith
        · push_cast at hjx
          refine le_trans ?_ (le_max_right _ _ : (X - 2 * Y) / 12 ≤ first X Y)
          refine max_le (max_le ?_ ?_) ?_ <;> linarith
  · rintro ⟨h1, h2⟩
    have ht := point_mem_triangle.2 h1.le
    have hint : point X Y ∉ interior (triangle 2) := by
      rw [interior_triangle]
      rintro ⟨i1, i2, i3⟩
      simp only [point] at i1 i2 i3
      push_cast at i2
      have : triGauge X Y < 1 :=
        max_lt (max_lt (by linarith) (by linarith)) (by linarith)
      exact this.ne h1
    rcases mem_side₁_or_mem_side₂ ht hint with h | ⟨-, h⟩
    · exact h
    simp only [second, max_le_iff] at h2
    simp only [first, le_max_iff] at h2
    obtain ⟨⟨k4, k5⟩, k6⟩ := h2
    obtain ⟨t1, t2, t3⟩ := ht
    refine ⟨⟨t1, t2, t3⟩, ?_⟩
    simp only [point] at h t1 t2 t3 ⊢
    push_cast at h t2
    rcases h with h | ⟨h, j, hj, hjx⟩
    · rcases k6 with (k | k) | k
      · exact Or.inl (by linarith)
      · exact absurd k (by linarith)
      · exact Or.inr ⟨by linarith, 1, by norm_num,
          abs_le.2 ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
    · rw [abs_le] at hjx
      interval_cases j
      · push_cast at hjx
        rcases k4 with (k | k) | k
        · exact Or.inl (by linarith)
        · exact Or.inr ⟨h, 0, by norm_num,
            abs_le.2 ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
        · exact absurd k (by linarith)
      · push_cast at hjx
        rcases k5 with (k | k) | k
        · exact absurd k (by linarith)
        · exact Or.inr ⟨h, 0, by norm_num,
            abs_le.2 ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
        · exact Or.inr ⟨h, 1, by norm_num,
            abs_le.2 ⟨by push_cast; linarith, by push_cast; linarith⟩⟩

/-- The arcs of the second kind are the boundary points at which the second maximum is the larger
one. -/
theorem point_mem_side₂ {X Y : ℝ} :
    point X Y ∈ side₂ 2 ↔ triGauge X Y = 1 ∧ first X Y ≤ second X Y := by
  constructor
  · intro h
    have ht := point_mem_triangle.1 h.1
    obtain ⟨⟨h1, h2, h3⟩, hs⟩ := h
    simp only [point] at h1 h2 h3 hs
    push_cast at h2 hs
    rcases hs with h | ⟨h, j, hj, hjx⟩
    · refine ⟨le_antisymm ht (le_trans (le_of_eq ?_) (le_max_right _ _)), ?_⟩
      · linarith
      · refine le_trans ?_ (le_max_right _ _ : (X + 2 * Y) / 4 ≤ second X Y)
        refine max_le (max_le ?_ ?_) ?_ <;> linarith
    · refine ⟨le_antisymm ht (le_trans (le_of_eq ?_)
        ((le_max_left _ _).trans (le_max_left _ _))), ?_⟩
      · linarith
      · rw [abs_le] at hjx
        interval_cases j
        · push_cast at hjx
          refine le_trans ?_ ((le_max_left _ _).trans (le_max_left _ _) :
            -(X + 2 * Y) / 12 ≤ second X Y)
          refine max_le (max_le ?_ ?_) ?_ <;> linarith
        · push_cast at hjx
          refine le_trans ?_ ((le_max_right _ _).trans (le_max_left _ _) :
            (X - 6 * Y) / 24 ≤ second X Y)
          refine max_le (max_le ?_ ?_) ?_ <;> linarith
  · rintro ⟨h1, h2⟩
    have ht := point_mem_triangle.2 h1.le
    have hint : point X Y ∉ interior (triangle 2) := by
      rw [interior_triangle]
      rintro ⟨i1, i2, i3⟩
      simp only [point] at i1 i2 i3
      push_cast at i2
      have : triGauge X Y < 1 :=
        max_lt (max_lt (by linarith) (by linarith)) (by linarith)
      exact this.ne h1
    rcases mem_side₁_or_mem_side₂ ht hint with ⟨-, h⟩ | h
    · simp only [first, max_le_iff] at h2
      simp only [second, le_max_iff] at h2
      obtain ⟨⟨k1, k2⟩, k3⟩ := h2
      obtain ⟨t1, t2, t3⟩ := ht
      refine ⟨⟨t1, t2, t3⟩, ?_⟩
      simp only [point] at h t1 t2 t3 ⊢
      push_cast at t2 ⊢
      rcases h with h | ⟨h, j, hj, hjx⟩
      · rcases k1 with (k | k) | k
        · exact Or.inr ⟨by linarith, 0, by norm_num,
            abs_le.2 ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
        · exact absurd k (by linarith)
        · exact Or.inl (by linarith)
      · rw [abs_le] at hjx
        interval_cases j
        · push_cast at hjx
          rcases k2 with (k | k) | k
          · exact Or.inr ⟨h, 0, by norm_num,
              abs_le.2 ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
          · exact Or.inr ⟨h, 1, by norm_num,
              abs_le.2 ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
          · exact absurd k (by linarith)
        · push_cast at hjx
          rcases k3 with (k | k) | k
          · exact absurd k (by linarith)
          · exact Or.inr ⟨h, 1, by norm_num,
              abs_le.2 ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
          · exact Or.inl (by linarith)
    · exact h

/-- The first maximum on four-space. -/
def maxFirst (w : EuclideanSpace ℝ (Fin 4)) : ℝ := max |w 2| (first (w 0) (w 1))

/-- The second maximum on four-space. -/
def maxSecond (w : EuclideanSpace ℝ (Fin 4)) : ℝ := max |w 3| (second (w 0) (w 1))

/-- The gauge of the hexagon times a square. -/
def bodyGauge (w : EuclideanSpace ℝ (Fin 4)) : ℝ := max (maxFirst w) (maxSecond w)

/-- The first maximum is positively homogeneous. -/
theorem maxFirst_smul {c : ℝ} (hc : 0 ≤ c) (w : EuclideanSpace ℝ (Fin 4)) :
    maxFirst (c • w) = c * maxFirst w := by
  simp only [maxFirst, PiLp.smul_apply, smul_eq_mul, first_mul hc, abs_mul, abs_of_nonneg hc,
    mul_max_of_nonneg _ _ hc]

/-- The second maximum is positively homogeneous. -/
theorem maxSecond_smul {c : ℝ} (hc : 0 ≤ c) (w : EuclideanSpace ℝ (Fin 4)) :
    maxSecond (c • w) = c * maxSecond w := by
  simp only [maxSecond, PiLp.smul_apply, smul_eq_mul, second_mul hc, abs_mul, abs_of_nonneg hc,
    mul_max_of_nonneg _ _ hc]

/-- The gauge on four-space is positively homogeneous. -/
theorem bodyGauge_smul {c : ℝ} (hc : 0 ≤ c) (w : EuclideanSpace ℝ (Fin 4)) :
    bodyGauge (c • w) = c * bodyGauge w := by
  rw [bodyGauge, maxFirst_smul hc, maxSecond_smul hc, bodyGauge, mul_max_of_nonneg _ _ hc]

/-- The gauge on four-space is positive away from the origin. -/
theorem bodyGauge_pos {w : EuclideanSpace ℝ (Fin 4)} (hw : w ≠ 0) : 0 < bodyGauge w := by
  have h2 : |w 2| ≤ bodyGauge w := (le_max_left _ _).trans (le_max_left _ _)
  have h3 : |w 3| ≤ bodyGauge w := (le_max_left _ _).trans (le_max_right _ _)
  have h0 : hexGauge (w 0) (w 1) ≤ bodyGauge w :=
    max_le_max (le_max_right _ _) (le_max_right _ _)
  refine lt_of_le_of_ne (le_trans (abs_nonneg _) h2) fun h => hw ?_
  rw [← h] at h2 h3 h0
  obtain ⟨e0, e1⟩ := hexGauge_eq_zero.1 (le_antisymm h0 (hexGauge_nonneg _ _))
  ext i
  fin_cases i
  · simpa using e0
  · simpa using e1
  · simpa using abs_nonpos_iff.1 h2
  · simpa using abs_nonpos_iff.1 h3

/-- A point of the sphere is not the origin. -/
theorem ne_zero_of_mem_sphere (w : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (w : EuclideanSpace ℝ (Fin 4)) ≠ 0 :=
  ne_zero_of_mem_unit_sphere w

/-- The gauge on four-space is continuous. -/
theorem continuous_bodyGauge : Continuous bodyGauge := by
  unfold bodyGauge maxFirst maxSecond first second
  fun_prop

/-- The scalar of the map from the hexagon to the triangle. -/
def ratio (X Y : ℝ) : ℝ := hexGauge X Y / triGauge X Y

/-- The map from the hexagon to the triangle is continuous in each coordinate. -/
theorem continuous_ratio_smul :
    Continuous (fun p : ℝ × ℝ => ratio p.1 p.2 • p) := by
  have ch : Continuous fun p : ℝ × ℝ => hexGauge p.1 p.2 := by
    unfold hexGauge first second
    fun_prop
  have ct : Continuous fun p : ℝ × ℝ => triGauge p.1 p.2 := by
    unfold triGauge
    fun_prop
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p = 0
  · subst hp
    show Tendsto _ _ _
    simp only [smul_zero]
    refine squeeze_zero_norm (a := fun p : ℝ × ℝ => 24 * hexGauge p.1 p.2) (fun p => ?_) ?_
    · by_cases ht : triGauge p.1 p.2 = 0
      · obtain ⟨e1, e2⟩ := triGauge_eq_zero.1 ht
        have : p = 0 := Prod.ext e1 e2
        subst this
        simp [hexGauge, first, second]
      · have hpos := lt_of_le_of_ne (triGauge_nonneg p.1 p.2) (Ne.symm ht)
        obtain ⟨h1, h2⟩ := abs_le_triGauge p.1 p.2
        rw [norm_smul, ratio, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg (hexGauge_nonneg _ _) hpos.le)]
        have hn : ‖p‖ ≤ 24 * triGauge p.1 p.2 := by
          rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
          exact max_le h1 h2
        refine (mul_le_mul_of_nonneg_left hn
          (div_nonneg (hexGauge_nonneg _ _) hpos.le)).trans (le_of_eq ?_)
        field_simp
    · have := ((ch.const_mul 24 : Continuous fun p : ℝ × ℝ => 24 * hexGauge p.1 p.2)).tendsto 0
      simpa [hexGauge, first, second] using this
  · refine ContinuousAt.smul (ch.continuousAt.div ct.continuousAt fun h => hp ?_) continuousAt_id
    obtain ⟨e1, e2⟩ := triGauge_eq_zero.1 h
    exact Prod.ext e1 e2

/-- The point of the body over a point of four-space: the hexagon goes to the triangle and the
square to the square. -/
def toBody (v : EuclideanSpace ℝ (Fin 4)) : ℂ × ℝ × ℝ :=
  (point (ratio (v 0) (v 1) * v 0) (ratio (v 0) (v 1) * v 1), (v 2 + 1) / 2, (v 3 + 1) / 2)

/-- The map to the body is continuous. -/
theorem continuous_toBody : Continuous toBody := by
  have h : Continuous fun v : EuclideanSpace ℝ (Fin 4) =>
      ratio (v 0) (v 1) • ((v 0, v 1) : ℝ × ℝ) :=
    continuous_ratio_smul.comp (f := fun v : EuclideanSpace ℝ (Fin 4) => ((v 0, v 1) : ℝ × ℝ))
      (by fun_prop)
  unfold toBody point
  refine Continuous.prodMk (continuous_complex_mk ?_ ?_) (by fun_prop)
  · exact ((continuous_fst.comp h).div_const 8).add continuous_const
  · exact ((continuous_snd.comp h).div_const 8).add continuous_const

/-- The gauge of the triangle at the image is the gauge of the hexagon. -/
theorem triGauge_ratio (X Y : ℝ) :
    triGauge (ratio X Y * X) (ratio X Y * Y) = hexGauge X Y := by
  rw [show triGauge (ratio X Y * X) (ratio X Y * Y) = ratio X Y * triGauge X Y from
    triGauge_mul (div_nonneg (hexGauge_nonneg _ _) (triGauge_nonneg _ _)) X Y]
  by_cases h : triGauge X Y = 0
  · rw [h, mul_zero, hexGauge_eq_zero.2 (triGauge_eq_zero.1 h)]
  · rw [ratio, div_mul_cancel₀ _ h]

/-- The image of a unit vector of the gauge lies in the first piece exactly when the second
maximum does not exceed the first, and correspondingly for the second piece. -/
theorem toBody_mem {v : EuclideanSpace ℝ (Fin 4)} (hv : bodyGauge v = 1) :
    (toBody v ∈ piece₁ 2 ↔ maxSecond v ≤ maxFirst v) ∧
      (toBody v ∈ piece₂ 2 ↔ maxFirst v ≤ maxSecond v) := by
  have hP : maxFirst v ≤ 1 := hv ▸ le_max_left _ _
  have hQ : maxSecond v ≤ 1 := hv ▸ le_max_right _ _
  obtain ⟨ha, hu⟩ := max_le_iff.1 hP
  obtain ⟨hb, hu'⟩ := max_le_iff.1 hQ
  have ht := triGauge_ratio (v 0) (v 1)
  have hr : 0 ≤ ratio (v 0) (v 1) := div_nonneg (hexGauge_nonneg _ _) (triGauge_nonneg _ _)
  have hH : hexGauge (v 0) (v 1) ≤ 1 := max_le hu hu'
  have hbody : toBody v ∈ body 2 := by
    refine ⟨?_, ?_⟩
    · exact point_mem_triangle.2 (ht.trans_le hH)
    · rw [abs_le] at ha hb
      simp only [toBody, mem_prod, mem_Icc]
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hne : hexGauge (v 0) (v 1) = 1 → 0 < ratio (v 0) (v 1) := fun h => by
    refine div_pos (by linarith) (lt_of_le_of_ne (triGauge_nonneg _ _) fun h' => ?_)
    have := hexGauge_eq_zero.2 (triGauge_eq_zero.1 h'.symm)
    linarith
  have s1 : point (ratio (v 0) (v 1) * v 0) (ratio (v 0) (v 1) * v 1) ∈ side₁ 2 ↔
      first (v 0) (v 1) = 1 := by
    rw [point_mem_side₁, ht, first_mul hr, second_mul hr]
    constructor
    · rintro ⟨h1, h2⟩
      have := le_of_mul_le_mul_left h2 (hne h1)
      rwa [hexGauge, max_eq_left this] at h1
    · intro h
      have : hexGauge (v 0) (v 1) = 1 :=
        le_antisymm hH (h ▸ le_max_left _ _)
      exact ⟨this, mul_le_mul_of_nonneg_left (h.symm ▸ hu') hr⟩
  have s2 : point (ratio (v 0) (v 1) * v 0) (ratio (v 0) (v 1) * v 1) ∈ side₂ 2 ↔
      second (v 0) (v 1) = 1 := by
    rw [point_mem_side₂, ht, first_mul hr, second_mul hr]
    constructor
    · rintro ⟨h1, h2⟩
      have := le_of_mul_le_mul_left h2 (hne h1)
      rwa [hexGauge, max_eq_right this] at h1
    · intro h
      have : hexGauge (v 0) (v 1) = 1 :=
        le_antisymm hH (h ▸ le_max_right _ _)
      exact ⟨this, mul_le_mul_of_nonneg_left (h.symm ▸ hu) hr⟩
  have e1 : maxSecond v ≤ maxFirst v ↔ maxFirst v = 1 := by
    refine ⟨fun h => ?_, fun h => h.symm ▸ hQ⟩
    rwa [bodyGauge, max_eq_left h] at hv
  have e2 : maxFirst v ≤ maxSecond v ↔ maxSecond v = 1 := by
    refine ⟨fun h => ?_, fun h => h.symm ▸ hP⟩
    rwa [bodyGauge, max_eq_right h] at hv
  have key : ∀ {t u : ℝ}, |t| ≤ 1 → u ≤ 1 →
      (((t + 1) / 2 = 0 ∨ (t + 1) / 2 = 1 ∨ u = 1) ↔ max |t| u = 1) := by
    intro t u h1 h2
    constructor
    · rintro (h | h | h)
      · rw [show t = -1 by linarith]; simpa using h2
      · rw [show t = 1 by linarith]; simpa using h2
      · rw [h]; simpa using h1
    · intro h
      rcases max_choice |t| u with e | e
      · rw [e] at h
        rcases abs_eq (zero_le_one' ℝ) |>.1 h with h' | h'
        · exact Or.inr (Or.inl (by linarith))
        · exact Or.inl (by linarith)
      · exact Or.inr (Or.inr (e ▸ h))
  refine ⟨?_, ?_⟩
  · rw [e1, maxFirst, ← key ha hu, ← s1]
    exact ⟨fun h => h.2, fun h => ⟨hbody, h⟩⟩
  · rw [e2, maxSecond, ← key hb hu', ← s2]
    exact ⟨fun h => h.2, fun h => ⟨hbody, h⟩⟩

/-- The map from the round sphere to four-space, radially onto the unit vectors of the gauge. -/
def unit (w : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4) :=
  (bodyGauge w)⁻¹ • (w : EuclideanSpace ℝ (Fin 4))

/-- The radial image has gauge one. -/
theorem bodyGauge_unit (w : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    bodyGauge (unit w) = 1 := by
  have h := bodyGauge_pos (ne_zero_of_mem_sphere w)
  rw [unit, bodyGauge_smul (inv_nonneg.2 h.le), inv_mul_cancel₀ h.ne']

/-- The point of the boundary of the body over a point of the sphere lies in the first piece
exactly when the second maximum does not exceed the first, and correspondingly for the second
piece. -/
theorem toBody_unit_mem (w : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (toBody (unit w) ∈ piece₁ 2 ↔ maxSecond w ≤ maxFirst w) ∧
      (toBody (unit w) ∈ piece₂ 2 ↔ maxFirst w ≤ maxSecond w) := by
  have h := inv_pos.2 (bodyGauge_pos (ne_zero_of_mem_sphere w))
  obtain ⟨h1, h2⟩ := toBody_mem (bodyGauge_unit w)
  rw [h1, h2, unit, maxFirst_smul h.le, maxSecond_smul h.le]
  exact ⟨mul_le_mul_iff_right₀ h, mul_le_mul_iff_right₀ h⟩

/-- The point over a point of the sphere is on the boundary of the body. -/
theorem toBody_unit_mem_frontier (w : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    toBody (unit w) ∈ frontier (body 2) := by
  rw [frontier_body]
  obtain ⟨h1, h2⟩ := toBody_unit_mem w
  exact (le_total _ _).imp h1.2 h2.2

/-- The map from the round sphere onto the boundary of the body is bijective. -/
theorem bijective_toBody_unit :
    Function.Bijective (fun w : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (⟨toBody (unit w), toBody_unit_mem_frontier w⟩ : frontier (body 2))) := by
  constructor
  · intro w w' h
    have h' : toBody (unit w) = toBody (unit w') := congrArg Subtype.val h
    simp only [toBody, point, Prod.mk.injEq, Complex.mk.injEq] at h'
    obtain ⟨⟨hX, hY⟩, ha, hb⟩ := h'
    have hX' : ratio (unit w 0) (unit w 1) * unit w 0 =
        ratio (unit w' 0) (unit w' 1) * unit w' 0 := by linarith
    have hY' : ratio (unit w 0) (unit w 1) * unit w 1 =
        ratio (unit w' 0) (unit w' 1) * unit w' 1 := by linarith
    have hr : ∀ X Y X' Y' : ℝ, ratio X Y * X = ratio X' Y' * X' →
        ratio X Y * Y = ratio X' Y' * Y' → X = X' ∧ Y = Y' := by
      intro X Y X' Y' e1 e2
      have hh : hexGauge X Y = hexGauge X' Y' := by
        rw [← triGauge_ratio X Y, e1, e2, triGauge_ratio]
      by_cases h0 : hexGauge X Y = 0
      · obtain ⟨rfl, rfl⟩ := hexGauge_eq_zero.1 h0
        obtain ⟨rfl, rfl⟩ := hexGauge_eq_zero.1 (hh ▸ h0)
        exact ⟨rfl, rfl⟩
      · have p1 : 0 < hexGauge X Y := lt_of_le_of_ne (hexGauge_nonneg _ _) (Ne.symm h0)
        have q : ∀ {A B : ℝ}, 0 < hexGauge A B → 0 < ratio A B := fun {A B} hA =>
          div_pos hA (lt_of_le_of_ne (triGauge_nonneg _ _) fun h' =>
            hA.ne' (hexGauge_eq_zero.2 (triGauge_eq_zero.1 h'.symm)))
        have r1 := q p1
        have r2 := q (hh ▸ p1)
        have hc : ratio X Y = ratio X' Y' := by
          have e3 : hexGauge (ratio X Y * X) (ratio X Y * Y) =
              hexGauge (ratio X' Y' * X') (ratio X' Y' * Y') := by rw [e1, e2]
          rw [hexGauge_mul r1.le, hexGauge_mul r2.le, ← hh] at e3
          exact mul_right_cancel₀ h0 e3
        rw [← hc] at e1 e2
        exact ⟨mul_left_cancel₀ r1.ne' e1, mul_left_cancel₀ r1.ne' e2⟩
    obtain ⟨e0, e1⟩ := hr _ _ _ _ hX' hY'
    have hu : unit w = unit w' := by
      ext i
      fin_cases i
      · exact e0
      · exact e1
      · simp only [Fin.reduceFinMk]; linarith
      · simp only [Fin.reduceFinMk]; linarith
    have hw : ∀ w : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        ‖unit w‖⁻¹ • unit w = (w : EuclideanSpace ℝ (Fin 4)) := fun w => by
      have h := inv_pos.2 (bodyGauge_pos (ne_zero_of_mem_sphere w))
      rw [unit, norm_smul, norm_eq_of_mem_sphere, Real.norm_of_nonneg h.le, mul_one, smul_smul,
        inv_mul_cancel₀ h.ne', one_smul]
    exact Subtype.ext ((hw w).symm.trans ((congrArg (fun u => ‖u‖⁻¹ • u) hu).trans (hw w')))
  · rintro ⟨p, hp⟩
    have hp' := hp
    rw [frontier_body] at hp'
    set X := 8 * (p.1.re - 3 / 4) with hX
    set Y := 8 * (p.1.im - 1 / 2) with hY
    have hz : p.1 = point X Y := by
      apply Complex.ext <;> simp only [point, hX, hY] <;> ring
    set c := triGauge X Y / hexGauge X Y with hc
    have hc0 : 0 ≤ c := div_nonneg (triGauge_nonneg _ _) (hexGauge_nonneg _ _)
    set v : EuclideanSpace ℝ (Fin 4) := !₂[c * X, c * Y, 2 * p.2.1 - 1, 2 * p.2.2 - 1] with hv
    have v0 : v 0 = c * X := rfl
    have v1 : v 1 = c * Y := rfl
    have v2 : v 2 = 2 * p.2.1 - 1 := rfl
    have v3 : v 3 = 2 * p.2.2 - 1 := rfl
    have hh : hexGauge (v 0) (v 1) = triGauge X Y := by
      rw [v0, v1, hexGauge_mul hc0]
      by_cases h : hexGauge X Y = 0
      · rw [h, mul_zero, triGauge_eq_zero.2 (hexGauge_eq_zero.1 h)]
      · rw [hc, div_mul_cancel₀ _ h]
    have hb : toBody v = p := by
      have hr : ratio (v 0) (v 1) * v 0 = X ∧ ratio (v 0) (v 1) * v 1 = Y := by
        by_cases h : hexGauge X Y = 0
        · obtain ⟨e1, e2⟩ := hexGauge_eq_zero.1 h
          rw [v0, v1, e1, e2]
          simp
        · have ht : triGauge X Y ≠ 0 := fun h' =>
            h (hexGauge_eq_zero.2 (triGauge_eq_zero.1 h'))
          rw [ratio, v0, v1, hexGauge_mul hc0, triGauge_mul hc0, hc]
          constructor <;> field_simp
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · show point _ _ = _
        rw [hr.1, hr.2, hz]
      · show (v 2 + 1) / 2 = _
        rw [v2]; ring
      · show (v 3 + 1) / 2 = _
        rw [v3]; ring
    have hbody : p ∈ body 2 := hp'.elim (fun h => h.1) fun h => h.1
    obtain ⟨hz', ⟨ha0, ha1⟩, hb0, hb1⟩ := hbody
    have hle : bodyGauge v ≤ 1 := by
      have ht : triGauge X Y ≤ 1 := point_mem_triangle.1 (hz ▸ hz')
      refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
      · rw [v2]; exact abs_le.2 ⟨by linarith, by linarith⟩
      · exact (le_max_left _ _).trans (hh.trans_le ht)
      · rw [v3]; exact abs_le.2 ⟨by linarith, by linarith⟩
      · exact (le_max_right _ _).trans (hh.trans_le ht)
    have hge : 1 ≤ bodyGauge v := by
      rcases hp' with ⟨-, h | h | h⟩ | ⟨-, h | h | h⟩
      · refine le_trans ?_ ((le_max_left _ _).trans (le_max_left _ _) : |v 2| ≤ bodyGauge v)
        rw [v2, h]; norm_num
      · refine le_trans ?_ ((le_max_left _ _).trans (le_max_left _ _) : |v 2| ≤ bodyGauge v)
        rw [v2, h]; norm_num
      · rw [hz] at h
        refine le_trans ?_ (show hexGauge (v 0) (v 1) ≤ bodyGauge v from
          max_le_max (le_max_right _ _) (le_max_right _ _))
        rw [hh, (point_mem_side₁.1 h).1]
      · refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _) : |v 3| ≤ bodyGauge v)
        rw [v3, h]; norm_num
      · refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _) : |v 3| ≤ bodyGauge v)
        rw [v3, h]; norm_num
      · rw [hz] at h
        refine le_trans ?_ (show hexGauge (v 0) (v 1) ≤ bodyGauge v from
          max_le_max (le_max_right _ _) (le_max_right _ _))
        rw [hh, (point_mem_side₂.1 h).1]
    have hv1 : bodyGauge v = 1 := le_antisymm hle hge
    have hvn : v ≠ 0 := fun h => by
      rw [h, ← zero_smul ℝ (0 : EuclideanSpace ℝ (Fin 4)), bodyGauge_smul le_rfl,
        zero_mul] at hv1
      exact zero_ne_one hv1
    refine ⟨⟨‖v‖⁻¹ • v, by simp [norm_smul, norm_ne_zero_iff.2 hvn]⟩, Subtype.ext ?_⟩
    show toBody (unit _) = p
    have hpos : 0 < ‖v‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hvn)
    simp only [unit, bodyGauge_smul hpos.le, hv1, mul_one, smul_smul, inv_mul_cancel₀ hpos.ne',
      one_smul, hb]

/-- The round sphere as the boundary of the body. -/
def sphereHomeomorph : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ frontier (body 2) :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ bijective_toBody_unit) (by
    refine Continuous.subtype_mk (continuous_toBody.comp ?_) _
    exact ((continuous_bodyGauge.comp continuous_subtype_val).inv₀ fun w =>
      (bodyGauge_pos (ne_zero_of_mem_sphere w)).ne').smul continuous_subtype_val)

/-- The forms of the sides of the hexagon over the arcs of the first kind. -/
def firstForm : Fin 3 → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℝ :=
  ![form (-1 / 10) (-1 / 10) 0 0, form (-1 / 24) (-1 / 4) 0 0, form (1 / 12) (-1 / 6) 0 0]

/-- The forms of the sides of the hexagon over the arcs of the second kind. -/
def secondForm : Fin 3 → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℝ :=
  ![form (-1 / 12) (-1 / 6) 0 0, form (1 / 24) (-1 / 4) 0 0, form (1 / 4) (1 / 2) 0 0]

/-- A point where the two maxima agree: all but one form of each kind are smaller there. -/
theorem exists_index {x : EuclideanSpace ℝ (Fin 4)} {m : ℝ} (hm : 0 < m)
    (h₁ : first (x 0) (x 1) ≤ m) (h₂ : second (x 0) (x 1) ≤ m) :
    (∃ i, ∀ k, k ≠ i → firstForm k x < m) ∧ ∃ j, ∀ k, k ≠ j → secondForm k x < m := by
  simp only [first, second, max_le_iff] at h₁ h₂
  obtain ⟨⟨a1, a2⟩, a3⟩ := h₁
  obtain ⟨⟨b1, b2⟩, b3⟩ := h₂
  refine ⟨?_, ?_⟩
  · by_cases c1 : -(x 0 + x 1) / 10 = m
    · refine ⟨0, fun k hk => ?_⟩
      fin_cases k <;> simp [firstForm, form_apply] at hk ⊢ <;> linarith
    by_cases c2 : -(x 0 + 6 * x 1) / 24 = m
    · refine ⟨1, fun k hk => ?_⟩
      fin_cases k <;> simp [firstForm, form_apply] at hk ⊢ <;> linarith
    have := lt_of_le_of_ne a1 c1
    have := lt_of_le_of_ne a2 c2
    refine ⟨2, fun k hk => ?_⟩
    fin_cases k <;> simp [firstForm, form_apply] at hk ⊢ <;> linarith
  · by_cases c1 : -(x 0 + 2 * x 1) / 12 = m
    · refine ⟨0, fun k hk => ?_⟩
      fin_cases k <;> simp [secondForm, form_apply] at hk ⊢ <;> linarith
    by_cases c2 : (x 0 - 6 * x 1) / 24 = m
    · refine ⟨1, fun k hk => ?_⟩
      fin_cases k <;> simp [secondForm, form_apply] at hk ⊢ <;> linarith
    have := lt_of_le_of_ne b1 c1
    have := lt_of_le_of_ne b2 c2
    refine ⟨2, fun k hk => ?_⟩
    fin_cases k <;> simp [secondForm, form_apply] at hk ⊢ <;> linarith

/-- No side of the first kind has the outward direction of a side of the second kind. -/
theorem exists_separating (i j : Fin 3) :
    ∃ X Y : ℝ, ∀ a b : ℝ,
      firstForm i !₂[X, Y, a, b] < 0 ∧ 0 < secondForm j !₂[X, Y, a, b] := by
  have key : ∀ X Y a b : ℝ, ∀ c₀ c₁ : ℝ, form c₀ c₁ 0 0 !₂[X, Y, a, b] = c₀ * X + c₁ * Y :=
    fun X Y a b c₀ c₁ => by simp [form_apply]
  fin_cases i <;> fin_cases j
  · exact ⟨3, -2, fun a b => by norm_num [firstForm, secondForm, key]⟩
  · exact ⟨1, 0, fun a b => by norm_num [firstForm, secondForm, key]⟩
  · exact ⟨1, 0, fun a b => by norm_num [firstForm, secondForm, key]⟩
  · exact ⟨-4, 1, fun a b => by norm_num [firstForm, secondForm, key]⟩
  · exact ⟨1, 0, fun a b => by norm_num [firstForm, secondForm, key]⟩
  · exact ⟨1, 0, fun a b => by norm_num [firstForm, secondForm, key]⟩
  · exact ⟨-1, 0, fun a b => by norm_num [firstForm, secondForm, key]⟩
  · exact ⟨-4, -1, fun a b => by norm_num [firstForm, secondForm, key]⟩
  · exact ⟨0, 1, fun a b => by norm_num [firstForm, secondForm, key]⟩

/-- The maximum over the sides of the first kind is that of the three forms. -/
theorem first_eq (y : EuclideanSpace ℝ (Fin 4)) :
    first (y 0) (y 1) = max (max (firstForm 0 y) (firstForm 1 y)) (firstForm 2 y) := by
  simp [first, firstForm, form_apply]
  ring_nf

/-- The maximum over the sides of the second kind is that of the three forms. -/
theorem second_eq (y : EuclideanSpace ℝ (Fin 4)) :
    second (y 0) (y 1) = max (max (secondForm 0 y) (secondForm 1 y)) (secondForm 2 y) := by
  simp [second, secondForm, form_apply]
  ring_nf

/-- Near a point at which one of three forms `f` is the only possible maximum besides one of the
two signs of a coordinate, the maximum of all of them is that of two forms. -/
theorem eventually_max_eq {X : Type*} [TopologicalSpace X] {x : X} {m : ℝ} {t : X → ℝ}
    (ht : Continuous t) {f : Fin 3 → X → ℝ} (hf : ∀ k, Continuous (f k)) {i : Fin 3} {s : ℝ}
    (hs : s = 1 ∧ 0 ≤ t x ∨ s = -1 ∧ t x ≤ 0)
    (hm : 0 < m) (hmax : max |t x| (max (max (f 0 x) (f 1 x)) (f 2 x)) = m)
    (hi : ∀ k, k ≠ i → f k x < m) :
    ∀ᶠ y in 𝓝 x, max |t y| (max (max (f 0 y) (f 1 y)) (f 2 y)) = max (s * t y) (f i y) := by
  have hx : max (s * t x) (f i x) = m := by
    have habs : |t x| = s * t x := by
      rcases hs with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_nonpos h]
    rw [habs] at hmax
    refine le_antisymm ?_ ?_
    · rw [← hmax]
      refine max_le_max le_rfl ?_
      fin_cases i <;> simp
    · by_contra hlt
      rw [not_le, max_lt_iff] at hlt
      have : ∀ k, f k x < m := fun k => (eq_or_ne k i).elim (fun h => h ▸ hlt.2) (hi k)
      exact (max_lt hlt.1 (max_lt (max_lt (this 0) (this 1)) (this 2))).ne hmax
  have hc : Continuous fun y => max (s * t y) (f i y) := (ht.const_mul s).max (hf i)
  have e1 : ∀ᶠ y in 𝓝 x, -(s * t y) < max (s * t y) (f i y) := by
    refine (ht.const_mul s).neg.continuousAt.eventually_lt hc.continuousAt ?_
    show -(s * t x) < max (s * t x) (f i x)
    rw [hx]
    rcases hs with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> linarith
  have e2 : ∀ k, ∀ᶠ y in 𝓝 x, k ≠ i → f k y < max (s * t y) (f i y) := fun k => by
    by_cases hk : k = i
    · exact Eventually.of_forall fun y h => absurd hk h
    · exact ((hf k).continuousAt.eventually_lt hc.continuousAt (hx.symm ▸ hi k hk)).mono
        fun y h _ => h
  filter_upwards [e1, e2 0, e2 1, e2 2] with y h h0 h1 h2
  have hk : ∀ k, f k y ≤ max (s * t y) (f i y) := fun k => by
    by_cases hk : k = i
    · exact hk ▸ le_max_right _ _
    · fin_cases k
      · exact (h0 hk).le
      · exact (h1 hk).le
      · exact (h2 hk).le
  refine le_antisymm (max_le ?_ (max_le (max_le (hk 0) (hk 1)) (hk 2))) (max_le_max ?_ ?_)
  · rcases hs with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact abs_le.2 ⟨by linarith, by linarith [le_max_left (1 * t y) (f i y)]⟩
    · exact abs_le.2 ⟨by linarith [le_max_left (-1 * t y) (f i y)], by linarith⟩
  · rcases hs with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · simpa using le_abs_self (t y)
    · simpa using neg_le_abs (t y)
  · fin_cases i <;> simp

/-- A sign of a real number. -/
theorem exists_sign (t : ℝ) : ∃ s : ℝ, s = 1 ∧ 0 ≤ t ∨ s = -1 ∧ t ≤ 0 :=
  (le_total 0 t).elim (fun h => ⟨1, Or.inl ⟨rfl, h⟩⟩) fun h => ⟨-1, Or.inr ⟨rfl, h⟩⟩

/-- The local forms at a point where the two maxima agree. -/
theorem exists_forms (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hx : maxFirst x = maxSecond x) :
    ∃ W ∈ 𝓝 x, ∃ (q₁ q₂ p₁ p₂ : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℝ)
      (e : EuclideanSpace ℝ (Fin 4)),
      p₁ e < q₁ e ∧ p₂ e < q₁ e ∧ p₁ e < q₂ e ∧ p₂ e < q₂ e ∧
        max (q₁ x) (q₂ x) = max (p₁ x) (p₂ x) ∧
        ∀ y ∈ W, max (q₁ y) (q₂ y) = maxSecond y ∧ max (p₁ y) (p₂ y) = maxFirst y := by
  have hm : 0 < maxFirst x := by
    have := bodyGauge_pos (ne_zero_of_mem_sphere x)
    rwa [bodyGauge, ← hx, max_self] at this
  obtain ⟨⟨i, hi⟩, j, hj⟩ := exists_index hm (le_max_right |(x : EuclideanSpace ℝ (Fin 4)) 2| _)
    ((le_max_right _ _).trans hx.ge)
  obtain ⟨sa, hsa⟩ := exists_sign ((x : EuclideanSpace ℝ (Fin 4)) 2)
  obtain ⟨sb, hsb⟩ := exists_sign ((x : EuclideanSpace ℝ (Fin 4)) 3)
  have hc : ∀ f : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℝ,
      Continuous fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => f y := fun f =>
    f.continuous_of_finiteDimensional.comp continuous_subtype_val
  have h1 := eventually_max_eq (t := fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (y : EuclideanSpace ℝ (Fin 4)) 2) (by fun_prop) (f := fun k y => firstForm k y)
    (fun k => hc _) hsa hm (by simp only [maxFirst, first_eq]) hi
  have h2 := eventually_max_eq (t := fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (y : EuclideanSpace ℝ (Fin 4)) 3) (by fun_prop) (f := fun k y => secondForm k y)
    (fun k => hc _) hsb hm (by simp only [hx, maxSecond, second_eq]) hj
  have hW : ∀ᶠ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 in 𝓝 x,
      max (form 0 0 0 sb y) (secondForm j y) = maxSecond y ∧
        max (form 0 0 sa 0 y) (firstForm i y) = maxFirst y := by
    filter_upwards [h1, h2] with y e1 e2
    simp [form_apply, maxFirst, maxSecond, first_eq, second_eq, e1, e2]
  obtain ⟨X, Y, hXY⟩ := exists_separating i j
  obtain ⟨hfi, hsj⟩ := hXY (-sa) sb
  have hsa' : sa * sa = 1 := by rcases hsa with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  have hsb' : sb * sb = 1 := by rcases hsb with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  have ea : form 0 0 sa 0 !₂[X, Y, -sa, sb] = -1 := by simp [form_apply, hsa']
  have eb : form 0 0 0 sb !₂[X, Y, -sa, sb] = 1 := by simp [form_apply, hsb']
  obtain ⟨eq, ep⟩ := hW.self_of_nhds
  refine ⟨_, hW, form 0 0 0 sb, secondForm j, form 0 0 sa 0, firstForm i, !₂[X, Y, -sa, sb],
    ?_, ?_, ?_, ?_, ?_, fun y hy => hy⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · rw [eq, ep, hx]

end HexagonSplitting

open HexagonSplitting SphereSplitting in
/-- **A genus two Heegaard splitting of the three-sphere cut out by linear forms.**  Near every
point of the surface the first piece is where the larger of two linear forms is at most the
larger of two others, and some vector gives both of the first two larger values than both of the
others. -/
theorem exists_isHeegaardSplitting_two_forms :
    ∃ H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsHeegaardSplitting 2 H₁ H₂ ∧
      ∀ x ∈ H₁ ∩ H₂, ∃ W ∈ 𝓝 x, ∃ (q₁ q₂ p₁ p₂ : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℝ)
        (e : EuclideanSpace ℝ (Fin 4)),
        p₁ e < q₁ e ∧ p₂ e < q₁ e ∧ p₁ e < q₂ e ∧ p₂ e < q₂ e ∧
          max (q₁ x) (q₂ x) = max (p₁ x) (p₂ x) ∧
          ∀ y ∈ W, (y ∈ H₁ ↔ max (q₁ y) (q₂ y) ≤ max (p₁ y) (p₂ y)) ∧
            (y ∈ H₂ ↔ max (p₁ y) (p₂ y) ≤ max (q₁ y) (q₂ y)) := by
  obtain ⟨e₁, he₁⟩ := exists_homeomorph_piece₁ (g := 2) two_pos
  obtain ⟨e₂, he₂⟩ := exists_homeomorph_piece₂ (g := 2) two_pos
  have h := (isHeegaardSplitting_of_union (frontier_body 2) e₁ he₁ e₂ he₂).image
    sphereHomeomorph.symm
  refine ⟨{w | maxSecond w ≤ maxFirst w}, {w | maxFirst w ≤ maxSecond w}, ?_, fun x hx => ?_⟩
  · convert h using 1 <;> ext w <;> rw [Homeomorph.image_symm]
    · exact (toBody_unit_mem w).1.symm
    · exact (toBody_unit_mem w).2.symm
  · obtain ⟨W, hW, q₁, q₂, p₁, p₂, e, h1, h2, h3, h4, h5, h6⟩ :=
      exists_forms x (le_antisymm hx.2 hx.1)
    refine ⟨W, hW, q₁, q₂, p₁, p₂, e, h1, h2, h3, h4, h5, fun y hy => ?_⟩
    obtain ⟨hq, hp⟩ := h6 y hy
    rw [hq, hp]
    exact ⟨Iff.rfl, Iff.rfl⟩

end Manifold3
