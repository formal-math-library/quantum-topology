import Canon.Lemmas.Topology.CircleWinding

/-!
# The number of turns of a closed curve about a point

For a closed curve `X : Circle → ℂ` and a point `b` off the curve, `Circle.turns` is the number
of turns of `X` about `b`: the degree of the direction of `X - b`, a self-map of the circle.

## Main definitions and results

* `Circle.turns`: the number of turns.
* `Circle.turns_eq_zero_of_re_lt`, `Circle.turns_eq_zero_of_re_gt`: a curve in a half plane
  that does not contain the point makes no turn about it.
* `Circle.turns_neg`: the mirror image of the curve makes the same number of turns about the
  mirror image of the point.
* `Circle.turns_eq_of_eq_zpow_mul_div`: if `X s - b = s ^ k * (N s / D s)` with `N` and `D` in
  the right half plane, the curve makes `k` turns about `b`.
-/

namespace Circle

/-- The direction only depends on the complex number. -/
theorem direction_eq_direction {z w : ℂ} (h : z = w) (hz : z ≠ 0) (hw : w ≠ 0) :
    direction z hz = direction w hw := by
  subst h
  rfl

/-- The direction of a product is the product of the directions. -/
theorem direction_mul {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    direction (z * w) (mul_ne_zero hz hw) = direction z hz * direction w hw := by
  apply Circle.ext
  rw [Circle.coe_mul, coe_direction, coe_direction, coe_direction, norm_mul]
  push_cast
  rw [mul_div_mul_comm]

/-- The number of turns of a closed curve `X` about a point `b` off the curve: the degree of
the direction of `X - b`. -/
noncomputable def turns {X : Circle → ℂ} (hX : Continuous X) {b : ℂ} (hb : ∀ s, X s ≠ b) : ℤ :=
  degree ⟨fun s => direction (X s - b) (sub_ne_zero.2 (hb s)),
    continuous_direction (hX.sub continuous_const) _⟩

/-- The number of turns about equal points is the same. -/
theorem turns_congr {X : Circle → ℂ} (hX : Continuous X) {b b' : ℂ} (h : b = b')
    (hb : ∀ s, X s ≠ b) (hb' : ∀ s, X s ≠ b') : turns hX hb = turns hX hb' := by
  subst h
  rfl

/-- A closed curve to the right of a point makes no turn about it. -/
theorem turns_eq_zero_of_re_gt {X : Circle → ℂ} (hX : Continuous X) {b : ℂ} (hb : ∀ s, X s ≠ b)
    (h : ∀ s, b.re < (X s).re) : turns hX hb = 0 :=
  degree_direction_eq_zero_of_re_pos (g := fun s => X s - b) (hX.sub continuous_const) _
    fun s => by
      show 0 < (X s - b).re
      rw [Complex.sub_re]
      exact sub_pos.2 (h s)

/-- The degree of the direction of the negative of a loop is that of the loop. -/
theorem degree_direction_neg {g : Circle → ℂ} (hg : Continuous g) (h0 : ∀ u, g u ≠ 0)
    (h0' : ∀ u, -g u ≠ 0) :
    degree ⟨fun u => direction (-g u) (h0' u), continuous_direction hg.neg h0'⟩ =
      degree ⟨fun u => direction (g u) (h0 u), continuous_direction hg h0⟩ := by
  have h1 := degree_zpow_mul_zpow (ContinuousMap.const Circle (direction (-1) (by norm_num)))
    ⟨fun u => direction (g u) (h0 u), continuous_direction hg h0⟩ 1 1
  rw [degree_const, mul_zero, zero_add, one_mul] at h1
  rw [← h1]
  congr 1
  ext u
  simp only [ContinuousMap.coe_mk, ContinuousMap.const_apply, zpow_one]
  rw [← direction_mul]
  exact congrArg _ (direction_eq_direction (by ring) _ _)

/-- A closed curve to the left of a point makes no turn about it. -/
theorem turns_eq_zero_of_re_lt {X : Circle → ℂ} (hX : Continuous X) {b : ℂ} (hb : ∀ s, X s ≠ b)
    (h : ∀ s, (X s).re < b.re) : turns hX hb = 0 := by
  have h0 : ∀ s, b - X s ≠ 0 := fun s => sub_ne_zero.2 (hb s).symm
  have h1 := degree_direction_neg (g := fun s => b - X s) (continuous_const.sub hX) h0
    (fun s => neg_ne_zero.2 (h0 s))
  rw [degree_direction_eq_zero_of_re_pos (g := fun s => b - X s) (continuous_const.sub hX) h0
    fun s => by
      show 0 < (b - X s).re
      rw [Complex.sub_re]
      exact sub_pos.2 (h s)] at h1
  rw [← h1]
  unfold turns
  congr 1
  ext s
  simp only [ContinuousMap.coe_mk]
  exact congrArg _ (direction_eq_direction (by ring) _ _)

/-- The mirror image `-X` of a closed curve makes as many turns about `-b` as `X` about `b`. -/
theorem turns_neg {X : Circle → ℂ} (hX : Continuous X) {b : ℂ} (hb : ∀ s, X s ≠ b)
    (hb' : ∀ s, -X s ≠ -b) : turns (X := fun s => -X s) hX.neg hb' = turns hX hb := by
  have h0 : ∀ s, X s - b ≠ 0 := fun s => sub_ne_zero.2 (hb s)
  have h1 := degree_direction_neg (g := fun s => X s - b) (hX.sub continuous_const) h0
    (fun s => neg_ne_zero.2 (h0 s))
  unfold turns
  rw [← h1]
  congr 1
  ext s
  simp only [ContinuousMap.coe_mk]
  exact congrArg _ (direction_eq_direction (by ring) _ _)

/-- If `X s - b = s ^ k * (N s / D s)` on the circle, with `N` and `D` in the right half plane,
then the closed curve `X` makes `k` turns about `b`. -/
theorem turns_eq_of_eq_zpow_mul_div {X : Circle → ℂ} (hX : Continuous X) {b : ℂ}
    (hb : ∀ s, X s ≠ b) (k : ℤ) {N D : Circle → ℂ} (hN : Continuous N) (hD : Continuous D)
    (hNre : ∀ s, 0 < (N s).re) (hDre : ∀ s, 0 < (D s).re)
    (h : ∀ s : Circle, X s - b = (s : ℂ) ^ k * (N s / D s)) : turns hX hb = k := by
  have hN0 : ∀ s, N s ≠ 0 := fun s h0 => by
    have := hNre s
    rw [h0] at this
    simp at this
  have hD0 : ∀ s, D s ≠ 0 := fun s h0 => by
    have := hDre s
    rw [h0] at this
    simp at this
  set dN : C(Circle, Circle) := ⟨fun s => direction (N s) (hN0 s), continuous_direction hN hN0⟩
    with hdN
  set dD : C(Circle, Circle) := ⟨fun s => direction (D s) (hD0 s), continuous_direction hD hD0⟩
    with hdD
  have e1 := degree_zpow_mul_zpow dN dD 1 (-1)
  rw [hdN, hdD, degree_direction_eq_zero_of_re_pos hN hN0 hNre,
    degree_direction_eq_zero_of_re_pos hD hD0 hDre, mul_zero, mul_zero, add_zero] at e1
  have e2 := degree_zpow_mul_zpow (ContinuousMap.id Circle)
    ⟨fun z => dN z ^ (1 : ℤ) * dD z ^ (-1 : ℤ),
      ((continuous_zpow 1).comp dN.continuous).mul ((continuous_zpow (-1)).comp dD.continuous)⟩
    k 1
  rw [hdN, hdD, e1, degree_id, mul_one, mul_zero, add_zero] at e2
  rw [← e2]
  unfold turns
  congr 1
  ext s
  simp only [ContinuousMap.coe_mk, ContinuousMap.id_apply, zpow_one, zpow_neg]
  rw [Circle.coe_mul, Circle.coe_zpow, Circle.coe_mul, Circle.coe_inv, coe_direction,
    coe_direction, coe_direction, h s, norm_mul, norm_zpow, Circle.norm_coe, one_zpow, one_mul,
    norm_div]
  have hn : (‖N s‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hN0 s))
  have hd : (‖D s‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hD0 s))
  have hD0' := hD0 s
  push_cast
  field_simp

end Circle
