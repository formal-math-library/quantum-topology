/-
A map of the ball to the complex plane which vanishes only on the coupon and two of its legs.
-/
import Canon.Lemmas.CGP.PairLoop
import Canon.Lemmas.Published5.CouponBall.Support

/-!
# Maps of the ball without the coupon

Let `a` be the first and `b` another one of the marked points of a standard sphere.  The affine
function `CGP.pairMap a b` of the sphere, which vanishes at `a` and `b` only, is extended to a
function of the ball which vanishes only on the coupon and on its legs to `a` and `b`.

## Main definitions and results

* `Published5.CouponModel.radius p`: the distance of a point of space from the centre.
* `Published5.CouponModel.side a b`: the function of the ball.
* `Published5.CouponModel.side_one`: on the sphere it is the function of the two points.
* `Published5.CouponModel.mem_graphSet_of_side_eq_zero`: its zeros.
-/

open CGP CGP.DecoratedSurface BordismB Set

noncomputable section

namespace Published5.CouponModel

/-- The distance of a point of space from the centre of the ball. -/
def radius (p : ℝ × ℝ × ℝ) : ℝ :=
  √(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)

/-- The distance from the centre is continuous. -/
theorem continuous_radius : Continuous radius := by
  unfold radius
  fun_prop

/-- The squares of the coordinates of a point on a ray. -/
theorem sq_spherePoint (ρ : ℝ) (x : (ClosedOrientedManifold.sphere 2).carrier) :
    (spherePoint 0 ρ x).1 ^ 2 + (spherePoint 0 ρ x).2.1 ^ 2 + (spherePoint 0 ρ x).2.2 ^ 2 =
      ρ ^ 2 := by
  simp only [spherePoint, zero_add]
  linear_combination ρ ^ 2 * sphere_sq_sum x

/-- The distance from the centre of a point on a ray. -/
theorem radius_spherePoint {ρ : ℝ} (hρ : 0 ≤ ρ) (x : (ClosedOrientedManifold.sphere 2).carrier) :
    radius (spherePoint 0 ρ x) = ρ := by
  rw [radius, sq_spherePoint, Real.sqrt_sq hρ]

/-- The points of the rays at positive distances from the centre are different. -/
theorem spherePoint_inj {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 ≤ ρ')
    {x x' : (ClosedOrientedManifold.sphere 2).carrier} :
    spherePoint 0 ρ x = spherePoint 0 ρ' x' ↔ ρ = ρ' ∧ x = x' := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  obtain rfl : ρ = ρ' := by rw [← radius_spherePoint hρ.le x, h, radius_spherePoint hρ']
  refine ⟨rfl, Subtype.ext ?_⟩
  simp only [spherePoint, zero_add, Prod.mk.injEq] at h
  ext i
  fin_cases i
  · exact mul_left_cancel₀ hρ.ne' h.1
  · exact mul_left_cancel₀ hρ.ne' h.2.1
  · exact mul_left_cancel₀ hρ.ne' h.2.2

/-- Outside the coupon a point on a ray is on the graph when the ray is that of a leg. -/
theorem spherePoint_mem_graphSet_iff {n : ℕ} {ρ : ℝ} (hρ : ρ ∈ Ioc (1 / 2) 1)
    (x : (ClosedOrientedManifold.sphere 2).carrier) :
    spherePoint 0 ρ x ∈ graphSet n ↔ ∃ k : Fin n, x = IsStandardSphere.point n k := by
  have hρ0 : 0 < ρ := by linarith [hρ.1]
  constructor
  · rintro (⟨ρ', hρ', y, -, h⟩ | ⟨k, ρ', hρ', h⟩)
    · obtain rfl := ((spherePoint_inj hρ0 (by linarith [hρ'.1])).1 h).1
      exact absurd hρ.1 (not_lt.2 hρ'.2)
    · exact ⟨k, ((spherePoint_inj hρ0 (by linarith [hρ'.1])).1 h).2⟩
  · rintro ⟨k, rfl⟩
    exact Or.inr ⟨k, ρ, ⟨hρ.1.le, hρ.2⟩, rfl⟩

/-- The coordinates of a point of space, as a vector. -/
theorem continuous_toVector : Continuous
    fun p : ℝ × ℝ × ℝ => (!₂[p.1, p.2.1, p.2.2] : EuclideanSpace ℝ (Fin 3)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd.fst
  · exact continuous_snd.snd

/-- The point of the sphere in the direction of a point of space other than the centre. -/
def pointOf {p : ℝ × ℝ × ℝ} (h : radius p ≠ 0) : (ClosedOrientedManifold.sphere 2).carrier :=
  ⟨(radius p)⁻¹ • !₂[p.1, p.2.1, p.2.2], by
    have hs : radius p ^ 2 = p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 := Real.sq_sqrt (by positivity)
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
    simp only [PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp
    exact hs.symm⟩

/-- A point of space other than the centre lies on the ray in its direction. -/
theorem spherePoint_pointOf {p : ℝ × ℝ × ℝ} (h : radius p ≠ 0) :
    spherePoint 0 (radius p) (pointOf h) = p := by
  simp only [spherePoint, pointOf, PiLp.smul_apply, smul_eq_mul, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_add,
    mul_inv_cancel_left₀ h]

/-- Every point of space lies on a ray. -/
theorem exists_eq_spherePoint (p : ℝ × ℝ × ℝ) :
    ∃ x : (ClosedOrientedManifold.sphere 2).carrier, p = spherePoint 0 (radius p) x := by
  by_cases h0 : radius p = 0
  · refine ⟨bottomPole, ?_⟩
    have h : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 0 :=
      (Real.sqrt_eq_zero (by positivity)).1 h0
    have h1 : p.1 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2.1, sq_nonneg p.2.2]
    have h2 : p.2.1 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2.1, sq_nonneg p.2.2]
    have h3 : p.2.2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2.1, sq_nonneg p.2.2]
    rw [h0]
    simp only [spherePoint, zero_mul, add_zero]
    exact Prod.ext h1 (Prod.ext h2 h3)
  · exact ⟨_, (spherePoint_pointOf h0).symm⟩

/-- The function of the ball given by two points `a`, `b` of the great circle `y = 0`.  Its real
part is the coordinate `y`; its imaginary part is the distance from the plane through `a`, `b` and
the centre line, cut off at the distance `1 / 2` from the centre. -/
def side (a b : EuclideanSpace ℝ (Fin 3)) (p : ℝ × ℝ × ℝ) : ℂ :=
  ⟨p.2.1, min ((pairLin a b !₂[p.1, p.2.1, p.2.2]).im + radius p * (pairMap a b 0).im)
    (4 * radius p - 2)⟩

/-- The function of the ball is continuous. -/
theorem continuous_side (a b : EuclideanSpace ℝ (Fin 3)) : Continuous (side a b) := by
  have h1 := continuous_toVector
  have h2 := continuous_radius
  have h3 : Continuous fun p : ℝ × ℝ × ℝ =>
      min ((pairLin a b !₂[p.1, p.2.1, p.2.2]).im + radius p * (pairMap a b 0).im)
        (4 * radius p - 2) :=
    ((Complex.continuous_im.comp ((pairLin a b).continuous.comp h1)).add
      (h2.mul continuous_const)).min ((continuous_const.mul h2).sub continuous_const)
  exact Complex.equivRealProdCLM.symm.continuous.comp (continuous_snd.fst.prodMk h3)

/-- The function of the ball at a point on a ray. -/
theorem side_spherePoint (a b : EuclideanSpace ℝ (Fin 3)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (x : (ClosedOrientedManifold.sphere 2).carrier) :
    side a b (spherePoint 0 ρ x) = ⟨ρ * x.1 1, min (ρ * (pairMap a b x.1).im) (4 * ρ - 2)⟩ := by
  have h : (!₂[(spherePoint 0 ρ x).1, (spherePoint 0 ρ x).2.1, (spherePoint 0 ρ x).2.2] :
      EuclideanSpace ℝ (Fin 3)) = ρ • x.1 := by
    ext i
    fin_cases i <;> simp [spherePoint]
  rw [side, radius_spherePoint hρ, h, map_smul, pairMap_eq_pairLin_add a b x.1]
  refine Complex.ext rfl ?_
  simp only [Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul]
  rw [mul_add]

variable {a b : (ClosedOrientedManifold.sphere 2).carrier}

/-- The distance of a point of the sphere from the line through two of its points is at most
`2`. -/
theorem im_pairMap_le (ha : a.1 1 = 0) (hb : b.1 1 = 0) (hab : a ≠ b)
    (x : (ClosedOrientedManifold.sphere 2).carrier) : (pairMap a.1 b.1 x.1).im ≤ 2 := by
  have hn : 0 < ‖b.1 - a.1‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hab (Subtype.ext h).symm)
  have h2 : ‖b.1 - a.1‖ ^ 2 = (b.1 0 - a.1 0) ^ 2 + (b.1 2 - a.1 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [ha, hb]
  have hA := sphere_sq_sum a
  have hX := sphere_sq_sum x
  rw [ha] at hA
  simp only [pairMap]
  rw [div_le_iff₀ hn]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, h2]
  nlinarith [sq_nonneg ((b.1 0 - a.1 0) * (x.1 0 - a.1 0) + (b.1 2 - a.1 2) * (x.1 2 - a.1 2)),
    sq_nonneg (x.1 0 + a.1 0), sq_nonneg (x.1 2 + a.1 2), sq_nonneg (x.1 1),
    mul_nonneg (add_nonneg (sq_nonneg (b.1 0 - a.1 0)) (sq_nonneg (b.1 2 - a.1 2)))
      (add_nonneg (add_nonneg (sq_nonneg (x.1 0 + a.1 0)) (sq_nonneg (x.1 2 + a.1 2)))
        (mul_nonneg zero_le_two (sq_nonneg (x.1 1))))]

/-- On the sphere the function of the ball is the function of the two points. -/
theorem side_one (ha : a.1 1 = 0) (hb : b.1 1 = 0) (hab : a ≠ b)
    (x : (ClosedOrientedManifold.sphere 2).carrier) :
    side a.1 b.1 (spherePoint 0 1 x) = pairMap a.1 b.1 x.1 := by
  rw [side_spherePoint _ _ zero_le_one]
  refine Complex.ext (one_mul _) ?_
  simp only [one_mul]
  exact min_eq_left ((im_pairMap_le ha hb hab x).trans (by norm_num))

/-- The distance of a point of the great circle `y = 0` from the line through two of its points, in
stereographic coordinates. -/
theorem im_pairMap_stereoVector {α β : ℝ} (h : α ≠ β) (t : ℝ) :
    (pairMap (stereoVector α 0) (stereoVector β 0) (stereoVector t 0)).im *
        ‖stereoVector β 0 - stereoVector α 0‖ =
      4 * (β - α) * ((t - α) * (β - t)) / ((1 + α ^ 2) * (1 + β ^ 2) * (1 + t ^ 2)) := by
  have hn : ‖stereoVector β 0 - stereoVector α 0‖ ≠ 0 := fun h0 =>
    h (stereoVector_inj.1 (sub_eq_zero.1 (norm_eq_zero.1 h0))).1.symm
  simp only [pairMap]
  rw [div_mul_cancel₀ _ hn]
  simp only [stereoVector_apply_zero, stereoVector_apply_two]
  field_simp
  ring

/-- The distance of the point `(0, 0, -1)` from the line through two points of the great circle
`y = 0`, in stereographic coordinates. -/
theorem im_pairMap_bottomPole {α β : ℝ} (h : α ≠ β) :
    (pairMap (stereoVector α 0) (stereoVector β 0) bottomPole.1).im *
        ‖stereoVector β 0 - stereoVector α 0‖ =
      -(4 * (β - α) / ((1 + α ^ 2) * (1 + β ^ 2))) := by
  have hn : ‖stereoVector β 0 - stereoVector α 0‖ ≠ 0 := fun h0 =>
    h (stereoVector_inj.1 (sub_eq_zero.1 (norm_eq_zero.1 h0))).1.symm
  have h0 : bottomPole.1 0 = 0 := by simp [bottomPole]
  have h2 : bottomPole.1 2 = -1 := by simp [bottomPole]
  simp only [pairMap]
  rw [div_mul_cancel₀ _ hn, h0, h2]
  simp only [stereoVector_apply_zero, stereoVector_apply_two]
  field_simp
  ring

variable {n : ℕ}

/-- The points of the great circle `y = 0` on the same side of the line through two marked points as
the points between them lie over the coupon. -/
theorem mem_arc_of_im_pairMap_nonneg {k : Fin n} (hk : (k : ℕ) ≠ 0)
    {x : (ClosedOrientedManifold.sphere 2).carrier} (hx : x.1 1 = 0)
    (h : 0 ≤ (pairMap (IsStandardSphere.point n 0).1 (IsStandardSphere.point n k).1 x.1).im) :
    x ∈ arc n := by
  have hs := IsStandardSphere.scale_pos n
  have hk0 : (0 : ℝ) < (k : ℕ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
  have hkn : ((k : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast k.2
  have hpt : ∀ j : ℕ, (IsStandardSphere.point n j).1 =
      stereoVector (IsStandardSphere.scale n * j - 1) 0 := fun j => by
    rw [← direction_place]
    change stereoVector (coordA n _) (coordB n _) = _
    rw [coordA_place, coordB]
    simp
  have hlt : IsStandardSphere.scale n * (0 : ℕ) - 1 < IsStandardSphere.scale n * (k : ℕ) - 1 := by
    rw [Nat.cast_zero, mul_zero]
    linarith [mul_pos hs hk0]
  have hn : 0 ≤ ‖stereoVector (IsStandardSphere.scale n * (k : ℕ) - 1) 0 -
      stereoVector (IsStandardSphere.scale n * (0 : ℕ) - 1) 0‖ := norm_nonneg _
  rw [hpt, hpt] at h
  have hb : x.1 ≠ EuclideanSpace.single 2 (-1 : ℝ) := fun hb => by
    have h1 := mul_nonneg h hn
    rw [hb] at h1
    have h2 := im_pairMap_bottomPole hlt.ne
    rw [show bottomPole.1 = EuclideanSpace.single 2 (-1 : ℝ) from rfl] at h2
    rw [h2] at h1
    have h3 : 0 < 4 * (IsStandardSphere.scale n * (k : ℕ) - 1 -
        (IsStandardSphere.scale n * (0 : ℕ) - 1)) /
          ((1 + (IsStandardSphere.scale n * (0 : ℕ) - 1) ^ 2) *
            (1 + (IsStandardSphere.scale n * (k : ℕ) - 1) ^ 2)) :=
      div_pos (mul_pos (by norm_num) (sub_pos.2 hlt)) (by positivity)
    linarith
  obtain ⟨t, c, htc⟩ := exists_stereoVector_eq (mem_sphere_zero_iff_norm.1 x.2) hb
  have hc : c = 0 := by
    rw [← htc, stereoVector_apply_one] at hx
    have : (1 : ℝ) + (t ^ 2 + c ^ 2) ≠ 0 := by positivity
    simpa [this] using hx
  subst hc
  have h1 := mul_nonneg h hn
  rw [← htc, im_pairMap_stereoVector hlt.ne] at h1
  set α := IsStandardSphere.scale n * (0 : ℕ) - 1 with hα
  set β := IsStandardSphere.scale n * (k : ℕ) - 1 with hβ
  have h2 : 0 ≤ (t - α) * (β - t) := by
    by_contra h2
    refine absurd h1 (not_le.2 (div_neg_of_neg_of_pos ?_ (by positivity)))
    exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) (sub_pos.2 hlt)) (not_le.1 h2)
  have h3 : α ≤ t := by nlinarith
  have h4 : t ≤ β := by nlinarith
  have hα' : α = -1 := by rw [hα, Nat.cast_zero]; ring
  refine ⟨((t + 1) / IsStandardSphere.scale n + 2) / (n + 3), ⟨?_, ?_⟩, Subtype.ext ?_⟩
  · refine div_le_div_of_nonneg_right ?_ (by positivity)
    linarith [div_nonneg (by linarith : 0 ≤ t + 1) hs.le]
  · refine div_le_div_of_nonneg_right ?_ (by positivity)
    have : (t + 1) / IsStandardSphere.scale n ≤ k := (div_le_iff₀ hs).2 (by linarith)
    linarith
  · change stereoVector (coordA n _) (coordB n _) = _
    rw [← htc, coordA, coordB]
    congr 1
    · field_simp
      ring
    · ring

/-- The function of the ball given by the first and another marked point vanishes only on the coupon
and on its legs. -/
theorem mem_graphSet_of_side_eq_zero {k : Fin n} (hk : (k : ℕ) ≠ 0) {p : ℝ × ℝ × ℝ}
    (hp : radius p ≤ 1)
    (h : side (IsStandardSphere.point n 0).1 (IsStandardSphere.point n k).1 p = 0) :
    p ∈ graphSet n := by
  obtain ⟨x, hx⟩ := exists_eq_spherePoint p
  have hr : 0 ≤ radius p := Real.sqrt_nonneg _
  rw [hx, side_spherePoint _ _ hr] at h
  have h1 : radius p * x.1 1 = 0 := congrArg Complex.re h
  have h2 : min (radius p * (pairMap (IsStandardSphere.point n 0).1
      (IsStandardSphere.point n k).1 x.1).im) (4 * radius p - 2) = 0 := congrArg Complex.im h
  have h3 : 1 / 2 ≤ radius p := by linarith [h2.symm.trans_le (min_le_right _ _)]
  have hr0 : 0 < radius p := by linarith
  have h4 := (mul_eq_zero.1 h1).resolve_left hr0.ne'
  have h5 := (mul_nonneg_iff_of_pos_left hr0).1 (h2.symm.trans_le (min_le_left _ _))
  rcases min_eq_iff.1 h2 with ⟨h6, -⟩ | ⟨h6, -⟩
  · have h7 := (mul_eq_zero.1 h6).resolve_left hr0.ne'
    have h0 : IsStandardSphere.point n 0 ≠ IsStandardSphere.point n k := fun e =>
      hk (IsStandardSphere.point_injective n e).symm
    rcases (pairMap_eq_zero_iff (IsStandardSphere.point_apply_one n 0)
      (IsStandardSphere.point_apply_one n k) h0 x).1 (Complex.ext h4 h7) with rfl | rfl
    · exact Or.inr ⟨⟨0, k.pos⟩, _, ⟨h3, hp⟩, hx⟩
    · exact Or.inr ⟨k, _, ⟨h3, hp⟩, hx⟩
  · exact Or.inl ⟨_, ⟨by linarith, by linarith⟩, x, mem_arc_of_im_pairMap_nonneg hk h4 h5, hx⟩

end Published5.CouponModel
