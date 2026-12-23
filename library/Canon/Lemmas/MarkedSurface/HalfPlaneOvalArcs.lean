/-
Half ovals in the closed half-plane between two points of the boundary line, and crossing arcs.
-/
import Canon.Lemmas.MarkedSurface.HalfPlaneArcFamily
import Canon.Lemmas.Skein.Punctured.Planar

/-!
# Half ovals in the closed half-plane

Model arcs of the closed half-plane `{(x₀, x₁) | 0 ≤ x₀}` which join two points of the boundary
line `x₀ = 0`, for tests about arcs in surfaces with marked points on the boundary.

## Main definitions and results

* `Manifold.HalfPlane.linePoint y`: the point `(0, y)` of the boundary line.
* `Manifold.HalfPlane.ovalPath a m r`, `Manifold.HalfPlane.ovalArc a m r ha`: the half oval
  `t ↦ (a sin (π t), m - r cos (π t))` from `(0, m - r)` to `(0, m + r)`; for `a = r` it is a
  half circle. For `0 < a` and `0 < r` it is a smooth injective immersion of `[0, 1]` which
  meets the boundary line only at its two ends.
* `Manifold.HalfPlane.ovalFamily a b m r`: the family of the half ovals of widths `a + b s`,
  `s ∈ [0, 1]`, a smooth map of the square.
* `Manifold.HalfPlane.ovalArc_eq_ovalArc_width`: half ovals with the same ends and different
  widths meet only at their ends; `Manifold.HalfPlane.ovalArc_eq_ovalArc_circle`: half circles
  with the same first end and different radii meet only at this end.
* `Manifold.HalfPlane.lowArc`, `Manifold.HalfPlane.highArc`, `Manifold.HalfPlane.wideArc`: the
  half circles between the points of heights `-3` and `1 / 3`, `-1 / 2` and `2`, `-3` and `2`
  of the boundary line; `Manifold.HalfPlane.linkedPoints`: the set of these four points.
* `Manifold.HalfPlane.spokeArc b`: the arc `t ↦ (2 t, b t (1 - t))` from `(0, 0)` to the interior
  point `Manifold.HalfPlane.spokeTip`, which is `(2, 0)`; `Manifold.HalfPlane.spokeFamily`: the
  family of these arcs for `b ∈ [0, 1]`; two of them meet only at their ends.
* `Manifold.HalfPlane.discPoint`: a continuous injective map of the closed half-plane into the
  closed unit disc, which sends the points of heights `-1 / 2`, `-3`, `2`, `1 / 3` of the
  boundary line to `-1`, `-i`, `1`, `i`.
* `Manifold.HalfPlane.exists_eq_of_linked`: a path of the closed half-plane from height
  `-1 / 2` to height `2` of the boundary line meets every path from height `-3` to height
  `1 / 3`.
* `Skein.PointedSurface.apply_eq_of_forall_mem_marked`: a point which moves
  continuously inside the set of marked points does not move.
-/

open Set
open scoped Manifold ContDiff Real

namespace Manifold.HalfPlane

/-- The point `(0, y)` of the boundary line of the closed half-plane. -/
noncomputable def linePoint (y : ℝ) : EuclideanHalfSpace 2 :=
  ⟨y • EuclideanSpace.single 1 1, by simp⟩

/-- The first coordinate of a point of the boundary line. -/
theorem val_linePoint_zero (y : ℝ) : (linePoint y).val 0 = 0 := by simp [linePoint]

/-- The second coordinate of the point `(0, y)`. -/
theorem val_linePoint_one (y : ℝ) : (linePoint y).val 1 = y := by simp [linePoint]

/-- The points `(0, y)` are on the boundary of the closed half-plane. -/
theorem linePoint_mem_boundary (y : ℝ) :
    linePoint y ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) :=
  (mem_boundary_euclideanHalfSpace_iff _).2 (val_linePoint_zero y)

/-- Different heights give different points of the boundary line. -/
theorem linePoint_injective : Function.Injective linePoint := fun y y' h => by
  have h1 := congrArg (fun p : EuclideanHalfSpace 2 => p.val 1) h
  simpa [val_linePoint_one] using h1

/-- A point of the closed half-plane is determined by its two coordinates. -/
theorem eq_of_val_eq {p q : EuclideanHalfSpace 2} (h0 : p.val 0 = q.val 0)
    (h1 : p.val 1 = q.val 1) : p = q := by
  refine Subtype.ext ?_
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- A point of the boundary of the closed half-plane is the point `(0, y)` for its height `y`. -/
theorem eq_linePoint_of_mem_boundary {p : EuclideanHalfSpace 2}
    (hp : p ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) : p = linePoint (p.val 1) :=
  eq_of_val_eq (((mem_boundary_euclideanHalfSpace_iff _).1 hp).trans (val_linePoint_zero _).symm)
    (val_linePoint_one _).symm

/-- The path `t ↦ (a sin (π t), m - r cos (π t))` along the right half of the oval with centre
`(0, m)`, half width `a` and half height `r`. -/
noncomputable def ovalPath (a m r t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (a * Real.sin (π * t)) • EuclideanSpace.single 0 1 +
    (m - r * Real.cos (π * t)) • EuclideanSpace.single 1 1

/-- The first coordinate of the half oval path. -/
theorem ovalPath_apply_zero (a m r t : ℝ) : ovalPath a m r t 0 = a * Real.sin (π * t) := by
  simp [ovalPath]

/-- The second coordinate of the half oval path. -/
theorem ovalPath_apply_one (a m r t : ℝ) : ovalPath a m r t 1 = m - r * Real.cos (π * t) := by
  simp [ovalPath]

/-- For parameters between `0` and `1` the sine of `π t` is not negative. -/
theorem sin_pi_mul_nonneg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ Real.sin (π * t) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ht.1)
    (by nlinarith [Real.pi_pos, ht.2])

/-- For parameters strictly between `0` and `1` the sine of `π t` is positive. -/
theorem sin_pi_mul_pos {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : 0 < Real.sin (π * t) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])

/-- On `[0, 1]` the cosine of `π t` determines `t`. -/
theorem eq_of_cos_pi_mul_eq {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (h : Real.cos (π * t) = Real.cos (π * t')) : t = t' := by
  have hpi := Real.pi_pos
  exact mul_left_cancel₀ hpi.ne' (Real.injOn_cos ⟨mul_nonneg hpi.le ht.1, by nlinarith [ht.2]⟩
    ⟨mul_nonneg hpi.le ht'.1, by nlinarith [ht'.2]⟩ h)

/-- For a width which is not negative and parameters between `0` and `1` the half oval path
stays in the closed half-plane. -/
theorem ovalPath_apply_zero_nonneg {a : ℝ} (ha : 0 ≤ a) (m r : ℝ) :
    ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ ovalPath a m r t 0 := fun t ht => by
  rw [ovalPath_apply_zero]
  exact mul_nonneg ha (sin_pi_mul_nonneg ht)

/-- The half oval paths depend smoothly on the pair of a parameter `s`, on which the half width
depends smoothly, and the parameter `t` of the path. -/
theorem contDiff_ovalPath_comp {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (m r : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => ovalPath (f q.1) m r q.2 :=
  (((hf.comp contDiff_fst).mul
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd))).smul contDiff_const).add
    ((contDiff_const.sub (contDiff_const.mul
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd)))).smul contDiff_const)

/-- The half oval path is smooth. -/
theorem contDiff_ovalPath (a m r : ℝ) : ContDiff ℝ ∞ (ovalPath a m r) :=
  ((contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).smul
    contDiff_const).add ((contDiff_const.sub (contDiff_const.mul
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))).smul contDiff_const)

/-- The velocity of the half oval path. -/
theorem hasDerivAt_ovalPath (a m r t : ℝ) :
    HasDerivAt (ovalPath a m r)
      ((a * (Real.cos (π * t) * π)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (-(r * (-Real.sin (π * t) * π))) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) t := by
  have h1 : HasDerivAt (fun s : ℝ => π * s) π t := by
    simpa using (hasDerivAt_id t).const_mul π
  exact ((((Real.hasDerivAt_sin _).comp t h1).const_mul a).smul_const _).add
    (((((Real.hasDerivAt_cos _).comp t h1).const_mul r).const_sub m).smul_const _)

/-- The velocity of a half oval path of width and height different from zero is never zero. -/
theorem deriv_ovalPath_ne_zero {a r : ℝ} (ha : a ≠ 0) (hr : r ≠ 0) (m t : ℝ) :
    deriv (ovalPath a m r) t ≠ 0 := fun h => by
  rw [(hasDerivAt_ovalPath a m r t).deriv] at h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  simp [Real.pi_ne_zero, ha, hr] at h0 h1
  have h2 := Real.cos_sq_add_sin_sq (π * t)
  rw [h0, h1] at h2
  norm_num at h2

/-- The half oval with centre `(0, m)`, half width `a` and half height `r` in the closed
half-plane, from `(0, m - r)` through `(a, m)` to `(0, m + r)`. -/
noncomputable def ovalArc (a m r : ℝ) (ha : 0 ≤ a) : Icc (0 : ℝ) 1 → EuclideanHalfSpace 2 :=
  arc (ovalPath a m r) (ovalPath_apply_zero_nonneg ha m r)

/-- The first coordinate of a point of the half oval. -/
theorem val_ovalArc_zero (a m r : ℝ) (ha : 0 ≤ a) (t : Icc (0 : ℝ) 1) :
    (ovalArc a m r ha t).val 0 = a * Real.sin (π * t) :=
  ovalPath_apply_zero a m r t

/-- The second coordinate of a point of the half oval. -/
theorem val_ovalArc_one (a m r : ℝ) (ha : 0 ≤ a) (t : Icc (0 : ℝ) 1) :
    (ovalArc a m r ha t).val 1 = m - r * Real.cos (π * t) :=
  ovalPath_apply_one a m r t

/-- The half oval starts at `(0, m - r)`. -/
theorem ovalArc_zero (a m r : ℝ) (ha : 0 ≤ a) : ovalArc a m r ha 0 = linePoint (m - r) :=
  eq_of_val_eq (by rw [val_ovalArc_zero, val_linePoint_zero]; simp)
    (by rw [val_ovalArc_one, val_linePoint_one]; simp)

/-- The half oval ends at `(0, m + r)`. -/
theorem ovalArc_one (a m r : ℝ) (ha : 0 ≤ a) : ovalArc a m r ha 1 = linePoint (m + r) :=
  eq_of_val_eq (by rw [val_ovalArc_zero, val_linePoint_zero]; simp)
    (by rw [val_ovalArc_one, val_linePoint_one]; simp)

/-- The half oval is a smooth map of the interval into the half-plane. -/
theorem contMDiff_ovalArc (a m r : ℝ) (ha : 0 ≤ a) :
    ContMDiff (𝓡∂ 1) (𝓡∂ 2) ∞ (ovalArc a m r ha) :=
  contMDiff_arc _ (contDiff_ovalPath a m r)

/-- The differential of a half oval of positive width and height is injective at every point,
end points included. -/
theorem injective_mfderiv_ovalArc {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (m : ℝ)
    (t : Icc (0 : ℝ) 1) :
    Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ 2) (ovalArc a m r ha.le) t) :=
  injective_mfderiv_arc _ (contDiff_ovalPath a m r) t (deriv_ovalPath_ne_zero ha.ne' hr.ne' m t)

/-- A half oval of positive height is injective: its second coordinate increases. -/
theorem injective_ovalArc {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (m : ℝ) :
    Function.Injective (ovalArc a m r ha) := fun t t' h => by
  have h1 := congrArg (fun p : EuclideanHalfSpace 2 => p.val 1) h
  simp only [val_ovalArc_one] at h1
  exact Subtype.ext (eq_of_cos_pi_mul_eq t.2 t'.2 (mul_left_cancel₀ hr.ne' (by linarith)))

/-- The points of a half oval of positive width other than its two ends are not on the boundary
line. -/
theorem ovalArc_notMem_boundary {a : ℝ} (ha : 0 < a) (m r : ℝ) (t : Icc (0 : ℝ) 1)
    (h0 : (0 : ℝ) < t) (h1 : (t : ℝ) < 1) :
    ovalArc a m r ha.le t ∉ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
  rw [mem_boundary_euclideanHalfSpace_iff, val_ovalArc_zero]
  exact (mul_pos ha (sin_pi_mul_pos h0 h1)).ne'

/-- The widths `a + b s`, for `s` between `0` and `1`, are not negative when the first one `a`
and the last one `a + b` are not. -/
theorem width_nonneg {a b : ℝ} (h0 : 0 ≤ a) (h1 : 0 ≤ a + b) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 ≤ a + b * s := by
  nlinarith [hs.1, hs.2]

/-- The family of the half ovals with centre `(0, m)` and half height `r` whose half widths
`a + b s` change from `a` to `a + b`. -/
noncomputable def ovalFamily (a b m r : ℝ) (h0 : 0 ≤ a) (h1 : 0 ≤ a + b)
    (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) : EuclideanHalfSpace 2 :=
  ovalArc (a + b * p.1) m r (width_nonneg h0 h1 p.1.2) p.2

/-- The family of half ovals is a smooth map of the square into the half-plane. -/
theorem contMDiff_ovalFamily (a b m r : ℝ) (h0 : 0 ≤ a) (h1 : 0 ≤ a + b) :
    ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ (ovalFamily a b m r h0 h1) :=
  contMDiff_arcFamily (Γ := fun s => ovalPath (a + b * s) m r)
    (fun _ hs => ovalPath_apply_zero_nonneg (width_nonneg h0 h1 hs) m r)
    (contDiff_ovalPath_comp (contDiff_const.add (contDiff_const.mul contDiff_id)) m r)

/-- Half ovals with equal widths are equal. -/
theorem ovalArc_congr {a a' : ℝ} (h : a = a') (m r : ℝ) (ha : 0 ≤ a) (ha' : 0 ≤ a') :
    ovalArc a m r ha = ovalArc a' m r ha' := by
  subst h
  rfl

/-- The family of half ovals starts at the half oval of width `a`. -/
theorem ovalFamily_zero (a b m r : ℝ) (h0 : 0 ≤ a) (h1 : 0 ≤ a + b) (t : Icc (0 : ℝ) 1) :
    ovalFamily a b m r h0 h1 (0, t) = ovalArc a m r h0 t :=
  congrFun (ovalArc_congr (by simp) m r _ h0) t

/-- The family of half ovals ends at the half oval of width `a + b`. -/
theorem ovalFamily_one (a b m r : ℝ) (h0 : 0 ≤ a) (h1 : 0 ≤ a + b) (t : Icc (0 : ℝ) 1) :
    ovalFamily a b m r h0 h1 (1, t) = ovalArc (a + b) m r h1 t :=
  congrFun (ovalArc_congr (by simp) m r _ h1) t

/-- **Same ends, different widths.** Two half ovals with the same centre and the same height,
of different widths, meet only at their two ends. -/
theorem ovalArc_eq_ovalArc_width {a a' m r : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a') (hne : a ≠ a')
    (hr : 0 < r) {t t' : Icc (0 : ℝ) 1} (h : ovalArc a m r ha t = ovalArc a' m r ha' t') :
    t = t' ∧ ((t : ℝ) = 0 ∨ (t : ℝ) = 1) := by
  have h0 := congrArg (fun p : EuclideanHalfSpace 2 => p.val 0) h
  have h1 := congrArg (fun p : EuclideanHalfSpace 2 => p.val 1) h
  simp only [val_ovalArc_zero, val_ovalArc_one] at h0 h1
  have htt : (t : ℝ) = t' :=
    eq_of_cos_pi_mul_eq t.2 t'.2 (mul_left_cancel₀ hr.ne' (by linarith))
  refine ⟨Subtype.ext htt, ?_⟩
  rw [← htt] at h0
  have hsin : Real.sin (π * t) = 0 := by
    have h2 : (a - a') * Real.sin (π * t) = 0 := by linarith
    exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hne)
  by_contra hcon
  rw [not_or] at hcon
  exact (sin_pi_mul_pos (lt_of_le_of_ne t.2.1 (Ne.symm hcon.1))
    (lt_of_le_of_ne t.2.2 hcon.2)).ne' hsin

/-- **Half circles from one point.** Two half circles of different radii which start at the same
point `(0, u)` of the boundary line meet only there. -/
theorem ovalArc_eq_ovalArc_circle {u r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (hne : r ≠ r')
    {t t' : Icc (0 : ℝ) 1}
    (h : ovalArc r (u + r) r hr.le t = ovalArc r' (u + r') r' hr'.le t') :
    (t : ℝ) = 0 ∧ (t' : ℝ) = 0 := by
  have h0 := congrArg (fun p : EuclideanHalfSpace 2 => p.val 0) h
  have h1 := congrArg (fun p : EuclideanHalfSpace 2 => p.val 1) h
  simp only [val_ovalArc_zero, val_ovalArc_one] at h0 h1
  have e := Real.sin_sq_add_cos_sq (π * t)
  have e' := Real.sin_sq_add_cos_sq (π * t')
  -- the common height above `u`
  set w : ℝ := r * (1 - Real.cos (π * t)) with hw
  have hw' : w = r' * (1 - Real.cos (π * t')) := by rw [hw]; linarith
  have k : (r * Real.sin (π * t)) ^ 2 = w * (2 * r - w) := by
    rw [hw]
    linear_combination r ^ 2 * e
  have k' : (r' * Real.sin (π * t')) ^ 2 = w * (2 * r' - w) := by
    rw [hw']
    linear_combination r' ^ 2 * e'
  have hw0 : w = 0 := by
    have h2 : w * (2 * (r - r')) = 0 := by
      have h3 : w * (2 * r - w) = w * (2 * r' - w) := by rw [← k, ← k', h0]
      linarith
    exact (mul_eq_zero.1 h2).resolve_right
      (mul_ne_zero two_ne_zero (sub_ne_zero.2 hne))
  have hc : Real.cos (π * t) = 1 := by
    have h2 : r * (1 - Real.cos (π * t)) = 0 := hw ▸ hw0
    have h3 := (mul_eq_zero.1 h2).resolve_left hr.ne'
    linarith
  have hc' : Real.cos (π * t') = 1 := by
    have h2 : r' * (1 - Real.cos (π * t')) = 0 := hw' ▸ hw0
    have h3 := (mul_eq_zero.1 h2).resolve_left hr'.ne'
    linarith
  have z : Real.cos (π * (0 : ℝ)) = 1 := by simp
  exact ⟨eq_of_cos_pi_mul_eq t.2 ⟨le_rfl, zero_le_one⟩ (hc.trans z.symm),
    eq_of_cos_pi_mul_eq t'.2 ⟨le_rfl, zero_le_one⟩ (hc'.trans z.symm)⟩

/-- The half circle from the point of height `-3` to the point of height `1 / 3` of the boundary
line. -/
noncomputable def lowArc : Icc (0 : ℝ) 1 → EuclideanHalfSpace 2 :=
  ovalArc (5 / 3) (-3 + 5 / 3) (5 / 3) (by norm_num)

/-- The half circle from the point of height `-1 / 2` to the point of height `2` of the boundary
line. -/
noncomputable def highArc : Icc (0 : ℝ) 1 → EuclideanHalfSpace 2 :=
  ovalArc (5 / 4) (3 / 4) (5 / 4) (by norm_num)

/-- The half circle from the point of height `-3` to the point of height `2` of the boundary
line. -/
noncomputable def wideArc : Icc (0 : ℝ) 1 → EuclideanHalfSpace 2 :=
  ovalArc (5 / 2) (-3 + 5 / 2) (5 / 2) (by norm_num)

/-- The four points of heights `-3`, `-1 / 2`, `1 / 3` and `2` of the boundary line. -/
noncomputable def linkedPoints : Set (EuclideanHalfSpace 2) :=
  {linePoint (-3), linePoint (-1 / 2), linePoint (1 / 3), linePoint 2}

/-- The set `Manifold.HalfPlane.linkedPoints` is finite. -/
theorem linkedPoints_finite : linkedPoints.Finite := by
  simp [linkedPoints]

/-- The path `t ↦ (2 t, b t (1 - t))` from `(0, 0)` to `(2, 0)`; for `b = 0` it is straight. -/
noncomputable def spokePath (b t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (2 * t) • EuclideanSpace.single 0 1 + (b * (t * (1 - t))) • EuclideanSpace.single 1 1

/-- The first coordinate of the path to `(2, 0)`. -/
theorem spokePath_apply_zero (b t : ℝ) : spokePath b t 0 = 2 * t := by
  simp [spokePath]

/-- The second coordinate of the path to `(2, 0)`. -/
theorem spokePath_apply_one (b t : ℝ) : spokePath b t 1 = b * (t * (1 - t)) := by
  simp [spokePath]

/-- The paths to `(2, 0)` depend smoothly on the pair of the two parameters. -/
theorem contDiff_spokePath_prod : ContDiff ℝ ∞ fun q : ℝ × ℝ => spokePath q.1 q.2 :=
  ((contDiff_const.mul contDiff_snd).smul contDiff_const).add
    ((contDiff_fst.mul (contDiff_snd.mul (contDiff_const.sub contDiff_snd))).smul contDiff_const)

/-- Every path to `(2, 0)` is smooth. -/
theorem contDiff_spokePath (b : ℝ) : ContDiff ℝ ∞ (spokePath b) :=
  ((contDiff_const.mul contDiff_id).smul contDiff_const).add
    ((contDiff_const.mul (contDiff_id.mul (contDiff_const.sub contDiff_id))).smul contDiff_const)

/-- The velocity of a path to `(2, 0)` is never zero: its first coordinate is `2`. -/
theorem deriv_spokePath_ne_zero (b t : ℝ) : deriv (spokePath b) t ≠ 0 := fun h => by
  have hd : HasDerivAt (spokePath b) (deriv (spokePath b) t) t :=
    ((contDiff_spokePath b).differentiable (by simp)).differentiableAt.hasDerivAt
  have h1 : HasDerivAt (fun s : ℝ => 2 * s)
      (EuclideanSpace.proj (0 : Fin 2) (deriv (spokePath b) t)) t := by
    have h2 := (EuclideanSpace.proj (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt t hd
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    exact (spokePath_apply_zero b s).symm
  have h3 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
    simpa using (hasDerivAt_id t).const_mul 2
  have h4 := h1.unique h3
  rw [h] at h4
  simp at h4

/-- The arc `t ↦ (2 t, b t (1 - t))` of the closed half-plane from `(0, 0)` to the interior
point `(2, 0)`. -/
noncomputable def spokeArc (b : ℝ) : Icc (0 : ℝ) 1 → EuclideanHalfSpace 2 :=
  arc (spokePath b) fun t ht => by
    rw [spokePath_apply_zero]
    exact mul_nonneg zero_le_two ht.1

/-- The first coordinate of a point of an arc to `(2, 0)`. -/
theorem val_spokeArc_zero (b : ℝ) (t : Icc (0 : ℝ) 1) : (spokeArc b t).val 0 = 2 * t :=
  spokePath_apply_zero b t

/-- The second coordinate of a point of an arc to `(2, 0)`. -/
theorem val_spokeArc_one (b : ℝ) (t : Icc (0 : ℝ) 1) :
    (spokeArc b t).val 1 = b * (t * (1 - t)) :=
  spokePath_apply_one b t

/-- The interior point `(2, 0)` of the closed half-plane. -/
noncomputable def spokeTip : EuclideanHalfSpace 2 :=
  ⟨(2 : ℝ) • EuclideanSpace.single 0 1, by simp⟩

/-- The point `(2, 0)` is not on the boundary line. -/
theorem spokeTip_notMem_boundary : spokeTip ∉ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
  rw [mem_boundary_euclideanHalfSpace_iff]
  simp [spokeTip]

/-- Every arc to `(2, 0)` starts at `origin`. -/
theorem spokeArc_zero (b : ℝ) : spokeArc b 0 = origin :=
  eq_of_val_eq (by rw [val_spokeArc_zero]; simp [origin])
    (by rw [val_spokeArc_one]; simp [origin])

/-- Every arc to `(2, 0)` ends at `(2, 0)`. -/
theorem spokeArc_one (b : ℝ) : spokeArc b 1 = spokeTip :=
  eq_of_val_eq (by rw [val_spokeArc_zero]; simp [spokeTip])
    (by rw [val_spokeArc_one]; simp [spokeTip])

/-- The points `origin` and `(2, 0)` are different. -/
theorem origin_ne_spokeTip : origin ≠ spokeTip := fun h =>
  spokeTip_notMem_boundary (h ▸ (mem_boundary_euclideanHalfSpace_iff _).2 val_origin_zero)

/-- Every arc to `(2, 0)` is a smooth map of the interval into the half-plane. -/
theorem contMDiff_spokeArc (b : ℝ) : ContMDiff (𝓡∂ 1) (𝓡∂ 2) ∞ (spokeArc b) :=
  contMDiff_arc _ (contDiff_spokePath b)

/-- The differential of every arc to `(2, 0)` is injective at every point, end points
included. -/
theorem injective_mfderiv_spokeArc (b : ℝ) (t : Icc (0 : ℝ) 1) :
    Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ 2) (spokeArc b) t) :=
  injective_mfderiv_arc _ (contDiff_spokePath b) t (deriv_spokePath_ne_zero b t)

/-- Every arc to `(2, 0)` is injective: its first coordinate increases. -/
theorem injective_spokeArc (b : ℝ) : Function.Injective (spokeArc b) := fun t t' h => by
  have h1 := congrArg (fun p : EuclideanHalfSpace 2 => p.val 0) h
  simp only [val_spokeArc_zero] at h1
  exact Subtype.ext (by linarith)

/-- The points of an arc to `(2, 0)` other than its first end are not on the boundary line. -/
theorem spokeArc_notMem_boundary (b : ℝ) (t : Icc (0 : ℝ) 1) (h0 : (0 : ℝ) < t) :
    spokeArc b t ∉ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
  rw [mem_boundary_euclideanHalfSpace_iff, val_spokeArc_zero]
  exact (mul_pos zero_lt_two h0).ne'

/-- The family of the arcs `t ↦ (2 t, s t (1 - t))` to `(2, 0)`, which starts at the straight
one. -/
noncomputable def spokeFamily (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) : EuclideanHalfSpace 2 :=
  spokeArc p.1 p.2

/-- The family of arcs to `(2, 0)` is a smooth map of the square into the half-plane. -/
theorem contMDiff_spokeFamily : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ spokeFamily :=
  contMDiff_arcFamily (Γ := spokePath)
    (fun _ _ t ht => by rw [spokePath_apply_zero]; exact mul_nonneg zero_le_two ht.1)
    contDiff_spokePath_prod

/-- **Arcs to `(2, 0)`.** Two of the arcs `t ↦ (2 t, b t (1 - t))` with different `b` meet only
at their two ends. -/
theorem spokeArc_eq_spokeArc {b b' : ℝ} (hne : b ≠ b') {t t' : Icc (0 : ℝ) 1}
    (h : spokeArc b t = spokeArc b' t') : t = t' ∧ ((t : ℝ) = 0 ∨ (t : ℝ) = 1) := by
  have h0 := congrArg (fun p : EuclideanHalfSpace 2 => p.val 0) h
  have h1 := congrArg (fun p : EuclideanHalfSpace 2 => p.val 1) h
  simp only [val_spokeArc_zero, val_spokeArc_one] at h0 h1
  have htt : (t : ℝ) = t' := by linarith
  refine ⟨Subtype.ext htt, ?_⟩
  rw [← htt] at h1
  have h2 : (b - b') * ((t : ℝ) * (1 - t)) = 0 := by linarith
  rcases mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hne)) with h3 | h3
  · exact Or.inl h3
  · exact Or.inr (by linarith)

/-- The complex number `x₀ + i x₁` of a point `(x₀, x₁)` of the closed half-plane. -/
noncomputable def toComplex (p : EuclideanHalfSpace 2) : ℂ :=
  ⟨p.val 0, p.val 1⟩

/-- The image of a point `z = x₀ + i x₁` of the closed half-plane under the map
`z ↦ ((3 - 4 i) / 5) (z - 1) / (z + 1)`, which sends the closed half-plane into the closed unit
disc. -/
noncomputable def discPoint (p : EuclideanHalfSpace 2) : ℂ :=
  (3 - 4 * Complex.I) / 5 * ((toComplex p - 1) / (toComplex p + 1))

/-- The complex number of a point of the closed half-plane depends continuously on it. -/
theorem continuous_toComplex : Continuous toComplex := by
  have h0 : Continuous fun p : EuclideanHalfSpace 2 => p.val 0 :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val
  have h1 : Continuous fun p : EuclideanHalfSpace 2 => p.val 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val
  have h2 : toComplex = fun p : EuclideanHalfSpace 2 =>
      ((p.val 0 : ℝ) : ℂ) + ((p.val 1 : ℝ) : ℂ) * Complex.I := by
    funext p
    apply Complex.ext <;> simp [toComplex]
  rw [h2]
  exact (Complex.continuous_ofReal.comp h0).add
    ((Complex.continuous_ofReal.comp h1).mul continuous_const)

/-- The denominator in `Manifold.HalfPlane.discPoint` does not vanish. -/
theorem toComplex_add_one_ne_zero (p : EuclideanHalfSpace 2) : toComplex p + 1 ≠ 0 := fun h => by
  have h1 := congrArg Complex.re h
  have h2 : (0 : ℝ) ≤ p.val 0 := p.2
  simp [toComplex] at h1
  linarith

/-- The scalar `(3 - 4 i) / 5` is not zero. -/
theorem rotation_ne_zero : ((3 - 4 * Complex.I) / 5 : ℂ) ≠ 0 := fun h => by
  have h1 := congrArg Complex.re h
  simp at h1

/-- The map `Manifold.HalfPlane.discPoint` is continuous. -/
theorem continuous_discPoint : Continuous discPoint :=
  continuous_const.mul ((continuous_toComplex.sub continuous_const).div
    (continuous_toComplex.add continuous_const) toComplex_add_one_ne_zero)

/-- The map `Manifold.HalfPlane.discPoint` is injective. -/
theorem injective_discPoint : Function.Injective discPoint := fun p q h => by
  have h1 : (toComplex p - 1) / (toComplex p + 1) = (toComplex q - 1) / (toComplex q + 1) :=
    mul_left_cancel₀ rotation_ne_zero h
  rw [div_eq_div_iff (toComplex_add_one_ne_zero p) (toComplex_add_one_ne_zero q)] at h1
  have h2 : toComplex p = toComplex q := by linear_combination h1 / 2
  exact eq_of_val_eq (congrArg Complex.re h2) (congrArg Complex.im h2)

/-- The map `Manifold.HalfPlane.discPoint` takes its values in the closed unit disc. -/
theorem norm_discPoint_le_one (p : EuclideanHalfSpace 2) : ‖discPoint p‖ ≤ 1 := by
  have h0 : (0 : ℝ) ≤ p.val 0 := p.2
  have h1 : ‖((3 - 4 * Complex.I) / 5 : ℂ)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
    norm_num
  have h2 : ‖toComplex p - 1‖ ≤ ‖toComplex p + 1‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp [toComplex]
    nlinarith
  have h3 : 0 < ‖toComplex p + 1‖ := norm_pos_iff.2 (toComplex_add_one_ne_zero p)
  rw [discPoint, norm_mul, h1, one_mul, norm_div]
  exact (div_le_one h3).2 h2

/-- The complex number of the point `(0, y)`. -/
theorem toComplex_linePoint (y : ℝ) : toComplex (linePoint y) = y * Complex.I := by
  apply Complex.ext <;> simp [toComplex, val_linePoint_zero, val_linePoint_one]

/-- The point of height `-1 / 2` of the boundary line is sent to `-1`. -/
theorem discPoint_linePoint_neg_half : discPoint (linePoint (-1 / 2)) = -1 := by
  have h : ((-1 / 2 : ℝ) : ℂ) * Complex.I + 1 ≠ 0 := by
    rw [← toComplex_linePoint]
    exact toComplex_add_one_ne_zero _
  rw [discPoint, toComplex_linePoint, ← mul_div_assoc, div_eq_iff h]
  apply Complex.ext <;> simp <;> norm_num

/-- The point of height `2` of the boundary line is sent to `1`. -/
theorem discPoint_linePoint_two : discPoint (linePoint 2) = 1 := by
  have h : ((2 : ℝ) : ℂ) * Complex.I + 1 ≠ 0 := by
    rw [← toComplex_linePoint]
    exact toComplex_add_one_ne_zero _
  rw [discPoint, toComplex_linePoint, ← mul_div_assoc, div_eq_iff h]
  apply Complex.ext <;> simp <;> norm_num

/-- The point of height `-3` of the boundary line is sent to `-i`. -/
theorem discPoint_linePoint_neg_three : discPoint (linePoint (-3)) = -Complex.I := by
  have h : ((-3 : ℝ) : ℂ) * Complex.I + 1 ≠ 0 := by
    rw [← toComplex_linePoint]
    exact toComplex_add_one_ne_zero _
  rw [discPoint, toComplex_linePoint, ← mul_div_assoc, div_eq_iff h]
  apply Complex.ext <;> simp <;> norm_num

/-- The point of height `1 / 3` of the boundary line is sent to `i`. -/
theorem discPoint_linePoint_third : discPoint (linePoint (1 / 3)) = Complex.I := by
  have h : ((1 / 3 : ℝ) : ℂ) * Complex.I + 1 ≠ 0 := by
    rw [← toComplex_linePoint]
    exact toComplex_add_one_ne_zero _
  rw [discPoint, toComplex_linePoint, ← mul_div_assoc, div_eq_iff h]
  apply Complex.ext <;> simp <;> norm_num

/-- **Linked ends.** In the closed half-plane, a path from the point of height `-1 / 2` to the
point of height `2` of the boundary line meets every path from the point of height `-3` to the
point of height `1 / 3`: the four ends are linked on the boundary line. -/
theorem exists_eq_of_linked {c d : Icc (0 : ℝ) 1 → EuclideanHalfSpace 2} (hc : Continuous c)
    (hd : Continuous d) (hc0 : c 0 = linePoint (-1 / 2)) (hc1 : c 1 = linePoint 2)
    (hd0 : d 0 = linePoint (-3)) (hd1 : d 1 = linePoint (1 / 3)) : ∃ s t, c s = d t := by
  set P : ℝ → ℝ × ℝ := fun x =>
    ((discPoint (c (projIcc 0 1 zero_le_one x))).re, (discPoint (c (projIcc 0 1 zero_le_one x))).im)
    with hP
  set Q : ℝ → ℝ × ℝ := fun x =>
    ((discPoint (d (projIcc 0 1 zero_le_one x))).re, (discPoint (d (projIcc 0 1 zero_le_one x))).im)
    with hQ
  have hPc : Continuous P :=
    (Complex.continuous_re.comp (continuous_discPoint.comp (hc.comp continuous_projIcc))).prodMk
      (Complex.continuous_im.comp (continuous_discPoint.comp (hc.comp continuous_projIcc)))
  have hQc : Continuous Q :=
    (Complex.continuous_re.comp (continuous_discPoint.comp (hd.comp continuous_projIcc))).prodMk
      (Complex.continuous_im.comp (continuous_discPoint.comp (hd.comp continuous_projIcc)))
  have p0 : projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := Subtype.ext (by simp)
  have p1 : projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := Subtype.ext (by simp)
  have hP0 : P 0 = (-1, 0) := by
    simp only [hP, p0, hc0, discPoint_linePoint_neg_half]
    simp
  have hP1 : P 1 = (1, 0) := by
    simp only [hP, p1, hc1, discPoint_linePoint_two]
    simp
  have hQ0 : Q 0 = (0, -1) := by
    simp only [hQ, p0, hd0, discPoint_linePoint_neg_three]
    simp
  have hQ1 : Q 1 = (0, 1) := by
    simp only [hQ, p1, hd1, discPoint_linePoint_third]
    simp
  obtain ⟨s, -, t, -, hst⟩ := Skein.Punctured.exists_eq_of_crossing hPc.continuousOn
    hQc.continuousOn
    (fun t _ => by
      rw [hP0, hP1]
      exact abs_le.1 ((Complex.abs_re_le_norm _).trans (norm_discPoint_le_one _)))
    (fun s _ => by
      rw [hQ0, hQ1]
      exact abs_le.1 ((Complex.abs_im_le_norm _).trans (norm_discPoint_le_one _)))
  exact ⟨projIcc 0 1 zero_le_one s, projIcc 0 1 zero_le_one t, injective_discPoint
    (Complex.ext (congrArg Prod.fst hst) (congrArg Prod.snd hst))⟩

end Manifold.HalfPlane

namespace Skein.PointedSurface

variable {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]

/-- **Marked points do not move.** If, in a continuous family of maps of a space `C`, such as
a family of curves, the image of a fixed point `e` of `C` is a marked point for every map of the
family, then it is the same point for all of them: the set of marked points is finite. -/
theorem apply_eq_of_forall_mem_marked {S : PointedSurface F} {C : Type*}
    [TopologicalSpace C] {g : Icc (0 : ℝ) 1 × C → F} (hc : Continuous g) (e : C)
    (hm : ∀ s, g (s, e) ∈ S.marked) (s s' : Icc (0 : ℝ) 1) : g (s, e) = g (s', e) := by
  by_contra hne
  have hpre : IsPreconnected (range fun r : Icc (0 : ℝ) 1 => g (r, e)) :=
    isPreconnected_range (hc.comp (Continuous.prodMk continuous_id continuous_const))
  have hinf := hpre.infinite_of_nontrivial ⟨_, mem_range_self s, _, mem_range_self s', hne⟩
  exact hinf (S.marked.finite_toSet.subset (range_subset_iff.2 fun r => Finset.mem_coe.2 (hm r)))

end Skein.PointedSurface
