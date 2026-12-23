/-
The great circle of the three-sphere with one unknotted tunnel has a handlebody exterior.
-/
import Canon.Lemmas.Manifold3.TunnelModels
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.Manifold3.CliffordSplitting
import Canon.Lemmas.Manifold3.TunnelFilling.ReferenceEdge
import Canon.Lemmas.Manifold3.TunnelFilling.Splitting
import Canon.Manifold3.TunnelNumber

/-!
# One tunnel at the great circle

In coordinates `(v, z)` on the solid torus `1/2 ≤ x₂² + x₃²` of the three-sphere, with `v` in the
plane, the solid torus is `z² ≤ (1 - |v|²) (|v|² - 1/9)`.  A chart around the vertical segment
over `v = √5/3` reads the tube around the great circle as `1 ≤ |z|`, so the exterior of the tube
with this tunnel is a thickened annulus with a hole.  A Möbius transformation of the disc,
followed by a radial map, carries the disc with two holes of the standard handlebody onto it.

## Main results

* `Manifold3.TunnelOne.oneTunnelChart`: the chart, whose axis is the open semicircle of
  `Knot.SphereTunnel.chartMap`.
* `Manifold3.TunnelOne.isSmoothHandlebody_closure_compl`: the exterior of the tube with the
  tunnel is a smooth handlebody of genus two.
-/

open Set Metric Complex Manifold3.TunnelFilling
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3.TunnelOne

/-! ### The plane -/

/-- The squared absolute value is smooth. -/
theorem contDiff_normSq : ContDiff ℝ ∞ fun v : ℂ => normSq v :=
  (reCLM.contDiff.mul reCLM.contDiff).add (imCLM.contDiff.mul imCLM.contDiff)

/-- The function which is negative inside the circle through the points `p`, `q` of the real
line, with centre on the line. -/
def circleFn (p q : ℝ) (w : ℂ) : ℝ := normSq w - (p + q) * w.re + p * q

/-- The automorphism `w ↦ (w + μ) / (1 + μ w)` of the disc. -/
def moebius (μ : ℝ) (w : ℂ) : ℂ := (w + μ) / (1 + μ * w)

/-- Its restriction to the real line. -/
def moebiusReal (μ p : ℝ) : ℝ := (p + μ) / (1 + μ * p)

/-- The automorphism carries circles to circles. -/
theorem circleFn_moebius {μ p q : ℝ} {w : ℂ} (hp : 1 + μ * p ≠ 0) (hq : 1 + μ * q ≠ 0)
    (hw : 1 + (μ : ℂ) * w ≠ 0) :
    circleFn (moebiusReal μ p) (moebiusReal μ q) (moebius μ w) =
      (1 - μ ^ 2) ^ 2 / ((1 + μ * p) * (1 + μ * q)) * circleFn p q w /
        normSq (1 + (μ : ℂ) * w) := by
  have hn : normSq (1 + (μ : ℂ) * w) ≠ 0 := normSq_eq_zero.not.2 hw
  have e1 : (moebius μ w).re =
      ((w.re + μ) * (1 + μ * w.re) + μ * w.im ^ 2) / normSq (1 + (μ : ℂ) * w) := by
    rw [moebius, div_re, ← add_div]
    congr 1
    simp
    ring
  have e2 : normSq (moebius μ w) =
      ((w.re + μ) ^ 2 + w.im ^ 2) / normSq (1 + (μ : ℂ) * w) := by
    rw [moebius, map_div₀]
    congr 1
    simp [normSq_apply]
    ring
  have e3 : normSq (1 + (μ : ℂ) * w) = (1 + μ * w.re) ^ 2 + μ ^ 2 * w.im ^ 2 := by
    simp [normSq_apply]
    ring
  have e4 : normSq w = w.re ^ 2 + w.im ^ 2 := by
    simp [normSq_apply]
    ring
  rw [e3] at hn e1 e2
  simp only [circleFn, moebiusReal, e1, e2, e3, e4]
  generalize hN : (1 + μ * w.re) ^ 2 + μ ^ 2 * w.im ^ 2 = N at hn ⊢
  have hpq := mul_ne_zero hp hq
  field_simp
  rw [← hN]
  ring

/-- The automorphism is undone by the opposite one. -/
theorem moebius_neg_moebius {μ : ℝ} (hμ : μ ^ 2 < 1) {w : ℂ} (hw : 1 + (μ : ℂ) * w ≠ 0) :
    1 + ((-μ : ℝ) : ℂ) * moebius μ w ≠ 0 ∧ moebius (-μ) (moebius μ w) = w := by
  have h1 : (1 : ℂ) - μ ^ 2 ≠ 0 := sub_ne_zero.2 fun h => by
    have : μ ^ 2 = 1 := by exact_mod_cast h.symm
    linarith
  have h2 : 1 + ((-μ : ℝ) : ℂ) * moebius μ w = (1 - (μ : ℂ) ^ 2) / (1 + μ * w) := by
    rw [moebius, ofReal_neg, eq_div_iff hw, add_mul, mul_assoc, div_mul_cancel₀ _ hw]
    ring
  have h3 : 1 + ((-μ : ℝ) : ℂ) * moebius μ w ≠ 0 := h2 ▸ div_ne_zero h1 hw
  refine ⟨h3, ?_⟩
  rw [moebius, h2, moebius, div_div_eq_mul_div, div_eq_iff h1, add_mul, div_mul_cancel₀ _ hw,
    ofReal_neg]
  ring

/-- The parameter of the automorphism which centres the left hole. -/
def shift : ℝ := (11 - 2 * √10) / 9

/-- The radius of the centred left hole. -/
def innerRadius : ℝ := moebiusReal shift (-1 / 3)

/-- The lower real end of the image of the right hole. -/
def lowEnd : ℝ := moebiusReal shift (1 / 3)

/-- The upper real end of the image of the right hole. -/
def highEnd : ℝ := moebiusReal shift (2 / 3)

/-- The centre of the image of the right hole. -/
def holeCentre : ℝ := (lowEnd + highEnd) / 2

/-- The radius of the image of the right hole. -/
def holeRadius : ℝ := (highEnd - lowEnd) / 2

/-- Bounds for the parameter of the automorphism. -/
theorem shift_bounds : 517 / 1000 < shift ∧ shift < 521 / 1000 := by
  have h1 : (316 : ℝ) / 100 < √10 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : √10 < (317 : ℝ) / 100 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  unfold shift
  constructor <;> linarith

/-- Bounds for the radius of the centred hole. -/
theorem innerRadius_bounds : 22 / 100 < innerRadius ∧ innerRadius < 23 / 100 := by
  obtain ⟨h1, h2⟩ := shift_bounds
  have h : 0 < 1 + shift * (-1 / 3) := by linarith
  rw [innerRadius, moebiusReal, lt_div_iff₀ h, div_lt_iff₀ h]
  constructor <;> linarith

/-- Bounds for the lower end of the moved hole. -/
theorem lowEnd_bounds : 72 / 100 < lowEnd ∧ lowEnd < 73 / 100 := by
  obtain ⟨h1, h2⟩ := shift_bounds
  have h : 0 < 1 + shift * (1 / 3) := by linarith
  rw [lowEnd, moebiusReal, lt_div_iff₀ h, div_lt_iff₀ h]
  constructor <;> linarith

/-- Bounds for the upper end of the moved hole. -/
theorem highEnd_bounds : 87 / 100 < highEnd ∧ highEnd < 89 / 100 := by
  obtain ⟨h1, h2⟩ := shift_bounds
  have h : 0 < 1 + shift * (2 / 3) := by linarith
  rw [highEnd, moebiusReal, lt_div_iff₀ h, div_lt_iff₀ h]
  constructor <;> linarith

/-- The left hole is centred. -/
theorem moebiusReal_left : moebiusReal shift (-2 / 3) = -innerRadius := by
  obtain ⟨h1, h2⟩ := shift_bounds
  have hq : 9 * shift ^ 2 - 22 * shift + 9 = 0 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 10 by norm_num)
    unfold shift
    nlinarith
  have ha : 3 - shift ≠ 0 := by linarith
  have hb : 3 - 2 * shift ≠ 0 := by linarith
  rw [innerRadius, moebiusReal, moebiusReal, ← neg_div, div_eq_div_iff (by linarith) (by linarith)]
  linarith

/-! ### The radial map -/

/-- The slope of the denominator of the radial map. -/
def slope : ℝ := (1 - 2 * holeCentre ^ 2 + innerRadius ^ 2) / (1 - innerRadius ^ 2)

/-- The value at `0` of the denominator of the radial map. -/
def offset : ℝ := 1 - holeCentre ^ 2 - slope

/-- The denominator of the radial map. -/
def denom (s : ℝ) : ℝ := slope * s + offset

/-- The map of squared distances: it carries `a²`, `c²`, `1` to `1/9`, `5/9`, `1`. -/
def level (s : ℝ) : ℝ :=
  ((4 + 5 * slope) * s + (5 * offset - 4 * holeCentre ^ 2)) / (9 * denom s)

/-- The inverse of `level`. -/
def unlevel (s : ℝ) : ℝ :=
  (holeCentre ^ 2 + (9 * s - 5) / 4 * offset) / (1 - slope * ((9 * s - 5) / 4))

/-- The radial map. -/
def radial (v : ℂ) : ℂ := √(level (normSq v) / normSq v) • v

/-- The inverse of the radial map. -/
def unradial (v : ℂ) : ℂ := √(unlevel (normSq v) / normSq v) • v

/-- Bounds for the centre of the moved hole. -/
theorem holeCentre_bounds : 795 / 1000 < holeCentre ∧ holeCentre < 810 / 1000 := by
  obtain ⟨⟨a, b⟩, c, d⟩ := lowEnd_bounds, highEnd_bounds
  unfold holeCentre
  constructor <;> linarith

/-- Bounds for the slope of the denominator. -/
theorem slope_bounds : -3 / 10 < slope ∧ slope < -2 / 10 := by
  obtain ⟨⟨a, b⟩, c, d⟩ := innerRadius_bounds, holeCentre_bounds
  have h : 0 < 1 - innerRadius ^ 2 := by nlinarith
  rw [slope, lt_div_iff₀ h, div_lt_iff₀ h]
  constructor <;> nlinarith

/-- The equation defining the slope. -/
theorem slope_rel :
    slope * (1 - innerRadius ^ 2) = 1 - 2 * holeCentre ^ 2 + innerRadius ^ 2 := by
  obtain ⟨a, b⟩ := innerRadius_bounds
  rw [slope, div_mul_cancel₀ _ (by nlinarith)]

/-- The denominator and numerator of the radial map are positive where needed. -/
theorem offset_bounds : 0 < offset ∧ 0 < offset + slope * holeCentre ^ 2 ∧
    0 < 5 * offset - 4 * holeCentre ^ 2 := by
  obtain ⟨⟨a, b⟩, c, d⟩ := slope_bounds, holeCentre_bounds
  unfold offset
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- The denominator is positive up to the rim of the disc. -/
theorem denom_pos_of_le_one {s : ℝ} (hs : s ≤ 1) : 0 < denom s := by
  obtain ⟨a, b⟩ := slope_bounds
  obtain ⟨c, d⟩ := holeCentre_bounds
  unfold denom offset
  nlinarith

/-- The map of squared distances is positive on its domain. -/
theorem level_pos {s : ℝ} (hs : 0 < s) (hd : 0 < denom s) : 0 < level s := by
  obtain ⟨a, b⟩ := slope_bounds
  obtain ⟨-, -, c⟩ := offset_bounds
  refine div_pos ?_ (by linarith)
  nlinarith [mul_pos (show 0 < 4 + 5 * slope by linarith) hs]

/-- The two factors of the torus at a moved point. -/
theorem level_factors {s : ℝ} (hd : denom s ≠ 0) :
    1 - level s = 4 * (1 - slope) / 9 * (1 - s) / denom s ∧
      level s - 1 / 9 = 4 * (1 + slope) / 9 * (s - innerRadius ^ 2) / denom s := by
  have h := slope_rel
  unfold level
  refine ⟨?_, ?_⟩ <;> field_simp <;> unfold denom offset <;> linarith

/-- `unlevel` undoes `level`. -/
theorem unlevel_level {s : ℝ} (hd : denom s ≠ 0) : unlevel (level s) = s := by
  have hu : (9 * level s - 5) / 4 = (s - holeCentre ^ 2) / denom s := by
    unfold level
    field_simp
    unfold denom
    ring
  have hk : 1 - slope * ((s - holeCentre ^ 2) / denom s) =
      (offset + slope * holeCentre ^ 2) / denom s := by
    field_simp
    unfold denom
    ring
  rw [unlevel, hu, hk, div_eq_iff (div_ne_zero offset_bounds.2.1.ne' hd)]
  field_simp
  unfold denom
  ring

/-- On the annulus `1/9 < s < 1` the inverse is an inverse on the right. -/
theorem unlevel_spec {s : ℝ} (h0 : 1 / 9 < s) (h1 : s < 1) :
    innerRadius ^ 2 < unlevel s ∧ unlevel s < 1 ∧ level (unlevel s) = s := by
  obtain ⟨a, b⟩ := slope_bounds
  obtain ⟨c, d⟩ := holeCentre_bounds
  obtain ⟨e, f⟩ := innerRadius_bounds
  have hr := slope_rel
  set u := (9 * s - 5) / 4 with hu
  have hd : 0 < 1 - slope * u := by nlinarith
  have hd' : denom (unlevel s) = (offset + slope * holeCentre ^ 2) / (1 - slope * u) := by
    rw [denom, unlevel, ← hu, eq_div_iff hd.ne', add_mul, mul_assoc, div_mul_cancel₀ _ hd.ne']
    ring
  have hlt : unlevel s < 1 := by
    rw [unlevel, ← hu, div_lt_one hd]
    unfold offset
    nlinarith [mul_pos (show 0 < 1 - holeCentre ^ 2 by nlinarith) (show 0 < 1 - u by linarith)]
  refine ⟨?_, hlt, ?_⟩
  · rw [unlevel, ← hu, lt_div_iff₀ hd]
    unfold offset
    nlinarith [mul_pos (show 0 < holeCentre ^ 2 - innerRadius ^ 2 by nlinarith)
      (show 0 < 1 + u by linarith)]
  · have hpos := denom_pos_of_le_one hlt.le
    rw [level, div_eq_iff (by linarith), hd', unlevel, ← hu]
    field_simp
    rw [hu]
    ring

/-- The radial map moves squared distances by `level`. -/
theorem normSq_radial {v : ℂ} (hv : 0 < normSq v) (hd : 0 < denom (normSq v)) :
    normSq (radial v) = level (normSq v) := by
  rw [radial, real_smul, map_mul, normSq_ofReal, Real.mul_self_sqrt
    (div_pos (level_pos hv hd) hv).le, div_mul_cancel₀ _ hv.ne']

/-- `unradial` undoes the radial map. -/
theorem unradial_radial {v : ℂ} (hv : 0 < normSq v) (hd : 0 < denom (normSq v)) :
    unradial (radial v) = v := by
  have hl := level_pos hv hd
  rw [unradial, normSq_radial hv hd, unlevel_level hd.ne', radial, smul_smul,
    ← Real.sqrt_mul (div_pos hv hl).le, div_mul_div_cancel₀ hl.ne', div_self hv.ne',
    Real.sqrt_one, one_smul]

/-- Over the annulus `1/9 < |v|² < 1` the radial map undoes `unradial`, with values in the
annulus between the centred hole and the rim. -/
theorem radial_unradial {v : ℂ} (h0 : 1 / 9 < normSq v) (h1 : normSq v < 1) :
    innerRadius ^ 2 < normSq (unradial v) ∧ normSq (unradial v) < 1 ∧
      radial (unradial v) = v := by
  obtain ⟨hlo, hhi, hinv⟩ := unlevel_spec h0 h1
  have hv : 0 < normSq v := by linarith
  have hu : 0 < unlevel (normSq v) := lt_of_le_of_lt (sq_nonneg _) hlo
  have hn : normSq (unradial v) = unlevel (normSq v) := by
    rw [unradial, real_smul, map_mul, normSq_ofReal, Real.mul_self_sqrt (div_pos hu hv).le,
      div_mul_cancel₀ _ hv.ne']
  refine ⟨hn ▸ hlo, hn ▸ hhi, ?_⟩
  rw [radial, hn, hinv, unradial, smul_smul, ← Real.sqrt_mul (div_pos hv hu).le,
    div_mul_div_cancel₀ hu.ne', div_self hv.ne', Real.sqrt_one, one_smul]

/-- The radial map is smooth on its domain. -/
theorem contDiffAt_radial {v : ℂ} (hv : 0 < normSq v) (hd : 0 < denom (normSq v)) :
    ContDiffAt ℝ ∞ radial v := by
  have hN := contDiff_normSq
  have hl : ContDiffAt ℝ ∞ (fun v : ℂ => level (normSq v)) v :=
    ((contDiffAt_const.mul hN.contDiffAt).add contDiffAt_const).div
      (contDiffAt_const.mul ((contDiffAt_const.mul hN.contDiffAt).add contDiffAt_const))
      (mul_pos (by norm_num : (0 : ℝ) < 9) hd).ne'
  exact ((hl.div hN.contDiffAt hv.ne').sqrt (div_pos (level_pos hv hd) hv).ne').smul
    contDiffAt_id

/-- The inverse of the radial map is differentiable at the values. -/
theorem differentiableAt_unradial {v : ℂ} (hv : 0 < normSq v) (hd : 0 < denom (normSq v)) :
    DifferentiableAt ℝ unradial (radial v) := by
  have hl := level_pos hv hd
  have hN : Differentiable ℝ fun v : ℂ => normSq v := contDiff_normSq.differentiable (by simp)
  have hn := normSq_radial hv hd
  have hne : 1 - slope * ((9 * normSq (radial v) - 5) / 4) ≠ 0 := fun h => by
    have := unlevel_level hd.ne'
    rw [← hn, unlevel, h, div_zero] at this
    linarith
  have hu : DifferentiableAt ℝ (fun v : ℂ => unlevel (normSq v)) (radial v) := by
    unfold unlevel
    have h4 : DifferentiableAt ℝ (fun v : ℂ => (9 * normSq v - 5) / 4) (radial v) := by
      simp only [div_eq_mul_inv]
      exact (((hN (radial v)).const_mul (9 : ℝ)).sub_const (5 : ℝ)).mul_const _
    have hd' : DifferentiableAt ℝ (fun v : ℂ => 1 - slope * ((9 * normSq v - 5) / 4)) (radial v) :=
      (h4.const_mul slope).const_sub 1
    simp only [div_eq_mul_inv] at hd' h4 hne ⊢
    exact ((h4.mul_const offset).const_add _).mul (hd'.inv hne)
  have hq : DifferentiableAt ℝ (fun v : ℂ => unlevel (normSq v) / normSq v) (radial v) :=
    by simpa only [div_eq_mul_inv, Pi.mul_def, Pi.inv_def] using
      hu.mul ((hN (radial v)).inv (ne_of_eq_of_ne hn hl.ne'))
  exact (hq.sqrt (by rw [hn, unlevel_level hd.ne']; exact (div_pos hv hl).ne')).smul
    differentiableAt_id

/-! ### Maps of space -/

/-- The planar coordinate of a point of space. -/
def planePart (q : EuclideanSpace ℝ (Fin 3)) : ℂ := equivRealProdCLM.symm (q 0, q 1)

/-- The point of space with given planar coordinate and height. -/
def spacePoint (v : ℂ) (z : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[v.re, v.im, z]

/-- The plane part of a point over the plane is the plane point. -/
@[simp] theorem planePart_spacePoint (v : ℂ) (z : ℝ) : planePart (spacePoint v z) = v := by
  apply Complex.ext <;> simp [planePart, spacePoint]

/-- The last coordinate of a point over the plane is the height. -/
@[simp] theorem spacePoint_two (v : ℂ) (z : ℝ) : spacePoint v z 2 = z := by simp [spacePoint]

/-- A point is the point over its plane part at its height. -/
@[simp] theorem spacePoint_planePart (q : EuclideanSpace ℝ (Fin 3)) :
    spacePoint (planePart q) (q 2) = q := by
  ext i
  fin_cases i <;> simp [planePart, spacePoint]

/-- The squared distance from the axis in the planar coordinate. -/
theorem axisDist_eq (q : EuclideanSpace ℝ (Fin 3)) :
    CliffordSplitting.axisDist q = normSq (planePart q) := by
  simp [CliffordSplitting.axisDist, normSq_apply, planePart]
  ring

/-- The planar coordinate is smooth. -/
theorem contDiff_planePart : ContDiff ℝ ∞ planePart :=
  equivRealProdCLM.symm.contDiff.comp ((contDiff_piLp_apply 2).prodMk (contDiff_piLp_apply 2))

/-- A point of space depends smoothly on its coordinates. -/
theorem contDiff_spacePoint : ContDiff ℝ ∞ fun p : ℂ × ℝ => spacePoint p.1 p.2 := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [spacePoint]
  exacts [reCLM.contDiff.comp contDiff_fst, imCLM.contDiff.comp contDiff_fst, contDiff_snd]

/-- A map of space with a differentiable left inverse is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_of_eventually_leftInverse
    {f g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 3)}
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) (hg : DifferentiableAt ℝ g (f x))
    (hgf : ∀ᶠ y in 𝓝 x, g (f y) = y) : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (hf.mono fun y hy => hy.contMDiffAt) ?_
  have hinj : Function.Injective (fderiv ℝ f x) := by
    have h1 : fderiv ℝ (g ∘ f) x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) := by
      rw [(show g ∘ f =ᶠ[𝓝 x] id from hgf).fderiv_eq, fderiv_id]
    rw [fderiv_comp x hg (hf.self_of_nhds.differentiableAt (by simp))] at h1
    exact Function.LeftInverse.injective (g := fderiv ℝ g (f x)) fun v => DFunLike.congr_fun h1 v
  rw [mfderiv_eq_fderiv]
  exact ⟨hinj, (LinearMap.injective_iff_surjective
    (f := (fderiv ℝ f x : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _))).1 hinj⟩

/-! ### The tunnel -/

/-- The radius of the chart: the bend of the middle circle `r² = 1/2` has the radius of the
hole. -/
def chartRadius : ℝ := holeRadius / √(bendSq (5 / 4) (1 / 2))

/-- The radius of the chart is small, and its middle circle bends to the hole. -/
theorem chartRadius_spec : 0 < chartRadius ∧ chartRadius ^ 2 < 108375 / 10000000 ∧
    chartRadius ^ 2 * bendSq (5 / 4) (1 / 2) = holeRadius ^ 2 := by
  obtain ⟨⟨a, b⟩, c, d⟩ := lowEnd_bounds, highEnd_bounds
  have hβ : 0 < bendSq (5 / 4) (1 / 2) := by linarith [bend_half_mem.1]
  have he : 0 < holeRadius ∧ holeRadius < 85 / 1000 := by
    unfold holeRadius; constructor <;> linarith
  refine ⟨div_pos he.1 (Real.sqrt_pos.2 hβ), ?_, ?_⟩ <;>
    rw [chartRadius, div_pow, Real.sq_sqrt hβ.le]
  · rw [div_lt_iff₀ hβ]
    nlinarith [bend_half_mem.1]
  · exact div_mul_cancel₀ _ hβ.ne'

/-- The squared relative distance from the centre of the hole. -/
def holeDist (v : ℂ) : ℝ := normSq (v - holeCentre) / chartRadius ^ 2

/-- The part of the height left by the tunnel. -/
def tunnelHeight (v : ℂ) : ℝ := 1 - 2 * cover (holeDist v)

/-- The relative distance measures the circle of the hole. -/
theorem holeDist_sub (v : ℂ) : holeDist v - bendSq (5 / 4) (1 / 2) =
    circleFn lowEnd highEnd v / chartRadius ^ 2 := by
  obtain ⟨h0, -, h2⟩ := chartRadius_spec
  rw [holeDist, eq_div_iff (pow_pos h0 2).ne', sub_mul, div_mul_cancel₀ _ (pow_pos h0 2).ne',
    mul_comm _ (chartRadius ^ 2), h2]
  simp [circleFn, normSq_apply, holeCentre, holeRadius]
  ring

/-- The height left by the tunnel is a positive multiple of `d - β`. -/
theorem exists_tunnelFactor : ∃ k : ℝ → ℝ, ContDiff ℝ ∞ k ∧ (∀ d, 0 < k d) ∧
    ∀ d, 1 - 2 * cover d = k d * (d - bendSq (5 / 4) (1 / 2)) := by
  obtain ⟨hβ0, hβ1⟩ := bend_half_mem
  have hg : ContDiff ℝ ∞ fun d => 1 - 2 * cover d :=
    contDiff_const.sub (contDiff_const.mul contDiff_cover)
  have hzero : ∀ d, d - bendSq (5 / 4) (1 / 2) = 0 ↔ 1 - 2 * cover d = 0 := fun d => by
    rw [sub_eq_zero]
    constructor
    · rintro rfl
      rw [cover_bend_half]
      norm_num
    · intro h
      rcases lt_trichotomy d (bendSq (5 / 4) (1 / 2)) with hlt | heq | hgt
      · exfalso
        by_cases hd : d ≤ 0
        · rw [cover_eq_one hd] at h
          norm_num at h
        · have hanti : StrictAntiOn cover (Icc 0 1) := strictAntiOn_of_deriv_neg (convex_Icc _ _)
            contDiff_cover.continuous.continuousOn fun x hx => by
              rw [interior_Icc] at hx
              exact deriv_cover_neg hx.1 hx.2
          have := hanti ⟨(not_le.1 hd).le, by linarith⟩ ⟨by linarith, hβ1.le⟩ hlt
          rw [cover_bend_half] at this
          linarith
      · exact heq
      · have := cover_lt_half_iff.2 hgt
        linarith
  obtain ⟨k, hk, hpos, heq⟩ := DefiningQuotient.exists_contDiffOn_pos_mul isOpen_univ
    (f := fun d => d - bendSq (5 / 4) (1 / 2)) (g := fun d => 1 - 2 * cover d)
    (contDiff_id.sub contDiff_const).contDiffOn hg.contDiffOn
    (fun d _ _ h => by
      have h1 := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h
      simp at h1)
    (fun d _ hd h => by
      have hdβ : d = bendSq (5 / 4) (1 / 2) := sub_eq_zero.1 ((hzero d).2 hd)
      subst hdβ
      have h1 := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h
      have h2 := deriv_cover_neg (show 0 < bendSq (5 / 4) (1 / 2) by linarith) hβ1
      have h3 : HasDerivAt (fun d => 1 - 2 * cover d)
          (-(2 * deriv cover (bendSq (5 / 4) (1 / 2)))) (bendSq (5 / 4) (1 / 2)) :=
        ((((contDiff_cover.differentiable (by simp)) _).hasDerivAt).const_mul 2).const_sub 1
      rw [fderiv_apply_one_eq_deriv, h3.deriv] at h1
      simp only [zero_apply] at h1
      linarith)
    (fun d _ => by
      constructor
      · intro h
        by_contra hle
        rcases (not_lt.1 hle).lt_or_eq with h1 | h1
        · have := cover_lt_half_iff.1 (show cover d < 1 / 2 by linarith)
          linarith
        · exact h.ne ((hzero d).2 h1.symm)
      · intro h
        by_contra hle
        rcases (not_lt.1 hle).lt_or_eq with h1 | h1
        · have := cover_lt_half_iff.2 (show bendSq (5 / 4) (1 / 2) < d by linarith)
          linarith
        · exact h.ne ((hzero d).1 h1.symm))
    (fun d _ => hzero d)
  exact ⟨k, contDiffOn_univ.1 hk, fun d => hpos d trivial, fun d => heq d trivial⟩

/-- The squared thickness of the solid torus over a point of the plane. -/
def thickness (v : ℂ) : ℝ := (1 - normSq v) * (normSq v - 1 / 9)

/-- The thickness at a moved point. -/
theorem thickness_radial {v : ℂ} (hv : 0 < normSq v) (hd : 0 < denom (normSq v)) :
    thickness (radial v) = 16 * (1 - slope ^ 2) / 81 *
      ((1 - normSq v) * (normSq v - innerRadius ^ 2)) / denom (normSq v) ^ 2 := by
  obtain ⟨h1, h2⟩ := level_factors hd.ne'
  rw [thickness, normSq_radial hv hd, h1, h2]
  field_simp
  ring

/-- The base of the chart: the bent disc around the centre of the hole. -/
def chartBase (b : ℂ) : ℂ := holeCentre + chartRadius • bend (5 / 4) b

/-- The relative distance at a point of the chart. -/
theorem holeDist_chartBase (b : ℂ) : holeDist (chartBase b) = bendSq (5 / 4) (normSq b) := by
  have h0 := chartRadius_spec.1
  rw [holeDist, chartBase, add_sub_cancel_left, real_smul, map_mul, normSq_ofReal, ← sq,
    mul_div_cancel_left₀ _ (pow_pos h0 2).ne', ← Complex.sq_norm, norm_bend_sq (by norm_num),
      Complex.sq_norm]

/-- The disc of the chart lies inside the annulus. -/
theorem normSq_mem_of_holeDist_lt {v : ℂ} (h : holeDist v < 5 / 4) :
    innerRadius ^ 2 < normSq v ∧ normSq v < 1 := by
  obtain ⟨h0, h1, -⟩ := chartRadius_spec
  obtain ⟨⟨a, b⟩, c, d⟩ := innerRadius_bounds, holeCentre_bounds
  rw [holeDist, div_lt_iff₀ (pow_pos h0 2)] at h
  simp [normSq_apply] at h ⊢
  have hre : |v.re - holeCentre| < 118 / 1000 := abs_lt_of_sq_lt_sq
    (by nlinarith [mul_self_nonneg v.im]) (by norm_num)
  rw [abs_lt] at hre
  constructor <;> nlinarith

/-- The chart lies over the annulus. -/
theorem chartBase_mem (b : ℂ) :
    innerRadius ^ 2 < normSq (chartBase b) ∧ normSq (chartBase b) < 1 :=
  normSq_mem_of_holeDist_lt (holeDist_chartBase b ▸ bendSq_lt (by norm_num) _)

/-- The chart lies in the domain of the radial map. -/
theorem chartBase_dom (b : ℂ) :
    0 < normSq (chartBase b) ∧ 0 < denom (normSq (chartBase b)) :=
  ⟨lt_of_le_of_lt (sq_nonneg _) (chartBase_mem b).1, denom_pos_of_le_one (chartBase_mem b).2.le⟩

/-- The solid torus has positive thickness over the chart. -/
theorem thickness_chart_pos (b : ℂ) : 0 < thickness (radial (chartBase b)) := by
  obtain ⟨hv, hd⟩ := chartBase_dom b
  obtain ⟨h1, h2⟩ := chartBase_mem b
  obtain ⟨a, c⟩ := slope_bounds
  rw [thickness_radial hv hd]
  refine div_pos (mul_pos (div_pos (by nlinarith) (by norm_num)) (mul_pos ?_ ?_)) (pow_pos hd 2)
  all_goals linarith

/-- The chart in the coordinates of the solid torus. -/
def flatChart (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  spacePoint (radial (chartBase (planePart q)))
    (q 2 * √(thickness (radial (chartBase (planePart q)))))

/-- The inverse of the chart. -/
def flatChartInv (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  spacePoint (unbend (5 / 4) (chartRadius⁻¹ • (unradial (planePart p) - holeCentre)))
    (p 2 / √(thickness (planePart p)))

/-- `flatChartInv` undoes the chart. -/
theorem flatChartInv_flatChart (q : EuclideanSpace ℝ (Fin 3)) :
    flatChartInv (flatChart q) = q := by
  obtain ⟨hv, hd⟩ := chartBase_dom (planePart q)
  rw [flatChartInv, flatChart, planePart_spacePoint, spacePoint_two, unradial_radial hv hd,
    mul_div_cancel_right₀ _ (Real.sqrt_pos.2 (thickness_chart_pos _)).ne',
    chartBase, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ chartRadius_spec.1.ne', one_smul,
    unbend_bend (by norm_num), spacePoint_planePart]

/-- The chart is a local diffeomorphism. -/
theorem isLocalDiffeomorph_flatChart : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ flatChart := by
  intro q
  have hP := contDiff_planePart
  have hb : ContDiff ℝ ∞ fun q => chartBase (planePart q) :=
    contDiff_const.add (((contDiff_bend (by norm_num)).comp hP).const_smul chartRadius)
  have hN : ContDiff ℝ ∞ fun v : ℂ => thickness v := by
    exact (contDiff_const.sub contDiff_normSq).mul (contDiff_normSq.sub contDiff_const)
  refine isLocalDiffeomorphAt_of_eventually_leftInverse (g := flatChartInv)
    (Filter.Eventually.of_forall fun y => ?_) ?_
      (Filter.Eventually.of_forall flatChartInv_flatChart)
  · have hr := (contDiffAt_radial (chartBase_dom (planePart y)).1
      (chartBase_dom (planePart y)).2).comp y hb.contDiffAt
    exact contDiff_spacePoint.contDiffAt.comp y (hr.prodMk ((contDiff_piLp_apply 2).contDiffAt.mul
      (((hN.contDiffAt).comp y hr).sqrt (thickness_chart_pos _).ne')))
  · obtain ⟨hv, hd⟩ := chartBase_dom (planePart q)
    have hr : planePart (flatChart q) = radial (chartBase (planePart q)) := planePart_spacePoint _ _
    have h1 : DifferentiableAt ℝ (fun p => unradial (planePart p)) (flatChart q) :=
      DifferentiableAt.comp (flatChart q) (g := unradial) (hr ▸ differentiableAt_unradial hv hd)
        ((hP.differentiable (by simp)) _)
    have h2 := ((contDiffAt_unbend (by norm_num) (show ‖chartRadius⁻¹ •
        (unradial (planePart (flatChart q)) - holeCentre)‖ ^ 2 < 5 / 4 by
      rw [hr, unradial_radial hv hd, chartBase, add_sub_cancel_left, smul_smul,
        inv_mul_cancel₀ chartRadius_spec.1.ne', one_smul]
      exact norm_bend_sq_lt (by norm_num) _)).differentiableAt (by simp)).comp (flatChart q)
      ((h1.sub_const (holeCentre : ℂ)).const_smul chartRadius⁻¹)
    have hne : thickness (planePart (flatChart q)) ≠ 0 :=
      hr.symm ▸ (thickness_chart_pos _).ne'
    have hne' : √(thickness (planePart (flatChart q))) ≠ 0 :=
      hr.symm ▸ (Real.sqrt_pos.2 (thickness_chart_pos _)).ne'
    have h5 : DifferentiableAt ℝ (fun p => thickness (planePart p)) (flatChart q) :=
      DifferentiableAt.comp (flatChart q) (g := thickness) ((hN.differentiable (by simp)) _)
        ((hP.differentiable (by simp)) _)
    have h6 : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin 3) => p 2) (flatChart q) :=
      by fun_prop
    have h3 : DifferentiableAt ℝ (fun p => p 2 / √(thickness (planePart p))) (flatChart q) :=
      by simpa only [div_eq_mul_inv, Pi.mul_def, Pi.inv_def] using
        h6.mul ((h5.sqrt hne).inv hne')
    exact ((contDiff_spacePoint.differentiable (by simp)) _).comp _ (h2.prodMk h3)

/-! ### Into the sphere -/

attribute [local instance] Knot.SphereTunnel.fact_finrank

/-- The change of the order of the coordinates. -/
def reorder : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    { toFun := ![2, 3, 1, 0]
      invFun := ![3, 2, 0, 1]
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun i => by fin_cases i <;> rfl }

/-- The solid torus coordinates of the three-sphere. -/
def torusMap (q : EuclideanSpace ℝ (Fin 3)) : Knot.SphereTunnel.S3 :=
  Manifold.sphereEquiv reorder (CliffordSplitting.param q)

/-- The coordinates in the new order. -/
theorem reorder_apply (x : EuclideanSpace ℝ (Fin 4)) :
    reorder x 0 = x 3 ∧ reorder x 1 = x 2 ∧ reorder x 2 = x 0 ∧ reorder x 3 = x 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Off the axis the torus coordinates are a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_torusMap {q : EuclideanSpace ℝ (Fin 3)}
    (hq : 0 < normSq (planePart q)) : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ torusMap q := by
  let D : Knot.SphereTunnel.S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ Knot.SphereTunnel.S3 :=
    { toEquiv := Manifold.sphereEquiv reorder
      contMDiff_toFun := (Manifold.contMDiff_sphereEquiv _).of_le le_top
      contMDiff_invFun := (Manifold.contMDiff_sphereEquiv _).of_le le_top }
  exact IsLocalDiffeomorphAt.comp (𝓡 3) _
    ⟨CliffordSplitting.paramDiffeomorph, (axisDist_eq q ▸ hq :), fun _ _ => rfl⟩
    (D.isLocalDiffeomorph _)

/-- Off the axis the torus coordinates are injective. -/
theorem injOn_torusMap : InjOn torusMap {q | 0 < normSq (planePart q)} := fun p hp q hq h =>
  CliffordSplitting.paramDiffeomorph.toPartialEquiv.injOn
    ((mem_ofPred_eq.trans (congrArg _ (axisDist_eq p))).mpr hp)
    ((mem_ofPred_eq.trans (congrArg _ (axisDist_eq q))).mpr hq)
    ((Manifold.sphereEquiv reorder).injective h)

/-- The closed tube around the great circle in these coordinates. -/
theorem torusMap_mem_tube {q : EuclideanSpace ℝ (Fin 3)} (hq : 0 < normSq (planePart q)) :
    (torusMap q).1 2 ^ 2 + (torusMap q).1 3 ^ 2 ≤ 1 / 2 ↔ thickness (planePart q) ≤ q 2 ^ 2 := by
  have h := CliffordSplitting.param_sq (axisDist_eq q ▸ hq :)
  have hs := EuclideanSpace.real_norm_sq_eq (CliffordSplitting.param q).1
  rw [norm_eq_of_mem_sphere, Fin.sum_univ_four] at hs
  have hpos : 0 < (‖CliffordSplitting.lift q‖⁻¹) ^ 2 := by
    have := norm_pos_iff.2 (CliffordSplitting.lift_ne_zero q)
    positivity
  have hdef : Surface.StandardModel.defect 1 q = q 2 ^ 2 - thickness (planePart q) := by
    simp only [Surface.StandardModel.defect, Surface.StandardModel.profile, Fin.prod_univ_one,
      Fin.val_zero, Nat.cast_zero, Nat.cast_one, thickness, normSq_apply, planePart]
    simp
    ring
  rw [hdef] at h
  show (reorder _) 2 ^ 2 + (reorder _) 3 ^ 2 ≤ _ ↔ _
  rw [(reorder_apply _).2.2.1, (reorder_apply _).2.2.2]
  constructor <;> intro h' <;> nlinarith

/-- Every point outside the tube has such coordinates. -/
theorem exists_torusMap_eq {y : Knot.SphereTunnel.S3} (hy : 1 / 2 < y.1 2 ^ 2 + y.1 3 ^ 2) :
    ∃ q, 0 < normSq (planePart q) ∧ torusMap q = y := by
  set p := (Manifold.sphereEquiv reorder).symm y with hp
  have hyp : y = Manifold.sphereEquiv reorder p := (Equiv.apply_symm_apply _ _).symm
  have hs := EuclideanSpace.real_norm_sq_eq p.1
  rw [norm_eq_of_mem_sphere, Fin.sum_univ_four] at hs
  rw [hyp, Manifold.coe_sphereEquiv, (reorder_apply _).2.2.1, (reorder_apply _).2.2.2] at hy
  have hm : p ∈ CliffordSplitting.paramDiffeomorph.target :=
    CliffordSplitting.mem_target (by
      simp only [CliffordSplitting.solidTorus, mem_ofPred_eq]
      linarith)
  refine ⟨CliffordSplitting.coord p, axisDist_eq _ ▸
    CliffordSplitting.paramDiffeomorph.map_target' hm, ?_⟩
  rw [hyp]
  exact congrArg _ (CliffordSplitting.paramDiffeomorph.right_inv' hm)

/-- The chart of the tunnel. -/
def oneTunnelChart : EuclideanSpace ℝ (Fin 3) → Knot.SphereTunnel.S3 := torusMap ∘ flatChart

/-- The chart stays off the axis. -/
theorem flatChart_dom (q : EuclideanSpace ℝ (Fin 3)) :
    0 < normSq (planePart (flatChart q)) := by
  obtain ⟨hv, hd⟩ := chartBase_dom (planePart q)
  rw [flatChart, planePart_spacePoint, normSq_radial hv hd]
  exact level_pos hv hd

/-- The chart of the tunnel is a local diffeomorphism. -/
theorem isLocalDiffeomorph_oneTunnelChart :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ oneTunnelChart := fun q =>
  (isLocalDiffeomorph_flatChart q).comp _ _ (isLocalDiffeomorphAt_torusMap (flatChart_dom q))

/-- The chart of the tunnel is injective. -/
theorem injective_oneTunnelChart : Function.Injective oneTunnelChart := fun p q h =>
  Function.LeftInverse.injective flatChartInv_flatChart
    (injOn_torusMap (flatChart_dom p) (flatChart_dom q) h)

/-- In the chart the closed tube is `1 ≤ |z|`. -/
theorem oneTunnelChart_mem_tube (q : EuclideanSpace ℝ (Fin 3)) :
    (oneTunnelChart q).1 2 ^ 2 + (oneTunnelChart q).1 3 ^ 2 ≤ 1 / 2 ↔ 1 ≤ |q 2| := by
  have hA := thickness_chart_pos (planePart q)
  rw [oneTunnelChart, Function.comp_apply, torusMap_mem_tube (flatChart_dom q), flatChart,
    planePart_spacePoint, spacePoint_two, mul_pow, Real.sq_sqrt hA.le,
    le_mul_iff_one_le_left hA, one_le_sq_iff_one_le_abs]

/-- The axis of the chart is the open semicircle, as in `Knot.SphereTunnel.chartMap`. -/
theorem oneTunnelChart_axis {q : EuclideanSpace ℝ (Fin 3)} (h0 : q 0 = 0) (h1 : q 1 = 0) :
    oneTunnelChart q = Knot.SphereTunnel.chartMap q := by
  have hb : planePart q = 0 := by apply Complex.ext <;> simp [planePart, h0, h1]
  obtain ⟨hc0, hc1⟩ := holeCentre_bounds
  have hbase : chartBase 0 = (holeCentre : ℂ) := by simp [chartBase, bend]
  have hcd := denom_pos_of_le_one (show holeCentre ^ 2 ≤ 1 by nlinarith)
  have hlev : level (holeCentre ^ 2) = 5 / 9 := by
    rw [level, div_eq_iff (by linarith)]
    unfold denom
    ring
  have hrad : radial (holeCentre : ℂ) = ((√5 / 3 : ℝ) : ℂ) := by
    rw [radial, normSq_ofReal, ← sq, hlev, real_smul, ← ofReal_mul, Real.sqrt_div (by norm_num),
      Real.sqrt_sq (by linarith), div_mul_cancel₀ _ (by linarith), Real.sqrt_div (by norm_num),
      show √(9 : ℝ) = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hA : √(thickness ((√5 / 3 : ℝ) : ℂ)) = 4 / 9 := by
    have : ((√5 / 3 : ℝ)) * (√5 / 3) = 5 / 9 := by
      rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
      norm_num
    rw [thickness, normSq_ofReal, this, show (1 - (5 : ℝ) / 9) * (5 / 9 - 1 / 9) = (4 / 9) ^ 2 by
      norm_num, Real.sqrt_sq (by norm_num)]
  have hflat : flatChart q = !₂[√5 / 3, 0, q 2 * (4 / 9)] := by
    rw [flatChart, hb, hbase, hrad, hA]
    ext i
    fin_cases i <;> simp [spacePoint]
  have hlift : CliffordSplitting.lift (flatChart q) = !₂[1, 0, 0, q 2] := by
    have h5 : √5 * √5 = (5 : ℝ) := Real.mul_self_sqrt (by norm_num)
    have hax : CliffordSplitting.axisDist (flatChart q) = 5 / 9 := by
      rw [hflat]
      simp [CliffordSplitting.axisDist, div_pow]
      norm_num
    have hsq : √(5 / 9 : ℝ) = √5 / 3 := by
      rw [Real.sqrt_div (by norm_num), show √(9 : ℝ) = 3 by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ext i
    fin_cases i <;> simp [CliffordSplitting.lift, hax, hsq] <;> (try simp [hflat]) <;> ring
  apply Subtype.ext
  rw [Knot.SphereTunnel.coe_chartMap_axis h0 h1]
  show reorder (‖CliffordSplitting.lift (flatChart q)‖⁻¹ • CliffordSplitting.lift (flatChart q)) = _
  have hn : ‖(!₂[1, 0, 0, q 2] : EuclideanSpace ℝ (Fin 4))‖ = √(1 + q 2 ^ 2) := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_four]
  rw [hlift, hn, map_smul]
  congr 1
  obtain ⟨e0, e1, e2, e3⟩ := reorder_apply (!₂[1, 0, 0, q 2] : EuclideanSpace ℝ (Fin 4))
  ext i
  fin_cases i <;> simp [e0, e1, e2, e3]

/-! ### The exterior -/

/-- The domain of the change of coordinates of the plane. -/
def planeDomain : Set ℂ :=
  {w | 1 + (shift : ℂ) * w ≠ 0 ∧ 0 < normSq (moebius shift w) ∧
    0 < denom (normSq (moebius shift w))}

/-- The domain of the planar change of coordinates is open. -/
theorem isOpen_planeDomain : IsOpen planeDomain := by
  have ho : IsOpen {w : ℂ | 1 + (shift : ℂ) * w ≠ 0} :=
    isOpen_ne_fun (by fun_prop) continuous_const
  have hc : ContinuousOn (fun w => normSq (moebius shift w)) {w : ℂ | 1 + (shift : ℂ) * w ≠ 0} :=
    continuous_normSq.comp_continuousOn
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun _ h => h)
  exact hc.isOpen_inter_preimage ho
    (show IsOpen {s : ℝ | 0 < s ∧ 0 < denom s} from
      (isOpen_lt continuous_const continuous_id).inter
        (isOpen_lt continuous_const ((continuous_const.mul continuous_id).add continuous_const)))

/-- The automorphism and the rim of the disc. -/
theorem normSq_sub_one_moebius {w : ℂ} (hw : 1 + (shift : ℂ) * w ≠ 0) :
    1 - normSq (moebius shift w) =
      (1 - shift ^ 2) * (1 - normSq w) / normSq (1 + (shift : ℂ) * w) := by
  obtain ⟨h1, h2⟩ := shift_bounds
  have h := circleFn_moebius (p := -1) (q := 1) (by linarith) (by linarith) hw
  have e1 : moebiusReal shift (-1) = -1 := by
    rw [moebiusReal, div_eq_iff (by linarith)]
    ring
  have e2 : moebiusReal shift 1 = 1 := by
    rw [moebiusReal, div_eq_iff (by linarith)]
    ring
  rw [e1, e2] at h
  simp [circleFn] at h
  have hK : (1 - shift ^ 2) ^ 2 / ((1 + -shift) * (1 + shift)) = 1 - shift ^ 2 := by
    rw [show (1 + -shift) * (1 + shift) = 1 - shift ^ 2 by ring, sq, mul_div_assoc,
      div_self (by nlinarith), mul_one]
  rw [hK] at h
  linear_combination -h

/-- The automorphism and the two holes. -/
theorem holes_moebius {w : ℂ} (hw : 1 + (shift : ℂ) * w ≠ 0) :
    normSq (moebius shift w) - innerRadius ^ 2 =
        (1 - shift ^ 2) ^ 2 / ((1 + shift * (-2 / 3)) * (1 + shift * (-1 / 3))) *
          circleFn (-2 / 3) (-1 / 3) w / normSq (1 + (shift : ℂ) * w) ∧
      circleFn lowEnd highEnd (moebius shift w) =
        (1 - shift ^ 2) ^ 2 / ((1 + shift * (1 / 3)) * (1 + shift * (2 / 3))) *
          circleFn (1 / 3) (2 / 3) w / normSq (1 + (shift : ℂ) * w) := by
  obtain ⟨h1, h2⟩ := shift_bounds
  refine ⟨?_, circleFn_moebius (by linarith) (by linarith) hw⟩
  rw [← circleFn_moebius (by linarith) (by linarith) hw, moebiusReal_left, ← innerRadius]
  simp [circleFn]
  ring

/-- The scale of heights. -/
def scaleSq (k : ℝ → ℝ) (w : ℂ) : ℝ :=
  16 * (1 - slope ^ 2) / 81 * k (holeDist (moebius shift w)) *
      ((1 - shift ^ 2) * ((1 - shift ^ 2) ^ 2 / ((1 + shift * (-2 / 3)) * (1 + shift * (-1 / 3)))) *
        ((1 - shift ^ 2) ^ 2 / ((1 + shift * (1 / 3)) * (1 + shift * (2 / 3))))) /
    (denom (normSq (moebius shift w)) ^ 2 * chartRadius ^ 2 *
      normSq (1 + (shift : ℂ) * w) ^ 3)

/-- The change of coordinates from the standard handlebody. -/
def exteriorParam (k : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  spacePoint (radial (moebius shift (planePart q))) (q 2 * √(scaleSq k (planePart q)))

variable {k : ℝ → ℝ}

/-- The scale of heights is positive on the domain. -/
theorem scaleSq_pos (hk : ∀ d, 0 < k d) {w : ℂ} (hw : w ∈ planeDomain) : 0 < scaleSq k w := by
  obtain ⟨h1, h2⟩ := shift_bounds
  obtain ⟨h3, h4⟩ := slope_bounds
  obtain ⟨hne, -, hd⟩ := hw
  have hs : (0 : ℝ) < 1 - shift ^ 2 := by nlinarith
  have hl : (0 : ℝ) < 1 - slope ^ 2 := by nlinarith
  have hn := normSq_pos.2 hne
  have hr := chartRadius_spec.1
  have a1 : 0 < 1 + shift * (-2 / 3) := by linarith
  have a2 : 0 < 1 + shift * (-1 / 3) := by linarith
  have a3 : 0 < 1 + shift * (1 / 3) := by linarith
  have a4 : 0 < 1 + shift * (2 / 3) := by linarith
  have := hk (holeDist (moebius shift w))
  unfold scaleSq
  positivity

/-- The profile of the standard handlebody of genus two. -/
theorem profile_two (w : ℂ) : Surface.StandardModel.profile 2 w.re w.im =
    (1 - normSq w) * circleFn (-2 / 3) (-1 / 3) w * circleFn (1 / 3) (2 / 3) w := by
  simp [Surface.StandardModel.profile, Fin.prod_univ_two, circleFn, normSq_apply]
  ring

/-- The thickness left by the tunnel is the scaled profile. -/
theorem thickness_mul_tunnelHeight
    (hk : ∀ d, 1 - 2 * cover d = k d * (d - bendSq (5 / 4) (1 / 2))) {w : ℂ}
    (hw : w ∈ planeDomain) :
    thickness (radial (moebius shift w)) * tunnelHeight (moebius shift w) =
      scaleSq k w * Surface.StandardModel.profile 2 w.re w.im := by
  obtain ⟨hne, hv, hd⟩ := hw
  obtain ⟨e1, e2⟩ := holes_moebius hne
  rw [thickness_radial hv hd, tunnelHeight, hk, holeDist_sub, normSq_sub_one_moebius hne, e1, e2,
    profile_two, scaleSq]
  ring

/-- The two parts of the planar coordinate. -/
theorem planePart_re_im (q : EuclideanSpace ℝ (Fin 3)) :
    (planePart q).re = q 0 ∧ (planePart q).im = q 1 := by
  simp [planePart]

/-- The handlebody lies over the domain. -/
theorem planeDomain_of_mem {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ smoothHandlebody 2) :
    planePart q ∈ planeDomain := by
  obtain ⟨h1, h2⟩ := shift_bounds
  have hp : 0 ≤ Surface.StandardModel.profile 2 (q 0) (q 1) := (sq_nonneg _).trans hq
  obtain ⟨hu, hh⟩ := Surface.StandardModel.profile_nonneg_iff.1 hp
  have hnorm : normSq (planePart q) ≤ 1 := by
    simp [normSq_apply, planePart]
    linarith
  have hne : 1 + (shift : ℂ) * planePart q ≠ 0 := fun h => by
    have h' : (shift : ℂ) * planePart q = -1 := by linear_combination h
    have := congrArg normSq h'
    rw [map_mul, normSq_ofReal, normSq_neg, map_one] at this
    nlinarith [normSq_nonneg (planePart q)]
  have hn := normSq_pos.2 hne
  have hlo : 0 ≤ circleFn (-2 / 3) (-1 / 3) (planePart q) := by
    have := hh 0
    simp [Surface.StandardModel.hole] at this
    simp [circleFn, normSq_apply, planePart]
    linarith
  refine ⟨hne, ?_, denom_pos_of_le_one ?_⟩
  · have e := (holes_moebius hne).1
    have : 0 ≤ normSq (moebius shift (planePart q)) - innerRadius ^ 2 := by
      rw [e]
      refine div_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) ?_) hlo) hn.le
      exact mul_nonneg (by linarith) (by linarith)
    nlinarith [innerRadius_bounds.1]
  · have : 0 ≤ 1 - normSq (moebius shift (planePart q)) := by
      rw [normSq_sub_one_moebius hne]
      exact div_nonneg (mul_nonneg (by nlinarith) (by linarith)) hn.le
    linarith

/-- The change of coordinates has an explicit left inverse. -/
theorem leftInverse_exteriorParam (hk : ∀ d, 0 < k d) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : planePart q ∈ planeDomain) :
    spacePoint (moebius (-shift) (unradial (planePart (exteriorParam k q))))
      (exteriorParam k q 2 /
        √(scaleSq k (moebius (-shift) (unradial (planePart (exteriorParam k q)))))) = q := by
  obtain ⟨h1, h2⟩ := shift_bounds
  have hs := Real.sqrt_pos.2 (scaleSq_pos hk hq)
  rw [exteriorParam, planePart_spacePoint, spacePoint_two, unradial_radial hq.2.1 hq.2.2,
    (moebius_neg_moebius (by nlinarith) hq.1).2, mul_div_cancel_right₀ _ hs.ne',
    spacePoint_planePart]

/-- The change of coordinates is a local diffeomorphism over its domain. -/
theorem isLocalDiffeomorphAt_exteriorParam (hks : ContDiff ℝ ∞ k) (hk : ∀ d, 0 < k d)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : planePart q ∈ planeDomain) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (exteriorParam k) q := by
  have hP := contDiff_planePart
  have hnhds := (isOpen_planeDomain.preimage hP.continuous).mem_nhds hq
  have hN := contDiff_normSq
  have hT : ∀ w ∈ planeDomain, ContDiffAt ℝ ∞ (moebius shift) w := fun w hw =>
    ContDiffAt.mul (contDiff_id.add contDiff_const).contDiffAt
      ((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).inv hw.1)
        |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => div_eq_mul_inv _ _)
  have hS : ∀ w ∈ planeDomain, ContDiffAt ℝ ∞ (scaleSq k) w := fun w hw => by
    have hd : ContDiffAt ℝ ∞ (fun w => holeDist (moebius shift w)) w :=
      ((hN.contDiffAt.comp w ((hT w hw).sub contDiffAt_const))).div_const _
    have hden : ContDiffAt ℝ ∞ (fun w => denom (normSq (moebius shift w))) w :=
      (contDiffAt_const.mul (hN.contDiffAt.comp w (hT w hw))).add contDiffAt_const
    refine ((contDiffAt_const.mul (hks.contDiffAt.comp w hd)).mul contDiffAt_const).div
      (((hden.pow 2).mul contDiffAt_const).mul
        ((hN.contDiffAt.comp w (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id))).pow 3))
      ?_
    have h1 := hw.2.2
    have h2 := normSq_pos.2 hw.1
    have h3 := chartRadius_spec.1
    positivity
  refine isLocalDiffeomorphAt_of_eventually_leftInverse
    (g := fun p => spacePoint (moebius (-shift) (unradial (planePart p)))
      (p 2 / √(scaleSq k (moebius (-shift) (unradial (planePart p))))))
    ?_ ?_ (Filter.mem_of_superset hnhds fun y hy => leftInverse_exteriorParam hk hy)
  · filter_upwards [hnhds] with y (hy : planePart y ∈ planeDomain)
    have hw := hP.contDiffAt (x := y)
    exact contDiff_spacePoint.contDiffAt.comp y
      (((contDiffAt_radial hy.2.1 hy.2.2).comp y ((hT _ hy).comp y hw)).prodMk
        ((contDiff_piLp_apply 2).contDiffAt.mul
          (((hS _ hy).comp y hw).sqrt (scaleSq_pos hk hy).ne')))
  · obtain ⟨h1, h2⟩ := shift_bounds
    obtain ⟨hne', hinv⟩ := moebius_neg_moebius (show shift ^ 2 < 1 by nlinarith) hq.1
    have hr : planePart (exteriorParam k q) = radial (moebius shift (planePart q)) :=
      planePart_spacePoint _ _
    have hu : DifferentiableAt ℝ (fun p => unradial (planePart p)) (exteriorParam k q) :=
      DifferentiableAt.comp (exteriorParam k q) (g := unradial)
        (hr ▸ differentiableAt_unradial hq.2.1 hq.2.2) ((hP.differentiable (by simp)) _)
    have hw : DifferentiableAt ℝ (fun p => moebius (-shift) (unradial (planePart p)))
        (exteriorParam k q) := by
      refine DifferentiableAt.congr_of_eventuallyEq ((hu.add_const ((-shift : ℝ) : ℂ)).mul
        (((hu.const_mul ((-shift : ℝ) : ℂ)).const_add 1).inv ?_))
        (Filter.Eventually.of_forall fun x => div_eq_mul_inv _ _)
      rw [hr, unradial_radial hq.2.1 hq.2.2]
      exact hne'
    have hval : moebius (-shift) (unradial (planePart (exteriorParam k q))) = planePart q := by
      rw [hr, unradial_radial hq.2.1 hq.2.2, hinv]
    have hsd : DifferentiableAt ℝ
        (fun p => scaleSq k (moebius (-shift) (unradial (planePart p)))) (exteriorParam k q) :=
      DifferentiableAt.comp (exteriorParam k q) (g := scaleSq k)
        (hval ▸ (hS _ hq).differentiableAt (by simp)) hw
    have h6 : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin 3) => p 2) (exteriorParam k q) :=
      by fun_prop
    have h7 := (hsd.sqrt (hval.symm ▸ (scaleSq_pos hk hq).ne')).inv
      (hval.symm ▸ (Real.sqrt_pos.2 (scaleSq_pos hk hq)).ne')
    have h8 : DifferentiableAt ℝ
        (fun p => p 2 / √(scaleSq k (moebius (-shift) (unradial (planePart p)))))
        (exteriorParam k q) := by
      simpa only [div_eq_mul_inv, Pi.mul_def, Pi.inv_def] using h6.mul h7
    exact ((contDiff_spacePoint.differentiable (by simp)) _).comp _ (hw.prodMk h8)

/-- A point is in the tunnel exactly when it is over the disc of the chart and high enough. -/
theorem mem_image_tunnelModel_iff {p : EuclideanSpace ℝ (Fin 3)}
    (h0 : 1 / 9 < normSq (planePart p)) (h1 : normSq (planePart p) < 1) :
    p ∈ flatChart '' tunnelModel ↔ holeDist (unradial (planePart p)) < 5 / 4 ∧
      thickness (planePart p) * tunnelHeight (unradial (planePart p)) ≤ p 2 ^ 2 := by
  have key : ∀ q : EuclideanSpace ℝ (Fin 3), q ∈ tunnelModel ↔
      1 - 2 * cover (bendSq (5 / 4) (normSq (planePart q))) ≤ q 2 ^ 2 := fun q => by
    rw [cover_eq (bendSq_sq_lt (by norm_num) _), unbendSq_bendSq (by norm_num), tunnelModel,
      mem_ofPred_eq, show normSq (planePart q) = q 0 ^ 2 + q 1 ^ 2 by
        simp [normSq_apply, planePart]; ring]
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨hv, hd⟩ := chartBase_dom (planePart q)
    have hA := thickness_chart_pos (planePart q)
    rw [flatChart, planePart_spacePoint, spacePoint_two, unradial_radial hv hd, tunnelHeight,
      holeDist_chartBase, mul_pow, Real.sq_sqrt hA.le, mul_comm _ (thickness _)]
    exact ⟨bendSq_lt (by norm_num) _, mul_le_mul_of_nonneg_left ((key q).1 hq) hA.le⟩
  · rintro ⟨hd, hz⟩
    obtain ⟨-, -, hinv⟩ := radial_unradial h0 h1
    set v := unradial (planePart p)
    set b := unbend (5 / 4) (chartRadius⁻¹ • (v - holeCentre))
    have hlt : ‖chartRadius⁻¹ • (v - (holeCentre : ℂ))‖ ^ 2 < 5 / 4 := by
      rw [Complex.sq_norm, real_smul, map_mul, normSq_ofReal, ← sq, inv_pow, inv_mul_eq_div]
      exact hd
    have hbase : chartBase b = v := by
      rw [chartBase, bend_unbend (by norm_num) hlt, smul_smul,
        mul_inv_cancel₀ chartRadius_spec.1.ne', one_smul, add_sub_cancel]
    have hA : 0 < thickness (planePart p) := mul_pos (by linarith) (by linarith)
    refine ⟨spacePoint b (p 2 / √(thickness (planePart p))), (key _).2 ?_, ?_⟩
    · rw [planePart_spacePoint, spacePoint_two, ← holeDist_chartBase, hbase, div_pow,
        Real.sq_sqrt hA.le, le_div_iff₀ hA, mul_comm]
      exact hz
    · rw [flatChart, planePart_spacePoint, spacePoint_two, hbase, hinv,
        div_mul_cancel₀ _ (Real.sqrt_pos.2 hA).ne', spacePoint_planePart]

/-- The open exterior of the tube with the tunnel, in the coordinates of the solid torus. -/
def openExterior : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | 0 < thickness (planePart p) ∧
    p 2 ^ 2 < thickness (planePart p) * tunnelHeight (unradial (planePart p))}

/-- Positive thickness means lying over the open annulus. -/
theorem annulus_of_thickness_pos {v : ℂ} (h : 0 < thickness v) :
    1 / 9 < normSq v ∧ normSq v < 1 := by
  unfold thickness at h
  constructor <;> by_contra hc <;> nlinarith

/-- The exterior of the tube with the tunnel is the image of the thickened planar domain. -/
theorem compl_union_eq :
    ({y : Knot.SphereTunnel.S3 | y.1 2 ^ 2 + y.1 3 ^ 2 ≤ 1 / 2} ∪
      oneTunnelChart '' tunnelModel)ᶜ = torusMap '' openExterior := by
  ext y
  simp only [mem_compl_iff, mem_union, mem_ofPred_eq, not_or, not_le]
  constructor
  · rintro ⟨hy, htun⟩
    obtain ⟨p, hp, rfl⟩ := exists_torusMap_eq hy
    have hz : p 2 ^ 2 < thickness (planePart p) :=
      not_le.1 fun h => absurd ((torusMap_mem_tube hp).2 h) (not_le.2 hy)
    have hA : 0 < thickness (planePart p) := lt_of_le_of_lt (sq_nonneg _) hz
    refine ⟨p, ⟨hA, ?_⟩, rfl⟩
    obtain ⟨h0, h1⟩ := annulus_of_thickness_pos hA
    by_cases hd : holeDist (unradial (planePart p)) < 5 / 4
    · exact not_le.1 fun hle => htun (by
        rw [oneTunnelChart, image_comp]
        exact mem_image_of_mem _ ((mem_image_tunnelModel_iff h0 h1).2 ⟨hd, hle⟩))
    · rw [tunnelHeight, cover_eq_zero (by linarith [not_lt.1 hd]), mul_zero, sub_zero, mul_one]
      exact hz
  · rintro ⟨p, ⟨hA, hz⟩, rfl⟩
    obtain ⟨h0, h1⟩ := annulus_of_thickness_pos hA
    have hp : 0 < normSq (planePart p) := by linarith
    have hle : tunnelHeight (unradial (planePart p)) ≤ 1 := by
      unfold tunnelHeight
      linarith [(cover_mem_Icc (holeDist (unradial (planePart p)))).1]
    refine ⟨not_le.1 fun h => ?_, ?_⟩
    · nlinarith [(torusMap_mem_tube hp).1 h]
    · rintro ⟨q, hq, he⟩
      obtain rfl := injOn_torusMap (flatChart_dom q) hp he
      exact absurd ((mem_image_tunnelModel_iff h0 h1).1 (mem_image_of_mem _ hq)).2 (not_le.2 hz)

/-- The change of coordinates carries the interior of the standard handlebody onto it. -/
theorem image_interior_eq (hk : ∀ d, 0 < k d)
    (hkf : ∀ d, 1 - 2 * cover d = k d * (d - bendSq (5 / 4) (1 / 2))) :
    exteriorParam k '' interior (smoothHandlebody 2) = openExterior := by
  obtain ⟨hμ1, hμ2⟩ := shift_bounds
  obtain ⟨hα1, hα2⟩ := slope_bounds
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hq' := interior_subset hq
    have hdom := planeDomain_of_mem hq'
    rw [interior_smoothHandlebody] at hq
    have hlt : q 2 ^ 2 < Surface.StandardModel.profile 2 (q 0) (q 1) := sub_neg.1 hq
    rw [← (planePart_re_im q).1, ← (planePart_re_im q).2] at hlt
    have hs := scaleSq_pos hk hdom
    have key := thickness_mul_tunnelHeight hkf hdom
    obtain ⟨hu, hh⟩ := Surface.StandardModel.profile_nonneg_iff.1 ((sq_nonneg _).trans hq')
    have hne : Surface.StandardModel.profile 2 (q 0) (q 1) ≠ 0 := by
      rw [← (planePart_re_im q).1, ← (planePart_re_im q).2]
      exact ((sq_nonneg _).trans_lt hlt).ne'
    rw [Surface.StandardModel.profile_eq, mul_ne_zero_iff, Fin.prod_univ_two, mul_ne_zero_iff]
      at hne
    refine ⟨?_, ?_⟩
    · rw [exteriorParam, planePart_spacePoint, thickness_radial hdom.2.1 hdom.2.2]
      refine div_pos (mul_pos (div_pos (by nlinarith) (by norm_num)) (mul_pos ?_ ?_))
        (pow_pos hdom.2.2 2)
      · rw [normSq_sub_one_moebius hdom.1]
        refine div_pos (mul_pos (by nlinarith) ?_) (normSq_pos.2 hdom.1)
        have := hu.lt_of_ne' hne.1
        simp [normSq_apply, planePart]
        linarith
      · rw [(holes_moebius hdom.1).1]
        refine div_pos (mul_pos (div_pos (pow_pos (by nlinarith) 2)
          (mul_pos (by linarith) (by linarith))) ?_) (normSq_pos.2 hdom.1)
        have := (hh 0).lt_of_ne' hne.2.1
        simp [Surface.StandardModel.hole] at this
        simp [circleFn, normSq_apply, planePart]
        linarith
    · rw [exteriorParam, planePart_spacePoint, spacePoint_two,
        unradial_radial hdom.2.1 hdom.2.2, key, mul_pow, Real.sq_sqrt hs.le, mul_comm]
      exact mul_lt_mul_of_pos_left hlt hs
  · rintro ⟨hA, hz⟩
    obtain ⟨h0, h1⟩ := annulus_of_thickness_pos hA
    obtain ⟨hlo, hhi, hinv⟩ := radial_unradial h0 h1
    set v := unradial (planePart p)
    have hne : 1 + ((-shift : ℝ) : ℂ) * v ≠ 0 := fun h => by
      have h' : ((-shift : ℝ) : ℂ) * v = -1 := by linear_combination h
      have := congrArg normSq h'
      rw [map_mul, normSq_ofReal, normSq_neg, map_one] at this
      nlinarith [normSq_nonneg v]
    obtain ⟨hw, hwv⟩ := moebius_neg_moebius (μ := -shift) (by nlinarith) hne
    rw [neg_neg] at hw hwv
    set w := moebius (-shift) v
    have hdom : w ∈ planeDomain :=
      ⟨hw, hwv.symm ▸ (lt_of_le_of_lt (sq_nonneg _) hlo),
        hwv.symm ▸ denom_pos_of_le_one hhi.le⟩
    have hs := scaleSq_pos hk hdom
    have key := thickness_mul_tunnelHeight hkf hdom
    rw [hwv, hinv] at key
    refine ⟨spacePoint w (p 2 / √(scaleSq k w)), ?_, ?_⟩
    · rw [interior_smoothHandlebody]
      refine (sub_neg (α := ℝ)).2 ?_
      rw [key, mul_comm, ← div_lt_iff₀ hs] at hz
      simpa [spacePoint, div_pow, Real.sq_sqrt hs.le] using hz
    · rw [exteriorParam, planePart_spacePoint, spacePoint_two, hwv, hinv,
        div_mul_cancel₀ _ (Real.sqrt_pos.2 hs).ne', spacePoint_planePart]

/-- **The exterior of the great circle with one tunnel is a handlebody of genus two.** -/
theorem isSmoothHandlebody_closure_compl :
    IsSmoothHandlebody 2 (closure ({y : Knot.SphereTunnel.S3 | y.1 2 ^ 2 + y.1 3 ^ 2 ≤ 1 / 2} ∪
      oneTunnelChart '' tunnelModel)ᶜ) := by
  obtain ⟨k, hks, hk, hkf⟩ := exists_tunnelFactor
  have hpos : ∀ q ∈ smoothHandlebody 2, 0 < normSq (planePart (exteriorParam k q)) :=
    fun q hq => by
      obtain ⟨-, hv, hd⟩ := planeDomain_of_mem hq
      rw [exteriorParam, planePart_spacePoint, normSq_radial hv hd]
      exact level_pos hv hd
  set F := torusMap ∘ exteriorParam k
  have hF : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ F (smoothHandlebody 2) := fun q =>
    (isLocalDiffeomorphAt_exteriorParam hks hk (planeDomain_of_mem q.2)).comp _ _
      (isLocalDiffeomorphAt_torusMap (hpos q q.2))
  have hinj : InjOn F (smoothHandlebody 2) := fun p hp q hq h => by
    have h' := injOn_torusMap (hpos p hp) (hpos q hq) h
    rw [← leftInverse_exteriorParam hk (planeDomain_of_mem hp), h',
      leftInverse_exteriorParam hk (planeDomain_of_mem hq)]
  refine ⟨F, hF, hinj, ?_⟩
  have hint : F '' interior (smoothHandlebody 2) = torusMap '' openExterior := by
    rw [image_comp, image_interior_eq hk hkf]
  rw [compl_union_eq, ← hint]
  refine subset_antisymm ?_ (closure_minimal (image_mono interior_subset)
    ((isCompact_smoothHandlebody 2).image_of_continuousOn hF.contMDiffOn.continuousOn).isClosed)
  rintro _ ⟨q, hq, rfl⟩
  exact mem_closure_image (hF ⟨q, hq⟩).contMDiffAt.continuousAt
    (subset_closure_interior_smoothHandlebody 2 hq)

end Manifold3.TunnelOne
