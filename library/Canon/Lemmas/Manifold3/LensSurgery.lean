/-
The lens space `L(4, 1)` as the result of surgery on the great circle of the 3-sphere.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Canon.Manifold3.OrientedSurgery
import Canon.Lemmas.Manifold3.UnknotSurgery
import Canon.Lemmas.Manifold3.LensFundamentalCycle
import Canon.Lemmas.Manifold3.OrientedSurgery
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.OpensSummand
import Canon.Lemmas.Manifold.Orientation.OpensExtend

/-!
# The lens space `L(4, 1)` as a surgery on the great circle

The 3-sphere is the unit sphere of `ℝ⁴ = ℂ²`, the great circle is the set of its points `(z, 0)`,
and the lens space `L(4, 1)` is the orbit space of the sphere under `(z, w) ↦ (i z, i w)`, which
is left multiplication by the quaternion `i`
(`Manifold3.SphereQuotient Quaternion.quarterSubgroup`).  It is oriented by the sphere.

Off the great circle, the map `(z, w) ↦ (z (w/|w|)⁻¹, |w| (w/|w|)⁴)` of the sphere into itself is
constant on the orbits, and it identifies the complement of the circle `w = 0` in the lens space
with the complement of the great circle in the sphere.  Its inverse `e` sends `(z, w)` to the
class of `(z β, |w| β)` for any fourth root `β` of `w/|w|`.  In the coordinates
`(t, ω) ↦ (e^{it}, e^{ikt} ω) / √(1 + |ω|²)` of the `k` times twisted tube, the point with
coordinates `(θ, e^{u - it})` of the tube with `k = -4` goes under `e` to the class of the point
with coordinates `(-t/4, e^{u - iθ})` of the tube with `k = 1`: a parallel of the `-4` times
twisted tube bounds a disc in the lens space.

These are the data which exhibit the lens space, with the orientation from the sphere, as the
result of the surgery on the great circle along the parallel of the `-4` times twisted tube.

The map `e` preserves orientation.  No derivative is computed for this: the map which multiplies
the angle of `w` by four is the square of the map which doubles it, and a map of a connected
manifold with invertible differential either preserves or reverses orientation.

## Main results

* `Manifold3.LensSurgery.lensMap`: the map `e`, on the whole sphere.
* `Manifold3.LensSurgery.isOpenEmbedding_lensMap`, `Manifold3.LensSurgery.contMDiff_lensMap`,
  `Manifold3.LensSurgery.preserves_lensMap`: on the complement of the great circle it is a smooth
  open embedding which preserves orientation.
* `Manifold3.LensSurgery.isOrientedDehnSurgery_lens`: the lens space `L(4, 1)` with the
  orientation from the sphere is the result of the surgery with coefficient `0 / 1` on the great
  circle, for the `-4` times twisted tube.
-/

open scoped Manifold ContDiff Quaternion
open Metric

noncomputable section

namespace Manifold3.LensSurgery

open Knot.SphereTube Manifold3.UnknotSurgery

/-! ### Complex coordinates -/

/-- Two points of `ℝ⁴ = ℂ²` with the same complex coordinates are equal. -/
theorem ext_coords {y y' : EuclideanSpace ℝ (Fin 4)} (hz : zCoord y = zCoord y')
    (hw : wCoord y = wCoord y') :
    y = y' := by
  rw [← ofCoords_zCoord_wCoord y, ← ofCoords_zCoord_wCoord y', hz, hw]

/-- The first complex coordinate of the opposite point. -/
theorem zCoord_neg (y : EuclideanSpace ℝ (Fin 4)) : zCoord (-y) = -zCoord y := by
  apply Complex.ext <;> simp [zCoord]

/-- The second complex coordinate of the opposite point. -/
theorem wCoord_neg (y : EuclideanSpace ℝ (Fin 4)) : wCoord (-y) = -wCoord y := by
  apply Complex.ext <;> simp [wCoord]

/-- Left multiplication by the quaternion `i` multiplies the first complex coordinate by `i`. -/
theorem zCoord_coordMulLeftI (y : EuclideanSpace ℝ (Fin 4)) :
    zCoord (coordMulLeftI y) = Complex.I * zCoord y := by
  apply Complex.ext <;> simp [zCoord, coordMulLeftI_apply_zero, coordMulLeftI_apply_one]

/-- Left multiplication by the quaternion `i` multiplies the second complex coordinate by `i`. -/
theorem wCoord_coordMulLeftI (y : EuclideanSpace ℝ (Fin 4)) :
    wCoord (coordMulLeftI y) = Complex.I * wCoord y := by
  apply Complex.ext <;> simp [wCoord, coordMulLeftI_apply_two, coordMulLeftI_apply_three]

/-- The phase of a product with a complex number of modulus one. -/
theorem phase_mul_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) (w : ℂ) : phase (w * u) = phase w * u := by
  unfold phase
  rw [norm_mul, hu, mul_one, mul_div_right_comm]

/-- A complex number of modulus one is its own phase. -/
theorem phase_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) : phase u = u := by
  unfold phase
  rw [hu, Complex.ofReal_one, div_one]

/-- A complex number is its modulus times its phase. -/
theorem norm_mul_phase (w : ℂ) : (‖w‖ : ℂ) * phase w = w := by
  unfold phase
  by_cases hw : w = 0
  · simp [hw]
  · rw [mul_div_cancel₀]
    exact_mod_cast norm_ne_zero_iff.2 hw

/-- Complex numbers with the same fourth power differ by a power of `i`. -/
theorem eq_or_of_pow_four_eq {a b : ℂ} (h : a ^ 4 = b ^ 4) :
    a = b ∨ a = Complex.I * b ∨ a = -b ∨ a = -(Complex.I * b) := by
  have h1 : (a - b) * (a - Complex.I * b) * (a + b) * (a + Complex.I * b) = 0 := by
    have h2 : (a - b) * (a - Complex.I * b) * (a + b) * (a + Complex.I * b) = a ^ 4 - b ^ 4 := by
      linear_combination (b ^ 4 - a ^ 2 * b ^ 2) * Complex.I_sq
    rw [h2, h, sub_self]
  rcases mul_eq_zero.1 h1 with h3 | h3
  · rcases mul_eq_zero.1 h3 with h4 | h4
    · rcases mul_eq_zero.1 h4 with h5 | h5
      · exact Or.inl (sub_eq_zero.1 h5)
      · exact Or.inr (Or.inl (sub_eq_zero.1 h5))
    · exact Or.inr (Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h4)))
  · exact Or.inr (Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h3)))

/-! ### Doubling the angle of the second coordinate -/

/-- The map of `ℝ⁴ = ℂ²` which doubles the angle of the second complex coordinate:
`(z, w) ↦ (z, w · w/|w|)`. -/
def doubleFun (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  ofCoords (zCoord y) (wCoord y * phase (wCoord y))

/-- Doubling the angle does not change the first complex coordinate. -/
theorem zCoord_doubleFun (y : EuclideanSpace ℝ (Fin 4)) : zCoord (doubleFun y) = zCoord y :=
  zCoord_ofCoords _ _

/-- The second complex coordinate after doubling the angle. -/
theorem wCoord_doubleFun (y : EuclideanSpace ℝ (Fin 4)) :
    wCoord (doubleFun y) = wCoord y * phase (wCoord y) :=
  wCoord_ofCoords _ _

/-- Doubling the angle does not change the norm of a point whose second complex coordinate is
not zero. -/
theorem norm_doubleFun {y : EuclideanSpace ℝ (Fin 4)} (hy : wCoord y ≠ 0) :
    ‖doubleFun y‖ = ‖y‖ := by
  have h : ‖doubleFun y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq y, zCoord_doubleFun, wCoord_doubleFun, norm_mul, norm_phase hy,
      mul_one]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- Doubling the angle is smooth on the set of points whose second complex coordinate is not
zero. -/
theorem contDiffOn_doubleFun : ContDiffOn ℝ ∞ doubleFun {y | wCoord y ≠ 0} := by
  unfold doubleFun
  apply contDiff_ofCoords
  · exact contDiff_zCoord.contDiffOn
  · apply contDiff_wCoord.contDiffOn.mul
    intro y hy
    exact ((contDiffAt_phase hy).comp y contDiff_wCoord.contDiffAt).contDiffWithinAt

/-- Doubling the angle maps the complement of the great circle into the 3-sphere. -/
theorem doubleFun_mem_sphere (x : greatCircle.complement) :
    doubleFun ((x : S3) : EuclideanSpace ℝ (Fin 4)) ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_doubleFun (wCoord_ne_zero x), norm_coe_S3]

/-- Doubling the angle of the second coordinate, as a map of the complement of the great circle
into the 3-sphere. -/
def doubleMap : greatCircle.complement → S3 :=
  Set.codRestrict
      (fun x : greatCircle.complement => doubleFun ((x : S3) : EuclideanSpace ℝ (Fin 4)))
    (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) doubleFun_mem_sphere

/-- The point of `ℝ⁴` underlying the image of a point under the doubling of the angle. -/
theorem coe_doubleMap (x : greatCircle.complement) :
    ((doubleMap x : S3) : EuclideanSpace ℝ (Fin 4)) =
        doubleFun ((x : S3) : EuclideanSpace ℝ (Fin 4)) := rfl

/-- Doubling the angle maps the complement of the great circle into itself. -/
theorem doubleMap_mem_complement (x : greatCircle.complement) :
    doubleMap x ∈ greatCircle.complement := by
  rw [mem_complement_greatCircle, coe_doubleMap, wCoord_doubleFun]
  exact mul_ne_zero (wCoord_ne_zero x) (phase_ne_zero (wCoord_ne_zero x))

/-- Doubling the angle of the second coordinate, as a self-map of the complement of the great
circle. -/
def doubleSelf (x : greatCircle.complement) : greatCircle.complement :=
  ⟨doubleMap x, doubleMap_mem_complement x⟩

/-- Doubling the angle does not change the first complex coordinate. -/
theorem zCoord_doubleSelf (x : greatCircle.complement) :
    zCoord (((doubleSelf x : greatCircle.complement) : S3) : EuclideanSpace ℝ (Fin 4)) =
        zCoord ((x : S3) : EuclideanSpace ℝ (Fin 4)) :=
  zCoord_doubleFun _

/-- The second complex coordinate after doubling the angle. -/
theorem wCoord_doubleSelf (x : greatCircle.complement) :
    wCoord (((doubleSelf x : greatCircle.complement) : S3) : EuclideanSpace ℝ (Fin 4)) =
      wCoord ((x : S3) : EuclideanSpace ℝ (Fin 4)) *
          phase (wCoord ((x : S3) : EuclideanSpace ℝ (Fin 4))) :=
  wCoord_doubleFun _

/-- Doubling the angle is a smooth map of the complement of the great circle into the
3-sphere. -/
theorem contMDiff_doubleMap : ContMDiff (𝓡 3) (𝓡 3) ∞ doubleMap := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      doubleFun {y | wCoord y ≠ 0} :=
    contDiffOn_doubleFun.contMDiffOn
  have h2 : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      (fun x : greatCircle.complement => ((x : S3) : EuclideanSpace ℝ (Fin 4))) :=
    (contMDiff_coe_sphere (m := ∞)).comp contMDiff_subtype_val
  have h3 : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      (fun x : greatCircle.complement => doubleFun ((x : S3) : EuclideanSpace ℝ (Fin 4))) :=
    h1.comp_contMDiff h2 fun x => wCoord_ne_zero x
  exact h3.codRestrict_sphere _

/-- Doubling the angle is a smooth self-map of the complement of the great circle. -/
theorem contMDiff_doubleSelf : ContMDiff (𝓡 3) (𝓡 3) ∞ doubleSelf := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact contMDiff_doubleMap

/-! ### The covering of the complement of the great circle by itself -/

/-- The map `(z, w) ↦ (z (w/|w|)⁻¹, |w| (w/|w|)⁴)` of the complement of the great circle onto
itself: the twist, followed by two doublings of the angle of the second coordinate. -/
def coverSelf (x : greatCircle.complement) : greatCircle.complement :=
  doubleSelf (doubleSelf (twistSelf 1 x))

/-- The covering of the complement of the great circle by itself is smooth. -/
theorem contMDiff_coverSelf : ContMDiff (𝓡 3) (𝓡 3) ∞ coverSelf :=
  contMDiff_doubleSelf.comp (contMDiff_doubleSelf.comp (contMDiff_twistSelf 1))

/-- The first complex coordinate of the image of a point under the covering. -/
theorem zCoord_coverSelf (x : greatCircle.complement) :
    zCoord (((coverSelf x : greatCircle.complement) : S3) : EuclideanSpace ℝ (Fin 4)) =
      zCoord ((x : S3) : EuclideanSpace ℝ (Fin 4)) *
          (phase (wCoord ((x : S3) : EuclideanSpace ℝ (Fin 4))))⁻¹ := by
  unfold coverSelf
  rw [zCoord_doubleSelf, zCoord_doubleSelf]
  change zCoord (twistFun 1 ((x : S3) : EuclideanSpace ℝ (Fin 4))) = _
  rw [zCoord_twistFun, zpow_neg, zpow_one]

/-- The second complex coordinate of the image of a point under the covering. -/
theorem wCoord_coverSelf (x : greatCircle.complement) :
    wCoord (((coverSelf x : greatCircle.complement) : S3) : EuclideanSpace ℝ (Fin 4)) =
      wCoord ((x : S3) : EuclideanSpace ℝ (Fin 4)) *
          phase (wCoord ((x : S3) : EuclideanSpace ℝ (Fin 4))) ^ 3 := by
  have hw : wCoord (((twistSelf 1 x : greatCircle.complement) : S3) : EuclideanSpace ℝ (Fin 4)) =
      wCoord ((x : S3) : EuclideanSpace ℝ (Fin 4)) := wCoord_twistFun 1 _
  unfold coverSelf
  rw [wCoord_doubleSelf, wCoord_doubleSelf, hw,
    phase_mul_of_norm_eq_one (norm_phase (wCoord_ne_zero x))]
  ring

/-! ### Fourth roots of the phase -/

/-- The point `(z β, |w| β)` of `ℝ⁴ = ℂ²`, for a point `(z, w)` and a complex number `β`. -/
def rootFun (β : ℂ) (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  ofCoords (zCoord y * β) ((‖wCoord y‖ : ℂ) * β)

/-- The first complex coordinate of the point `(z β, |w| β)`. -/
theorem zCoord_rootFun (β : ℂ) (y : EuclideanSpace ℝ (Fin 4)) :
    zCoord (rootFun β y) = zCoord y * β :=
  zCoord_ofCoords _ _

/-- The second complex coordinate of the point `(z β, |w| β)`. -/
theorem wCoord_rootFun (β : ℂ) (y : EuclideanSpace ℝ (Fin 4)) :
    wCoord (rootFun β y) = (‖wCoord y‖ : ℂ) * β :=
  wCoord_ofCoords _ _

/-- For `β` of modulus one the point `(z β, |w| β)` has the norm of `(z, w)`. -/
theorem norm_rootFun {β : ℂ} (hβ : ‖β‖ = 1) (y : EuclideanSpace ℝ (Fin 4)) :
    ‖rootFun β y‖ = ‖y‖ := by
  have h : ‖rootFun β y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq y, zCoord_rootFun, wCoord_rootFun, norm_mul, norm_mul, hβ,
      mul_one, mul_one, Complex.norm_real, norm_norm]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- Multiplying `β` by `i` multiplies the point `(z β, |w| β)` by the quaternion `i`. -/
theorem rootFun_I_mul (β : ℂ) (y : EuclideanSpace ℝ (Fin 4)) :
    rootFun (Complex.I * β) y = coordMulLeftI (rootFun β y) := by
  apply ext_coords
  · rw [zCoord_coordMulLeftI, zCoord_rootFun, zCoord_rootFun]
    ring
  · rw [wCoord_coordMulLeftI, wCoord_rootFun, wCoord_rootFun]
    ring

/-- Replacing `β` by `-β` replaces the point `(z β, |w| β)` by its opposite. -/
theorem rootFun_neg (β : ℂ) (y : EuclideanSpace ℝ (Fin 4)) : rootFun (-β) y = -rootFun β y := by
  apply ext_coords
  · rw [zCoord_neg, zCoord_rootFun, zCoord_rootFun, mul_neg]
  · rw [wCoord_neg, wCoord_rootFun, wCoord_rootFun, mul_neg]

/-- The point `(z β, |w| β)` of the 3-sphere, for a point `(z, w)` of the sphere and a complex
number `β` of modulus one. -/
def rootPt (β : Circle) (x : S3) : S3 :=
  ⟨rootFun β x, by rw [mem_sphere_zero_iff_norm, norm_rootFun β.norm_coe, norm_coe_S3]⟩

/-- The point of `ℝ⁴` underlying the point `(z β, |w| β)` of the sphere. -/
theorem coe_rootPt (β : Circle) (x : S3) :
    ((rootPt β x : S3) : EuclideanSpace ℝ (Fin 4)) = rootFun β x := rfl

/-- The class in the lens space of the point `(z β, |w| β)` depends only on `β⁴`. -/
theorem sphereCover_rootPt_eq {β β' : Circle} (h : (β' : ℂ) ^ 4 = (β : ℂ) ^ 4) (x : S3) :
    sphereCover Quaternion.quarterSubgroup (rootPt β' x) =
      sphereCover Quaternion.quarterSubgroup (rootPt β x) := by
  refine (sphereCover_quarterSubgroup_eq_iff.2 ?_).symm
  rcases eq_or_of_pow_four_eq h with h1 | h1 | h1 | h1
  · exact Or.inl (congrArg (fun γ => rootPt γ x) (Circle.ext h1))
  · refine Or.inr (Or.inl (Subtype.ext ?_))
    rw [coe_sphereMulLeftI, coe_rootPt, coe_rootPt, h1, rootFun_I_mul]
  · refine Or.inr (Or.inr (Or.inl (Subtype.ext ?_)))
    rw [coe_neg_sphere, coe_rootPt, coe_rootPt, h1, rootFun_neg]
  · refine Or.inr (Or.inr (Or.inr (Subtype.ext ?_)))
    rw [coe_neg_sphere, coe_sphereMulLeftI, coe_rootPt, coe_rootPt, h1, rootFun_neg,
      rootFun_I_mul]

/-- A fourth root of the phase of a complex number: for `c` of modulus one,
`rootBranch c w = c · exp (i · arg (w · conj (c⁴)) / 4)`.  It is smooth in `w` where `w / c⁴` is
not a negative real number. -/
def rootBranch (c : Circle) (w : ℂ) : Circle :=
  c * Circle.exp (Complex.arg (w * (starRingEnd ℂ) ((c : ℂ) ^ 4)) / 4)

/-- The fourth power of `rootBranch c w` is the phase of `w`. -/
theorem rootBranch_pow (c : Circle) {w : ℂ} (hw : w ≠ 0) :
    ((rootBranch c w : Circle) : ℂ) ^ 4 = phase w := by
  have hc4 : ‖(c : ℂ) ^ 4‖ = 1 := by rw [norm_pow, Circle.norm_coe, one_pow]
  have hcc : (c : ℂ) ^ 4 * (starRingEnd ℂ) ((c : ℂ) ^ 4) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc4]
    norm_num
  have hconj : ‖(starRingEnd ℂ) ((c : ℂ) ^ 4)‖ = 1 := by rw [Complex.norm_conj, hc4]
  set v : ℂ := w * (starRingEnd ℂ) ((c : ℂ) ^ 4) with hv
  have h1 : Complex.exp ((Complex.arg v : ℂ) * Complex.I) = phase v := by
    have h2 := norm_mul_phase v
    have h3 := Complex.norm_mul_exp_arg_mul_I v
    have hv0 : v ≠ 0 := mul_ne_zero hw (norm_ne_zero_iff.1 (by rw [hconj]; exact one_ne_zero))
    have hvn : ((‖v‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hv0
    exact mul_left_cancel₀ hvn (h3.trans h2.symm)
  have h4 : ((4 : ℕ) : ℂ) * (((Complex.arg v / 4 : ℝ) : ℂ) * Complex.I) =
      (Complex.arg v : ℂ) * Complex.I := by
    push_cast
    ring
  unfold rootBranch
  rw [Circle.coe_mul, Circle.coe_exp, mul_pow, ← Complex.exp_nat_mul, h4, h1, hv,
    phase_mul_of_norm_eq_one hconj, mul_comm (phase w), ← mul_assoc, hcc, one_mul]

/-- The fourth root `rootBranch c w` of the phase is a smooth function of `w` where
`w · conj (c⁴)` is not a negative real number. -/
theorem contDiffAt_rootBranch (c : Circle) {w : ℂ}
    (h : w * (starRingEnd ℂ) ((c : ℂ) ^ 4) ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ (fun w : ℂ => ((rootBranch c w : Circle) : ℂ)) w := by
  have h0 : (fun w : ℂ => ((rootBranch c w : Circle) : ℂ)) = fun w : ℂ =>
      (c : ℂ) * Complex.exp ((((Complex.log (w * (starRingEnd ℂ) ((c : ℂ) ^ 4))).im / 4 : ℝ) : ℂ) *
        Complex.I) := by
    funext w
    unfold rootBranch
    rw [Circle.coe_mul, Circle.coe_exp, Complex.log_im]
  rw [h0]
  have h1 : ContDiffAt ℝ ∞ (fun w : ℂ => w * (starRingEnd ℂ) ((c : ℂ) ^ 4)) w :=
    contDiffAt_id.mul contDiffAt_const
  have h2 : ContDiffAt ℝ ∞ Complex.log (w * (starRingEnd ℂ) ((c : ℂ) ^ 4)) :=
    (Complex.contDiffAt_log h).restrict_scalars ℝ
  have h3 : ContDiffAt ℝ ∞ (fun w : ℂ => Complex.log (w * (starRingEnd ℂ) ((c : ℂ) ^ 4))) w :=
    ContDiffAt.comp (g := Complex.log) (f := fun w : ℂ => w * (starRingEnd ℂ) ((c : ℂ) ^ 4)) w h2 h1
  have h4 : ContDiffAt ℝ ∞
      (fun w : ℂ => (((Complex.log (w * (starRingEnd ℂ) ((c : ℂ) ^ 4))).im / 4 : ℝ) : ℂ)) w :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp w
      ((Complex.imCLM.contDiff.contDiffAt.comp w h3).div_const 4)
  exact contDiffAt_const.mul (Complex.contDiff_exp.contDiffAt.comp w (h4.mul contDiffAt_const))

/-! ### The map of the complement of the great circle into the lens space -/

/-- The point `(z β, |w| β)` of `ℝ⁴ = ℂ²` for the fourth root `β = rootBranch c w` of the phase
of `w`. -/
def secFun (c : Circle) (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  rootFun (rootBranch c (wCoord y)) y

/-- The map `(z, w) ↦ (z β, |w| β)`, with `β = rootBranch c w`, is smooth where `w · conj (c⁴)` is
not a negative real number. -/
theorem contDiffOn_secFun (c : Circle) :
    ContDiffOn ℝ ∞ (secFun c)
      {y | wCoord y * (starRingEnd ℂ) ((c : ℂ) ^ 4) ∈ Complex.slitPlane} := by
  have hr : ∀ y : EuclideanSpace ℝ (Fin 4),
      wCoord y * (starRingEnd ℂ) ((c : ℂ) ^ 4) ∈ Complex.slitPlane →
      ContDiffAt ℝ ∞
        (fun y : EuclideanSpace ℝ (Fin 4) => ((rootBranch c (wCoord y) : Circle) : ℂ)) y :=
    fun y hy =>
    ContDiffAt.comp (g := fun w : ℂ => ((rootBranch c w : Circle) : ℂ)) (f := wCoord) y
      (contDiffAt_rootBranch c hy) contDiff_wCoord.contDiffAt
  unfold secFun rootFun
  apply contDiff_ofCoords
  · exact contDiff_zCoord.contDiffOn.mul fun y hy => (hr y hy).contDiffWithinAt
  · intro y hy
    have hw : wCoord y ≠ 0 := by
      intro h0
      have hy' : wCoord y * (starRingEnd ℂ) ((c : ℂ) ^ 4) ∈ Complex.slitPlane := hy
      rw [h0, zero_mul] at hy'
      exact Complex.zero_notMem_slitPlane hy'
    have h1 : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 4) => ((‖wCoord y‖ : ℝ) : ℂ)) y :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp y
        ((contDiffAt_norm ℝ hw).comp y contDiff_wCoord.contDiffAt)
    exact (h1.mul (hr y hy)).contDiffWithinAt

/-- The open set of the points `(z, w)` of the 3-sphere for which `w · conj (c⁴)` is not a
negative real number. -/
def branchOpens (c : Circle) : TopologicalSpace.Opens S3 :=
  ⟨{x | wCoord (x : EuclideanSpace ℝ (Fin 4)) * (starRingEnd ℂ) ((c : ℂ) ^ 4) ∈ Complex.slitPlane},
    Complex.isOpen_slitPlane.preimage
      ((contDiff_wCoord.continuous.comp continuous_subtype_val).mul continuous_const)⟩

/-- The map `(z, w) ↦ (z β, |w| β)` of the 3-sphere, with `β = rootBranch c w`, is smooth where
`w · conj (c⁴)` is not a negative real number. -/
theorem contMDiffAt_rootPt_rootBranch (c : Circle) {x : S3} (hx : x ∈ branchOpens c) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞
        (fun x : S3 => rootPt (rootBranch c (wCoord (x : EuclideanSpace ℝ (Fin 4)))) x) x := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ (secFun c)
      {y | wCoord y * (starRingEnd ℂ) ((c : ℂ) ^ 4) ∈ Complex.slitPlane} :=
    (contDiffOn_secFun c).contMDiffOn
  have h2 : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      (fun x : branchOpens c => ((x : S3) : EuclideanSpace ℝ (Fin 4))) :=
    (contMDiff_coe_sphere (m := ∞)).comp contMDiff_subtype_val
  have h3 : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      (fun x : branchOpens c => secFun c ((x : S3) : EuclideanSpace ℝ (Fin 4))) :=
    h1.comp_contMDiff h2 fun x => x.2
  have h4 : ContMDiff (𝓡 3) (𝓡 3) ∞
      (fun x : branchOpens c =>
          rootPt (rootBranch c (wCoord ((x : S3) : EuclideanSpace ℝ (Fin 4)))) (x : S3)) :=
    h3.codRestrict_sphere fun x =>
        (rootPt (rootBranch c (wCoord ((x : S3) : EuclideanSpace ℝ (Fin 4)))) (x : S3)).2
  exact Manifold.contMDiffAt_of_eq_on_opens h4 (fun y => rfl) ⟨x, hx⟩

/-- The map of the 3-sphere into the lens space `L(4, 1)` which sends `(z, w)` to the class of
`(z β, |w| β)`, where `β = exp (i · arg w / 4)` is a fourth root of the phase of `w`.  Off the
great circle `w = 0` the class is the same for every fourth root of the phase. -/
def lensMap (x : S3) : SphereQuotient Quaternion.quarterSubgroup :=
  sphereCover Quaternion.quarterSubgroup
      (rootPt (rootBranch 1 (wCoord (x : EuclideanSpace ℝ (Fin 4)))) x)

/-- Off the great circle, the image of `(z, w)` in the lens space is the class of `(z β, |w| β)`
for every fourth root `β` of the phase of `w`. -/
theorem lensMap_eq {x : S3} (hx : wCoord (x : EuclideanSpace ℝ (Fin 4)) ≠ 0) {β : Circle}
    (hβ : (β : ℂ) ^ 4 = phase (wCoord (x : EuclideanSpace ℝ (Fin 4)))) :
    lensMap x = sphereCover Quaternion.quarterSubgroup (rootPt β x) :=
  sphereCover_rootPt_eq ((rootBranch_pow 1 hx).trans hβ.symm) x

/-- Off the great circle the map into the lens space is smooth. -/
theorem contMDiffAt_lensMap {x : S3} (hx : wCoord (x : EuclideanSpace ℝ (Fin 4)) ≠ 0) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ lensMap x := by
  set c : Circle := rootBranch 1 (wCoord (x : EuclideanSpace ℝ (Fin 4))) with hc
  have hmem : x ∈ branchOpens c := by
    change wCoord (x : EuclideanSpace ℝ (Fin 4)) * (starRingEnd ℂ) ((c : ℂ) ^ 4) ∈ Complex.slitPlane
    have h1 : wCoord (x : EuclideanSpace ℝ (Fin 4)) * (starRingEnd ℂ) ((c : ℂ) ^ 4) =
        (‖wCoord (x : EuclideanSpace ℝ (Fin 4))‖ : ℂ) := by
      rw [hc, rootBranch_pow 1 hx]
      nth_rewrite 1 [← norm_mul_phase (wCoord (x : EuclideanSpace ℝ (Fin 4)))]
      rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_phase hx]
      norm_num
    rw [h1, Complex.ofReal_mem_slitPlane]
    exact norm_pos_iff.2 hx
  have h2 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun y : S3 =>
      sphereCover Quaternion.quarterSubgroup
          (rootPt (rootBranch c (wCoord (y : EuclideanSpace ℝ (Fin 4)))) y)) x :=
    (((contMDiff_sphereCover Quaternion.quarterSubgroup).of_le le_top).contMDiffAt).comp x
      (contMDiffAt_rootPt_rootBranch c hmem)
  refine h2.congr_of_eventuallyEq ?_
  have hopen : IsOpen {y : S3 | wCoord (y : EuclideanSpace ℝ (Fin 4)) ≠ 0} :=
    isOpen_ne_fun (contDiff_wCoord.continuous.comp continuous_subtype_val) continuous_const
  filter_upwards [hopen.mem_nhds hx] with y hy
  exact lensMap_eq hy (rootBranch_pow c hy)

/-- The map of the complement of the great circle into the lens space is smooth. -/
theorem contMDiff_lensMap :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (fun x : greatCircle.complement => lensMap x) := fun x =>
  ContMDiffAt.comp (g := lensMap) (f := Subtype.val) x (contMDiffAt_lensMap (wCoord_ne_zero x))
    contMDiff_subtype_val.contMDiffAt

/-- The map into the lens space undoes the covering of the complement of the great circle by
itself: it sends the image of a point to the class of the point. -/
theorem lensMap_coverSelf (x : greatCircle.complement) :
    lensMap (coverSelf x : S3) = sphereCover Quaternion.quarterSubgroup (x : S3) := by
  have hw := wCoord_ne_zero x
  have hpn : ‖phase (wCoord ((x : S3) : EuclideanSpace ℝ (Fin 4)))‖ = 1 := norm_phase hw
  set β : Circle :=
    ⟨phase (wCoord ((x : S3) : EuclideanSpace ℝ (Fin 4))), mem_sphere_zero_iff_norm.2 hpn⟩
  have hβ : (β : ℂ) = phase (wCoord ((x : S3) : EuclideanSpace ℝ (Fin 4))) := rfl
  have h1 : (β : ℂ) ^ 4 = phase
      (wCoord (((coverSelf x : greatCircle.complement) : S3) : EuclideanSpace ℝ (Fin 4))) := by
    rw [wCoord_coverSelf, phase_mul_of_norm_eq_one (by rw [norm_pow, hpn, one_pow]), hβ]
    ring
  rw [lensMap_eq (wCoord_ne_zero (coverSelf x)) h1]
  congr 1
  apply Subtype.ext
  rw [coe_rootPt]
  apply ext_coords
  · rw [zCoord_rootFun, zCoord_coverSelf, hβ, inv_mul_cancel_right₀ (phase_ne_zero hw)]
  · rw [wCoord_rootFun, wCoord_coverSelf, norm_mul, norm_pow, hpn, one_pow, mul_one, hβ]
    exact norm_mul_phase _

/-- Every point off the great circle is the image of a point under the covering. -/
theorem surjective_coverSelf : Function.Surjective coverSelf := by
  intro x
  have hw := wCoord_ne_zero x
  set β : Circle := rootBranch 1 (wCoord ((x : S3) : EuclideanSpace ℝ (Fin 4)))
  have hβ4 : (β : ℂ) ^ 4 = phase (wCoord ((x : S3) : EuclideanSpace ℝ (Fin 4))) :=
    rootBranch_pow 1 hw
  have hs : rootPt β (x : S3) ∈ greatCircle.complement := by
    rw [mem_complement_greatCircle, coe_rootPt, wCoord_rootFun]
    exact mul_ne_zero (by exact_mod_cast norm_ne_zero_iff.2 hw) β.coe_ne_zero
  have hph : phase (wCoord (rootFun β ((x : S3) : EuclideanSpace ℝ (Fin 4)))) = β := by
    rw [wCoord_rootFun, phase_real_mul (norm_pos_iff.2 hw), phase_of_norm_eq_one β.norm_coe]
  refine ⟨⟨rootPt β (x : S3), hs⟩, Subtype.ext (Subtype.ext (ext_coords ?_ ?_))⟩
  · rw [zCoord_coverSelf]
    change zCoord (rootFun β ((x : S3) : EuclideanSpace ℝ (Fin 4))) *
        (phase (wCoord (rootFun β ((x : S3) : EuclideanSpace ℝ (Fin 4)))))⁻¹ = _
    rw [hph, zCoord_rootFun, mul_inv_cancel_right₀ β.coe_ne_zero]
  · rw [wCoord_coverSelf]
    change wCoord (rootFun β ((x : S3) : EuclideanSpace ℝ (Fin 4))) *
        phase (wCoord (rootFun β ((x : S3) : EuclideanSpace ℝ (Fin 4)))) ^ 3 = _
    rw [hph, wCoord_rootFun, mul_assoc, ← pow_succ', hβ4]
    exact norm_mul_phase _

/-- The map of the complement of the great circle into the lens space is injective. -/
theorem injective_lensMap :
    Function.Injective (fun x : greatCircle.complement => lensMap x) := by
  intro x y h
  have hx := wCoord_ne_zero x
  have hy := wCoord_ne_zero y
  set βx : Circle := rootBranch 1 (wCoord ((x : S3) : EuclideanSpace ℝ (Fin 4))) with hβx
  set βy : Circle := rootBranch 1 (wCoord ((y : S3) : EuclideanSpace ℝ (Fin 4))) with hβy
  have key : ∃ u : ℂ, u ^ 4 = 1 ∧
      zCoord (rootFun βy ((y : S3) : EuclideanSpace ℝ (Fin 4))) = u *
          zCoord (rootFun βx ((x : S3) : EuclideanSpace ℝ (Fin 4))) ∧
      wCoord (rootFun βy ((y : S3) : EuclideanSpace ℝ (Fin 4))) = u *
          wCoord (rootFun βx ((x : S3) : EuclideanSpace ℝ (Fin 4))) := by
    rcases sphereCover_quarterSubgroup_eq_iff.1 h with h1 | h1 | h1 | h1
    · have h2 : rootFun βy ((y : S3) : EuclideanSpace ℝ (Fin 4)) =
        rootFun βx ((x : S3) : EuclideanSpace ℝ (Fin 4)) :=
        congrArg Subtype.val h1
      exact ⟨1, one_pow 4, by rw [h2, one_mul], by rw [h2, one_mul]⟩
    · have h2 : rootFun βy ((y : S3) : EuclideanSpace ℝ (Fin 4)) =
        coordMulLeftI (rootFun βx ((x : S3) : EuclideanSpace ℝ (Fin 4))) :=
        congrArg Subtype.val h1
      exact ⟨Complex.I, Complex.I_pow_four, by rw [h2, zCoord_coordMulLeftI],
        by rw [h2, wCoord_coordMulLeftI]⟩
    · have h2 : rootFun βy ((y : S3) : EuclideanSpace ℝ (Fin 4)) =
        -rootFun βx ((x : S3) : EuclideanSpace ℝ (Fin 4)) :=
        congrArg Subtype.val h1
      exact ⟨-1, by norm_num, by rw [h2, zCoord_neg, neg_one_mul],
        by rw [h2, wCoord_neg, neg_one_mul]⟩
    · have h2 : rootFun βy ((y : S3) : EuclideanSpace ℝ (Fin 4)) =
        -coordMulLeftI (rootFun βx ((x : S3) : EuclideanSpace ℝ (Fin 4))) :=
        congrArg Subtype.val h1
      refine ⟨-Complex.I, ?_, by rw [h2, zCoord_neg, zCoord_coordMulLeftI, neg_mul],
        by rw [h2, wCoord_neg, wCoord_coordMulLeftI, neg_mul]⟩
      rw [neg_pow, Complex.I_pow_four]
      norm_num
  obtain ⟨u, hu4, hz, hw⟩ := key
  rw [zCoord_rootFun, zCoord_rootFun] at hz
  rw [wCoord_rootFun, wCoord_rootFun] at hw
  have hun : ‖u‖ = 1 := by
    have h1 : ‖u‖ ^ 4 = 1 := by rw [← norm_pow, hu4, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg u) (by norm_num)).1 h1
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hun]; exact one_ne_zero)
  have hnorm : ‖wCoord ((y : S3) : EuclideanSpace ℝ (Fin 4))‖ =
      ‖wCoord ((x : S3) : EuclideanSpace ℝ (Fin 4))‖ := by
    have h1 := congrArg norm hw
    simpa [norm_mul, hun, Circle.norm_coe] using h1
  have hxc : ((‖wCoord ((x : S3) : EuclideanSpace ℝ (Fin 4))‖ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.2 hx
  have hβ : (βy : ℂ) = u * βx := by
    rw [hnorm] at hw
    exact mul_left_cancel₀ hxc (hw.trans (by ring))
  have hzz : zCoord ((y : S3) : EuclideanSpace ℝ (Fin 4)) =
      zCoord ((x : S3) : EuclideanSpace ℝ (Fin 4)) := by
    rw [hβ] at hz
    exact mul_right_cancel₀ (mul_ne_zero hu0 βx.coe_ne_zero) (hz.trans (by ring))
  have hph : phase (wCoord ((y : S3) : EuclideanSpace ℝ (Fin 4))) =
      phase (wCoord ((x : S3) : EuclideanSpace ℝ (Fin 4))) := by
    rw [← rootBranch_pow 1 hy, ← rootBranch_pow 1 hx, ← hβy, ← hβx, hβ, mul_pow, hu4, one_mul]
  have hww : wCoord ((y : S3) : EuclideanSpace ℝ (Fin 4)) =
      wCoord ((x : S3) : EuclideanSpace ℝ (Fin 4)) := by
    rw [← norm_mul_phase (wCoord ((y : S3) : EuclideanSpace ℝ (Fin 4))),
      ← norm_mul_phase (wCoord ((x : S3) : EuclideanSpace ℝ (Fin 4))),
      hnorm, hph]
  exact (Subtype.ext (Subtype.ext (ext_coords hzz hww))).symm

/-- The projection of the 3-sphere onto the lens space is an open map. -/
theorem isOpenMap_sphereCover : IsOpenMap (sphereCover Quaternion.quarterSubgroup) :=
  (SphereQuotient.isOpenMap_mk Quaternion.quarterSubgroup).comp
    Quaternion.unitSphereHomeomorph.symm.isOpenMap

/-- The map of the complement of the great circle into the lens space is an open embedding. -/
theorem isOpenEmbedding_lensMap :
    Topology.IsOpenEmbedding (fun x : greatCircle.complement => lensMap x) := by
  refine .of_continuous_injective_isOpenMap contMDiff_lensMap.continuous injective_lensMap ?_
  intro U hU
  have h : (fun x : greatCircle.complement => lensMap x) '' U =
      sphereCover Quaternion.quarterSubgroup '' (Subtype.val '' (coverSelf ⁻¹' U)) := by
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨x', rfl⟩ := surjective_coverSelf x
      exact ⟨x', ⟨x', hx, rfl⟩, (lensMap_coverSelf x').symm⟩
    · rintro ⟨_, ⟨x', hx', rfl⟩, rfl⟩
      exact ⟨coverSelf x', hx', lensMap_coverSelf x'⟩
  rw [h]
  exact isOpenMap_sphereCover _ (greatCircle.complement.isOpen.isOpenMap_subtype_val _
    (hU.preimage contMDiff_coverSelf.continuous))

/-! ### Orientation -/

/-- An injective linear endomorphism of `ℝ³` is bijective. -/
theorem bijective_of_injective
    (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (hA : Function.Injective A) :
    Function.Bijective A :=
  ⟨hA, (LinearMap.injective_iff_surjective
    (f := (A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)))).1 hA⟩

/-- The projection of the complement of the great circle to the lens space preserves
orientation. -/
theorem preservesAt_sphereCover_val (x : greatCircle.complement) :
    ((Manifold.sphereOrientation 3).restrictOpens greatCircle.complement).PreservesAt
      (SphereQuotient.orientation Quaternion.quarterSubgroup)
      (sphereCover Quaternion.quarterSubgroup ∘ Subtype.val) x :=
  Manifold.Orientation.PreservesAt.comp (preserves_sphereCover Quaternion.quarterSubgroup _)
    (Manifold.Orientation.restrictOpens_preserves _ _ x)
    ((contMDiff_sphereCover Quaternion.quarterSubgroup _).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))

/-- The map into the lens space after the covering is the projection to the lens space. -/
theorem lensMap_comp_coverSelf :
    (fun y : greatCircle.complement => lensMap y) ∘ coverSelf =
      sphereCover Quaternion.quarterSubgroup ∘ Subtype.val :=
  funext lensMap_coverSelf

/-- The differential of the covering of the complement of the great circle by itself is
bijective at every point: the covering followed by the map into the lens space is the projection
of the sphere, a local diffeomorphism. -/
theorem bijective_mfderiv_coverSelf (x : greatCircle.complement) :
    Function.Bijective (mfderiv (𝓡 3) (𝓡 3) coverSelf x) := by
  have hcov : MDifferentiableAt (𝓡 3) (𝓡 3) coverSelf x :=
    contMDiff_coverSelf.mdifferentiableAt (by simp)
  have hl : MDifferentiableAt (𝓡 3) (𝓡 3) (fun y : greatCircle.complement => lensMap y)
      (coverSelf x) := contMDiff_lensMap.mdifferentiableAt (by simp)
  have h1 : mfderiv (𝓡 3) (𝓡 3) ((fun y : greatCircle.complement => lensMap y) ∘ coverSelf) x =
      (mfderiv (𝓡 3) (𝓡 3) (fun y : greatCircle.complement => lensMap y) (coverSelf x)).comp
        (mfderiv (𝓡 3) (𝓡 3) coverSelf x) := mfderiv_comp x hl hcov
  have h2 := preservesAt_sphereCover_val x
  rw [← lensMap_comp_coverSelf] at h2
  obtain ⟨A, hA, -⟩ := h2
  have hinj : Function.Injective (mfderiv (𝓡 3) (𝓡 3) coverSelf x) := by
    intro v v' hv
    apply A.injective
    rw [hA, hA, h1]
    exact congrArg (fun u => mfderiv (𝓡 3) (𝓡 3) (fun y : greatCircle.complement => lensMap y)
      (coverSelf x) u) hv
  exact bijective_of_injective _ hinj

/-- The differential of the doubling of the angle is bijective at every point. -/
theorem bijective_mfderiv_doubleSelf (y : greatCircle.complement) :
    Function.Bijective (mfderiv (𝓡 3) (𝓡 3) doubleSelf y) := by
  obtain ⟨x, rfl⟩ : ∃ x, twistSelf 1 x = y := by
    refine ⟨twistSelf (-1) y, ?_⟩
    have h := twistSelf_twistSelf (-1) y
    rwa [neg_neg] at h
  have htw : MDifferentiableAt (𝓡 3) (𝓡 3) (twistSelf 1) x :=
    (contMDiff_twistSelf 1).mdifferentiableAt (by simp)
  have hd : ∀ z, MDifferentiableAt (𝓡 3) (𝓡 3) doubleSelf z := fun z =>
    contMDiff_doubleSelf.mdifferentiableAt (by simp)
  have hbt : Function.Bijective (mfderiv (𝓡 3) (𝓡 3) (twistSelf 1) x) :=
    ((twistDiffeo 1).mfderivToContinuousLinearEquiv (by simp) x).bijective
  have h1 : mfderiv (𝓡 3) (𝓡 3) coverSelf x =
      (mfderiv (𝓡 3) (𝓡 3) doubleSelf (doubleSelf (twistSelf 1 x))).comp
        ((mfderiv (𝓡 3) (𝓡 3) doubleSelf (twistSelf 1 x)).comp
          (mfderiv (𝓡 3) (𝓡 3) (twistSelf 1) x)) := by
    have e1 : coverSelf = doubleSelf ∘ (doubleSelf ∘ twistSelf 1) := rfl
    rw [e1, mfderiv_comp x (hd _) ((hd _).comp x htw), mfderiv_comp x (hd _) htw]
    rfl
  have hinj : Function.Injective (mfderiv (𝓡 3) (𝓡 3) doubleSelf (twistSelf 1 x)) := by
    intro v v' hv
    obtain ⟨a, rfl⟩ := hbt.2 v
    obtain ⟨a', rfl⟩ := hbt.2 v'
    have h2 : mfderiv (𝓡 3) (𝓡 3) coverSelf x a = mfderiv (𝓡 3) (𝓡 3) coverSelf x a' := by
      rw [h1]
      exact congrArg (fun u => mfderiv (𝓡 3) (𝓡 3) doubleSelf (doubleSelf (twistSelf 1 x)) u) hv
    rw [(bijective_mfderiv_coverSelf x).1 h2]
  exact bijective_of_injective _ hinj

/-- Doubling the angle twice preserves every orientation of the 3-sphere: the doubling either
preserves or reverses it, as the complement of the great circle is connected. -/
theorem preservesAt_doubleSelf_doubleSelf (o : Manifold.Orientation (𝓡 3) S3)
    (x : greatCircle.complement) :
    (o.restrictOpens greatCircle.complement).PreservesAt
      (o.restrictOpens greatCircle.complement) (doubleSelf ∘ doubleSelf) x := by
  have hconn : ConnectedSpace greatCircle.complement := connectedSpace_complement
  have hd : ∀ z, MDifferentiableAt (𝓡 3) (𝓡 3) doubleSelf z := fun z =>
    contMDiff_doubleSelf.mdifferentiableAt (by simp)
  have hprop : ∀ o' : Manifold.Orientation (𝓡 3) greatCircle.complement,
      (o.restrictOpens greatCircle.complement).PreservesAt o' doubleSelf baseCompl →
      ∀ z, (o.restrictOpens greatCircle.complement).PreservesAt o' doubleSelf z :=
    fun o' h0 z => h0.of_isPreconnected isPreconnected_univ
      (fun y _ => (contMDiff_doubleSelf.of_le (by simp)).contMDiffAt)
      (fun y _ => bijective_mfderiv_doubleSelf y) (Set.mem_univ _) (Set.mem_univ z)
  rcases Manifold.Orientation.preservesAt_or_neg (o.restrictOpens greatCircle.complement)
    (o.restrictOpens greatCircle.complement) (bijective_mfderiv_doubleSelf baseCompl) with h | h
  · exact (hprop _ h _).comp (hprop _ h x) (hd _) (hd _)
  · exact (hprop _ h _).of_neg_right.comp (hprop _ h x) (hd _) (hd _)

/-- The twist of the complement of the great circle preserves every orientation of the sphere,
as a self-map of the complement. -/
theorem preserves_twistSelf (n : ℤ) (o : Manifold.Orientation (𝓡 3) S3) :
    (o.restrictOpens greatCircle.complement).Preserves
      (o.restrictOpens greatCircle.complement) (twistSelf n) :=
  Manifold.Orientation.Preserves.of_subtype_val_comp
    (fun x => (contMDiff_twistSelf n).mdifferentiableAt (by simp)) (twistMap_preserves n o)

/-- The covering of the complement of the great circle by itself preserves every orientation of
the sphere. -/
theorem preserves_coverSelf (o : Manifold.Orientation (𝓡 3) S3) :
    (o.restrictOpens greatCircle.complement).Preserves
      (o.restrictOpens greatCircle.complement) coverSelf := fun x =>
  Manifold.Orientation.PreservesAt.comp (f := twistSelf 1) (g := doubleSelf ∘ doubleSelf)
    (preservesAt_doubleSelf_doubleSelf o _) (preserves_twistSelf 1 o x)
    ((contMDiff_doubleSelf.comp contMDiff_doubleSelf).mdifferentiableAt (by simp))
    ((contMDiff_twistSelf 1).mdifferentiableAt (by simp))

/-- The map of the complement of the great circle into the lens space preserves orientation,
for the orientation of the lens space which comes from the sphere. -/
theorem preserves_lensMap :
    ((Manifold.sphereOrientation 3).restrictOpens greatCircle.complement).Preserves
      (SphereQuotient.orientation Quaternion.quarterSubgroup)
      (fun x : greatCircle.complement => lensMap x) := by
  intro y
  obtain ⟨x, rfl⟩ := surjective_coverSelf y
  have h2 := preservesAt_sphereCover_val x
  rw [← lensMap_comp_coverSelf] at h2
  exact Manifold.Orientation.PreservesAt.of_comp_right (preserves_coverSelf _ x) h2
    (contMDiff_lensMap.mdifferentiableAt (by simp))
    (contMDiff_coverSelf.mdifferentiableAt (by simp))

/-! ### The new solid torus -/

/-- The change of coordinates `(t, ω) ↦ (-t/4, conj ω)` of `ℝ × ℂ`. -/
theorem angleChange_quarter (x : ℝ × ℂ) :
    angleChange (-1 / 4) 0 0 (-1) x = (-x.1 / 4, (starRingEnd ℂ) x.2) := by
  rw [angleChange_apply]
  refine Prod.ext (by simp; ring) ?_
  apply Complex.ext <;> simp

/-- The solid torus around the circle `w = 0` of the lens space: the point with coordinates
`(t, ω)` is the class of the point with coordinates `(-t/4, conj ω)` of the once twisted tube of
the great circle. -/
def lensTube (p : ℝ × ℂ) : SphereQuotient Quaternion.quarterSubgroup :=
  sphereCover Quaternion.quarterSubgroup (tubeMap 1 (angleChange (-1 / 4) 0 0 (-1) p))

/-- The parametrization of the solid torus of the lens space is smooth. -/
theorem contMDiff_lensTube : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ lensTube :=
  ((contMDiff_sphereCover Quaternion.quarterSubgroup).of_le le_top).comp
    (((tube 1).contMDiff_self 0).comp (angleChange (-1 / 4) 0 0 (-1)).contMDiff)

/-- The parametrization of the solid torus of the lens space preserves orientation. -/
theorem preserves_lensTube :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).Preserves
      (SphereQuotient.orientation Quaternion.quarterSubgroup) lensTube := fun x =>
  Manifold.Orientation.PreservesAt.comp (f := fun p => tubeMap 1 (angleChange (-1 / 4) 0 0 (-1) p))
    (g := sphereCover Quaternion.quarterSubgroup)
    (preserves_sphereCover Quaternion.quarterSubgroup _)
    (Manifold.Orientation.PreservesAt.comp (f := angleChange (-1 / 4) 0 0 (-1)) (g := tubeMap 1)
      (Knot.SphereTube.preserves_sphereOrientation 1 0 _)
      (preservesAt_angleChange (by norm_num) x)
      (((tube 1).contMDiff_self 0).mdifferentiableAt (by simp))
      (angleChange (-1 / 4) 0 0 (-1)).differentiableAt.mdifferentiableAt)
    ((contMDiff_sphereCover Quaternion.quarterSubgroup _).mdifferentiableAt (by simp))
    ((((tube 1).contMDiff_self 0).comp
      (angleChange (-1 / 4) 0 0 (-1)).contMDiff).mdifferentiableAt (by simp))

/-- The normalising factor of the tube at a point whose disc coordinate is `exp (u + θ i)`. -/
theorem rho_exp (s u θ : ℝ) :
    rho (s, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) = Real.sqrt (1 + Real.exp u ^ 2) := by
  unfold rho
  rw [Complex.norm_exp]
  simp

/-- The second complex coordinate of the point of the `k` times twisted tube with coordinates
`(s, exp (u + θ i))`. -/
theorem wCoord_tubeFun_exp (k : ℤ) (s u θ : ℝ) :
    wCoord (tubeFun k (s, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) =
      ((Real.sqrt (1 + Real.exp u ^ 2))⁻¹ : ℝ) *
        Complex.exp ((u : ℂ) + ((k * s + θ : ℝ) : ℂ) * Complex.I) := by
  rw [wCoord_tubeFun, rho_exp]
  unfold twist
  rw [← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The first complex coordinate of the point of the `k` times twisted tube with coordinates
`(s, exp (u + θ i))`. -/
theorem zCoord_tubeFun_exp (k : ℤ) (s u θ : ℝ) :
    zCoord (tubeFun k (s, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) =
      ((Real.sqrt (1 + Real.exp u ^ 2))⁻¹ : ℝ) * Complex.exp ((s : ℂ) * Complex.I) := by
  rw [zCoord_tubeFun, rho_exp]

/-- The gluing rule of the surgery: the point with coordinates `(θ, exp (u - t i))` of the `-4`
times twisted tube of the great circle goes to the point with coordinates `(t, exp (u + θ i))` of
the solid torus of the lens space. -/
theorem lensMap_eq_lensTube (y : greatCircle.complement) (t u θ : ℝ)
    (hy : (y : S3) = tubeMap (-4) (θ, Complex.exp ((u : ℂ) + ((-t : ℝ) : ℂ) * Complex.I))) :
    lensMap y = lensTube (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) := by
  have hconj : (starRingEnd ℂ) (Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) =
      Complex.exp ((u : ℂ) + ((-θ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_conj]
    congr 1
    simp
  have hpos : 0 < (Real.sqrt (1 + Real.exp u ^ 2))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  -- the point of the once twisted tube
  set x' : S3 := tubeMap 1 (-t / 4, Complex.exp ((u : ℂ) + ((-θ : ℝ) : ℂ) * Complex.I)) with hx'
  have hw' : wCoord (x' : EuclideanSpace ℝ (Fin 4)) = ((Real.sqrt (1 + Real.exp u ^ 2))⁻¹ : ℝ) *
      Complex.exp ((u : ℂ) + (((1 : ℤ) * (-t / 4) + -θ : ℝ) : ℂ) * Complex.I) :=
    wCoord_tubeFun_exp 1 (-t / 4) u (-θ)
  have hz' : zCoord (x' : EuclideanSpace ℝ (Fin 4)) = ((Real.sqrt (1 + Real.exp u ^ 2))⁻¹ : ℝ) *
      Complex.exp (((-t / 4 : ℝ) : ℂ) * Complex.I) :=
    zCoord_tubeFun_exp 1 (-t / 4) u (-θ)
  have hxc : x' ∈ greatCircle.complement := by
    rw [mem_complement_greatCircle, hw']
    exact mul_ne_zero (by exact_mod_cast hpos.ne') (Complex.exp_ne_zero _)
  have hph : phase (wCoord (x' : EuclideanSpace ℝ (Fin 4))) =
      Complex.exp ((((1 : ℤ) * (-t / 4) + -θ : ℝ) : ℂ) * Complex.I) := by
    rw [hw', phase_real_mul hpos, phase_exp]
  have hcov : coverSelf ⟨x', hxc⟩ = y := by
    apply Subtype.ext
    apply Subtype.ext
    rw [hy, coe_tubeMap]
    apply ext_coords
    · rw [zCoord_coverSelf, zCoord_tubeFun_exp]
      change zCoord (x' : EuclideanSpace ℝ (Fin 4)) *
          (phase (wCoord (x' : EuclideanSpace ℝ (Fin 4))))⁻¹ = _
      rw [hph, hz', ← Complex.exp_neg, mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    · rw [wCoord_coverSelf, wCoord_tubeFun_exp]
      change wCoord (x' : EuclideanSpace ℝ (Fin 4)) *
          phase (wCoord (x' : EuclideanSpace ℝ (Fin 4))) ^ 3 = _
      rw [hph, hw', ← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
  rw [← hcov, lensMap_coverSelf]
  unfold lensTube
  rw [angleChange_quarter, hconj]

/-- The projection of the 3-sphere onto the lens space is surjective. -/
theorem surjective_sphereCover :
    Function.Surjective (sphereCover Quaternion.quarterSubgroup) :=
  (SphereQuotient.mk_surjective Quaternion.quarterSubgroup).comp
    Quaternion.unitSphereHomeomorph.symm.surjective

/-- The image of the complement of the great circle and the solid torus cover the lens space. -/
theorem range_lensMap_union_range_lensTube :
    Set.range (fun x : greatCircle.complement => lensMap x) ∪ Set.range lensTube = Set.univ := by
  ext q
  simp only [Set.mem_union, Set.mem_univ, iff_true]
  obtain ⟨x, rfl⟩ := surjective_sphereCover q
  by_cases hx : x ∈ greatCircle.complement
  · exact Or.inl ⟨coverSelf ⟨x, hx⟩, lensMap_coverSelf ⟨x, hx⟩⟩
  · right
    rw [Knot.Link.mem_complement] at hx
    push Not at hx
    obtain ⟨i, t, ht⟩ := hx
    refine ⟨(-4 * t, 0), ?_⟩
    unfold lensTube
    rw [angleChange_quarter, ← ht]
    change sphereCover Quaternion.quarterSubgroup (tubeMap 1 (-(-4 * t) / 4, (starRingEnd ℂ) 0)) =
      sphereCover Quaternion.quarterSubgroup (tubeMap 0 (t, 0))
    rw [map_zero, tubeMap_zero]
    congr 3
    ring

/-- **The lens space `L(4, 1)` is the result of the surgery on the great circle of the 3-sphere
along the parallel of its `-4` times twisted tube.**  The orbit space of the unit quaternions
under left multiplication by the powers of `i`, with the orientation which comes from the
sphere, is obtained from the 3-sphere with its standard orientation by the surgery with
coefficient `0 / 1` on the great circle, for the tube `(t, ω) ↦ (e^{it}, e^{-4it} ω) / √(1 + |ω|²)`
whose parallels have linking number `-4` with the circle. -/
theorem isOrientedDehnSurgery_lens :
    IsOrientedDehnSurgery (Manifold.sphereOrientation 3) (tube (-4)) (fun _ => 0) (fun _ => 1)
      (SphereQuotient.orientation Quaternion.quarterSubgroup) := by
  refine ⟨inferInstance, fun i => Knot.SphereTube.preserves_sphereOrientation (-4) i,
    fun x => lensMap x, fun _ => lensTube, fun _ => -1, fun _ => 0, isOpenEmbedding_lensMap,
    contMDiff_lensMap, ⟨_, Manifold.Orientation.restrictOpens_preserves _ _, preserves_lensMap⟩,
    fun _ => contMDiff_lensTube, fun _ => preserves_lensTube, ?_, fun _ => by norm_num, ?_⟩
  · rw [Set.iUnion_const]
    exact range_lensMap_union_range_lensTube
  · intro i y t u θ hy
    simp only [Int.cast_one, Int.cast_zero, Int.cast_neg, one_mul, zero_mul, add_zero, zero_add,
      neg_mul] at hy
    exact lensMap_eq_lensTube y t u θ hy

end Manifold3.LensSurgery
