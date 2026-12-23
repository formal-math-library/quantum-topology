/-
The pictures of a crossing and of its smoothing with horizontally framed bands.
-/
import Canon.Homfly.FramedSkein
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Skein.GridAnalysis
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Crossings of bands framed along the first coordinate

In coordinates `(x, θ, h)`, two bands which run in the direction of increasing `θ`, framed along
the first coordinate, cross along `x = ± θ` with hills at heights of opposite signs; their
oriented smoothing runs along `x = ± smoothAbs θ`.  The standard pictures are their images under
the linear map `(p₀, p₁, p₂) ↦ (p₀ - p₁, p₀ + p₁, p₂)`, once the cross-sections of the bands have
been sheared lengthwise over a ramp.

## Main definitions

* `SkeinStructure.CrossingWindow.picture`: the linear change of coordinates.
* `SkeinStructure.CrossingWindow.crossingPoint`, `SkeinStructure.CrossingWindow.smoothingPoint`:
  the two pictures.
* `SkeinStructure.CrossingWindow.shearedPoint`: the crossing with sheared cross-sections.
* `SkeinStructure.CrossingWindow.radius`: the half-length of a window in which the shear fits.

## Main results

* `SkeinStructure.CrossingWindow.isOrientedBall_picture`: a chart gives a ball.
* `SkeinStructure.CrossingWindow.picture_overStrip` and its three companions.
-/

open Set Skein
open scoped Manifold ContDiff

noncomputable section

namespace SkeinStructure.CrossingWindow

/-- The point with coordinates `(x, θ, h)`. -/
def point (x θ h : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x, θ, h]

/-- Two points are equal exactly when their coordinates are. -/
theorem point_inj {x θ h x' θ' h' : ℝ} :
    point x θ h = point x' θ' h' ↔ x = x' ∧ θ = θ' ∧ h = h' := by
  refine ⟨fun e => ⟨?_, ?_, ?_⟩, fun ⟨a, b, c⟩ => by rw [a, b, c]⟩
  · exact congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) e
  · exact congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) e
  · exact congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) e

/-- The linear map from the coordinates of the standard pictures to the coordinates
`(x, θ, h)`. -/
def picture : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => point (p 0 - p 1) (p 0 + p 1) (p 2)
      map_add' := fun p q => by
        ext k
        fin_cases k <;> simp [point] <;> ring
      map_smul' := fun a p => by
        ext k
        fin_cases k <;> simp [point] <;> ring }

/-- The map in coordinates. -/
theorem picture_apply (p : EuclideanSpace ℝ (Fin 3)) :
    picture p = point (p 0 - p 1) (p 0 + p 1) (p 2) :=
  rfl

/-- The map is injective. -/
theorem injective_picture : Function.Injective picture := fun p q e => by
  rw [picture_apply, picture_apply, point_inj] at e
  ext k
  fin_cases k <;> simp <;> linarith [e.1, e.2.1, e.2.2]

/-- Its determinant is positive. -/
theorem det_picture_pos :
    0 < LinearMap.det
      (picture : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe, picture_apply]
  simp [point]

/-- The part of the chart which holds the standard ball. -/
def core : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | |q 0| ≤ 6 ∧ |q 1| ≤ 6 ∧ |q 2| ≤ 3}

/-- The map carries the standard ball into the core. -/
theorem picture_mem_core {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardBall) :
    picture p ∈ core := by
  have h0 := abs_le.1 (hp 0)
  have h1 := abs_le.1 (hp 1)
  refine ⟨?_, ?_, hp 2⟩ <;> simp only [picture_apply, point] <;> simp <;> rw [abs_le] <;>
    constructor <;> linarith

/-! ### The ramp of the shear -/

/-- The derivative of the smooth transition is bounded. -/
theorem exists_bound_deriv_smoothTransition :
    ∃ L : ℝ, 2 < L ∧ ∀ x, |deriv Real.smoothTransition x| < L := by
  have hd : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := (1 : ℕ∞))).continuous_deriv le_rfl
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hd.continuousOn
  refine ⟨max B 0 + 3, by linarith [le_max_right B 0], fun x => ?_⟩
  by_cases hx : x ∈ Icc (-1 : ℝ) 2
  · have := hB x hx
    rw [Real.norm_eq_abs] at this
    linarith [le_max_left B 0]
  · have h0 : deriv Real.smoothTransition x = 0 := by
      rcases not_and_or.1 hx with h | h
      · rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)), deriv_const]
        filter_upwards [Iio_mem_nhds (not_le.1 h)] with y hy
        exact Real.smoothTransition.zero_of_nonpos (by linarith [mem_Iio.1 hy])
      · rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ)), deriv_const]
        filter_upwards [Ioi_mem_nhds (not_le.1 h)] with y hy
        exact Real.smoothTransition.one_of_one_le (by linarith [mem_Ioi.1 hy])
    rw [h0, abs_zero]
    linarith [le_max_right B 0]

/-- The length of the ramp of the shear. -/
def rampLength : ℝ :=
  exists_bound_deriv_smoothTransition.choose

/-- The half-length of a window. -/
def radius : ℝ :=
  4 + rampLength

/-- The ramp is at least `2` long. -/
theorem two_le_rampLength : 2 ≤ rampLength :=
  exists_bound_deriv_smoothTransition.choose_spec.1.le

/-- A window reaches at least to `6`. -/
theorem six_le_radius : 6 ≤ radius := by
  unfold radius
  linarith [two_le_rampLength]

/-- A window reaches beyond the core. -/
theorem six_lt_radius : 6 < radius := by
  unfold radius
  linarith [show 2 < rampLength from exists_bound_deriv_smoothTransition.choose_spec.1]

/-- The amount of shear: `1` for `|T| ≤ 4` and `0` outside the window. -/
def ramp (T : ℝ) : ℝ :=
  Real.smoothTransition ((radius - T) / rampLength) *
    Real.smoothTransition ((radius + T) / rampLength)

/-- The ramp is smooth. -/
theorem contDiff_ramp : ContDiff ℝ ∞ ramp :=
  (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.add contDiff_id).div_const _))

/-- The ramp takes values in `[0, 1]`. -/
theorem ramp_mem_Icc (T : ℝ) : ramp T ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

/-- The shear is full for `|T| ≤ 4`. -/
theorem ramp_eq_one {T : ℝ} (h : |T| ≤ 4) : ramp T = 1 := by
  have hL : 0 < rampLength := by linarith [two_le_rampLength]
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [ramp, Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, one_mul] <;>
    rw [le_div_iff₀ hL] <;> unfold radius <;> linarith

/-- There is no shear outside the window. -/
theorem ramp_eq_zero {T : ℝ} (h : radius ≤ |T|) : ramp T = 0 := by
  have hL : 0 < rampLength := by linarith [two_le_rampLength]
  rcases le_abs.1 h with h | h
  · rw [ramp, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le), zero_mul]
  · rw [ramp, Real.smoothTransition.zero_of_nonpos (x := (radius + T) / rampLength)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le), mul_zero]

/-- The slope of the ramp is less than `2`. -/
theorem abs_deriv_ramp_lt (T : ℝ) : |deriv ramp T| < 2 := by
  have hL : 0 < rampLength := by linarith [two_le_rampLength]
  have hst : ∀ x, HasDerivAt Real.smoothTransition (deriv Real.smoothTransition x) x := fun x =>
    ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable
        one_ne_zero).differentiableAt.hasDerivAt
  have h1 := (hst ((radius - T) / rampLength)).comp T
    (((hasDerivAt_id T).const_sub radius).div_const rampLength)
  have h2 := (hst ((radius + T) / rampLength)).comp T
    (((hasDerivAt_id T).const_add radius).div_const rampLength)
  have hd : HasDerivAt ramp _ T := h1.mul h2
  rw [hd.deriv]
  have key : ∀ x y c : ℝ, |c| = 1 / rampLength →
      |deriv Real.smoothTransition x * c * Real.smoothTransition y| < 1 := by
    intro x y c hc
    have hx := exists_bound_deriv_smoothTransition.choose_spec.2 x
    change |deriv Real.smoothTransition x| < rampLength at hx
    rw [abs_mul, abs_mul, hc, abs_of_nonneg (Real.smoothTransition.nonneg y)]
    calc |deriv Real.smoothTransition x| * (1 / rampLength) * Real.smoothTransition y
        ≤ |deriv Real.smoothTransition x| * (1 / rampLength) :=
          mul_le_of_le_one_right (by positivity) (Real.smoothTransition.le_one y)
      _ < 1 := by rw [mul_one_div, div_lt_one hL]; exact hx
  refine (abs_add_le _ _).trans_lt ?_
  have ha := key ((radius - T) / rampLength) ((radius + T) / rampLength) (-1 / rampLength)
    (by rw [abs_div, abs_neg, abs_one, abs_of_pos hL])
  have hb := key ((radius + T) / rampLength) ((radius - T) / rampLength) (1 / rampLength)
    (abs_of_pos (by positivity))
  simp only [Function.comp_apply, id_eq] at ha hb ⊢
  rw [mul_comm (Real.smoothTransition _) (deriv Real.smoothTransition _ * _)]
  linarith

/-! ### The pictures -/

/-- The direction of the two strands: `x = θ` and `x = -θ`. -/
def strandSign : Fin 2 → ℝ :=
  ![1, -1]

/-- The direction is a sign. -/
theorem abs_strandSign (w : Fin 2) : |strandSign w| = 1 := by
  fin_cases w <;> simp [strandSign]

/-- The crossing: at the time `θ` and the position `s` across it the band `w` is at
`(σ θ + e s / 2, θ, ζ σ hill θ)`, `σ` its direction.  For `ζ = 1` the band `x = θ` is on top. -/
def crossingPoint (ζ e : ℝ) (w : Fin 2) (θ s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  point (strandSign w * θ + e * s / 2) θ (ζ * strandSign w * hill θ)

/-- The smoothing: the band `w` follows `x = σ smoothAbs θ` at height `0`. -/
def smoothingPoint (e : ℝ) (w : Fin 2) (θ s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  point (strandSign w * smoothAbs θ + e * s / 2) θ 0

/-- The time at the position `s` of the sheared cross-section of parameter `T`, at the stage
`u` of the shear. -/
def shearTime (e u : ℝ) (w : Fin 2) (p : ℝ × ℝ) : ℝ :=
  p.1 - u * strandSign w * e * p.2 / 4 * ramp p.1

/-- The crossing with sheared cross-sections. -/
def shearedPoint (ζ e u : ℝ) (w : Fin 2) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  point (strandSign w * shearTime e u w p + e * p.2 / 2) (shearTime e u w p)
    (ζ * strandSign w * hill p.1)

/-- At the stage `0` nothing is sheared. -/
theorem shearedPoint_zero (ζ e : ℝ) (w : Fin 2) (p : ℝ × ℝ) :
    shearedPoint ζ e 0 w p = crossingPoint ζ e w p.1 p.2 := by
  simp [shearedPoint, shearTime, crossingPoint]

/-- Outside the window nothing is sheared. -/
theorem shearedPoint_of_radius_le (ζ e u : ℝ) (w : Fin 2) {p : ℝ × ℝ} (h : radius ≤ |p.1|) :
    shearedPoint ζ e u w p = crossingPoint ζ e w p.1 p.2 := by
  simp [shearedPoint, shearTime, crossingPoint, ramp_eq_zero h]

/-- The time is smooth in all variables. -/
theorem contDiff_shearTime (e : ℝ) (w : Fin 2) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => shearTime e q.1 w q.2 := by
  have := contDiff_ramp
  unfold shearTime
  fun_prop

/-- The sheared crossing is smooth in all variables. -/
theorem contDiff_shearedPoint (ζ e : ℝ) (w : Fin 2) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => shearedPoint ζ e q.1 w q.2 := by
  have ht := contDiff_shearTime e w
  rw [contDiff_euclidean]
  intro k
  fin_cases k <;> simp [shearedPoint, point]
  · exact (contDiff_const.mul ht).add
      ((contDiff_const.mul (contDiff_snd.comp contDiff_snd)).div_const 2)
  · exact ht
  · exact contDiff_const.mul (Skein.contDiff_hill.comp (contDiff_fst.comp contDiff_snd))

/-- The shear moves a time by at most `1/4`. -/
theorem abs_shearTime_sub_le {e u : ℝ} (he : |e| = 1) (hu : u ∈ Icc (0 : ℝ) 1) (w : Fin 2)
    {p : ℝ × ℝ} (hp : |p.2| ≤ 1) : |shearTime e u w p - p.1| ≤ 1 / 4 := by
  have hr := ramp_mem_Icc p.1
  rw [shearTime, sub_sub_cancel_left, abs_neg, abs_mul, abs_div, abs_mul, abs_mul, abs_mul,
    abs_strandSign, he, abs_of_nonneg hu.1, abs_of_nonneg hr.1, abs_of_pos (four_pos : (0 : ℝ) < 4),
        mul_one,
    mul_one]
  calc u * |p.2| / 4 * ramp p.1 ≤ 1 * 1 / 4 * 1 := by
        gcongr
        · exact hr.1
        · exact hu.2
        · exact hr.2
    _ = 1 / 4 := by ring

/-- The time grows along the band. -/
theorem deriv_shearTime_pos {e u : ℝ} (he : |e| = 1) (hu : u ∈ Icc (0 : ℝ) 1) (w : Fin 2) {s : ℝ}
    (hs : |s| ≤ 1) (T : ℝ) : 0 < deriv (fun T => shearTime e u w (T, s)) T := by
  have hd : HasDerivAt ramp (deriv ramp T) T :=
    ((contDiff_ramp.differentiable (by simp)) T).hasDerivAt
  have h : HasDerivAt (fun T => shearTime e u w (T, s))
      (1 - u * strandSign w * e * s / 4 * deriv ramp T) T :=
    (hasDerivAt_id T).sub (hd.const_mul (u * strandSign w * e * s / 4))
  rw [h.deriv]
  have hb : |u * strandSign w * e * s / 4 * deriv ramp T| < 1 := by
    rw [abs_mul, abs_div, abs_mul, abs_mul, abs_mul, abs_strandSign, he, abs_of_nonneg hu.1,
      abs_of_pos (four_pos : (0 : ℝ) < 4), mul_one, mul_one]
    calc u * |s| / 4 * |deriv ramp T| ≤ 1 * 1 / 4 * 2 := by
          gcongr
          · exact hu.2
          · exact (abs_deriv_ramp_lt T).le
      _ < 1 := by norm_num
  linarith [(abs_lt.1 hb).2]

/-- The time is strictly increasing along the band. -/
theorem strictMono_shearTime {e u : ℝ} (he : |e| = 1) (hu : u ∈ Icc (0 : ℝ) 1) (w : Fin 2) {s : ℝ}
    (hs : |s| ≤ 1) : StrictMono fun T => shearTime e u w (T, s) :=
  strictMono_of_deriv_pos (deriv_shearTime_pos he hu w hs)

/-! ### Comparison with the standard pictures -/

/-- The upper strip is the band `x = θ` of the crossing with `ζ = 1`, fully sheared. -/
theorem picture_overStrip {e : ℝ} (he : |e| = 1) {t : ℝ} (ht : |t| ≤ 3) (s : ℝ) :
    shearedPoint 1 e 1 0 (t, -e * s) = picture (overStrip (t, s)) := by
  have h2 : e * e = 1 := by rw [← abs_mul_abs_self, he, one_mul]
  rw [picture_apply, shearedPoint, shearTime, ramp_eq_one (by linarith), point_inj]
  simp only [overStrip, strandSign]
  simp
  exact ⟨by linear_combination (-s / 4) * h2, by linear_combination (s / 4) * h2⟩

/-- The upper strip lowered is the band `x = θ` with `ζ = -1`, fully sheared. -/
theorem picture_oppositeUnderStrip {e : ℝ} (he : |e| = 1) {t : ℝ} (ht : |t| ≤ 3) (s : ℝ) :
    shearedPoint (-1) e 1 0 (t, -e * s) = picture (oppositeUnderStrip (t, s)) := by
  have h2 : e * e = 1 := by rw [← abs_mul_abs_self, he, one_mul]
  rw [picture_apply, shearedPoint, shearTime, ramp_eq_one (by linarith), point_inj]
  simp only [oppositeUnderStrip, strandSign]
  simp
  exact ⟨by linear_combination (-s / 4) * h2, by linear_combination (s / 4) * h2⟩

/-- The lower strip is the band `x = -θ` with `ζ = 1`, fully sheared. -/
theorem picture_underStrip {e : ℝ} (he : |e| = 1) {t : ℝ} (ht : |t| ≤ 3) (s : ℝ) :
    shearedPoint 1 e 1 1 (t, e * s) = picture (underStrip (t, s)) := by
  have h2 : e * e = 1 := by rw [← abs_mul_abs_self, he, one_mul]
  rw [picture_apply, shearedPoint, shearTime, ramp_eq_one (by linarith), point_inj]
  simp only [underStrip, strandSign]
  simp
  refine ⟨?_, ?_⟩ <;> linear_combination (s / 4) * h2

/-- The lower strip raised is the band `x = -θ` with `ζ = -1`, fully sheared. -/
theorem picture_oppositeOverStrip {e : ℝ} (he : |e| = 1) {t : ℝ} (ht : |t| ≤ 3) (s : ℝ) :
    shearedPoint (-1) e 1 1 (t, e * s) = picture (oppositeOverStrip (t, s)) := by
  have h2 : e * e = 1 := by rw [← abs_mul_abs_self, he, one_mul]
  rw [picture_apply, shearedPoint, shearTime, ramp_eq_one (by linarith), point_inj]
  simp only [oppositeOverStrip, strandSign]
  simp
  refine ⟨?_, ?_⟩ <;> linear_combination (s / 4) * h2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- An oriented chart of the coordinates `(x, θ, h)` gives a coordinate ball of the standard
pictures. -/
theorem isOrientedBall_picture {o : Manifold.Orientation I M}
    {C : EuclideanSpace ℝ (Fin 3) → M}
    (hC : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ C)
    (ho : (Manifold.Orientation.euclidean 3).Preserves o C) (hinj : InjOn C core) :
    IsOrientedBall o fun p => C (picture p) := by
  refine ⟨hC.comp picture.contDiff.contMDiff, fun x => ?_, fun p hp q hq h => ?_⟩
  · have hd : 0 < (fderiv ℝ (fun p => picture p) x).det := by
      rw [picture.fderiv]
      exact det_picture_pos
    exact Manifold.Orientation.PreservesAt.comp (g := C) (f := fun p => picture p)
      (ho (picture x)) (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ hd)
      (hC.mdifferentiableAt (by simp)) (picture.contDiff.contMDiff.mdifferentiableAt (n := ∞)
          (by simp))
  · exact injective_picture (hinj (picture_mem_core hp) (picture_mem_core hq) h)

end SkeinStructure.CrossingWindow
