/-
The inverse stereographic projection of the plane onto the unit sphere of `ℝ³`, and the two
hemispheres, in coordinates.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Stereographic projection of the unit sphere of `ℝ³`

The inverse stereographic projection from the pole `(0, 0, 1)` sends the point `x` of the plane to
`(2x₀, 2x₁, ‖x‖² - 1) / (‖x‖² + 1)`.  It is an open embedding of the plane into the unit sphere,
with image the complement of the pole; it carries the open unit disc onto the open lower
hemisphere and the closed unit disc onto the closed lower hemisphere.  Vertical projection
identifies the closed, respectively open, upper hemisphere with the closed, respectively open,
unit disc.

Everything is stated for a set `S` of `ℝ³` together with a proof `hS` that `S` is cut out by
`x² + y² + z² = 1`, so that the results apply verbatim to `Metric.sphere 0 1` (through
`Surface.mem_sphere_iff_coord`) and to any other description of the unit sphere.  This file
imports Mathlib only and contains lemmas only.

* `Surface.stereo`, `Surface.isOpenEmbedding_stereo`, `Surface.planeHomeomorphPole`;
* `Surface.image_stereo_ball`, `Surface.image_stereo_closedBall`;
* `Surface.closedBallHomeomorphUpper`, `Surface.ballHomeomorphUpper`;
* `Surface.closedBallComplexHomeomorphEuclidean`.
-/

noncomputable section

namespace Surface

/-- The squared norm of a point of the Euclidean plane in coordinates. -/
theorem norm_sq_fin_two (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- The point `(a, b, c)` of `ℝ³`. -/
def point₃ (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[a, b, c]

/-- The first coordinate of `(a, b, c)`. -/
@[simp] theorem point₃_zero (a b c : ℝ) : point₃ a b c 0 = a := rfl

/-- The second coordinate of `(a, b, c)`. -/
@[simp] theorem point₃_one (a b c : ℝ) : point₃ a b c 1 = b := rfl

/-- The third coordinate of `(a, b, c)`. -/
@[simp] theorem point₃_two (a b c : ℝ) : point₃ a b c 2 = c := rfl

/-- A point of `ℝ³` is determined by its three coordinates. -/
theorem point₃_eta (q : EuclideanSpace ℝ (Fin 3)) : point₃ (q 0) (q 1) (q 2) = q := by
  ext i
  fin_cases i <;> rfl

/-- The point `(a, b, c)` depends continuously on a parameter when its coordinates do. -/
theorem continuous_point₃ {X : Type*} [TopologicalSpace X] {a b c : X → ℝ} (ha : Continuous a)
    (hb : Continuous b) (hc : Continuous c) : Continuous fun x => point₃ (a x) (b x) (c x) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

/-- The unit sphere of `ℝ³` about the origin is cut out by `x² + y² + z² = 1`. -/
theorem mem_sphere_iff_coord (q : EuclideanSpace ℝ (Fin 3)) :
    q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↔ q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm, ← Fin.sum_univ_three fun i => q i ^ 2,
    ← EuclideanSpace.real_norm_sq_eq]
  constructor
  · intro h
    rw [h, one_pow]
  · intro h
    have h0 := norm_nonneg q
    nlinarith [h, h0]

section Sphere

variable {S : Set (EuclideanSpace ℝ (Fin 3))}

/-- The point `(a, b, c)` lies on the unit sphere when `a² + b² + c² = 1`. -/
theorem point₃_mem (hS : ∀ q, q ∈ S ↔ q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = 1) {a b c : ℝ}
    (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) : point₃ a b c ∈ S :=
  (hS _).2 (by simpa using h)

/-- The inverse stereographic projection of the plane onto the unit sphere minus the pole
`(0, 0, 1)`: the point `x` goes to `(2x₀, 2x₁, ‖x‖² - 1) / (‖x‖² + 1)`. -/
def stereo (hS : ∀ q, q ∈ S ↔ q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = 1) (x : EuclideanSpace ℝ (Fin 2)) :
    S :=
  ⟨point₃ (2 * x 0 / (‖x‖ ^ 2 + 1)) (2 * x 1 / (‖x‖ ^ 2 + 1)) ((‖x‖ ^ 2 - 1) / (‖x‖ ^ 2 + 1)), by
    have h : (‖x‖ ^ 2 + 1 : ℝ) ≠ 0 := by positivity
    apply point₃_mem hS
    have hn := norm_sq_fin_two x
    field_simp
    nlinarith [hn]⟩

variable (hS : ∀ q, q ∈ S ↔ q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = 1)
include hS

/-- The third coordinate of the inverse stereographic projection. -/
theorem stereo_two (x : EuclideanSpace ℝ (Fin 2)) :
    (stereo hS x : EuclideanSpace ℝ (Fin 3)) 2 = (‖x‖ ^ 2 - 1) / (‖x‖ ^ 2 + 1) := rfl

/-- The inverse stereographic projection misses the pole `(0, 0, 1)`. -/
theorem stereo_two_ne_one (x : EuclideanSpace ℝ (Fin 2)) :
    (stereo hS x : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1 := by
  have h : (0 : ℝ) < ‖x‖ ^ 2 + 1 := by positivity
  rw [stereo_two, Ne, div_eq_one_iff_eq h.ne']
  intro h'
  linarith

/-- The inverse stereographic projection is continuous. -/
theorem continuous_stereo : Continuous (stereo hS) := by
  have h0 : ∀ x : EuclideanSpace ℝ (Fin 2), (‖x‖ ^ 2 + 1 : ℝ) ≠ 0 := fun x => by positivity
  have hd : Continuous fun x : EuclideanSpace ℝ (Fin 2) => ‖x‖ ^ 2 + 1 :=
    (continuous_norm.pow 2).add continuous_const
  refine Continuous.subtype_mk (continuous_point₃ ?_ ?_ ?_) _
  · exact (continuous_const.mul (EuclideanSpace.proj (0 : Fin 2)).continuous).div hd h0
  · exact (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2)).continuous).div hd h0
  · exact ((continuous_norm.pow 2).sub continuous_const).div hd h0

/-- The plane is homeomorphic to the unit sphere minus the pole `(0, 0, 1)`, by the inverse
stereographic projection; the inverse is `q ↦ (q₀, q₁) / (1 - q₂)`. -/
def planeHomeomorphPole : EuclideanSpace ℝ (Fin 2) ≃ₜ
    ↥{q : S | (q : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1} where
  toFun x := ⟨stereo hS x, stereo_two_ne_one hS x⟩
  invFun q := !₂[((q : S) : EuclideanSpace ℝ (Fin 3)) 0 /
      (1 - ((q : S) : EuclideanSpace ℝ (Fin 3)) 2),
    ((q : S) : EuclideanSpace ℝ (Fin 3)) 1 /
      (1 - ((q : S) : EuclideanSpace ℝ (Fin 3)) 2)]
  left_inv x := by
    have h : (‖x‖ ^ 2 + 1 : ℝ) ≠ 0 := by positivity
    have h2 : 1 - (‖x‖ ^ 2 - 1) / (‖x‖ ^ 2 + 1) = 2 / (‖x‖ ^ 2 + 1) := by
      field_simp
      ring
    ext i
    fin_cases i
    · change 2 * x 0 / (‖x‖ ^ 2 + 1) / (1 - (‖x‖ ^ 2 - 1) / (‖x‖ ^ 2 + 1)) = x 0
      rw [h2]
      field_simp
    · change 2 * x 1 / (‖x‖ ^ 2 + 1) / (1 - (‖x‖ ^ 2 - 1) / (‖x‖ ^ 2 + 1)) = x 1
      rw [h2]
      field_simp
  right_inv q := by
    apply Subtype.ext
    apply Subtype.ext
    have hs := (hS _).1 (q : S).2
    have hq : ((q : S) : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1 := q.2
    have hq' : 1 - ((q : S) : EuclideanSpace ℝ (Fin 3)) 2 ≠ 0 := sub_ne_zero.2 (Ne.symm hq)
    refine Eq.trans ?_ (point₃_eta _)
    beta_reduce
    generalize ((q : S) : EuclideanSpace ℝ (Fin 3)) 0 = a at *
    generalize ((q : S) : EuclideanSpace ℝ (Fin 3)) 1 = b at *
    generalize ((q : S) : EuclideanSpace ℝ (Fin 3)) 2 = c at *
    have hn : ‖(!₂[a / (1 - c), b / (1 - c)] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
        (1 + c) / (1 - c) := by
      rw [norm_sq_fin_two]
      change (a / (1 - c)) ^ 2 + (b / (1 - c)) ^ 2 = _
      field_simp
      nlinarith [hs]
    have hn1 : (1 + c) / (1 - c) + 1 = 2 / (1 - c) := by
      field_simp
      ring
    have hn2 : (1 + c) / (1 - c) - 1 = 2 * c / (1 - c) := by
      field_simp
      ring
    change point₃ (2 * (a / (1 - c)) / (‖(!₂[a / (1 - c), b / (1 - c)] :
        EuclideanSpace ℝ (Fin 2))‖ ^ 2 + 1))
      (2 * (b / (1 - c)) / (‖(!₂[a / (1 - c), b / (1 - c)] :
        EuclideanSpace ℝ (Fin 2))‖ ^ 2 + 1))
      ((‖(!₂[a / (1 - c), b / (1 - c)] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 - 1) /
        (‖(!₂[a / (1 - c), b / (1 - c)] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 + 1)) = point₃ a b c
    rw [hn, hn1, hn2]
    congr 1 <;> field_simp
  continuous_toFun := Continuous.subtype_mk (continuous_stereo hS) _
  continuous_invFun := by
    have h : ∀ i : Fin 3, Continuous fun q : ↥{q : S |
        (q : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1} => ((q : S) : EuclideanSpace ℝ (Fin 3)) i :=
      fun i => (EuclideanSpace.proj i).continuous.comp
        (continuous_subtype_val.comp continuous_subtype_val)
    have h0 : ∀ q : ↥{q : S | (q : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1},
        1 - ((q : S) : EuclideanSpace ℝ (Fin 3)) 2 ≠ 0 :=
      fun q => sub_ne_zero.2 (Ne.symm q.2)
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (h 0).div (continuous_const.sub (h 2)) h0
    · exact (h 1).div (continuous_const.sub (h 2)) h0

/-- The inverse stereographic projection is an open embedding of the plane into the unit
sphere. -/
theorem isOpenEmbedding_stereo : Topology.IsOpenEmbedding (stereo hS) := by
  have ho : IsOpen {q : S | (q : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1} :=
    isOpen_ne_fun ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_subtype_val)
      continuous_const
  exact ho.isOpenEmbedding_subtypeVal.comp (planeHomeomorphPole hS).isOpenEmbedding

/-- A point of the unit sphere other than the pole `(0, 0, 1)` is the image under the inverse
stereographic projection of a point `x` of the plane, and its height is
`(‖x‖² - 1) / (‖x‖² + 1)`. -/
theorem exists_stereo_eq {q : S} (hq : (q : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1) :
    ∃ x, stereo hS x = q ∧
      (q : EuclideanSpace ℝ (Fin 3)) 2 = (‖x‖ ^ 2 - 1) / (‖x‖ ^ 2 + 1) := by
  have hx : stereo hS ((planeHomeomorphPole hS).symm ⟨q, hq⟩) = q :=
    congrArg Subtype.val ((planeHomeomorphPole hS).apply_symm_apply ⟨q, hq⟩)
  refine ⟨(planeHomeomorphPole hS).symm ⟨q, hq⟩, hx, ?_⟩
  rw [← stereo_two hS, hx]

/-- The image of the open unit disc under the inverse stereographic projection is the open lower
hemisphere. -/
theorem image_stereo_ball :
    stereo hS '' Metric.ball 0 1 = {q : S | (q : EuclideanSpace ℝ (Fin 3)) 2 < 0} := by
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : ‖x‖ < 1 := mem_ball_zero_iff.1 hx
    have h : (0 : ℝ) < ‖x‖ ^ 2 + 1 := by positivity
    change (‖x‖ ^ 2 - 1) / (‖x‖ ^ 2 + 1) < 0
    apply div_neg_of_neg_of_pos _ h
    nlinarith [norm_nonneg x]
  · intro hq
    have hq' : (q : EuclideanSpace ℝ (Fin 3)) 2 < 0 := hq
    obtain ⟨x, hx, h3⟩ := exists_stereo_eq hS (q := q) (by linarith)
    refine ⟨x, ?_, hx⟩
    rw [mem_ball_zero_iff]
    have h : (0 : ℝ) < ‖x‖ ^ 2 + 1 := by positivity
    rw [h3, div_lt_iff₀ h] at hq'
    nlinarith [norm_nonneg x]

/-- The image of the closed unit disc under the inverse stereographic projection is the closed
lower hemisphere. -/
theorem image_stereo_closedBall :
    stereo hS '' Metric.closedBall 0 1 = {q : S | (q : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0} := by
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 hx
    have h : (0 : ℝ) < ‖x‖ ^ 2 + 1 := by positivity
    change (‖x‖ ^ 2 - 1) / (‖x‖ ^ 2 + 1) ≤ 0
    apply div_nonpos_of_nonpos_of_nonneg _ h.le
    nlinarith [norm_nonneg x]
  · intro hq
    have hq' : (q : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0 := hq
    obtain ⟨x, hx, h3⟩ := exists_stereo_eq hS (q := q) (by linarith)
    refine ⟨x, ?_, hx⟩
    rw [mem_closedBall_zero_iff]
    have h : (0 : ℝ) < ‖x‖ ^ 2 + 1 := by positivity
    rw [h3, div_le_iff₀ h] at hq'
    nlinarith [norm_nonneg x]

/-- The squared modulus of `a + b i` for a point `(a, b, c)` of the unit sphere is `1 - c²`. -/
theorem norm_sq_ofReal_add_mul_I (q : S) :
    ‖((q : EuclideanSpace ℝ (Fin 3)) 0 : ℂ) +
      ((q : EuclideanSpace ℝ (Fin 3)) 1 : ℂ) * Complex.I‖ ^ 2 =
      1 - (q : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 := by
  have hs := (hS _).1 q.2
  rw [Complex.sq_norm, Complex.normSq_add_mul_I]
  linarith

/-- The closed unit disc of `ℂ` is homeomorphic to the closed upper hemisphere of the unit sphere:
`w` goes to `(re w, im w, √(1 - |w|²))`, and the inverse is the vertical projection. -/
def closedBallHomeomorphUpper : Metric.closedBall (0 : ℂ) 1 ≃ₜ
    ↥{q : S | 0 ≤ (q : EuclideanSpace ℝ (Fin 3)) 2} where
  toFun w := ⟨⟨point₃ (w : ℂ).re (w : ℂ).im (Real.sqrt (1 - ‖(w : ℂ)‖ ^ 2)), by
    have hw : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2
    have h : (0 : ℝ) ≤ 1 - ‖(w : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (w : ℂ)]
    apply point₃_mem hS
    rw [Real.sq_sqrt h, Complex.sq_norm, Complex.normSq_apply]
    ring⟩, Real.sqrt_nonneg _⟩
  invFun q := ⟨(((q : S) : EuclideanSpace ℝ (Fin 3)) 0 : ℂ) +
      (((q : S) : EuclideanSpace ℝ (Fin 3)) 1 : ℂ) * Complex.I, by
    rw [mem_closedBall_zero_iff]
    have h1 := norm_sq_ofReal_add_mul_I hS (q : S)
    nlinarith [norm_nonneg ((((q : S) : EuclideanSpace ℝ (Fin 3)) 0 : ℂ) +
        (((q : S) : EuclideanSpace ℝ (Fin 3)) 1 : ℂ) * Complex.I),
      sq_nonneg (((q : S) : EuclideanSpace ℝ (Fin 3)) 2)]⟩
  left_inv w := by
    apply Subtype.ext
    change (((w : ℂ).re : ℂ) + ((w : ℂ).im : ℂ) * Complex.I) = w
    exact Complex.re_add_im _
  right_inv q := by
    apply Subtype.ext
    apply Subtype.ext
    have hq : 0 ≤ ((q : S) : EuclideanSpace ℝ (Fin 3)) 2 := q.2
    refine Eq.trans ?_ (point₃_eta _)
    have h1 := norm_sq_ofReal_add_mul_I hS (q : S)
    change point₃ (((((q : S) : EuclideanSpace ℝ (Fin 3)) 0 : ℂ) +
        (((q : S) : EuclideanSpace ℝ (Fin 3)) 1 : ℂ) * Complex.I).re)
      (((((q : S) : EuclideanSpace ℝ (Fin 3)) 0 : ℂ) +
        (((q : S) : EuclideanSpace ℝ (Fin 3)) 1 : ℂ) * Complex.I).im)
      (Real.sqrt (1 - ‖(((q : S) : EuclideanSpace ℝ (Fin 3)) 0 : ℂ) +
        (((q : S) : EuclideanSpace ℝ (Fin 3)) 1 : ℂ) * Complex.I‖ ^ 2)) = _
    rw [h1, sub_sub_cancel, Real.sqrt_sq hq]
    simp
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_point₃ ?_ ?_ ?_) _) _
    · exact Complex.continuous_re.comp continuous_subtype_val
    · exact Complex.continuous_im.comp continuous_subtype_val
    · exact Real.continuous_sqrt.comp
        (continuous_const.sub ((continuous_norm.comp continuous_subtype_val).pow 2))
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have h : ∀ i : Fin 3, Continuous fun q : ↥{q : S |
        0 ≤ (q : EuclideanSpace ℝ (Fin 3)) 2} => ((q : S) : EuclideanSpace ℝ (Fin 3)) i :=
      fun i => (EuclideanSpace.proj i).continuous.comp
        (continuous_subtype_val.comp continuous_subtype_val)
    exact (Complex.continuous_ofReal.comp (h 0)).add
      ((Complex.continuous_ofReal.comp (h 1)).mul continuous_const)

/-- The open unit disc of `ℂ` is homeomorphic to the open upper hemisphere of the unit sphere:
`w` goes to `(re w, im w, √(1 - |w|²))`, and the inverse is the vertical projection. -/
def ballHomeomorphUpper : Metric.ball (0 : ℂ) 1 ≃ₜ
    ↥{q : S | 0 < (q : EuclideanSpace ℝ (Fin 3)) 2} where
  toFun w := ⟨⟨point₃ (w : ℂ).re (w : ℂ).im (Real.sqrt (1 - ‖(w : ℂ)‖ ^ 2)), by
    have hw : ‖(w : ℂ)‖ < 1 := mem_ball_zero_iff.1 w.2
    have h : (0 : ℝ) ≤ 1 - ‖(w : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (w : ℂ)]
    apply point₃_mem hS
    rw [Real.sq_sqrt h, Complex.sq_norm, Complex.normSq_apply]
    ring⟩, by
    have hw : ‖(w : ℂ)‖ < 1 := mem_ball_zero_iff.1 w.2
    have h : (0 : ℝ) < 1 - ‖(w : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (w : ℂ)]
    exact Real.sqrt_pos.2 h⟩
  invFun q := ⟨(((q : S) : EuclideanSpace ℝ (Fin 3)) 0 : ℂ) +
      (((q : S) : EuclideanSpace ℝ (Fin 3)) 1 : ℂ) * Complex.I, by
    rw [mem_ball_zero_iff]
    have h1 := norm_sq_ofReal_add_mul_I hS (q : S)
    have hq : 0 < ((q : S) : EuclideanSpace ℝ (Fin 3)) 2 := q.2
    nlinarith [norm_nonneg ((((q : S) : EuclideanSpace ℝ (Fin 3)) 0 : ℂ) +
        (((q : S) : EuclideanSpace ℝ (Fin 3)) 1 : ℂ) * Complex.I),
      sq_pos_of_pos hq]⟩
  left_inv w := by
    apply Subtype.ext
    change (((w : ℂ).re : ℂ) + ((w : ℂ).im : ℂ) * Complex.I) = w
    exact Complex.re_add_im _
  right_inv q := by
    apply Subtype.ext
    apply Subtype.ext
    have hq : 0 < ((q : S) : EuclideanSpace ℝ (Fin 3)) 2 := q.2
    refine Eq.trans ?_ (point₃_eta _)
    have h1 := norm_sq_ofReal_add_mul_I hS (q : S)
    change point₃ (((((q : S) : EuclideanSpace ℝ (Fin 3)) 0 : ℂ) +
        (((q : S) : EuclideanSpace ℝ (Fin 3)) 1 : ℂ) * Complex.I).re)
      (((((q : S) : EuclideanSpace ℝ (Fin 3)) 0 : ℂ) +
        (((q : S) : EuclideanSpace ℝ (Fin 3)) 1 : ℂ) * Complex.I).im)
      (Real.sqrt (1 - ‖(((q : S) : EuclideanSpace ℝ (Fin 3)) 0 : ℂ) +
        (((q : S) : EuclideanSpace ℝ (Fin 3)) 1 : ℂ) * Complex.I‖ ^ 2)) = _
    rw [h1, sub_sub_cancel, Real.sqrt_sq hq.le]
    simp
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_point₃ ?_ ?_ ?_) _) _
    · exact Complex.continuous_re.comp continuous_subtype_val
    · exact Complex.continuous_im.comp continuous_subtype_val
    · exact Real.continuous_sqrt.comp
        (continuous_const.sub ((continuous_norm.comp continuous_subtype_val).pow 2))
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have h : ∀ i : Fin 3, Continuous fun q : ↥{q : S |
        0 < (q : EuclideanSpace ℝ (Fin 3)) 2} => ((q : S) : EuclideanSpace ℝ (Fin 3)) i :=
      fun i => (EuclideanSpace.proj i).continuous.comp
        (continuous_subtype_val.comp continuous_subtype_val)
    exact (Complex.continuous_ofReal.comp (h 0)).add
      ((Complex.continuous_ofReal.comp (h 1)).mul continuous_const)

end Sphere

/-- The closed unit disc of `ℂ` is homeomorphic to the closed unit disc of the Euclidean plane. -/
def closedBallComplexHomeomorphEuclidean : Metric.closedBall (0 : ℂ) 1 ≃ₜ
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 where
  toFun w := ⟨!₂[(w : ℂ).re, (w : ℂ).im], by
    have hw : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2
    rw [mem_closedBall_zero_iff]
    have h1 : ‖(!₂[(w : ℂ).re, (w : ℂ).im] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = ‖(w : ℂ)‖ ^ 2 := by
      rw [norm_sq_fin_two, Complex.sq_norm, Complex.normSq_apply]
      change (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 = _
      ring
    nlinarith [norm_nonneg (!₂[(w : ℂ).re, (w : ℂ).im] : EuclideanSpace ℝ (Fin 2)),
      norm_nonneg (w : ℂ)]⟩
  invFun x := ⟨((x : EuclideanSpace ℝ (Fin 2)) 0 : ℂ) +
      ((x : EuclideanSpace ℝ (Fin 2)) 1 : ℂ) * Complex.I, by
    have hx : ‖(x : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
    rw [mem_closedBall_zero_iff]
    have h1 : ‖((x : EuclideanSpace ℝ (Fin 2)) 0 : ℂ) +
        ((x : EuclideanSpace ℝ (Fin 2)) 1 : ℂ) * Complex.I‖ ^ 2 =
        ‖(x : EuclideanSpace ℝ (Fin 2))‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_add_mul_I, norm_sq_fin_two]
    nlinarith [norm_nonneg (((x : EuclideanSpace ℝ (Fin 2)) 0 : ℂ) +
        ((x : EuclideanSpace ℝ (Fin 2)) 1 : ℂ) * Complex.I),
      norm_nonneg (x : EuclideanSpace ℝ (Fin 2))]⟩
  left_inv w := by
    apply Subtype.ext
    change (((w : ℂ).re : ℂ) + ((w : ℂ).im : ℂ) * Complex.I) = w
    exact Complex.re_add_im _
  right_inv x := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact Complex.continuous_re.comp continuous_subtype_val
    · exact Complex.continuous_im.comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have h : ∀ i : Fin 2, Continuous fun x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
        (x : EuclideanSpace ℝ (Fin 2)) i :=
      fun i => (EuclideanSpace.proj i).continuous.comp continuous_subtype_val
    exact (Complex.continuous_ofReal.comp (h 0)).add
      ((Complex.continuous_ofReal.comp (h 1)).mul continuous_const)

end Surface
