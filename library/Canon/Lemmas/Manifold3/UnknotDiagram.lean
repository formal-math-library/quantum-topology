/-
The great circle of the 3-sphere and the two discs that push it into the equatorial 2-sphere.
-/
import Canon.Lemmas.Manifold3.PointedHeegaardDiagram
import Canon.Lemmas.Manifold3.HeegaardDiagram
import Canon.Knot.Basic
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.Kirby.HopfTube
import Canon.Lemmas.Manifold.ImmersionCriterion

/-!
# The great circle of the 3-sphere and its diagram of genus zero

The unit sphere of `ℝ⁴` is split into the hemispheres `0 ≤ x₁` and `x₁ ≤ 0`.  The great circle
`t ↦ (cos t, sin t, 0, 0)` crosses the equatorial 2-sphere `x₁ = 0` at the two points
`(-1, 0, 0, 0)` and `(1, 0, 0, 0)`.  Each of its two halves is pushed into the equatorial sphere
across a disc: a quarter of the great 2-sphere `x₃ = 0`, parametrised by the unit disc of the
complex plane so that the lower half of the unit circle goes to the half great circle and the
upper half to an arc of the equatorial sphere.

## Main definitions

* `Manifold3.UnknotDiagram.lower`, `Manifold3.UnknotDiagram.upper`: the two hemispheres.
* `Manifold3.UnknotDiagram.unknot`: the great circle, as a knot.
* `Manifold3.UnknotDiagram.disc`: the two discs.
* `Manifold3.UnknotDiagram.wPt`, `Manifold3.UnknotDiagram.zPt`: the two crossing points.
* `Knot.Link.fibreCircle p`: the circle over the point `p` in the product of the 2-sphere and
  the circle, a knot that is not null-homologous.
-/

noncomputable section

namespace Manifold3

open Set Metric Topology

open scoped Manifold RealInnerProductSpace

namespace UnknotDiagram

/-- The hemisphere `0 ≤ x₁` of the unit sphere of `ℝ⁴`, the lower handlebody. -/
def lower : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | 0 ≤ ⟪(x : EuclideanSpace ℝ (Fin 4)), EuclideanSpace.single 1 1⟫}

/-- The hemisphere `x₁ ≤ 0` of the unit sphere of `ℝ⁴`, the upper handlebody. -/
def upper : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | ⟪(x : EuclideanSpace ℝ (Fin 4)), EuclideanSpace.single 1 1⟫ ≤ 0}

/-- The lower hemisphere in coordinates. -/
theorem mem_lower_iff (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ lower ↔ 0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 1 := by
  simp [lower, EuclideanSpace.inner_single_right]

/-- The upper hemisphere in coordinates. -/
theorem mem_upper_iff (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ upper ↔ (x : EuclideanSpace ℝ (Fin 4)) 1 ≤ 0 := by
  simp [upper, EuclideanSpace.inner_single_right]

/-- The two hemispheres form a Heegaard splitting of genus zero of the 3-sphere. -/
theorem isHeegaardSplitting : IsHeegaardSplitting 0 lower upper :=
  isHeegaardSplitting_hemispheres (E := EuclideanSpace ℝ (Fin 4)) (by simp)
    (EuclideanSpace.single 1 1) (by simp)

/-- The sum of the squares of the coordinates of a point of the unit sphere of `ℝ⁴`. -/
theorem sum_sq (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 +
      (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 = 1 := by
  have h : ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
  have h2 : ‖(x : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1 := by rw [h, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at h2
  simpa only [Real.norm_eq_abs, sq_abs] using h2

/-- The great circle `t ↦ (cos t, sin t, 0, 0)` of the 3-sphere, as a knot. -/
def unknot : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 :=
  Kirby.complexHopf.component 0

/-- The point of `ℝ⁴` at the parameter `t` of the great circle. -/
theorem coe_unknot (t : ℝ) :
    ((unknot 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      !₂[Real.cos t, Real.sin t, 0, 0] :=
  Kirby.coe_complexHopf_zero t

/-- The points of the great circle are the points of the sphere whose last two coordinates
vanish. -/
theorem mem_carrier_unknot_iff (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ unknot.carrier ↔ (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧
      (x : EuclideanSpace ℝ (Fin 4)) 3 = 0 := by
  constructor
  · intro hx
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    rw [Subsingleton.elim i 0, coe_unknot]
    simp
  · rintro ⟨h2, h3⟩
    have hs := sum_sq x
    rw [h2, h3] at hs
    set c : ℂ :=
      ⟨(x : EuclideanSpace ℝ (Fin 4)) 0, (x : EuclideanSpace ℝ (Fin 4)) 1⟩ with hc
    have hn : ‖c‖ = 1 := by
      have : ‖c‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [hc]
        nlinarith
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg c) two_ne_zero).1 this
    have hc0 : c ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hn
      exact zero_ne_one hn
    refine mem_iUnion.2 ⟨0, Complex.arg c, Subtype.ext ?_⟩
    rw [coe_unknot, Complex.cos_arg hc0, Complex.sin_arg, hn, div_one, div_one]
    ext i
    fin_cases i
    · simp [hc]
    · simp [hc]
    · simp [h2]
    · simp [h3]

/-! ### The two discs between the knot and the surface -/

/-- The half-width `√(1 - (re x)²)` of the unit disc at the abscissa of `x`. -/
def rad (x : ℂ) : ℝ := √(1 - x.re ^ 2)

/-- The normalising factor `√(2 + 2 ‖x‖²)` of the parametrisation of the discs. -/
def nrm (x : ℂ) : ℝ := √(2 + 2 * x.re ^ 2 + 2 * x.im ^ 2)

/-- The normalising factor is positive. -/
theorem nrm_pos (x : ℂ) : 0 < nrm x :=
  Real.sqrt_pos.2 (by positivity)

/-- The square of the normalising factor. -/
theorem sq_nrm (x : ℂ) : nrm x ^ 2 = 2 + 2 * x.re ^ 2 + 2 * x.im ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The square of the norm of a complex number, in coordinates. -/
theorem re_sq_add_im_sq (x : ℂ) : x.re ^ 2 + x.im ^ 2 = ‖x‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The coordinates of a point of the unit disc. -/
theorem re_sq_add_im_sq_le {x : ℂ} (hx : ‖x‖ ≤ 1) : x.re ^ 2 + x.im ^ 2 ≤ 1 := by
  rw [re_sq_add_im_sq]
  exact pow_le_one₀ (norm_nonneg x) hx

/-- The square of the half-width at a point of the unit disc. -/
theorem sq_rad {x : ℂ} (hx : ‖x‖ ≤ 1) : rad x ^ 2 = 1 - x.re ^ 2 :=
  Real.sq_sqrt ((sq_nonneg x.im).trans (le_sub_iff_add_le'.2 (re_sq_add_im_sq_le hx)))

/-- The half-width is not negative. -/
theorem rad_nonneg (x : ℂ) : 0 ≤ rad x :=
  Real.sqrt_nonneg _

/-- The ordinate of a point of the unit disc is at most the half-width in absolute value. -/
theorem abs_im_le_rad {x : ℂ} (hx : ‖x‖ ≤ 1) : |x.im| ≤ rad x :=
  Real.abs_le_sqrt (le_sub_iff_add_le'.2 (re_sq_add_im_sq_le hx))

/-- The point `x` lies on the upper half of the unit circle exactly when its ordinate is the
half-width. -/
theorem rad_eq_im_iff {x : ℂ} (hx : ‖x‖ ≤ 1) : rad x = x.im ↔ ‖x‖ = 1 ∧ 0 ≤ x.im := by
  have h1 := sq_rad hx
  have h2 := re_sq_add_im_sq x
  constructor
  · intro h
    have h0 : 0 ≤ x.im := h ▸ rad_nonneg x
    refine ⟨(pow_eq_one_iff_of_nonneg (norm_nonneg x) two_ne_zero).1 ?_, h0⟩
    rw [← h2, ← h, h1]
    ring
  · rintro ⟨h, h0⟩
    rw [h, one_pow] at h2
    have : rad x ^ 2 = x.im ^ 2 := by rw [h1]; exact sub_eq_iff_eq_add'.2 h2.symm
    exact (pow_left_inj₀ (rad_nonneg x) h0 two_ne_zero).1 this

/-- The point `x` lies on the lower half of the unit circle exactly when its ordinate is the
opposite of the half-width. -/
theorem rad_eq_neg_im_iff {x : ℂ} (hx : ‖x‖ ≤ 1) : rad x = -x.im ↔ ‖x‖ = 1 ∧ x.im ≤ 0 := by
  have h1 := sq_rad hx
  have h2 := re_sq_add_im_sq x
  constructor
  · intro h
    have h0 : x.im ≤ 0 := by linarith [rad_nonneg x]
    refine ⟨(pow_eq_one_iff_of_nonneg (norm_nonneg x) two_ne_zero).1 ?_, h0⟩
    rw [← h2]
    nlinarith
  · rintro ⟨h, h0⟩
    rw [h, one_pow] at h2
    have : rad x ^ 2 = (-x.im) ^ 2 := by rw [h1]; linarith
    exact (pow_left_inj₀ (rad_nonneg x) (neg_nonneg.2 h0) two_ne_zero).1 this

/-- The vector of `ℝ⁴` at the point `x` of the unit disc: the disc is mapped onto a quarter of a
great 2-sphere, the lower half of its boundary circle onto half of the great circle
`(cos t, sin t, 0, 0)` and the upper half onto an arc in the sphere `x₁ = 0`; the sign `σ`
chooses the hemisphere. -/
def discVec (σ : ℝ) (x : ℂ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[2 * x.re / nrm x, σ * (rad x - x.im) / nrm x, (rad x + x.im) / nrm x, 0]

/-- The parametrisation of the discs takes the unit disc into the unit sphere. -/
theorem norm_discVec {σ : ℝ} (hσ : σ ^ 2 = 1) {x : ℂ} (hx : ‖x‖ ≤ 1) : ‖discVec σ x‖ = 1 := by
  have h : ‖discVec σ x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [discVec, Real.norm_eq_abs, sq_abs]
    have hn := sq_nrm x
    have hr := sq_rad hx
    have hp := nrm_pos x
    simp
    field_simp
    nlinarith
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h


/-- The half-width is continuous. -/
theorem continuous_rad : Continuous rad :=
  Real.continuous_sqrt.comp (by fun_prop)

/-- The normalising factor is continuous. -/
theorem continuous_nrm : Continuous nrm :=
  Real.continuous_sqrt.comp (by fun_prop)

/-- The parametrisation of the discs is continuous. -/
theorem continuous_discVec (σ : ℝ) : Continuous (discVec σ) := by
  have h1 := continuous_rad
  have h2 := continuous_nrm
  have h3 : ∀ x, nrm x ≠ 0 := fun x => (nrm_pos x).ne'
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact (by fun_prop : Continuous fun x : ℂ => 2 * x.re).div h2 h3
  · exact ((continuous_const.mul (h1.sub Complex.continuous_im))).div h2 h3
  · exact (h1.add Complex.continuous_im).div h2 h3
  · exact continuous_const

/-- The coordinate `1` of the parametrisation of the discs. -/
theorem discVec_one (σ : ℝ) (x : ℂ) : discVec σ x 1 = σ * (rad x - x.im) / nrm x := rfl

/-- The coordinate `2` of the parametrisation of the discs. -/
theorem discVec_two (σ : ℝ) (x : ℂ) : discVec σ x 2 = (rad x + x.im) / nrm x := rfl

/-- The coordinate `3` of the parametrisation of the discs. -/
theorem discVec_three (σ : ℝ) (x : ℂ) : discVec σ x 3 = 0 := rfl

/-- The parametrisation of the discs is injective on the unit disc. -/
theorem discVec_injOn {σ : ℝ} (hσ : σ ^ 2 = 1) {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (h : discVec σ x = discVec σ y) : x = y := by
  have hσ0 : σ ≠ 0 := by
    rintro rfl
    norm_num at hσ
  have e0 : 2 * x.re / nrm x = 2 * y.re / nrm y := congrFun (congrArg (⇑) h) 0
  have e1 : σ * (rad x - x.im) / nrm x = σ * (rad y - y.im) / nrm y :=
    congrFun (congrArg (⇑) h) 1
  have e2 : (rad x + x.im) / nrm x = (rad y + y.im) / nrm y := congrFun (congrArg (⇑) h) 2
  have e1' : (rad x - x.im) / nrm x = (rad y - y.im) / nrm y := by
    rw [mul_div_assoc, mul_div_assoc] at e1
    exact mul_left_cancel₀ hσ0 e1
  have hnx := nrm_pos x
  have hny := nrm_pos y
  have hrx := sq_rad hx
  have hry := sq_rad hy
  have er : rad x / nrm x = rad y / nrm y := by
    have : (rad x - x.im) / nrm x + (rad x + x.im) / nrm x =
        (rad y - y.im) / nrm y + (rad y + y.im) / nrm y := by rw [e1', e2]
    rw [← add_div, ← add_div] at this
    have h2 : 2 * (rad x / nrm x) = 2 * (rad y / nrm y) := by
      rw [← mul_div_assoc, ← mul_div_assoc]
      convert this using 2 <;> ring
    linarith
  have ei : x.im / nrm x = y.im / nrm y := by
    have : (rad x + x.im) / nrm x - rad x / nrm x = (rad y + y.im) / nrm y - rad y / nrm y := by
      rw [e2, er]
    rw [← sub_div, ← sub_div] at this
    simpa using this
  have ere : x.re / nrm x = y.re / nrm y := by
    rw [mul_div_assoc, mul_div_assoc] at e0
    linarith
  -- the normalising factors agree
  have hn : nrm x = nrm y := by
    have h1 : (x.re / nrm x) ^ 2 + (rad x / nrm x) ^ 2 = 1 / nrm x ^ 2 := by
      rw [div_pow, div_pow, hrx]
      field_simp
      exact add_sub_cancel _ _
    have h2 : (y.re / nrm y) ^ 2 + (rad y / nrm y) ^ 2 = 1 / nrm y ^ 2 := by
      rw [div_pow, div_pow, hry]
      field_simp
      exact add_sub_cancel _ _
    rw [ere, er, h2] at h1
    have h3 : nrm y ^ 2 = nrm x ^ 2 := by
      have := congrArg (fun t => t⁻¹) h1
      simpa using this
    exact ((pow_left_inj₀ hnx.le hny.le two_ne_zero).1 h3.symm)
  rw [hn] at ere ei
  apply Complex.ext
  · exact (div_left_inj' hny.ne').1 ere
  · exact (div_left_inj' hny.ne').1 ei

/-- The disc of sign `σ`: a quarter of the great 2-sphere `x₃ = 0`, bounded by half of the great
circle `(cos t, sin t, 0, 0)` and an arc of the sphere `x₁ = 0`. -/
def disc (σ : ℝ) (hσ : σ ^ 2 = 1) (x : closedBall (0 : ℂ) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨discVec σ x, mem_sphere_zero_iff_norm.2 (norm_discVec hσ (mem_closedBall_zero_iff.1 x.2))⟩

/-- The point of `ℝ⁴` at a point of a disc. -/
theorem coe_disc (σ : ℝ) (hσ : σ ^ 2 = 1) (x : closedBall (0 : ℂ) 1) :
    (disc σ hσ x : EuclideanSpace ℝ (Fin 4)) = discVec σ x := rfl

/-- The discs are embedded. -/
theorem isEmbedding_disc (σ : ℝ) (hσ : σ ^ 2 = 1) : IsEmbedding (disc σ hσ) := by
  have hc : Continuous (disc σ hσ) :=
    ((continuous_discVec σ).comp continuous_subtype_val).subtype_mk _
  refine (hc.isClosedEmbedding fun x y h => Subtype.ext ?_).isEmbedding
  exact discVec_injOn hσ (mem_closedBall_zero_iff.1 x.2) (mem_closedBall_zero_iff.1 y.2)
    (congrArg Subtype.val h)

/-- The disc of sign `1` lies in the lower hemisphere. -/
theorem disc_one_mem_lower (x : closedBall (0 : ℂ) 1) : disc 1 (one_pow 2) x ∈ lower := by
  have hx := mem_closedBall_zero_iff.1 x.2
  rw [mem_lower_iff, coe_disc, discVec_one, one_mul]
  exact div_nonneg (sub_nonneg.2 ((le_abs_self (x : ℂ).im).trans (abs_im_le_rad hx))) (nrm_pos _).le

/-- The disc of sign `-1` lies in the upper hemisphere. -/
theorem disc_neg_one_mem_upper (x : closedBall (0 : ℂ) 1) :
    disc (-1) (by norm_num) x ∈ upper := by
  have hx := mem_closedBall_zero_iff.1 x.2
  rw [mem_upper_iff, coe_disc, discVec_one]
  have : 0 ≤ (rad (x : ℂ) - (x : ℂ).im) / nrm x :=
    div_nonneg (sub_nonneg.2 ((le_abs_self (x : ℂ).im).trans (abs_im_le_rad hx))) (nrm_pos _).le
  have h2 : -1 * (rad (x : ℂ) - (x : ℂ).im) / nrm x =
      -((rad (x : ℂ) - (x : ℂ).im) / nrm x) := by
    ring
  exact h2.trans_le (neg_nonpos.2 this)

/-- The disc of sign `1` meets the upper hemisphere along the upper half of its boundary. -/
theorem disc_one_mem_upper_iff (x : closedBall (0 : ℂ) 1) :
    disc 1 (one_pow 2) x ∈ upper ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im := by
  have hx := mem_closedBall_zero_iff.1 x.2
  rw [mem_upper_iff, coe_disc, discVec_one, one_mul, ← rad_eq_im_iff hx,
    div_le_iff₀ (nrm_pos _), zero_mul]
  have := abs_im_le_rad hx
  have h2 := le_abs_self (x : ℂ).im
  constructor <;> intro h <;> linarith

/-- The disc of sign `-1` meets the lower hemisphere along the upper half of its boundary. -/
theorem disc_neg_one_mem_lower_iff (x : closedBall (0 : ℂ) 1) :
    disc (-1) (by norm_num) x ∈ lower ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im := by
  have hx := mem_closedBall_zero_iff.1 x.2
  rw [mem_lower_iff, coe_disc, discVec_one, ← rad_eq_im_iff hx, le_div_iff₀ (nrm_pos _),
    zero_mul]
  have := abs_im_le_rad hx
  have h2 := le_abs_self (x : ℂ).im
  constructor <;> intro h <;> linarith

/-- A disc meets the great circle along the lower half of its boundary. -/
theorem disc_mem_carrier_iff (σ : ℝ) (hσ : σ ^ 2 = 1) (x : closedBall (0 : ℂ) 1) :
    disc σ hσ x ∈ unknot.carrier ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0 := by
  have hx := mem_closedBall_zero_iff.1 x.2
  rw [mem_carrier_unknot_iff, coe_disc, discVec_two, discVec_three, ← rad_eq_neg_im_iff hx,
    div_eq_zero_iff]
  have := (nrm_pos (x : ℂ)).ne'
  constructor
  · rintro ⟨h | h, -⟩
    · linarith
    · exact absurd h this
  · intro h
    exact ⟨Or.inl (by linarith), rfl⟩


/-- Every point of the great circle on the side of sign `σ` lies on the disc of sign `σ`. -/
theorem exists_disc_eq (σ : ℝ) (hσ : σ ^ 2 = 1) {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : y ∈ unknot.carrier) (h1 : 0 ≤ σ * (y : EuclideanSpace ℝ (Fin 4)) 1) :
    ∃ x, disc σ hσ x = y := by
  obtain ⟨h2, h3⟩ := (mem_carrier_unknot_iff y).1 hy
  have hs := sum_sq y
  rw [h2, h3] at hs
  obtain ⟨a, ha⟩ : ∃ a : ℝ, (y : EuclideanSpace ℝ (Fin 4)) 0 = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, (y : EuclideanSpace ℝ (Fin 4)) 1 = b := ⟨_, rfl⟩
  rw [ha, hb] at hs
  rw [hb] at h1
  have hab : a ^ 2 + b ^ 2 = 1 := by linarith
  have hsb : (σ * b) ^ 2 = b ^ 2 := by rw [mul_pow, hσ, one_mul]
  obtain ⟨x, hre, him⟩ : ∃ x : ℂ, x.re = a ∧ x.im = -(σ * b) := ⟨⟨a, -(σ * b)⟩, rfl, rfl⟩
  have hxn : ‖x‖ = 1 := by
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg x) two_ne_zero).1 ?_
    rw [← re_sq_add_im_sq, hre, him]
    nlinarith
  have hrad : rad x = σ * b := by
    rw [rad, hre, show 1 - a ^ 2 = (σ * b) ^ 2 by nlinarith, Real.sqrt_sq h1]
  have hnrm : nrm x = 2 := by
    rw [nrm, hre, him, show 2 + 2 * a ^ 2 + 2 * (-(σ * b)) ^ 2 = 2 ^ 2 by nlinarith,
      Real.sqrt_sq (by norm_num)]
  refine ⟨⟨x, mem_closedBall_zero_iff.2 hxn.le⟩, Subtype.ext ?_⟩
  rw [coe_disc]
  ext i
  fin_cases i
  · change 2 * x.re / nrm x = (y : EuclideanSpace ℝ (Fin 4)) 0
    rw [hnrm, hre, ha]
    ring
  · change σ * (rad x - x.im) / nrm x = (y : EuclideanSpace ℝ (Fin 4)) 1
    rw [hnrm, hrad, him, hb]
    linear_combination b * hσ
  · change (rad x + x.im) / nrm x = (y : EuclideanSpace ℝ (Fin 4)) 2
    rw [hrad, him, h2]
    ring
  · exact h3.symm

/-- The basepoint `(-1, 0, 0, 0)`, where the great circle passes from the lower to the upper
hemisphere. -/
def wPt : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := unknot 0 Real.pi

/-- The basepoint `(1, 0, 0, 0)`, where the great circle passes from the upper to the lower
hemisphere. -/
def zPt : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := unknot 0 0

/-- The great circle is in the lower hemisphere where the sine is not negative. -/
theorem unknot_mem_lower_iff (t : ℝ) : unknot 0 t ∈ lower ↔ 0 ≤ Real.sin t := by
  rw [mem_lower_iff, coe_unknot]
  simp

/-- The great circle is in the upper hemisphere where the sine is not positive. -/
theorem unknot_mem_upper_iff (t : ℝ) : unknot 0 t ∈ upper ↔ Real.sin t ≤ 0 := by
  rw [mem_upper_iff, coe_unknot]
  simp

/-- Two points of the great circle agree when the cosines and the sines agree. -/
theorem unknot_eq_iff (s t : ℝ) :
    unknot 0 s = unknot 0 t ↔ Real.cos s = Real.cos t ∧ Real.sin s = Real.sin t := by
  rw [Subtype.ext_iff, coe_unknot, coe_unknot]
  constructor
  · intro h
    exact ⟨by simpa using congrFun (congrArg (⇑) h) 0,
      by simpa using congrFun (congrArg (⇑) h) 1⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]

/-- The great circle meets the equatorial sphere in the two basepoints. -/
theorem carrier_inter : unknot.carrier ∩ (lower ∩ upper) = {wPt, zPt} := by
  ext x
  constructor
  · rintro ⟨hx, h1, h2⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    rw [Subsingleton.elim i 0] at h1 h2 ⊢
    rw [unknot_mem_lower_iff] at h1
    rw [unknot_mem_upper_iff] at h2
    have hs : Real.sin t = 0 := le_antisymm h2 h1
    have hc : Real.cos t ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq t
      rw [hs] at this
      linarith
    have hm : (Real.cos t - 1) * (Real.cos t + 1) = 0 := by linear_combination hc
    rcases mul_eq_zero.1 hm with h | h
    on_goal 1 => replace h : Real.cos t = 1 := sub_eq_zero.1 h
    on_goal 2 => replace h : Real.cos t = -1 := add_eq_zero_iff_eq_neg.1 h
    · right
      rw [mem_singleton_iff, zPt, unknot_eq_iff]
      simp [hs, h]
    · left
      rw [wPt, unknot_eq_iff]
      simp [hs, h]
  · rintro (rfl | rfl)
    · exact ⟨mem_iUnion.2 ⟨0, mem_range_self _⟩, (unknot_mem_lower_iff _).2 (by simp),
        (unknot_mem_upper_iff _).2 (by simp)⟩
    · exact ⟨mem_iUnion.2 ⟨0, mem_range_self _⟩, (unknot_mem_lower_iff _).2 (by simp),
        (unknot_mem_upper_iff _).2 (by simp)⟩

/-- The two crossing points are different. -/
theorem wPt_ne_zPt : wPt ≠ zPt := by
  intro h
  rw [wPt, zPt, unknot_eq_iff] at h
  simp at h
  linarith [h]

/-- The two crossing points lie on the equatorial sphere. -/
theorem wPt_mem : wPt ∈ lower ∩ upper := by
  have : wPt ∈ unknot.carrier ∩ (lower ∩ upper) := by
    rw [carrier_inter]
    exact Or.inl rfl
  exact this.2

/-- The two crossing points lie on the equatorial sphere. -/
theorem zPt_mem : zPt ∈ lower ∩ upper := by
  have : zPt ∈ unknot.carrier ∩ (lower ∩ upper) := by
    rw [carrier_inter]
    exact Or.inr rfl
  exact this.2

/-- On the two hemispheres, a point of the equatorial sphere and no circles form a pointed
Heegaard diagram of genus zero with one basepoint. -/
theorem isPointedHeegaardDiagram (α β : Fin (0 + 1 - 1) → Circle → _)
    {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hp : p ∈ lower ∩ upper) :
    IsPointedHeegaardDiagram 0 1 lower upper α β ![p] := by
  have hα : circleSet α = ∅ := iUnion_of_empty (ι := Fin 0) _
  have hβ : circleSet β = ∅ := iUnion_of_empty (ι := Fin 0) _
  refine isPointedHeegaardDiagram_one_iff.2
    ⟨isHeegaardDiagram_zero_iff.2 isHeegaardSplitting, fun q hq => ?_, ?_⟩
  · rw [hα] at hq
    exact absurd hq.1 (notMem_empty q)
  · rw [hα, hβ, union_empty, sdiff_empty]
    exact hp

/-- The great circle passes from the lower to the upper hemisphere at the point
`(-1, 0, 0, 0)` and from the upper to the lower hemisphere at the point `(1, 0, 0, 0)`. -/
theorem crosses : ∃ s t ε : ℝ, 0 < ε ∧ unknot 0 s = wPt ∧ unknot 0 t = zPt ∧ ∀ u ∈ Ioo 0 ε,
    unknot 0 (s - u) ∉ upper ∧ unknot 0 (s + u) ∉ lower ∧ unknot 0 (t - u) ∉ lower ∧
      unknot 0 (t + u) ∉ upper := by
  refine ⟨Real.pi, 0, Real.pi, Real.pi_pos, rfl, rfl, fun u hu => ?_⟩
  have h := Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [unknot_mem_upper_iff, Real.sin_pi_sub]
    exact not_le.2 h
  · rw [unknot_mem_lower_iff, add_comm, Real.sin_add_pi]
    exact not_le.2 (neg_lt_zero.2 h)
  · rw [unknot_mem_lower_iff, zero_sub, Real.sin_neg]
    exact not_le.2 (neg_lt_zero.2 h)
  · rw [unknot_mem_upper_iff, zero_add]
    exact not_le.2 h

/-- A short time before it reaches the point `(1, 0, 0, 0)` the great circle is in the upper
hemisphere. -/
theorem unknot_sub_mem_upper {s u : ℝ} (hs : unknot 0 s = zPt) (hu : 0 < u) (hu' : u < Real.pi) :
    unknot 0 (s - u) ∈ upper := by
  have hs' : unknot 0 s = unknot 0 0 := hs
  rw [unknot_eq_iff, Real.cos_zero, Real.sin_zero] at hs'
  rw [unknot_mem_upper_iff, Real.sin_sub, hs'.1, hs'.2]
  have := Real.sin_pos_of_pos_of_lt_pi hu hu'
  linarith

/-- A short time before it reaches the point `(-1, 0, 0, 0)` the great circle is in the lower
hemisphere. -/
theorem unknot_sub_mem_lower {s u : ℝ} (hs : unknot 0 s = wPt) (hu : 0 < u) (hu' : u < Real.pi) :
    unknot 0 (s - u) ∈ lower := by
  have hs' : unknot 0 s = unknot 0 Real.pi := hs
  rw [unknot_eq_iff, Real.cos_pi, Real.sin_pi] at hs'
  rw [unknot_mem_lower_iff, Real.sin_sub, hs'.1, hs'.2]
  have := Real.sin_pos_of_pos_of_lt_pi hu hu'
  linarith

/-- The last coordinate vanishes on the two discs. -/
theorem disc_three (σ : ℝ) (hσ : σ ^ 2 = 1) (x : closedBall (0 : ℂ) 1) :
    (disc σ hσ x : EuclideanSpace ℝ (Fin 4)) 3 = 0 := rfl

/-- In the lower hemisphere the great circle is one arc, which bounds a disc together with an
arc of the equatorial sphere; the disc misses every family of circles off the great 2-sphere
`x₃ = 0`. -/
theorem lower_arcs {ι : Type*} (α : ι → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hα : ∀ i u, (α i u : EuclideanSpace ℝ (Fin 4)) 3 ≠ 0) :
    ∃ D : Fin 1 → closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (∀ i, IsEmbedding (D i) ∧ range (D i) ⊆ lower \ circleSet α) ∧
      (Pairwise fun i j => Disjoint (range (D i)) (range (D j))) ∧
      (∀ i (x : closedBall (0 : ℂ) 1), D i x ∈ upper ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im) ∧
      (∀ i (x : closedBall (0 : ℂ) 1),
        D i x ∈ unknot.carrier ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0) ∧
      unknot.carrier ∩ lower ⊆ ⋃ i, range (D i) := by
  refine ⟨fun _ => disc 1 (one_pow 2), fun i => ⟨isEmbedding_disc _ _, ?_⟩,
    fun i j hij => absurd (Subsingleton.elim i j) hij, fun i x => disc_one_mem_upper_iff x,
    fun i x => disc_mem_carrier_iff _ _ x, ?_⟩
  · rintro _ ⟨x, rfl⟩
    refine ⟨disc_one_mem_lower x, fun hx => ?_⟩
    obtain ⟨j, u, hu⟩ := mem_iUnion.1 hx
    exact hα j u (by rw [hu, disc_three])
  · rintro y ⟨hy, hl⟩
    obtain ⟨x, rfl⟩ := exists_disc_eq 1 (one_pow 2) hy
      (by rw [one_mul]; exact (mem_lower_iff y).1 hl)
    exact mem_iUnion.2 ⟨0, mem_range_self x⟩

/-- In the upper hemisphere the great circle is one arc, which bounds a disc together with an
arc of the equatorial sphere; the disc misses every family of circles off the great 2-sphere
`x₃ = 0`. -/
theorem upper_arcs {ι : Type*} (β : ι → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hβ : ∀ i u, (β i u : EuclideanSpace ℝ (Fin 4)) 3 ≠ 0) :
    ∃ D : Fin 1 → closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (∀ i, IsEmbedding (D i) ∧ range (D i) ⊆ upper \ circleSet β) ∧
      (Pairwise fun i j => Disjoint (range (D i)) (range (D j))) ∧
      (∀ i (x : closedBall (0 : ℂ) 1), D i x ∈ lower ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im) ∧
      (∀ i (x : closedBall (0 : ℂ) 1),
        D i x ∈ unknot.carrier ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0) ∧
      unknot.carrier ∩ upper ⊆ ⋃ i, range (D i) := by
  refine ⟨fun _ => disc (-1) (by norm_num), fun i => ⟨isEmbedding_disc _ _, ?_⟩,
    fun i j hij => absurd (Subsingleton.elim i j) hij,
    fun i x => disc_neg_one_mem_lower_iff x, fun i x => disc_mem_carrier_iff _ _ x, ?_⟩
  · rintro _ ⟨x, rfl⟩
    refine ⟨disc_neg_one_mem_upper x, fun hx => ?_⟩
    obtain ⟨j, u, hu⟩ := mem_iUnion.1 hx
    exact hβ j u (by rw [hu, disc_three])
  · rintro y ⟨hy, hu⟩
    obtain ⟨x, rfl⟩ := exists_disc_eq (-1) (by norm_num) hy
      (by linarith [(mem_upper_iff y).1 hu])
    exact mem_iUnion.2 ⟨0, mem_range_self x⟩

end UnknotDiagram

end Manifold3

namespace Knot.Link

open Set Metric Topology

open scoped Manifold

/-- The fibre circle over a point `p` of the 2-sphere in the product of the 2-sphere and the
circle, as a knot: `t ↦ (p, exp (i t))`. -/
def fibreCircle (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Link ((𝓡 2).prod (𝓡 1)) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) 1 where
  toFun _ t := (p, Circle.exp t)
  contMDiff' _ := contMDiff_const.prodMk contMDiff_circleExp
  periodic' _ t := by simp [Circle.exp_add]
  mfderiv_ne_zero' _ t := by
    intro h
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2)
        (fun _ : ℝ => p) t := mdifferentiableAt_const
    have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t :=
      (contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero
    rw [mfderiv_prodMk h1 h2] at h
    refine Manifold.mfderiv_circleExp_ne_zero t (ContinuousLinearMap.ext fun v => ?_)
    exact congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) =>
      (L v).2) h
  injective' i j s t h := by
    refine ⟨Subsingleton.elim _ _, ?_⟩
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd h)
    exact ⟨m, by linarith⟩

end Knot.Link
