import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Oval
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.StandardCharts
import Canon.Other.Proofs.Lemmas.FiniteType.ClasperClasp.SphereModel
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction

/-!
# Placing the clasp in the neighbourhood of a clasper

`place` is an orientation-preserving embedding of space into the box
`(-13, 13) × (-2, 2) × (-2, 2)` that commutes with the half turn and carries the horizontal
circle of the clasp onto the horizontal oval of the clasper with two disk-leaves and one edge.
-/

noncomputable section

open Set Topology Function Module
open scoped Manifold ContDiff

namespace Canon.ClaspModel

open UnknotTube (V)
open ClasperCharts (flipLinear flipLinear_apply)

/-! ### Squeezing a line into an interval -/

/-- The amount by which a point of the half line is pushed back. -/
def pushBack (u : ℝ) : ℝ := u ^ 2 * expNegInvGlue u / (1 + u * expNegInvGlue u)

/-- The denominator of the push is positive. -/
lemma pushBack_den_pos (u : ℝ) : 0 < 1 + u * expNegInvGlue u := by
  rcases le_or_gt u 0 with h | h
  · simp [expNegInvGlue.zero_of_nonpos h]
  · linarith [mul_nonneg h.le (expNegInvGlue.nonneg u)]

/-- The push is smooth. -/
lemma contDiff_pushBack : ContDiff ℝ ∞ pushBack := by
  have hg : ContDiff ℝ ∞ expNegInvGlue := expNegInvGlue.contDiff
  exact ((contDiff_id.pow 2).mul hg).div (contDiff_const.add (contDiff_id.mul hg))
    fun u => (pushBack_den_pos u).ne'

/-- The push vanishes on the negative half line, has derivative below one and pushes below one. -/
lemma pushBack_props (u : ℝ) :
    (u ≤ 0 → pushBack u = 0 ∧ deriv pushBack u = 0) ∧ deriv pushBack u < 1 ∧
      u - pushBack u < 1 := by
  have hd : HasDerivAt expNegInvGlue (expNegInvGlue u * u⁻¹ ^ 2) u := by
    have := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : Polynomial ℝ) u
    simp only [Polynomial.eval_one, one_mul, Polynomial.derivative_one, sub_zero, mul_one,
      Polynomial.eval_pow, Polynomial.eval_X] at this
    rwa [mul_comm] at this
  have hp : HasDerivAt pushBack (((2 * u * expNegInvGlue u +
      u ^ 2 * (expNegInvGlue u * u⁻¹ ^ 2)) * (1 + u * expNegInvGlue u) -
      u ^ 2 * expNegInvGlue u * (expNegInvGlue u + u * (expNegInvGlue u * u⁻¹ ^ 2))) /
        (1 + u * expNegInvGlue u) ^ 2) u := by
    refine ((((hasDerivAt_id u).pow 2).mul hd).div (((hasDerivAt_id u).mul hd).const_add 1)
      (pushBack_den_pos u).ne').congr_deriv ?_
    simp
  rw [hp.deriv]
  rcases le_or_gt u 0 with h | h
  · simp [pushBack, expNegInvGlue.zero_of_nonpos h]
    linarith
  · have hg : expNegInvGlue u = Real.exp (-u⁻¹) := if_neg h.not_ge
    have h1 : expNegInvGlue u < 1 := by
      rw [hg, Real.exp_lt_one_iff, neg_lt_zero]; exact inv_pos.2 h
    refine ⟨fun h' => absurd h' h.not_ge, ?_, ?_⟩
    · rw [div_lt_one (pow_pos (pushBack_den_pos u) 2)]
      field_simp
      nlinarith
    · have h2 : 1 - u⁻¹ < expNegInvGlue u := by
        rw [hg]
        linarith [Real.add_one_lt_exp (neg_ne_zero.2 (inv_ne_zero h.ne'))]
      rw [show u - pushBack u = u / (1 + u * expNegInvGlue u) by
        rw [pushBack, eq_div_iff (pushBack_den_pos u).ne', sub_mul,
          div_mul_cancel₀ _ (pushBack_den_pos u).ne']; ring,
        div_lt_one (pushBack_den_pos u)]
      have := mul_lt_mul_of_pos_left h2 h
      rw [mul_sub, mul_inv_cancel₀ h.ne', mul_one] at this
      linarith

/-- The increasing map of the line into `(-B, B)` that is the identity on `[-b, b]`. -/
def clamp (b B t : ℝ) : ℝ :=
  t - (B - b) * pushBack ((t - b) / (B - b)) + (B - b) * pushBack ((-t - b) / (B - b))

section clamp

variable {b B : ℝ} (hb : 0 ≤ b) (hB : b < B)

/-- The squeeze is odd. -/
lemma clamp_neg (t : ℝ) : clamp b B (-t) = -clamp b B t := by
  simp only [clamp, neg_neg]; ring

/-- The squeeze is smooth. -/
lemma contDiff_clamp : ContDiff ℝ ∞ (clamp b B) :=
  (contDiff_id.sub (contDiff_const.mul (contDiff_pushBack.comp
    ((contDiff_id.sub contDiff_const).div_const _)))).add (contDiff_const.mul
    (contDiff_pushBack.comp (((contDiff_id.neg).sub contDiff_const).div_const _)))

include hb hB

/-- The squeeze has positive derivative. -/
lemma exists_hasDerivAt_clamp (t : ℝ) : ∃ d, 0 < d ∧ HasDerivAt (clamp b B) d t := by
  have hp : ∀ u, HasDerivAt pushBack (deriv pushBack u) u := fun u =>
    (contDiff_pushBack.differentiable (by simp) u).hasDerivAt
  have hw : 0 < B - b := sub_pos.2 hB
  refine ⟨1 - deriv pushBack ((t - b) / (B - b)) - deriv pushBack ((-t - b) / (B - b)), ?_, ?_⟩
  · rcases le_total t 0 with h | h
    · rw [((pushBack_props _).1 (div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le)).2]
      linarith [(pushBack_props ((-t - b) / (B - b))).2.1]
    · rw [((pushBack_props ((-t - b) / (B - b))).1
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le)).2]
      linarith [(pushBack_props ((t - b) / (B - b))).2.1]
  · exact (((hasDerivAt_id t).sub (((hp _).comp t
      (((hasDerivAt_id t).sub_const b).div_const (B - b))).const_mul (B - b))).add
      (((hp _).comp t ((((hasDerivAt_id t).neg).sub_const b).div_const (B - b))).const_mul
        (B - b))).congr_deriv (by simp; field_simp; ring)

/-- The squeeze is injective. -/
lemma injective_clamp : Injective (clamp b B) :=
  (strictMono_of_deriv_pos fun t => by
    obtain ⟨d, hd, h⟩ := exists_hasDerivAt_clamp hb hB t
    rwa [h.deriv]).injective

/-- The squeeze fixes `[-b, b]` and takes values in `(-B, B)`. -/
lemma clamp_props (t : ℝ) : (|t| ≤ b → clamp b B t = t) ∧ |clamp b B t| < B := by
  have hw : 0 < B - b := sub_pos.2 hB
  have h0 : ∀ s, s ≤ b → pushBack ((s - b) / (B - b)) = 0 := fun s hs =>
    ((pushBack_props _).1 (div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le)).1
  have hlt : ∀ s, 0 ≤ s → clamp b B s < B ∧ 0 ≤ clamp b B s := fun s hs => by
    have e : clamp b B s = s - (B - b) * pushBack ((s - b) / (B - b)) := by
      rw [clamp, h0 (-s) (by linarith)]; ring
    refine ⟨?_, ?_⟩
    · have := mul_lt_mul_of_pos_left (pushBack_props ((s - b) / (B - b))).2.2 hw
      rw [mul_sub, mul_div_cancel₀ _ hw.ne', mul_one] at this
      linarith
    · have hs' : clamp b B 0 ≤ clamp b B s :=
        (strictMono_of_deriv_pos fun t => by
          obtain ⟨d, hd, h⟩ := exists_hasDerivAt_clamp hb hB t
          rwa [h.deriv]).monotone hs
      rwa [show clamp b B 0 = 0 by simp [clamp]] at hs'
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := abs_le.1 h
    rw [clamp, h0 t h2, h0 (-t) (by linarith)]; ring
  · rw [abs_lt]
    rcases le_total 0 t with h | h
    · obtain ⟨h1, h2⟩ := hlt t h
      constructor <;> linarith
    · obtain ⟨h1, h2⟩ := hlt (-t) (by linarith)
      rw [clamp_neg] at h1 h2
      constructor <;> linarith

end clamp

/-! ### The placement -/

/-- The cubic term of the change of the first coordinate. -/
def cubicB : ℝ := (10 * √2 - 13) / (4 * √2)

/-- The linear term of the change of the first coordinate. -/
def cubicA : ℝ := 3 / 2 * (√2 + 1) - cubicB * (√2 - 1) ^ 2

/-- The change of the first coordinate: it carries `±(√2 - 1)` to `±3/2` and `±(√2 + 1)` to
`±23/2`. -/
def cubic (x : ℝ) : ℝ := cubicA * x + cubicB * x ^ 3

/-- The slope of the cubic between two points. -/
def slope (l x : ℝ) : ℝ := cubicA + cubicB * (x ^ 2 + x * l + l ^ 2)

/-- The factor of the second coordinate over `x`. -/
def stretch (x : ℝ) : ℝ :=
  √(Clasper.ovalFactor (cubic x + 10) * (slope (-(√2 + 1)) x * slope (√2 - 1) x))

/-- The coefficients of the cubic are positive. -/
lemma cubic_coeff_pos : 0 < cubicA ∧ 0 < cubicB := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h1 : 7 / 5 < √2 := Real.lt_sqrt (by norm_num) |>.2 (by norm_num)
  have h2 : √2 < 3 / 2 := Real.sqrt_lt' (by norm_num) |>.2 (by norm_num)
  have hb : 0 < cubicB := div_pos (by linarith) (by positivity)
  have hb' : cubicB ≤ 1 := by
    rw [cubicB, div_le_one (by positivity)]; linarith
  refine ⟨?_, hb⟩
  rw [cubicA]
  nlinarith

/-- The values of the cubic at the ends of the circles. -/
lemma cubic_values : cubic (√2 - 1) = 3 / 2 ∧ cubic (√2 + 1) = 23 / 2 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h0 : √2 ≠ 0 := by positivity
  have hb : cubicB * (4 * √2) = 10 * √2 - 13 := div_mul_cancel₀ _ (by positivity)
  constructor <;> rw [cubic, cubicA]
  · linear_combination (3 / 2 : ℝ) * h
  · linear_combination (√2 + 1) * hb + (23 / 2 : ℝ) * h

/-- The cubic is odd and increasing. -/
lemma cubic_props :
    (∀ x, cubic (-x) = -cubic x) ∧ StrictMono cubic ∧
      ∀ x, ∃ d, 0 < d ∧ HasDerivAt cubic d x := by
  obtain ⟨ha, hb⟩ := cubic_coeff_pos
  have hd : ∀ x, HasDerivAt cubic (cubicA + cubicB * (3 * x ^ 2)) x := fun x =>
    (((hasDerivAt_id x).const_mul cubicA).add ((hasDerivAt_pow 3 x).const_mul cubicB)).congr_deriv
      (by simp)
  have hpos : ∀ x : ℝ, 0 < cubicA + cubicB * (3 * x ^ 2) := fun x => by positivity
  exact ⟨fun x => by simp [cubic]; ring,
    strictMono_of_deriv_pos fun x => by rw [(hd x).deriv]; exact hpos x,
    fun x => ⟨_, hpos x, hd x⟩⟩

/-- The slope of the cubic is positive. -/
lemma slope_pos (l x : ℝ) : 0 < slope l x := by
  obtain ⟨ha, hb⟩ := cubic_coeff_pos
  have : 0 ≤ x ^ 2 + x * l + l ^ 2 := by nlinarith [sq_nonneg (x + l), sq_nonneg x, sq_nonneg l]
  rw [slope]
  positivity

/-- The factor of the second coordinate is smooth and positive. -/
lemma stretch_props : ContDiff ℝ ∞ stretch ∧ ∀ x, 0 < stretch x := by
  have hpos : ∀ x, 0 < Clasper.ovalFactor (cubic x + 10) *
      (slope (-(√2 + 1)) x * slope (√2 - 1) x) := fun x =>
    mul_pos (Clasper.ovalFactor_pos _) (mul_pos (slope_pos _ _) (slope_pos _ _))
  refine ⟨ContDiff.sqrt ?_ fun x => (hpos x).ne', fun x => Real.sqrt_pos.2 (hpos x)⟩
  have hc : ContDiff ℝ ∞ fun x => cubic x + 10 := by unfold cubic; fun_prop
  have ho : ContDiff ℝ ∞ Clasper.ovalFactor :=
    Clasper.contDiff_profileQuot.mul
      (Clasper.contDiff_profileQuot.comp (contDiff_const.sub contDiff_id))
  exact (ho.comp hc).mul (by unfold slope; fun_prop)

/-- The squared height over the horizontal circle becomes the squared height of the oval. -/
lemma stretch_sq_mul (x : ℝ) :
    stretch x ^ 2 * (2 - (x + 1) ^ 2) =
      Clasper.ovalFactor (cubic x + 10) * (169 / 4 - (cubic x + 5) ^ 2) := by
  obtain ⟨e1, e2⟩ := cubic_values
  have e2' : cubic (-(√2 + 1)) = -(23 / 2) := by rw [cubic_props.1, e2]
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  rw [stretch, Real.sq_sqrt (mul_pos (Clasper.ovalFactor_pos _)
    (mul_pos (slope_pos _ _) (slope_pos _ _))).le, mul_assoc]
  congr 1
  calc slope (-(√2 + 1)) x * slope (√2 - 1) x * (2 - (x + 1) ^ 2)
      = (slope (-(√2 + 1)) x * (x - -(√2 + 1))) * (slope (√2 - 1) x * (√2 - 1 - x)) := by
        linear_combination -(slope (-(√2 + 1)) x * slope (√2 - 1) x) * h
    _ = (cubic x - cubic (-(√2 + 1))) * (cubic (√2 - 1) - cubic x) := by
        simp only [slope, cubic]; ring
    _ = 169 / 4 - (cubic x + 5) ^ 2 := by rw [e1, e2']; ring

/-- The embedding of space into the box. -/
def place (v : V) : V :=
  !₂[clamp (23 / 2) 13 (cubic (v 0)), clamp 1 2 (stretch (v 0) * v 1),
    clamp 1 2 (stretch (-v 0) * v 2)]

/-- The placement commutes with the half turn. -/
lemma place_flipLinear (v : V) : place (flipLinear v) = flipLinear (place v) := by
  ext i
  fin_cases i <;> simp [place, flipLinear_apply, cubic_props.1, clamp_neg]

/-- The placement is smooth. -/
lemma contDiff_place : ContDiff ℝ ∞ place := by
  have hk := stretch_props.1
  have hc : ContDiff ℝ ∞ cubic := by unfold cubic; fun_prop
  have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun v : V => v i := UnknotTube.contDiff_coord
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp only [place, PiLp.toLp_apply]
  · exact contDiff_clamp.comp (hc.comp (hp 0))
  · exact contDiff_clamp.comp ((hk.comp (hp 0)).mul (hp 1))
  · exact contDiff_clamp.comp ((hk.comp (hp 0).neg).mul (hp 2))

/-- The placement is injective. -/
lemma injective_place : Injective place := fun v w h => by
  have h' : ∀ i, place v i = place w i := fun i => by rw [h]
  have e0 : v 0 = w 0 := cubic_props.2.1.injective
    (injective_clamp (b := 23 / 2) (B := 13) (by norm_num) (by norm_num)
      (by simpa [place] using h' 0))
  have e1 : v 1 = w 1 := by
    have := injective_clamp (b := 1) (B := 2) (by norm_num) (by norm_num)
      (by simpa [place] using h' 1)
    rw [e0] at this
    exact mul_left_cancel₀ (stretch_props.2 _).ne' this
  have e2 : v 2 = w 2 := by
    have := injective_clamp (b := 1) (B := 2) (by norm_num) (by norm_num)
      (by simpa [place] using h' 2)
    rw [e0] at this
    exact mul_left_cancel₀ (stretch_props.2 _).ne' this
  ext i
  fin_cases i
  exacts [e0, e1, e2]

/-- The differential of the placement has positive determinant. -/
lemma exists_hasFDerivAt_place (v : V) :
    ∃ L : V →L[ℝ] V, HasFDerivAt place L v ∧ 0 < LinearMap.det L.toLinearMap := by
  obtain ⟨dc, hdc, hc⟩ := cubic_props.2.2 (v 0)
  obtain ⟨d0, hd0, h0⟩ := exists_hasDerivAt_clamp (b := 23 / 2) (B := 13) (by norm_num)
    (by norm_num) (cubic (v 0))
  obtain ⟨d1, hd1, h1⟩ := exists_hasDerivAt_clamp (b := 1) (B := 2) (by norm_num) (by norm_num)
    (stretch (v 0) * v 1)
  obtain ⟨d2, hd2, h2⟩ := exists_hasDerivAt_clamp (b := 1) (B := 2) (by norm_num) (by norm_num)
    (stretch (-v 0) * v 2)
  have hk : ∀ x, HasDerivAt stretch (deriv stretch x) x := fun x =>
    (stretch_props.1.differentiable (by simp) x).hasDerivAt
  have hco : ∀ i : Fin 3, HasFDerivAt (fun w : V => w i) (UnknotTube.coord i) v :=
    fun i => (UnknotTube.coord i).hasFDerivAt
  let L : V →L[ℝ] V := LinearMap.toContinuousLinearMap
    { toFun := fun w => !₂[d0 * dc * w 0,
        d1 * (deriv stretch (v 0) * v 1 * w 0 + stretch (v 0) * w 1),
        d2 * (-(deriv stretch (-v 0)) * v 2 * w 0 + stretch (-v 0) * w 2)]
      map_add' := fun u w => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r w => by ext i; fin_cases i <;> simp <;> ring }
  refine ⟨L, ?_, ?_⟩
  · rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
    intro i
    rw [hasFDerivWithinAt_univ]
    fin_cases i <;> simp only [place]
    · have := h0.comp_hasFDerivAt v (hc.comp_hasFDerivAt v (hco 0))
      refine this.congr_fderiv ?_
      ext w; simp [L]; ring
    · have := h1.comp_hasFDerivAt v (((hk _).comp_hasFDerivAt v (hco 0)).mul (hco 1))
      refine this.congr_fderiv ?_
      ext w; simp [L]; ring
    · have := h2.comp_hasFDerivAt v (((hk _).comp_hasFDerivAt v (hco 0).neg).mul (hco 2))
      refine this.congr_fderiv ?_
      ext w; simp [L]; ring
  · rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
      Matrix.det_fin_three]
    simp [L, LinearMap.toMatrix_apply]
    exact mul_pos (mul_pos (mul_pos hd0 hdc) (mul_pos hd1 (stretch_props.2 _)))
      (mul_pos hd2 (stretch_props.2 _))

/-- The placement preserves orientation and is a diffeomorphism onto an open set. -/
lemma place_props : IsOpenEmbedding place ∧ IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ place ∧
    ∀ v, PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) place v := by
  have hl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ place := fun v =>
    isLocalDiffeomorphAt_of_injOn isOpen_univ contDiff_place.contMDiff.contMDiffOn
      injective_place.injOn (fun w _ => by
        obtain ⟨L, hL, hdet⟩ := exists_hasFDerivAt_place w
        rw [mfderiv_eq_fderiv, hL.fderiv]
        exact (LinearMap.equivOfDetNeZero _ hdet.ne').bijective) (mem_univ v)
  refine ⟨IsLocalHomeomorph.isOpenEmbedding_of_injective hl.isLocalHomeomorph injective_place,
    hl, fun v => ?_⟩
  obtain ⟨L, hL, hdet⟩ := exists_hasFDerivAt_place v
  exact Clasper.preservesOrientationAt_affine hL hdet

/-- The placement takes values in the box. -/
lemma place_mem_box (v : V) : |place v 0| < 13 ∧ |place v 1| < 2 ∧ |place v 2| < 2 := by
  simp only [place, PiLp.toLp_apply]
  exact ⟨(clamp_props (by norm_num) (by norm_num) _).2,
    (clamp_props (by norm_num) (by norm_num) _).2, (clamp_props (by norm_num) (by norm_num) _).2⟩

/-- A point of the horizontal plane stays in it. -/
lemma place_two_eq_zero {v : V} (h : v 2 = 0) : place v 2 = 0 := by
  simp [place, h, (clamp_props (b := 1) (B := 2) (by norm_num) (by norm_num) 0).1 (by simp)]

/-- The oval through the left end and the middle of the edge, read from the round circle. -/
def leftOval : Set V := {p | Clasper.widen.symm !₂[p 0 + 10, p 1, p 2] ∈ Clasper.roundOval}

/-- The membership in the left oval in coordinates. -/
lemma mem_leftOval {p : V} : p ∈ leftOval ↔
    p 2 = 0 ∧ (p 0 + 5) ^ 2 + p 1 ^ 2 / Clasper.ovalFactor (p 0 + 10) = 169 / 4 := by
  show (!₂[_, _, _] : V) ∈ Clasper.roundOval ↔ _
  simp [Clasper.roundOval, mul_pow, inv_pow, Real.sq_sqrt (Clasper.ovalFactor_pos _).le,
    div_eq_inv_mul]
  intro
  rw [show (p 0 + 10 - 5) = p 0 + 5 by ring]

/-- The placement carries the horizontal circle onto the left oval. -/
lemma place_image_circleA : place '' circleA = leftOval := by
  obtain ⟨e1, e2⟩ := cubic_values
  have e2' : cubic (-(√2 + 1)) = -(23 / 2) := by rw [cubic_props.1, e2]
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hmono := cubic_props.2.1
  have key : ∀ v : V, v 2 = 0 → (v 0 + 1) ^ 2 + v 1 ^ 2 = 2 →
      place v = !₂[cubic (v 0), stretch (v 0) * v 1, 0] ∧
        (cubic (v 0) + 5) ^ 2 + (stretch (v 0) * v 1) ^ 2 /
          Clasper.ovalFactor (cubic (v 0) + 10) = 169 / 4 := by
    intro v hz hc
    have hx : v 0 ∈ Icc (-(√2 + 1)) (√2 - 1) := by
      have : |v 0 + 1| ≤ √2 := Real.abs_le_sqrt (by nlinarith [sq_nonneg (v 1)])
      rw [abs_le] at this
      constructor <;> linarith
    have hb : cubic (v 0) ∈ Icc (-(23 / 2) : ℝ) (3 / 2) :=
      ⟨e2' ▸ hmono.monotone hx.1, e1 ▸ hmono.monotone hx.2⟩
    have hy : (stretch (v 0) * v 1) ^ 2 =
        Clasper.ovalFactor (cubic (v 0) + 10) * (169 / 4 - (cubic (v 0) + 5) ^ 2) := by
      rw [mul_pow, show v 1 ^ 2 = 2 - (v 0 + 1) ^ 2 by linarith, stretch_sq_mul]
    have hy1 : (stretch (v 0) * v 1) ^ 2 ≤ 1 := by
      rw [hy, show cubic (v 0) + 5 = cubic (v 0) + 10 - 5 by ring]
      rcases le_total (cubic (v 0) + 10) 6 with h | h
      · rw [Clasper.ovalFactor_mul h]; exact Clasper.profile_le_one _
      · rw [← Clasper.ovalFactor_symm, show (cubic (v 0) + 10 - 5) ^ 2 =
          (10 - (cubic (v 0) + 10) - 5) ^ 2 by ring, Clasper.ovalFactor_mul (by linarith)]
        exact Clasper.profile_le_one _
    refine ⟨?_, ?_⟩
    · rw [place, (clamp_props (by norm_num) (by norm_num) _).1
        (abs_le.2 ⟨hb.1, by linarith [hb.2]⟩), (clamp_props (by norm_num) (by norm_num) _).1
        (abs_le_one_iff_mul_self_le_one.2 (by nlinarith)), hz, mul_zero,
        (clamp_props (by norm_num) (by norm_num) 0).1 (by simp)]
    · rw [hy, mul_div_cancel_left₀ _ (Clasper.ovalFactor_pos _).ne']; ring
  ext p
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨hc, hz⟩ := mem_circleA.1 hv
    obtain ⟨h, h'⟩ := key v hz hc
    rw [mem_leftOval, h]
    simpa using h'
  · intro hp
    obtain ⟨hz, hc⟩ := mem_leftOval.1 hp
    have hg := Clasper.ovalFactor_pos (p 0 + 10)
    have hb : p 0 ∈ Icc (cubic (-(√2 + 1))) (cubic (√2 - 1)) := by
      have : (p 0 + 5) ^ 2 ≤ (13 / 2) ^ 2 := by
        have := div_nonneg (sq_nonneg (p 1)) hg.le
        norm_num
        linarith
      obtain ⟨ha, hb⟩ := abs_le_of_sq_le_sq' this (by norm_num)
      rw [e1, e2']
      constructor <;> linarith
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc (by linarith [Real.sqrt_nonneg 2])
      (Continuous.continuousOn (by unfold cubic; fun_prop)) hb
    have hk := stretch_props.2 x
    let v : V := !₂[x, p 1 / stretch x, 0]
    have hv : (v 0 + 1) ^ 2 + v 1 ^ 2 = 2 := by
      have h := stretch_sq_mul x
      rw [hx, show 169 / 4 - (p 0 + 5) ^ 2 = p 1 ^ 2 / Clasper.ovalFactor (p 0 + 10) by linarith,
        mul_div_cancel₀ _ hg.ne'] at h
      simp [v, div_pow, ← h]
      field_simp
      ring
    refine ⟨v, mem_circleA.2 ⟨hv, rfl⟩, ?_⟩
    rw [(key v rfl hv).1]
    ext i
    fin_cases i <;> simp [v, hx, hz]
    field_simp

end Canon.ClaspModel

end
