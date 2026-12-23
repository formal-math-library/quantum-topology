/-
A fifth curve that closes the chain of four curves of genus two to a cycle.
-/
import Canon.Lemmas.Surface.GenusTwoCrossings
import Canon.Lemmas.Surface.DualCurveComplement
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Lemmas.Surface.StandardHalfTurn

/-!
# A cycle of five curves in genus two

On `Surface.standard 2` the left section, the left hole, the middle section and the right hole
form a chain.  The lift of the circle of radius `47/60` about `(-1/12, 1/5)` is a fifth curve: it
touches the right hole and the outer seam, where it changes sheets, so it crosses the right hole
and the left section once and misses the left hole and the middle section.  With either of the
last two it does not separate the surface.

## Main definitions

* `Surface.GenusTwo.fifthLoop`: the fifth curve.

## Main results

* `Surface.GenusTwo.geometricIntersection_fifthLoop_leftSection`,
  `Surface.GenusTwo.geometricIntersection_fifthLoop_rightHole`: its two intersection numbers `1`.
* `Surface.GenusTwo.isConnected_compl_fifthLoop_leftHole`,
  `Surface.GenusTwo.isConnected_compl_fifthLoop_middleSection`: the two non-separating pairs.
-/

noncomputable section

open Topology Set

namespace Surface.GenusTwo

/-! ### The curve -/

/-- The abscissa of the fifth curve. -/
def fifthX (u : Circle) : ℝ := -1 / 12 + 47 / 60 * (u : ℂ).re

/-- The ordinate of the fifth curve. -/
def fifthY (u : Circle) : ℝ := 1 / 5 + 47 / 60 * (u : ℂ).im

/-- The linear form that vanishes where the fifth curve changes sheets. -/
def fifthForm (u : Circle) : ℝ := 15 * (u : ℂ).re + 16 * (u : ℂ).im - 9

/-- The factor of the profile of the left hole along the fifth curve. -/
def fifthFactor (u : Circle) : ℝ := (fifthX u + 1 / 2) ^ 2 + fifthY u ^ 2 - 1 / 36

/-- The factor under the root is positive. -/
theorem fifthFactor_pos (u : Circle) : 0 < fifthFactor u := by
  have h := re_sq_add_im_sq u
  have h2 : (2350 * (u : ℂ).re + 1128 * (u : ℂ).im) ^ 2 ≤ 2700 ^ 2 := by
    nlinarith [sq_nonneg (2350 * (u : ℂ).im - 1128 * (u : ℂ).re)]
  have h3 := (abs_le_of_sq_le_sq' h2 (by norm_num)).1
  simp only [fifthFactor, fifthX, fifthY]
  nlinarith

/-- The fifth curve lies on the standard surface. -/
theorem fifth_mem (u : Circle) :
    (!₂[fifthX u, fifthY u, 47 / 1800 * fifthForm u * Real.sqrt (fifthFactor u)] :
      EuclideanSpace ℝ (Fin 3)) ∈ standard 2 := by
  rw [mem_iff]
  show (47 / 1800 * fifthForm u * Real.sqrt (fifthFactor u)) ^ 2 =
    (1 - fifthX u ^ 2 - fifthY u ^ 2) * (((fifthX u + 1 / 2) ^ 2 + fifthY u ^ 2 - 1 / 36) *
      ((fifthX u - 1 / 2) ^ 2 + fifthY u ^ 2 - 1 / 36))
  rw [mul_pow, Real.sq_sqrt (fifthFactor_pos u).le]
  have h := re_sq_add_im_sq u
  have hA : 1 - fifthX u ^ 2 - fifthY u ^ 2 =
      47 / 1800 * (13 + 5 * (u : ℂ).re - 12 * (u : ℂ).im) := by
    simp only [fifthX, fifthY]
    linear_combination (-(47 / 60) ^ 2 : ℝ) * h
  have hC : (fifthX u - 1 / 2) ^ 2 + fifthY u ^ 2 - 1 / 36 =
      47 / 1800 * (37 - 35 * (u : ℂ).re + 12 * (u : ℂ).im) := by
    simp only [fifthX, fifthY]
    linear_combination ((47 / 60) ^ 2 : ℝ) * h
  have hid : (13 + 5 * (u : ℂ).re - 12 * (u : ℂ).im) * (37 - 35 * (u : ℂ).re + 12 * (u : ℂ).im) =
      fifthForm u ^ 2 := by
    simp only [fifthForm]
    linear_combination (-400 : ℝ) * h
  rw [hA, hC, fifthFactor]
  linear_combination
    (-(47 / 1800) ^ 2 * ((fifthX u + 1 / 2) ^ 2 + fifthY u ^ 2 - 1 / 36) : ℝ) * hid

/-- The fifth curve is continuous. -/
theorem continuous_fifth : Continuous fun u : Circle =>
    (!₂[fifthX u, fifthY u, 47 / 1800 * fifthForm u * Real.sqrt (fifthFactor u)] :
      EuclideanSpace ℝ (Fin 3)) := by
  have hx : Continuous fifthX := by unfold fifthX; fun_prop
  have hy : Continuous fifthY := by unfold fifthY; fun_prop
  have hl : Continuous fifthForm := by unfold fifthForm; fun_prop
  refine continuous_vec3 hx hy ((continuous_const.mul hl).mul ?_)
  refine Real.continuous_sqrt.comp ?_
  show Continuous fun u => (fifthX u + 1 / 2) ^ 2 + fifthY u ^ 2 - 1 / 36
  fun_prop

/-- The fifth curve of the cycle. -/
def fifthLoop : C(Circle, standard 2) :=
  ⟨fun u => ⟨_, fifth_mem u⟩, continuous_fifth.subtype_mk _⟩

/-- The coordinates of the fifth curve. -/
theorem fifthLoop_coord (u : Circle) :
    (fifthLoop u : EuclideanSpace ℝ (Fin 3)) 0 = fifthX u ∧
      (fifthLoop u : EuclideanSpace ℝ (Fin 3)) 1 = fifthY u ∧
      (fifthLoop u : EuclideanSpace ℝ (Fin 3)) 2 =
        47 / 1800 * fifthForm u * Real.sqrt (fifthFactor u) :=
  ⟨rfl, rfl, rfl⟩

/-- The fifth curve is simple. -/
theorem fifthLoop_injective : Function.Injective fifthLoop := by
  intro u v e
  have e0 : fifthX u = fifthX v :=
    congrArg (fun q : standard 2 => (q : EuclideanSpace ℝ (Fin 3)) 0) e
  have e1 : fifthY u = fifthY v :=
    congrArg (fun q : standard 2 => (q : EuclideanSpace ℝ (Fin 3)) 1) e
  simp only [fifthX] at e0
  simp only [fifthY] at e1
  exact Circle.ext (Complex.ext (by linarith) (by linarith))

/-- The fifth curve is a simple closed curve. -/
theorem isSimpleClosedCurve_range_fifthLoop : IsSimpleClosedCurve (range fifthLoop) :=
  ⟨fifthLoop, (fifthLoop.continuous.isClosedEmbedding fifthLoop_injective).isEmbedding, rfl⟩

/-! ### The disjoint curves -/

/-- The fifth curve misses the left hole. -/
theorem disjoint_fifthLoop_leftHole : Disjoint (range fifthLoop) (range (holeLoop 2 0)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨u, rfl⟩ h
  have h2 := ((mem_range_holeLoop_iff 0 _).1 h).2
  rw [(fifthLoop_coord u).1, (fifthLoop_coord u).2.1, holeCentre_zero] at h2
  have h3 := fifthFactor_pos u
  rw [fifthFactor] at h3
  nlinarith

/-- The fifth curve misses the middle section. -/
theorem disjoint_fifthLoop_middleSection :
    Disjoint (range fifthLoop) (axisSection (-1 / 3) (1 / 3)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨u, rfl⟩ ⟨hy, ha, hb⟩
  rw [(fifthLoop_coord u).2.1, fifthY] at hy
  rw [(fifthLoop_coord u).1, fifthX] at ha hb
  have h := re_sq_add_im_sq u
  have hi : (u : ℂ).im = -12 / 47 := by linarith
  rw [hi] at h
  nlinarith

/-! ### The right hole -/

/-- The parameter of the point where the fifth curve meets the right hole. -/
theorem re_im_eq_of_fifthLoop_mem_rightHole {u : Circle}
    (h : fifthLoop u ∈ range (holeLoop 2 1)) :
    (u : ℂ).re = 35 / 37 ∧ (u : ℂ).im = -12 / 37 := by
  obtain ⟨hz, hc⟩ := (mem_range_holeLoop_iff 1 _).1 h
  rw [(fifthLoop_coord u).2.2] at hz
  rw [(fifthLoop_coord u).1, (fifthLoop_coord u).2.1, holeCentre_one, fifthX, fifthY] at hc
  have hl : fifthForm u = 0 := by
    rcases mul_eq_zero.1 hz with h | h
    · exact (mul_eq_zero.1 h).resolve_left (by norm_num)
    · exact absurd h (Real.sqrt_pos.2 (fifthFactor_pos u)).ne'
  rw [fifthForm] at hl
  have hu := re_sq_add_im_sq u
  have h2 : 37 - 35 * (u : ℂ).re + 12 * (u : ℂ).im = 0 := by
    linear_combination (1800 / 47 : ℝ) * hc - (47 / 2 : ℝ) * hu
  constructor <;> linarith

/-- Minus the vector `(1/16 - d², z)`, where `d` is the distance to the right centre. -/
def rightVector (q : standard 2) : ℂ :=
  -⟨1 / 16 - (((q : EuclideanSpace ℝ (Fin 3)) 0 - 1 / 2) ^ 2 +
      (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2), (q : EuclideanSpace ℝ (Fin 3)) 2⟩

/-- The vector round the right hole is continuous. -/
theorem continuous_rightVector : Continuous rightVector := by
  refine Continuous.neg (Complex.equivRealProdCLM.symm.continuous.comp
    (Continuous.prodMk ?_ ?_)) <;> fun_prop

/-- Over the disc of radius `1/4` about the right centre the height vanishes only on the right
hole. -/
theorem mem_rightHole_of_height_eq_zero (q : standard 2)
    (hz : (q : EuclideanSpace ℝ (Fin 3)) 2 = 0)
    (hd : ((q : EuclideanSpace ℝ (Fin 3)) 0 - 1 / 2) ^ 2 +
      (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 ≤ 1 / 16) : q ∈ range (holeLoop 2 1) := by
  obtain ⟨b1, b2, b3⟩ := sheet_bounds q
  refine (mem_range_holeLoop_iff 1 q).2 ⟨hz, ?_⟩
  rw [holeCentre_one]
  have hm := (mem_iff _).1 q.2
  rw [hz] at hm
  rcases mul_eq_zero.1 (hm.symm.trans (by norm_num)) with h | h
  · nlinarith
  · rcases mul_eq_zero.1 h with h | h
    · nlinarith
    · linarith

/-- The vector round the right hole never vanishes. -/
theorem rightVector_ne_zero (q : standard 2) : rightVector q ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [rightVector, Complex.neg_re, Complex.neg_im, Complex.zero_re, Complex.zero_im,
    neg_eq_zero] at hre him
  have h2 := ((mem_range_holeLoop_iff 1 q).1
    (mem_rightHole_of_height_eq_zero q him (by linarith))).2
  rw [holeCentre_one] at h2
  linarith

/-- A map to the circle that takes the value `-1` only on the right hole. -/
def rightAngle : C(standard 2, Circle) :=
  dirMap ⟨rightVector, continuous_rightVector⟩ rightVector_ne_zero

/-- Off the right hole the angle is not `-1`. -/
theorem rightAngle_ne_neg_one {q : standard 2} (hq : q ∉ range (holeLoop 2 1)) :
    rightAngle q ≠ -1 := by
  intro h
  have h' : rightVector q / (‖rightVector q‖ : ℂ) = -1 := congrArg Subtype.val h
  have hn := norm_pos_iff.2 (rightVector_ne_zero q)
  rw [div_eq_iff (by exact_mod_cast hn.ne')] at h'
  have hre := congrArg Complex.re h'
  have him := congrArg Complex.im h'
  simp only [neg_mul, one_mul, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, neg_zero] at hre him
  generalize ‖rightVector q‖ = n at hn hre
  simp only [rightVector, Complex.neg_re, Complex.neg_im, neg_eq_zero] at hre him
  exact hq (mem_rightHole_of_height_eq_zero q him (by linarith))

/-- The angle `rightAngle` is essential along the fifth curve. -/
theorem not_nullhomotopic_rightAngle_fifthLoop : ¬ (rightAngle.comp fifthLoop).Nullhomotopic := by
  intro hn
  let w₁ : C(Circle, ℂ) :=
    ⟨fun u => -((⟨16, 15⟩ : ℂ) * u - ⟨0, 9⟩), by fun_prop⟩
  let w₂ : C(Circle, ℂ) := ⟨fun u => -((⟨16, 15⟩ : ℂ) * u), by fun_prop⟩
  have hc : (⟨16, 15⟩ : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.re h
  have h₂ : ∀ u, w₂ u ≠ 0 := fun u => neg_ne_zero.2 (mul_ne_zero hc u.coe_ne_zero)
  have hseg2 : ∀ (t : unitInterval) (u : Circle),
      (1 - (t : ℝ)) • w₁ u + (t : ℝ) • w₂ u ≠ 0 := by
    intro t u h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp [w₁, w₂] at hre him
    have hu := re_sq_add_im_sq u
    have ht0 := t.2.1
    have ht1 := t.2.2
    have e1 : 16 * (u : ℂ).re - 15 * (u : ℂ).im = 0 := by linarith
    have e2 : 15 * (u : ℂ).re + 16 * (u : ℂ).im = 9 * (1 - (t : ℝ)) := by linarith
    have e3 : (16 * (u : ℂ).re - 15 * (u : ℂ).im) ^ 2 +
        (15 * (u : ℂ).re + 16 * (u : ℂ).im) ^ 2 = 481 := by linear_combination 481 * hu
    rw [e1, e2] at e3
    nlinarith
  have h₁ : ∀ u, w₁ u ≠ 0 := fun u h => hseg2 0 u (by simp [h])
  have step1 : (rightAngle.comp fifthLoop).Homotopic (dirMap w₁ h₁) := by
    have e : rightAngle.comp fifthLoop =
        dirMap ((⟨rightVector, continuous_rightVector⟩ : C(standard 2, ℂ)).comp fifthLoop)
          fun _ => rightVector_ne_zero _ := rfl
    rw [e]
    refine dirMap_homotopic _ _ _ _ fun t u h => ?_
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp [w₁, rightVector, (fifthLoop_coord u).1, (fifthLoop_coord u).2.1,
      (fifthLoop_coord u).2.2] at hre him
    have hu := re_sq_add_im_sq u
    have ht0 := t.2.1
    have ht1 := t.2.2
    set a := (u : ℂ).re with ha
    set b := (u : ℂ).im with hb
    set r := Real.sqrt (fifthFactor u)
    have hr : 0 < r := Real.sqrt_pos.2 (fifthFactor_pos u)
    have hco : 0 < (1 - (t : ℝ)) * (47 / 1800 * r) + t := by
      rcases ht0.lt_or_eq with h' | h'
      · nlinarith [mul_nonneg (sub_nonneg.2 ht1) (by positivity : (0 : ℝ) ≤ 47 / 1800 * r)]
      · rw [← h']
        simpa using hr
    have hl : fifthForm u = 0 := by
      have : fifthForm u * ((1 - (t : ℝ)) * (47 / 1800 * r) + t) = 0 := by
        simp only [fifthForm, ← ha, ← hb] at him ⊢
        linear_combination -him
      exact (mul_eq_zero.1 this).resolve_right hco.ne'
    simp only [fifthForm, ← ha, ← hb] at hl
    simp only [fifthX, fifthY, ← ha, ← hb] at hre
    have hk : (16 * a - 15 * b) ^ 2 = 20 ^ 2 := by
      linear_combination 481 * hu - (15 * a + 16 * b + 9) * hl
    have hq : 3600 * (1 / 16 - ((-1 / 12 + 47 / 60 * a - 1 / 2) ^ 2 + (1 / 5 + 47 / 60 * b) ^ 2)) =
        -3353 + 3290 * a - 1128 * b := by linear_combination -2209 * hu
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hk with hk | hk
    · have hpos : 0 < -3353 + 3290 * a - 1128 * b := by linarith
      nlinarith
    · have hneg : -3353 + 3290 * a - 1128 * b < 0 := by linarith
      nlinarith
  have step2 : (dirMap w₁ h₁).Homotopic (dirMap w₂ h₂) := dirMap_homotopic _ _ _ _ hseg2
  have hn2 : (dirMap w₂ h₂).Nullhomotopic :=
    nullhomotopic_of_homotopic (step1.trans step2).symm hn
  let e : Circle := Circle.ofNonzero ⟨-(⟨16, 15⟩ : ℂ), neg_ne_zero.2 hc⟩
  have heq : (⟨fun z => e⁻¹ * z, by fun_prop⟩ : C(Circle, Circle)).comp (dirMap w₂ h₂) =
      ContinuousMap.id Circle := by
    ext u
    show ((e⁻¹ * dirMap w₂ h₂ u : Circle) : ℂ) = u
    rw [Circle.coe_mul, Circle.coe_inv, coe_dirMap]
    show ((-(⟨16, 15⟩ : ℂ)) / ‖-(⟨16, 15⟩ : ℂ)‖)⁻¹ *
      (-((⟨16, 15⟩ : ℂ) * u) / ‖-((⟨16, 15⟩ : ℂ) * u)‖) = u
    rw [norm_neg, norm_neg, norm_mul, Circle.norm_coe, mul_one]
    have : (‖(⟨16, 15⟩ : ℂ)‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hc
    field_simp
  exact Circle.not_nullhomotopic_id (heq ▸ hn2.comp_right _)

/-- The fifth curve and the right hole have intersection number one. -/
theorem geometricIntersection_fifthLoop_rightHole :
    geometricIntersection (range fifthLoop) (range (holeLoop 2 1)) = 1 := by
  refine le_antisymm ((geometricIntersection_le_encard_inter_self _ _).trans ?_)
    (one_le_geometricIntersection_of_ne_neg_one rightAngle fifthLoop
      (fun _ => rightAngle_ne_neg_one) not_nullhomotopic_rightAngle_fifthLoop)
  refine encard_le_one_iff.2 ?_
  rintro _ _ ⟨⟨u, rfl⟩, hu⟩ ⟨⟨v, rfl⟩, hv⟩
  obtain ⟨hur, hui⟩ := re_im_eq_of_fifthLoop_mem_rightHole hu
  obtain ⟨hvr, hvi⟩ := re_im_eq_of_fifthLoop_mem_rightHole hv
  exact congrArg fifthLoop (Circle.ext (Complex.ext (hur.trans hvr.symm) (hui.trans hvi.symm)))

/-! ### The left section -/

/-- The square of half-side `1/50` about the origin. -/
def sheetSquare : Set (ℝ × ℝ) := Ioo (-1 / 50) (1 / 50) ×ˢ Ioo (-1 / 50) (1 / 50)

/-- The fifth curve crosses the left section once. -/
theorem crossOnce_fifthLoop_leftSection :
    CrossOnce (range fifthLoop) (axisSection (-1) (-2 / 3)) := by
  let r : ℝ × ℝ → ℝ := fun p => Real.sqrt ((47 / 60) ^ 2 + p.2 - (p.1 - 1 / 5) ^ 2)
  let F : ℝ × ℝ → ℂ := fun p => ⟨-1 / 12 - r p, p.1⟩
  have hp : ∀ p ∈ sheetSquare, r p ^ 2 = (47 / 60) ^ 2 + p.2 - (p.1 - 1 / 5) ^ 2 ∧
      73 / 100 < r p ∧ r p < 79 / 100 ∧ 0 < prof (F p) := by
    rintro ⟨u, v⟩ ⟨⟨hu1, hu2⟩, hv1, hv2⟩
    have hu : (u - 1 / 5) ^ 2 < 49 / 1000 := by nlinarith
    have hin : 0 ≤ (47 / 60 : ℝ) ^ 2 + v - (u - 1 / 5) ^ 2 := by nlinarith
    have h2 := Real.sq_sqrt hin
    have hr1 : 73 / 100 < r (u, v) := (Real.lt_sqrt (by norm_num)).2 (by
      show _ < (47 / 60 : ℝ) ^ 2 + v - (u - 1 / 5) ^ 2
      nlinarith)
    have hr2 : r (u, v) < 79 / 100 := (Real.sqrt_lt' (by norm_num)).2 (by
      show (47 / 60 : ℝ) ^ 2 + v - (u - 1 / 5) ^ 2 < _
      nlinarith)
    refine ⟨h2, hr1, hr2, (prof_pos_iff _).2 ⟨?_, ?_, ?_⟩⟩ <;> simp only [F] <;> nlinarith
  have hFc : Continuous F := by
    refine Complex.equivRealProdCLM.symm.continuous.comp (Continuous.prodMk ?_ continuous_fst)
    fun_prop
  let D : standard 2 → ℝ := fun q => ((q : EuclideanSpace ℝ (Fin 3)) 0 + 1 / 12) ^ 2 +
    ((q : EuclideanSpace ℝ (Fin 3)) 1 - 1 / 5) ^ 2 - (47 / 60) ^ 2
  let W : Set (standard 2) := {q |
    ((q : EuclideanSpace ℝ (Fin 3)) 1, D q) ∈ sheetSquare ∧
    (q : EuclideanSpace ℝ (Fin 3)) 0 < -1 / 12 ∧ (q : EuclideanSpace ℝ (Fin 3)) 2 < 0}
  have c0 : Continuous fun q : standard 2 => (q : EuclideanSpace ℝ (Fin 3)) 0 := by fun_prop
  have c1 : Continuous fun q : standard 2 => (q : EuclideanSpace ℝ (Fin 3)) 1 := by fun_prop
  have c2 : Continuous fun q : standard 2 => (q : EuclideanSpace ℝ (Fin 3)) 2 := by fun_prop
  have hD : Continuous D := by fun_prop
  have hW : IsOpen W :=
    ((isOpen_Ioo.prod isOpen_Ioo).preimage (c1.prodMk hD)).inter
      ((isOpen_lt c0 continuous_const).inter (isOpen_lt c2 continuous_const))
  let f : sheetSquare → standard 2 := fun p =>
    ⟨sheetPt (-1) (F p), sheetPt_mem (by norm_num) (hp p p.2).2.2.2.le⟩
  have hDf : ∀ p : sheetSquare, D (f p) = (p : ℝ × ℝ).2 := by
    intro p
    show (-1 / 12 - r p + 1 / 12) ^ 2 + ((p : ℝ × ℝ).1 - 1 / 5) ^ 2 - (47 / 60) ^ 2 = _
    linear_combination (hp p p.2).1
  have hfW : ∀ p, f p ∈ W := by
    intro p
    refine ⟨?_, ?_, ?_⟩
    · rw [hDf]
      exact p.2
    · show -1 / 12 - r p < -1 / 12
      linarith [(hp p p.2).2.1]
    · show (-1 : ℝ) * Real.sqrt (prof (F p)) < 0
      linarith [Real.sqrt_pos.2 (hp p p.2).2.2.2]
  let e : sheetSquare ≃ₜ W :=
    { toFun := fun p => ⟨f p, hfW p⟩
      invFun := fun q => ⟨_, q.2.1⟩
      left_inv := fun p => Subtype.ext (Prod.ext rfl (hDf p))
      right_inv := fun q => by
        obtain ⟨-, hx, hz⟩ := q.2
        have ex : -1 / 12 - r ((q.1 : EuclideanSpace ℝ (Fin 3)) 1, D q.1) =
            (q.1 : EuclideanSpace ℝ (Fin 3)) 0 := by
          show -1 / 12 - Real.sqrt ((47 / 60) ^ 2 + D q.1 -
            ((q.1 : EuclideanSpace ℝ (Fin 3)) 1 - 1 / 5) ^ 2) = _
          rw [show (47 / 60) ^ 2 + D q.1 - ((q.1 : EuclideanSpace ℝ (Fin 3)) 1 - 1 / 5) ^ 2 =
              (-((q.1 : EuclideanSpace ℝ (Fin 3)) 0 + 1 / 12)) ^ 2 by simp only [D]; ring,
            Real.sqrt_sq (by linarith)]
          ring
        refine Subtype.ext (Subtype.ext (vec3_ext ex rfl ?_))
        show (-1 : ℝ) * Real.sqrt (prof ⟨-1 / 12 - r ((q.1 : EuclideanSpace ℝ (Fin 3)) 1, D q.1),
          (q.1 : EuclideanSpace ℝ (Fin 3)) 1⟩) = _
        rw [ex]
        show (-1 : ℝ) * Real.sqrt (prof (proj q.1)) = _
        rw [← sq_height, ← neg_sq, Real.sqrt_sq (by linarith)]
        ring
      continuous_toFun := (((continuous_sheetPt (-1)).comp
        (hFc.comp continuous_subtype_val)).subtype_mk _).subtype_mk _
      continuous_invFun := ((c1.prodMk hD).comp continuous_subtype_val).subtype_mk _ }
  have hι : IsOpenEmbedding (Subtype.val ∘ e) :=
    hW.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  have hrange : range (Subtype.val ∘ e) = W := by
    rw [range_comp, e.surjective.range_eq, image_univ, Subtype.range_coe]
  -- a point of the fifth curve over the chart lies in it
  have hsign : ∀ u : Circle, fifthY u ∈ Ioo (-1 / 50 : ℝ) (1 / 50) → fifthX u < -1 / 12 →
      (fifthLoop u : EuclideanSpace ℝ (Fin 3)) 2 < 0 := by
    intro u hy hx
    rw [(fifthLoop_coord u).2.2]
    have hl : fifthForm u < 0 := by
      obtain ⟨h1, h2⟩ := hy
      simp only [fifthX, fifthY] at hx h1 h2
      rw [fifthForm]
      nlinarith
    nlinarith [Real.sqrt_pos.2 (fifthFactor_pos u)]
  have hDu : ∀ u : Circle, D (fifthLoop u) = 0 := by
    intro u
    show (fifthX u + 1 / 12) ^ 2 + (fifthY u - 1 / 5) ^ 2 - (47 / 60) ^ 2 = 0
    simp only [fifthX, fifthY]
    linear_combination ((47 / 60) ^ 2 : ℝ) * re_sq_add_im_sq u
  have h1 : (Subtype.val ∘ e) ⁻¹' range fifthLoop = Subtype.val ⁻¹' {p : ℝ × ℝ | p.2 = 0} := by
    ext p
    constructor
    · rintro ⟨u, hu⟩
      show (p : ℝ × ℝ).2 = 0
      rw [← hDf p, show f p = fifthLoop u from hu.symm, hDu]
    · intro h
      have h' : (p : ℝ × ℝ).2 = 0 := h
      have hd := hDf p
      rw [h'] at hd
      set q := f p
      have hm : (((q : EuclideanSpace ℝ (Fin 3)) 0 + 1 / 12) * (60 / 47)) ^ 2 +
          (((q : EuclideanSpace ℝ (Fin 3)) 1 - 1 / 5) * (60 / 47)) ^ 2 = 1 := by
        simp only [D] at hd
        linear_combination ((60 / 47) ^ 2 : ℝ) * hd
      refine ⟨circleMk _ _ hm, ?_⟩
      have hX : fifthX (circleMk _ _ hm) = (q : EuclideanSpace ℝ (Fin 3)) 0 := by
        show -1 / 12 + 47 / 60 * (((q : EuclideanSpace ℝ (Fin 3)) 0 + 1 / 12) * (60 / 47)) = _
        ring
      have hY : fifthY (circleMk _ _ hm) = (q : EuclideanSpace ℝ (Fin 3)) 1 := by
        show 1 / 5 + 47 / 60 * (((q : EuclideanSpace ℝ (Fin 3)) 1 - 1 / 5) * (60 / 47)) = _
        ring
      obtain ⟨hsq, hx, hz⟩ := hfW p
      have hneg := hsign _ (by rw [hY]; exact hsq.1) (by rw [hX]; exact hx)
      have hsq : (fifthLoop (circleMk _ _ hm) : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 =
          (q : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 := by
        rw [sq_height, sq_height]
        exact congrArg prof (Complex.ext hX hY)
      refine Subtype.ext (vec3_ext hX hY ?_)
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
      · exact h
      · linarith
  have h2 : (Subtype.val ∘ e) ⁻¹' axisSection (-1) (-2 / 3) =
      Subtype.val ⁻¹' {p : ℝ × ℝ | p.1 = 0} := by
    ext p
    obtain ⟨-, hr1, hr2, -⟩ := hp p p.2
    show (p : ℝ × ℝ).1 = 0 ∧ -1 ≤ -1 / 12 - r p ∧ -1 / 12 - r p ≤ -2 / 3 ↔ (p : ℝ × ℝ).1 = 0
    exact ⟨And.left, fun h => ⟨h, by linarith, by linarith⟩⟩
  have h0 : ((0, 0) : ℝ × ℝ) ∈ sheetSquare := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num
  have hax : CrossOnce {p : ℝ × ℝ | p.2 = 0} {p : ℝ × ℝ | p.1 = 0} :=
    ⟨id, IsOpenEmbedding.id, by ext ⟨u, v⟩; simp [and_comm], rfl, rfl⟩
  have hsq : IsOpen sheetSquare := isOpen_Ioo.prod isOpen_Ioo
  have hQ := (crossOnce_preimage_iff hsq.isOpenEmbedding_subtypeVal (a := {p : ℝ × ℝ | p.2 = 0})
    (b := {p : ℝ × ℝ | p.1 = 0}) (by
      rintro ⟨u, v⟩ ⟨hv, hu⟩
      exact ⟨⟨(0, 0), h0⟩, Prod.ext (Eq.symm hu) (Eq.symm hv)⟩)).2 hax
  rw [← h1, ← h2] at hQ
  refine (crossOnce_preimage_iff hι ?_).1 hQ
  rintro _ ⟨⟨u, rfl⟩, hy, -, hb⟩
  rw [hrange]
  have hy' : fifthY u = 0 := hy
  have hb' : fifthX u ≤ -2 / 3 := hb
  refine ⟨⟨?_, ?_⟩, ?_, hsign u ?_ ?_⟩
  · show fifthY u ∈ Ioo (-1 / 50 : ℝ) (1 / 50)
    rw [hy']
    norm_num
  · rw [hDu]
    norm_num
  · show fifthX u < -1 / 12
    linarith
  · rw [hy']
    norm_num
  · linarith

/-- The fifth curve and the left section have intersection number one. -/
theorem geometricIntersection_fifthLoop_leftSection :
    geometricIntersection (range fifthLoop) (axisSection (-1) (-2 / 3)) = 1 := by
  refine le_antisymm (geometricIntersection_le_one_of_crossOnce crossOnce_fifthLoop_leftSection)
    (one_le_geometricIntersection_of_ne_neg_one (holeAngle 2 0) fifthLoop ?_ ?_)
  · intro q hq h
    have h' : holeVector 2 0 q / (‖holeVector 2 0 q‖ : ℂ) = -1 := congrArg Subtype.val h
    have hn := norm_pos_iff.2 (holeVector_ne_zero 2 0 q)
    rw [div_eq_iff (by exact_mod_cast hn.ne')] at h'
    have hre := congrArg Complex.re h'
    have him := congrArg Complex.im h'
    simp only [neg_mul, one_mul, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, neg_zero] at hre him
    generalize ‖holeVector 2 0 q‖ = n at hn hre
    simp only [holeVector, holeCentre_zero] at hre him
    obtain ⟨b1, b2, -⟩ := sheet_bounds q
    rw [him] at b1 b2
    exact hq ⟨him, by nlinarith, by nlinarith⟩
  · intro hn
    refine Circle.not_nullhomotopic_id (nullhomotopic_of_homotopic ?_ hn)
    rw [← dirMap_coe]
    refine ContinuousMap.Homotopic.symm ?_
    have e : (holeAngle 2 0).comp fifthLoop =
        dirMap ((⟨holeVector 2 0, continuous_holeVector 2 0⟩ : C(standard 2, ℂ)).comp fifthLoop)
          fun _ => holeVector_ne_zero 2 0 _ := rfl
    rw [e]
    refine dirMap_homotopic _ _ _ _ fun t u h => ?_
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp [holeVector, holeCentre_zero, (fifthLoop_coord u).1, (fifthLoop_coord u).2.1, fifthX,
      fifthY] at hre him
    have ht0 := t.2.1
    have ht1 := t.2.2
    have hu := re_sq_add_im_sq u
    have hs : 47 / 60 ≤ (1 - (t : ℝ)) * (47 / 60) + t := by nlinarith
    have h3 : ((1 - (t : ℝ)) * (47 / 60) + t) ^ 2 =
        (1 - (t : ℝ)) ^ 2 * ((5 / 12) ^ 2 + (1 / 5) ^ 2) := by
      have ea : ((1 - (t : ℝ)) * (47 / 60) + t) * (u : ℂ).re = -((1 - (t : ℝ)) * (5 / 12)) := by
        linear_combination hre
      have eb : ((1 - (t : ℝ)) * (47 / 60) + t) * (u : ℂ).im = -((1 - (t : ℝ)) * (1 / 5)) := by
        linear_combination him
      linear_combination (((1 - (t : ℝ)) * (47 / 60) + t) * (u : ℂ).re -
          (1 - (t : ℝ)) * (5 / 12)) * ea +
        (((1 - (t : ℝ)) * (47 / 60) + t) * (u : ℂ).im - (1 - (t : ℝ)) * (1 / 5)) * eb -
        ((1 - (t : ℝ)) * (47 / 60) + t) ^ 2 * hu
    nlinarith [mul_nonneg ht0 (sub_nonneg.2 ht1)]

/-! ### The complements -/

/-- Every point of the standard surface has a chart to the plane. -/
theorem exists_chart (x : standard 2) :
    ∃ e : OpenPartialHomeomorph (standard 2) ℂ, x ∈ e.source :=
  ⟨(chartAt (EuclideanSpace ℝ (Fin 2)) x).transHomeomorph
      (Complex.orthonormalBasisOneI.repr.symm.toHomeomorph),
    mem_chart_source (EuclideanSpace ℝ (Fin 2)) x⟩

/-- The fifth curve does not separate. -/
theorem isPreconnected_compl_fifthLoop : IsPreconnected (range fifthLoop)ᶜ := by
  have := Hyperelliptic.connectedSpace_standard 2
  refine isPreconnected_compl_of_crossOnce exists_chart isSimpleClosedCurve_range_fifthLoop ?_
    crossOnce_fifthLoop_leftSection
  have h := isSimpleClosedCurve_axisSection (m := -5 / 6) (h := 1 / 6) (by norm_num)
    (R := fun x => (1 - x) * (2 / 3 - x) * (1 / 3 - x) * (-(x + 1 / 3))) (by fun_prop)
    (fun x h1 h2 => by
      have : 0 < 1 - x := by linarith
      have : 0 < 2 / 3 - x := by linarith
      have : 0 < 1 / 3 - x := by linarith
      have : 0 < -(x + 1 / 3) := by linarith
      positivity)
    (fun x => by simp only [prof]; ring)
  norm_num at h
  convert h using 2; norm_num

/-- The fifth curve and the left hole together do not separate. -/
theorem isConnected_compl_fifthLoop_leftHole
    (hM : IsSimpleClosedCurve (axisSection (-1 / 3) (1 / 3))) :
    IsConnected (range fifthLoop ∪ range (holeLoop 2 0))ᶜ :=
  ⟨⟨outerLoop 1, by
      rintro (⟨u, hu⟩ | h)
      · have e1 : fifthY u = 0 :=
          (congrArg (fun q : standard 2 => (q : EuclideanSpace ℝ (Fin 3)) 1) hu).trans (by
            show (1 : Circle).val.im = 0; simp)
        have e0 : fifthX u = 1 :=
          (congrArg (fun q : standard 2 => (q : EuclideanSpace ℝ (Fin 3)) 0) hu).trans (by
            show (1 : Circle).val.re = 1; simp)
        simp only [fifthX, fifthY] at e0 e1
        nlinarith [re_sq_add_im_sq u]
      · have h2 := ((mem_range_holeLoop_iff 0 _).1 h).2
        rw [holeCentre_zero] at h2
        norm_num [outerLoop, outerParam] at h2⟩,
    isPreconnected_compl_union_of_crossOnce exists_chart
      (isCompact_range fifthLoop.continuous).isClosed isPreconnected_compl_fifthLoop
      (isSimpleClosedCurve_range_holeLoop 0) hM disjoint_fifthLoop_leftHole
      disjoint_fifthLoop_middleSection.symm
      (crossOnce_hole_axisSection (σ := 1) (by norm_num) (fun r h1 h2 => ⟨by linarith, by linarith⟩)
        (by norm_num))⟩

/-- The fifth curve and the middle section together do not separate. -/
theorem isConnected_compl_fifthLoop_middleSection
    (hM : IsSimpleClosedCurve (axisSection (-1 / 3) (1 / 3))) :
    IsConnected (range fifthLoop ∪ axisSection (-1 / 3) (1 / 3))ᶜ :=
  ⟨⟨outerLoop 1, by
      rintro (⟨u, hu⟩ | h)
      · have e1 : fifthY u = 0 :=
          (congrArg (fun q : standard 2 => (q : EuclideanSpace ℝ (Fin 3)) 1) hu).trans (by
            show (1 : Circle).val.im = 0; simp)
        have e0 : fifthX u = 1 :=
          (congrArg (fun q : standard 2 => (q : EuclideanSpace ℝ (Fin 3)) 0) hu).trans (by
            show (1 : Circle).val.re = 1; simp)
        simp only [fifthX, fifthY] at e0 e1
        nlinarith [re_sq_add_im_sq u]
      · obtain ⟨-, -, h2⟩ := h
        norm_num [outerLoop, outerParam] at h2⟩,
    isPreconnected_compl_union_of_crossOnce exists_chart
      (isCompact_range fifthLoop.continuous).isClosed isPreconnected_compl_fifthLoop hM
      (isSimpleClosedCurve_range_holeLoop 0) disjoint_fifthLoop_middleSection
      disjoint_fifthLoop_leftHole.symm
      (crossOnce_hole_axisSection (σ := 1) (by norm_num) (fun r h1 h2 => ⟨by linarith, by linarith⟩)
        (by norm_num)).symm⟩

end Surface.GenusTwo
