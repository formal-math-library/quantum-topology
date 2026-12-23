/-
The infinite cyclic cover of the complement of the zero fibre of a quadratic function, up to
homotopy.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Quadratic.SphereReflection
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Homotopy.Equiv

/-!
# The nearby fibre of a quadratic function

A pair `(a, b)` of vectors of a real inner product space `G` stands for the complex vector
`a + i b`; the value of the quadratic function there is `‖a‖² - ‖b‖² + 2 i ⟪a, b⟫`. The pull-back
to the universal cover of the punctured plane of the complement of its zero fibre, over a convex
set `C` of parameters and inside a ball, is homotopy equivalent to the unit sphere of `G`: to
`(y, a + i b, w)` it gives the direction of the real part of `exp (- w / 2) (a + i b)`.

## Main results

* `FarTopology.SkeinFloer.quadraticCover`, `FarTopology.SkeinFloer.quadraticCoverEquiv`.
-/

open AlgebraicTopology Metric
open scoped RealInnerProductSpace

universe u v w

noncomputable section

namespace FarTopology.SkeinFloer

variable {G : Type u} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- The quadratic function `‖a‖² - ‖b‖² + 2 i ⟪a, b⟫`, the value of `∑ zⱼ²` at `z = a + i b`. -/
def splitSquare (z : G × G) : ℂ := ⟨‖z.1‖ ^ 2 - ‖z.2‖ ^ 2, 2 * ⟪z.1, z.2⟫⟩

/-- Multiplication by a complex number of a pair read as `a + i b`. -/
def splitSMul (c : ℂ) (z : G × G) : G × G := (c.re • z.1 - c.im • z.2, c.re • z.2 + c.im • z.1)

/-- The squared length of `a + i b`. -/
def splitNormSq (z : G × G) : ℝ := ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2

/-- The quadratic function is homogeneous of degree two. -/
theorem splitSquare_splitSMul (c : ℂ) (z : G × G) :
    splitSquare (splitSMul c z) = c ^ 2 * splitSquare z := by
  apply Complex.ext <;>
  · simp only [splitSquare, splitSMul, sq c, Complex.mul_re, Complex.mul_im, norm_sub_sq_real,
      norm_add_sq_real, norm_smul, inner_sub_left, inner_add_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_self_eq_norm_sq, real_inner_comm z.1 z.2]
    ring

/-- Multiplication by a complex number scales the squared length by its squared modulus. -/
theorem splitNormSq_splitSMul (c : ℂ) (z : G × G) :
    splitNormSq (splitSMul c z) = Complex.normSq c * splitNormSq z := by
  simp only [splitNormSq, splitSMul, Complex.normSq_apply, norm_sub_sq_real, norm_add_sq_real,
    norm_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real, mul_pow, Real.norm_eq_abs,
    sq_abs, real_inner_comm z.1 z.2]
  ring

/-- Multiplying twice is multiplying by the product. -/
theorem splitSMul_splitSMul (c d : ℂ) (z : G × G) :
    splitSMul c (splitSMul d z) = splitSMul (c * d) z := by
  simp only [splitSMul, Complex.mul_re, Complex.mul_im, Prod.mk.injEq]
  constructor <;> module

/-- Multiplying by one does nothing. -/
theorem splitSMul_one (z : G × G) : splitSMul 1 z = z := by simp [splitSMul]

/-- The fibre of the quadratic function over `1` after the scaling by `exp (- w / 2)`. -/
def normalisedPoint (z : G × G) (w : ℂ) : G × G := splitSMul (Complex.exp (-(w / 2))) z

/-- The squared modulus of `exp (w / 2)`. -/
theorem normSq_exp_half (w : ℂ) : Complex.normSq (Complex.exp (w / 2)) = Real.exp w.re := by
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp, ← Real.exp_nat_mul]
  congr 1
  simp only [Nat.cast_ofNat, Complex.div_ofNat_re]
  ring

variable {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The pull-back to the universal cover of the punctured plane of the complement of the zero fibre
of the quadratic function, over `C` and inside the ball of radius `r`. -/
def quadraticCover (C : Set Y) (G : Type u) [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (r : ℝ) : Set (Y × (G × G) × ℂ) :=
  {p | p.1 ∈ C ∧ splitNormSq p.2.1 < r ^ 2 ∧ splitSquare p.2.1 = Complex.exp p.2.2}

variable {C : Set Y} {r : ℝ}

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
/-- A normalised point lies in the fibre over `1`. -/
theorem splitSquare_normalisedPoint {p : Y × (G × G) × ℂ} (hp : p ∈ quadraticCover C G r) :
    splitSquare (normalisedPoint p.2.1 p.2.2) = 1 := by
  rw [normalisedPoint, splitSquare_splitSMul, hp.2.2, sq, ← Complex.exp_add, ← Complex.exp_add,
    show -(p.2.2 / 2) + -(p.2.2 / 2) + p.2.2 = 0 by ring, Complex.exp_zero]

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
/-- The real part of a normalised point is a vector of length at least one. -/
theorem one_le_norm_fst_normalisedPoint {p : Y × (G × G) × ℂ} (hp : p ∈ quadraticCover C G r) :
    1 ≤ ‖(normalisedPoint p.2.1 p.2.2).1‖ := by
  have h := congrArg Complex.re (splitSquare_normalisedPoint hp)
  simp only [splitSquare, Complex.one_re] at h
  nlinarith [norm_nonneg (normalisedPoint p.2.1 p.2.2).1,
    sq_nonneg ‖(normalisedPoint p.2.1 p.2.2).2‖]

omit [NormedSpace ℝ Y] in
/-- The direction of the real part of the normalised point. -/
def quadraticCoverProj (C : Set Y) (G : Type u) [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (r : ℝ) : C(quadraticCover C G r, sphere (0 : G) 1) where
  toFun p := ⟨‖(normalisedPoint p.1.2.1 p.1.2.2).1‖⁻¹ • (normalisedPoint p.1.2.1 p.1.2.2).1, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (lt_of_lt_of_le one_pos (one_le_norm_fst_normalisedPoint p.2)).ne']⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hc : Continuous fun p : quadraticCover C G r =>
        (normalisedPoint p.1.2.1 p.1.2.2).1 := by
      simp only [normalisedPoint, splitSMul]
      fun_prop
    exact (hc.norm.inv₀ fun p =>
      (lt_of_lt_of_le one_pos (one_le_norm_fst_normalisedPoint p.2)).ne').smul hc

/-- The level of the reference fibre. -/
def coverLevel (r : ℝ) : ℂ := ((2 * Real.log (r / 2) : ℝ) : ℂ)

/-- The reference sphere: real vectors of length `r / 2` over the point `y₀`. -/
def quadraticCoverSection {y₀ : Y} (hy₀ : y₀ ∈ C) (hr : 0 < r) :
    C(sphere (0 : G) 1, quadraticCover C G r) where
  toFun s := ⟨(y₀, splitSMul (Complex.exp (coverLevel r / 2)) ((s : G), 0), coverLevel r), hy₀, by
    rw [splitNormSq_splitSMul, normSq_exp_half, coverLevel, Complex.ofReal_re, two_mul,
      Real.exp_add, Real.exp_log (by linarith : 0 < r / 2)]
    simp only [splitNormSq, norm_eq_of_mem_sphere s, norm_zero]
    nlinarith, by
    rw [splitSquare_splitSMul, sq, ← Complex.exp_add, add_halves]
    have : splitSquare ((s : G), (0 : G)) = 1 := by
      apply Complex.ext <;> simp [splitSquare]
    rw [this, mul_one]⟩
  continuous_toFun := by
    simp only [splitSMul]
    fun_prop

/-- Shrinking the imaginary part of a point of the fibre over `1`, staying in the fibre. -/
def shrunkenPoint (t : ℝ) (z : G × G) : G × G :=
  ((Real.sqrt (1 + (1 - t) ^ 2 * ‖z.2‖ ^ 2) * ‖z.1‖⁻¹) • z.1, (1 - t) • z.2)

/-- The shrunken point stays in the fibre over `1`. -/
theorem splitSquare_shrunkenPoint (t : ℝ) {z : G × G} (hz : splitSquare z = 1) :
    splitSquare (shrunkenPoint t z) = 1 := by
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp only [splitSquare, Complex.one_re, Complex.one_im] at hre him
  have h1 : ‖z.1‖ ≠ 0 := fun h => by rw [h] at hre; nlinarith [sq_nonneg ‖z.2‖]
  have hi : ⟪z.1, z.2⟫ = 0 := by linarith
  have hsq := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + (1 - t) ^ 2 * ‖z.2‖ ^ 2)
  apply Complex.ext
  · simp only [splitSquare, shrunkenPoint, norm_smul, Complex.one_re, Real.norm_eq_abs, mul_pow,
      sq_abs, inv_pow]
    field_simp
    linarith
  · simp [splitSquare, shrunkenPoint, inner_smul_left, inner_smul_right, hi]

/-- The shrunken point is no longer than the point, for `t` in the unit interval. -/
theorem splitNormSq_shrunkenPoint_le {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {z : G × G}
    (hz : splitSquare z = 1) : splitNormSq (shrunkenPoint t z) ≤ splitNormSq z := by
  have hre := congrArg Complex.re hz
  simp only [splitSquare, Complex.one_re] at hre
  have h1 : ‖z.1‖ ≠ 0 := fun h => by rw [h] at hre; nlinarith [sq_nonneg ‖z.2‖]
  have hsq := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + (1 - t) ^ 2 * ‖z.2‖ ^ 2)
  have key : (1 - t) ^ 2 * ‖z.2‖ ^ 2 ≤ ‖z.2‖ ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [ht.1, ht.2])
  have hfirst : ‖(Real.sqrt (1 + (1 - t) ^ 2 * ‖z.2‖ ^ 2) * ‖z.1‖⁻¹) • z.1‖ ^ 2 =
      1 + (1 - t) ^ 2 * ‖z.2‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, inv_pow]
    field_simp
    linarith
  simp only [splitNormSq, shrunkenPoint, hfirst]
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  linarith

/-- **The nearby fibre of the quadratic function is homotopy equivalent to the sphere.** -/
def quadraticCoverEquiv (hC : Convex ℝ C) {y₀ : Y} (hy₀ : y₀ ∈ C) (hr : 0 < r) :
    ContinuousMap.HomotopyEquiv (quadraticCover C G r) (sphere (0 : G) 1) where
  toFun := quadraticCoverProj C G r
  invFun := quadraticCoverSection hy₀ hr
  left_inv := by
    -- the two stages meet at the real point over the old level
    let mid : quadraticCover C G r → Y × (G × G) × ℂ := fun p =>
      (p.1.1, splitSMul (Complex.exp (p.1.2.2 / 2)) ((quadraticCoverProj C G r p : G), 0), p.1.2.2)
    have hmidnorm : ∀ p, splitNormSq (mid p).2.1 = Real.exp p.1.2.2.re := fun p => by
      change splitNormSq (splitSMul (Complex.exp (p.1.2.2 / 2))
        ((quadraticCoverProj C G r p : G), (0 : G))) = _
      rw [splitNormSq_splitSMul, normSq_exp_half]
      simp [splitNormSq]
    have hpr : Continuous fun p : quadraticCover C G r => (quadraticCoverProj C G r p : G) :=
      continuous_subtype_val.comp (quadraticCoverProj C G r).continuous
    have hlt : ∀ p : quadraticCover C G r, Real.exp p.1.2.2.re < r ^ 2 := fun p => by
      have h := splitNormSq_splitSMul (Complex.exp (p.1.2.2 / 2))
        (normalisedPoint p.1.2.1 p.1.2.2)
      rw [normalisedPoint, splitSMul_splitSMul, ← Complex.exp_add,
        show p.1.2.2 / 2 + -(p.1.2.2 / 2) = 0 by ring, Complex.exp_zero, splitSMul_one,
        normSq_exp_half] at h
      have h1 := one_le_norm_fst_normalisedPoint p.2
      have h2 : 1 ≤ splitNormSq (normalisedPoint p.1.2.1 p.1.2.2) := by
        simp only [splitNormSq]
        nlinarith [sq_nonneg ‖(normalisedPoint p.1.2.1 p.1.2.2).2‖]
      calc Real.exp p.1.2.2.re ≤ Real.exp p.1.2.2.re *
            splitNormSq (normalisedPoint p.1.2.1 p.1.2.2) :=
            le_mul_of_one_le_right (Real.exp_pos _).le h2
        _ = splitNormSq p.1.2.1 := h.symm
        _ < r ^ 2 := p.2.2.1
    have hsph : ∀ (w : ℂ) (s : sphere (0 : G) 1),
        splitSquare (splitSMul (Complex.exp (w / 2)) ((s : G), (0 : G))) = Complex.exp w :=
      fun w s => by
        rw [splitSquare_splitSMul, sq, ← Complex.exp_add, add_halves]
        have : splitSquare ((s : G), (0 : G)) = 1 := by
          apply Complex.ext <;> simp [splitSquare]
        rw [this, mul_one]
    let m : C(quadraticCover C G r, quadraticCover C G r) :=
      ⟨fun p => ⟨mid p, p.2.1, by rw [hmidnorm]; exact hlt p, hsph _ _⟩, by
        refine Continuous.subtype_mk ?_ _
        have he : Continuous fun p : quadraticCover C G r => Complex.exp (p.1.2.2 / 2) := by
          fun_prop
        exact Continuous.prodMk (by fun_prop) (((((Complex.continuous_re.comp he).smul hpr).sub
          ((Complex.continuous_im.comp he).smul continuous_const)).prodMk
          (((Complex.continuous_re.comp he).smul continuous_const).add
          ((Complex.continuous_im.comp he).smul hpr))).prodMk (by fun_prop))⟩
    refine ContinuousMap.Homotopic.trans (g := m) (ContinuousMap.Homotopic.symm ⟨?_⟩)
      (ContinuousMap.Homotopic.symm ⟨?_⟩)
    · -- move the parameter and the level linearly
      exact
        { toFun := fun q => ⟨((1 - (q.1 : ℝ)) • q.2.1.1 + (q.1 : ℝ) • y₀,
              splitSMul (Complex.exp (((1 - (q.1 : ℝ) : ℝ) * q.2.1.2.2 +
                (q.1 : ℝ) * coverLevel r) / 2))
                ((quadraticCoverProj C G r q.2 : G), 0),
              ((1 - (q.1 : ℝ) : ℝ) * q.2.1.2.2 + (q.1 : ℝ) * coverLevel r)),
            hC q.2.2.1 hy₀ (sub_nonneg.2 q.1.2.2) q.1.2.1 (by ring), by
              have hnn : 0 < r / 2 := by linarith
              have hb : Real.exp (coverLevel r).re < r ^ 2 := by
                rw [coverLevel, Complex.ofReal_re, two_mul, Real.exp_add, Real.exp_log hnn]
                nlinarith
              rw [splitNormSq_splitSMul, normSq_exp_half]
              simp only [splitNormSq, norm_eq_of_mem_sphere, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
                not_false_eq_true, zero_pow, add_zero, one_pow, mul_one, Complex.add_re,
                Complex.re_ofReal_mul]
              have hr2 : 0 < r ^ 2 := by positivity
              rw [← Real.lt_log_iff_exp_lt hr2] at hb ⊢
              have ha := (Real.lt_log_iff_exp_lt hr2).2 (hlt q.2)
              rcases eq_or_lt_of_le q.1.2.1 with h | h
              · rw [← h]; simpa using ha
              · nlinarith [mul_lt_mul_of_pos_left hb h,
                  mul_le_mul_of_nonneg_left ha.le (sub_nonneg.2 q.1.2.2)], hsph _ _⟩
          continuous_toFun := by
            refine Continuous.subtype_mk ?_ _
            have hw : Continuous fun q : unitInterval × quadraticCover C G r =>
                ((1 - (q.1 : ℝ) : ℝ) : ℂ) * q.2.1.2.2 +
                  ((q.1 : ℝ) : ℂ) * coverLevel r := by fun_prop
            have he : Continuous fun q : unitInterval × quadraticCover C G r =>
                Complex.exp ((((1 - (q.1 : ℝ) : ℝ) : ℂ) * q.2.1.2.2 +
                  ((q.1 : ℝ) : ℂ) * coverLevel r) / 2) := by fun_prop
            have hs : Continuous fun q : unitInterval × quadraticCover C G r =>
                (quadraticCoverProj C G r q.2 : G) := hpr.comp continuous_snd
            exact Continuous.prodMk (by fun_prop) (((((Complex.continuous_re.comp he).smul hs).sub
              ((Complex.continuous_im.comp he).smul continuous_const)).prodMk
              (((Complex.continuous_re.comp he).smul continuous_const).add
              ((Complex.continuous_im.comp he).smul hs))).prodMk hw)
          map_zero_left := fun p => Subtype.ext (by simp [m, mid])
          map_one_left := fun p => Subtype.ext (by simp [quadraticCoverSection]) }
    · -- shrink the imaginary part
      exact
        { toFun := fun q => ⟨(q.2.1.1, splitSMul (Complex.exp (q.2.1.2.2 / 2))
              (shrunkenPoint (q.1 : ℝ) (normalisedPoint q.2.1.2.1 q.2.1.2.2)), q.2.1.2.2),
            q.2.2.1, by
              have hs := splitNormSq_shrunkenPoint_le q.1.2 (splitSquare_normalisedPoint q.2.2)
              refine lt_of_le_of_lt ?_ q.2.2.2.1
              rw [splitNormSq_splitSMul]
              refine (mul_le_mul_of_nonneg_left hs (Complex.normSq_nonneg _)).trans_eq ?_
              rw [← splitNormSq_splitSMul, normalisedPoint, splitSMul_splitSMul, ← Complex.exp_add,
                show q.2.1.2.2 / 2 + -(q.2.1.2.2 / 2) = 0 by ring, Complex.exp_zero,
                splitSMul_one], by
              rw [splitSquare_splitSMul, splitSquare_shrunkenPoint _
                (splitSquare_normalisedPoint q.2.2), mul_one, sq, ← Complex.exp_add, add_halves]⟩
          continuous_toFun := by
            refine Continuous.subtype_mk ?_ _
            have hN : Continuous fun q : unitInterval × quadraticCover C G r =>
                (normalisedPoint q.2.1.2.1 q.2.1.2.2).1 := by
              simp only [normalisedPoint, splitSMul]
              fun_prop
            have hI := hN.norm.inv₀ fun q =>
              (lt_of_lt_of_le one_pos (one_le_norm_fst_normalisedPoint q.2.2)).ne'
            have hM : Continuous fun q : unitInterval × quadraticCover C G r =>
                (normalisedPoint q.2.1.2.1 q.2.1.2.2).2 := by
              simp only [normalisedPoint, splitSMul]
              fun_prop
            have ht : Continuous fun q : unitInterval × quadraticCover C G r => 1 - (q.1 : ℝ) := by
              fun_prop
            have he : Continuous fun q : unitInterval × quadraticCover C G r =>
                Complex.exp (q.2.1.2.2 / 2) := by fun_prop
            have hfst := (((continuous_const (y := (1 : ℝ))).add
              ((ht.pow 2).mul (hM.norm.pow 2))).sqrt.mul hI).smul hN
            have hsnd := ht.smul hM
            exact Continuous.prodMk (by fun_prop) (((((Complex.continuous_re.comp he).smul hfst).sub
              ((Complex.continuous_im.comp he).smul hsnd)).prodMk
              (((Complex.continuous_re.comp he).smul hsnd).add
              ((Complex.continuous_im.comp he).smul hfst))).prodMk (by fun_prop))
          map_zero_left := fun p => by
            refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ rfl))
            have hre := congrArg Complex.re (splitSquare_normalisedPoint p.2)
            simp only [splitSquare, Complex.one_re] at hre
            have h1 := (lt_of_lt_of_le one_pos (one_le_norm_fst_normalisedPoint p.2)).ne'
            have hsh : shrunkenPoint 0 (normalisedPoint p.1.2.1 p.1.2.2) =
                normalisedPoint p.1.2.1 p.1.2.2 := by
              simp only [shrunkenPoint, sub_zero, one_pow, one_mul, one_smul]
              rw [show 1 + ‖(normalisedPoint p.1.2.1 p.1.2.2).2‖ ^ 2 =
                ‖(normalisedPoint p.1.2.1 p.1.2.2).1‖ ^ 2 by linarith,
                Real.sqrt_sq (norm_nonneg _), mul_inv_cancel₀ h1, one_smul]
            change splitSMul (Complex.exp (p.1.2.2 / 2))
              (shrunkenPoint ((0 : unitInterval) : ℝ) _) = _
            rw [Set.Icc.coe_zero, hsh, normalisedPoint, splitSMul_splitSMul, ← Complex.exp_add,
              show p.1.2.2 / 2 + -(p.1.2.2 / 2) = 0 by ring, Complex.exp_zero, splitSMul_one]
            rfl
          map_one_left := fun p => Subtype.ext
            (by simp [m, mid, shrunkenPoint, quadraticCoverProj]) }
  right_inv := by
    have h : (quadraticCoverProj C G r).comp (quadraticCoverSection hy₀ hr) =
        ContinuousMap.id _ := by
      refine ContinuousMap.ext fun s => Subtype.ext ?_
      simp only [quadraticCoverProj, quadraticCoverSection, ContinuousMap.comp_apply,
        ContinuousMap.coe_mk, ContinuousMap.id_apply, normalisedPoint, splitSMul_splitSMul]
      rw [← Complex.exp_add, show -(coverLevel r / 2) + coverLevel r / 2 = 0 by ring,
        Complex.exp_zero, splitSMul_one, norm_eq_of_mem_sphere s, inv_one, one_smul]
    rw [h]

variable (R : Type w) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A]

/-- The projection of the cover to the sphere is bijective in cohomology. -/
theorem bijective_map_quadraticCoverProj (hC : Convex ℝ C) {y₀ : Y} (hy₀ : y₀ ∈ C) (hr : 0 < r)
    (n : ℕ) : Function.Bijective (singularCohomologyB.map R A n (quadraticCoverProj C G r)) :=
  (singularCohomologyB.equivOfHomotopyEquiv R A n
    (quadraticCoverEquiv (G := G) hC hy₀ hr)).bijective

end FarTopology.SkeinFloer
