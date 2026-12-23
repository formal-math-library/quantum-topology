import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Quarters
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Inverse
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.HalfPlaneChart
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The coordinate on the quarters of the standard surface

The abscissa gives the modulus and the product of the height and of the distance from the axis,
inverted near the outer circle, gives the argument of a map of the surface less its two extreme
points to the complex numbers. It carries each open quarter diffeomorphically onto the upper half
plane, the planes of symmetry to the real axis, and is an immersion off their common points.

## Main results

* `Canon.StandardSurface.quarterMap`: the map;
* `Canon.StandardSurface.bijOn_quarterMap`: an open quarter is mapped onto the upper half plane;
* `Canon.StandardSurface.isLocalDiffeomorphAt_quarterMap`: it is a local diffeomorphism off the
  common points of the planes of symmetry;
* `Canon.StandardSurface.injOn_quarterMap`: it is injective on a closed quarter.
-/

noncomputable section

open Set Filter Complex
open scoped Manifold Topology ContDiff

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

/-- The square of the direction of a plane vector. -/
def doubleDirection (v : ℂ) : ℂ := v ^ 2 / (normSq v : ℂ)

/-- The real part of the square of a direction. -/
theorem doubleDirection_re (v : ℂ) :
    (doubleDirection v).re = (v.re ^ 2 - v.im ^ 2) / normSq v := by
  simp [doubleDirection, div_ofReal_re, sq]

/-- The imaginary part of the square of a direction. -/
theorem doubleDirection_im (v : ℂ) : (doubleDirection v).im = 2 * v.re * v.im / normSq v := by
  simp [doubleDirection, div_ofReal_im, sq]
  ring

/-- Non-zero real factors do not change the square of the direction. -/
theorem doubleDirection_smul {c : ℝ} (hc : c ≠ 0) (v : ℂ) :
    doubleDirection (c • v) = doubleDirection v := by
  rw [doubleDirection, doubleDirection, real_smul, normSq_mul, normSq_ofReal, mul_pow]
  push_cast
  rw [← sq, mul_div_mul_left _ _ (pow_ne_zero 2 (ofReal_ne_zero.2 hc))]

/-- A squared direction is a unit vector. -/
theorem norm_doubleDirection {v : ℂ} (hv : v ≠ 0) : ‖doubleDirection v‖ = 1 := by
  rw [doubleDirection, norm_div, norm_pow, norm_real, Real.norm_of_nonneg (normSq_nonneg v),
    normSq_eq_norm_sq, div_self (pow_ne_zero 2 (norm_ne_zero_iff.2 hv))]

/-- Vectors in one quadrant with one squared direction are parallel. -/
theorem cross_eq_zero_of_doubleDirection_eq {v w : ℂ} (hv : v ≠ 0) (hw : w ≠ 0)
    (h : doubleDirection v = doubleDirection w) (hre : 0 ≤ v.re * w.re) (him : 0 ≤ v.im * w.im) :
    v.re * w.im = w.re * v.im := by
  have hv' : normSq v ≠ 0 := fun e => hv (normSq_eq_zero.1 e)
  have hw' : normSq w ≠ 0 := fun e => hw (normSq_eq_zero.1 e)
  have h1 := congrArg re h
  rw [doubleDirection_re, doubleDirection_re, div_eq_div_iff hv' hw'] at h1
  simp only [normSq_apply] at h1
  have h2 : (v.re * w.im) ^ 2 = (w.re * v.im) ^ 2 := by linear_combination h1 / 2
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h3 | h3
  · exact h3
  · have h4 : (v.re * w.im) * (w.re * v.im) = (v.re * w.re) * (v.im * w.im) := by ring
    have h5 : 0 ≤ (v.re * w.im) * (w.re * v.im) := h4 ▸ mul_nonneg hre him
    rw [h3] at h5 ⊢
    nlinarith [sq_nonneg (w.re * v.im)]

/-- Squaring the direction is smooth off zero. -/
theorem contDiffAt_doubleDirection {v : ℂ} (hv : v ≠ 0) : ContDiffAt ℝ ∞ doubleDirection v := by
  have h : ContDiff ℝ ∞ fun u : ℂ => (normSq u : ℂ) := by
    simp only [normSq_eq_norm_sq]
    exact ofRealCLM.contDiff.comp (contDiff_norm_sq ℝ)
  exact (contDiff_id.pow 2).contDiffAt.mul (h.contDiffAt.inv
    (ofReal_ne_zero.2 fun e => hv (normSq_eq_zero.1 e)))

/-- A sign does not vanish. -/
theorem sign_ne_zero (b : Bool) : sign b ≠ 0 := by cases b <;> simp [sign]

/-- The slope of the bump vanishes up to zero. -/
theorem deriv_bump_of_nonpos {t : ℝ} (h : t ≤ 0) : deriv bump t = 0 :=
  IsLocalMin.deriv_eq_zero (.of_forall fun s => (bump_of_nonpos h).trans_le (bump_nonneg s))

variable {g : ℕ}

/-- Where the outer factor is less than one every inner one is at least one half. -/
theorem half_le_factor_of_lt_one {q : Space} (h : factor g none q < 1) (i : Fin g) :
    1 / 2 ≤ factor g (some i) q := by
  simp only [factor] at h ⊢
  have h0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have h1 : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.2
  by_contra hi
  rw [not_le] at hi
  have hu : q 0 - 3 * ((i : ℕ) + 1) ≤ 5 / 4 := by nlinarith [sq_nonneg (q 1)]
  nlinarith [sq_nonneg (q 1), sq_nonneg (q 0 - 3 * ((i : ℕ) + 1) - 5 / 4)]

/-- Between the collars the squared height is the edge. -/
theorem sq_height_eq_edge {p : Surface g} (h1 : 1 / 2 ≤ factor g none (incl p))
    (h2 : factor g none (incl p) < 1) : incl p 2 ^ 2 = edge := by
  rw [sq_height]
  exact profile_eq_edge fun k => by
    cases k with
    | none => exact h1
    | some i => exact half_le_factor_of_lt_one h2 i

variable (g) in
/-- The modulus over an abscissa. -/
def axisRatio (x : ℝ) : ℝ := (3 * g + 2 + x) / (3 * g + 2 - x)

/-- The vector of the argument away from the outer circle. -/
def innerVec (b : Bool) (q : Space) : ℂ := ⟨1, sign b * q 1 * q 2⟩

/-- The vector of the argument near the outer circle. -/
def outerVec (b : Bool) (q : Space) : ℂ := ⟨q 2, sign b * q 1 * edge⟩

variable (g) in
/-- The vector of the argument. -/
def quarterVec (b : Bool) (q : Space) : ℂ :=
  if 3 / 4 ≤ factor g none q then innerVec b q else outerVec b q

variable (g) in
/-- The coordinate on the quarters in which the signs of the two sides agree, or differ, according
to `b`. -/
def quarterMap (b : Bool) (p : Surface g) : ℂ :=
  axisRatio g (incl p 0) • doubleDirection (quarterVec g b (incl p))

variable (g) in
/-- The surface less the two extreme points of the axis. -/
def quarterDomain : Set (Surface g) := {p | |incl p 0| < 3 * g + 2}

variable (g) in
/-- An open quarter. -/
def openQuarter (q : Bool × Bool) : Set (Surface g) :=
  {p | 0 < sign q.1 * incl p 1 ∧ 0 < sign q.2 * incl p 2}

/-- The domain of the coordinate is open. -/
theorem isOpen_quarterDomain : IsOpen (quarterDomain g) :=
  isOpen_lt (((EuclideanSpace.proj (0 : Fin 3)).continuous.comp
    isEmbedding_incl.continuous).abs) continuous_const

/-- An open quarter lies in its quarter. -/
theorem openQuarter_subset_quarter (q : Bool × Bool) : openQuarter g q ⊆ quarter g q :=
  fun _ hp => ⟨hp.1.le, hp.2.le⟩

/-- The outer arc bounds the horizontal coordinates. -/
theorem sq_add_sq_le (p : Surface g) :
    incl p 0 ^ 2 + incl p 1 ^ 2 ≤ (3 * (g : ℝ) + 2) ^ 2 := by
  simpa [factor] using factor_incl_nonneg p none

/-- Off the axis a point is in the domain of the coordinate. -/
theorem mem_quarterDomain_of_ne_zero {p : Surface g} (h : incl p 1 ≠ 0) :
    p ∈ quarterDomain g := by
  show |incl p 0| < _
  refine abs_lt_of_sq_lt_sq ?_ (by positivity)
  nlinarith [sq_add_sq_le p, sq_pos_of_ne_zero h]

/-- An open quarter lies in the domain of the coordinate. -/
theorem openQuarter_subset_quarterDomain (q : Bool × Bool) :
    openQuarter g q ⊆ quarterDomain g :=
  fun _ hp => mem_quarterDomain_of_ne_zero fun h => by simp [openQuarter, h] at hp

/-- The modulus is positive on the domain. -/
theorem axisRatio_pos {x : ℝ} (h : |x| < 3 * g + 2) : 0 < axisRatio g x :=
  div_pos (by linarith [neg_abs_le x]) (by linarith [le_abs_self x])

/-- The inner vector does not vanish. -/
theorem innerVec_ne_zero (b : Bool) (q : Space) : innerVec b q ≠ 0 :=
  fun h => one_ne_zero (congrArg re h)

/-- In the domain the outer vector does not vanish near the outer circle. -/
theorem outerVec_ne_zero (b : Bool) {p : Surface g} (hp : p ∈ quarterDomain g)
    (h : factor g none (incl p) < 1) : outerVec b (incl p) ≠ 0 := by
  intro e
  have hz : incl p 2 = 0 := congrArg re e
  have hy : incl p 1 = 0 := by
    have := congrArg im e
    simpa [outerVec, edge_pos.ne', sign_ne_zero] using this
  obtain ⟨k, hk⟩ := (height_eq_zero_iff p).1 hz
  cases k with
  | none =>
    simp [factor, hy] at hk
    have : |incl p 0| < 3 * g + 2 := hp
    nlinarith [sq_abs (incl p 0), abs_nonneg (incl p 0)]
  | some i => linarith [half_le_factor_of_lt_one h i]

/-- Away from the outer circle the inner vector may be used. -/
theorem doubleDirection_quarterVec_inner (b : Bool) {p : Surface g}
    (h : 1 / 2 < factor g none (incl p)) :
    doubleDirection (quarterVec g b (incl p)) = doubleDirection (innerVec b (incl p)) := by
  rw [quarterVec]
  split_ifs with h'
  · rfl
  · have hz := sq_height_eq_edge h.le (by linarith)
    have hz0 : incl p 2 ≠ 0 := fun e => edge_pos.ne' (by rw [← hz, e]; simp)
    rw [show outerVec b (incl p) = incl p 2 • innerVec b (incl p) from Complex.ext
      (by simp [outerVec, innerVec]) (by simp [outerVec, innerVec, ← hz]; ring),
      doubleDirection_smul hz0]

/-- Near the outer circle the outer vector may be used. -/
theorem doubleDirection_quarterVec_outer (b : Bool) {p : Surface g}
    (h : factor g none (incl p) < 1) :
    doubleDirection (quarterVec g b (incl p)) = doubleDirection (outerVec b (incl p)) := by
  rw [quarterVec]
  split_ifs with h'
  · have hz := sq_height_eq_edge (by linarith) h
    have hz0 : incl p 2 ≠ 0 := fun e => edge_pos.ne' (by rw [← hz, e]; simp)
    rw [show outerVec b (incl p) = incl p 2 • innerVec b (incl p) from Complex.ext
      (by simp [outerVec, innerVec]) (by simp [outerVec, innerVec, ← hz]; ring),
      doubleDirection_smul hz0]
  · rfl

/-- In the domain the vector of the argument does not vanish. -/
theorem quarterVec_ne_zero (b : Bool) {p : Surface g} (hp : p ∈ quarterDomain g) :
    quarterVec g b (incl p) ≠ 0 := by
  rw [quarterVec]
  split_ifs with h
  · exact innerVec_ne_zero _ _
  · exact outerVec_ne_zero b hp (by linarith)

/-- Near each point of the domain the coordinate is read from one vector. -/
theorem exists_eventuallyEq_quarterMap (b : Bool) {p : Surface g} (hp : p ∈ quarterDomain g) :
    ∃ v : Space → ℂ, (v = innerVec b ∧ 1 / 2 < factor g none (incl p) ∨
        v = outerVec b ∧ factor g none (incl p) < 1) ∧ v (incl p) ≠ 0 ∧
      quarterMap g b =ᶠ[𝓝 p] fun x => axisRatio g (incl x 0) • doubleDirection (v (incl x)) := by
  have hc : Continuous fun x : Surface g => factor g none (incl x) :=
    (contDiff_factor g none).continuous.comp isEmbedding_incl.continuous
  rcases lt_or_ge (1 / 2) (factor g none (incl p)) with h | h
  · refine ⟨_, .inl ⟨rfl, h⟩, innerVec_ne_zero _ _, ?_⟩
    filter_upwards [continuousAt_const.eventually_lt hc.continuousAt h] with x hx
    rw [quarterMap, doubleDirection_quarterVec_inner b hx]
  · have h' : factor g none (incl p) < 1 := by linarith
    refine ⟨_, .inr ⟨rfl, h'⟩, outerVec_ne_zero b hp h', ?_⟩
    filter_upwards [hc.continuousAt.eventually_lt continuousAt_const h'] with x hx
    rw [quarterMap, doubleDirection_quarterVec_outer b hx]

/-- The inner vector is smooth. -/
theorem contDiff_innerVec (b : Bool) : ContDiff ℝ ∞ (innerVec b) := by
  have h : ContDiff ℝ ∞ fun q : Space => ((1 : ℝ), sign b * q 1 * q 2) := by fun_prop
  exact (equivRealProdCLM.symm.contDiff.comp h :)

/-- The outer vector is smooth. -/
theorem contDiff_outerVec (b : Bool) : ContDiff ℝ ∞ (outerVec b) := by
  have h : ContDiff ℝ ∞ fun q : Space => (q 2, sign b * q 1 * edge) := by fun_prop
  exact (equivRealProdCLM.symm.contDiff.comp h :)

/-- The coordinate in space attached to a vector of the argument. -/
theorem contDiffAt_coordinate {v : Space → ℂ} (hv : ContDiff ℝ ∞ v) {q : Space} (h : v q ≠ 0)
    (hx : |q 0| < 3 * g + 2) :
    ContDiffAt ℝ ∞ (fun q : Space => axisRatio g (q 0) • doubleDirection (v q)) q := by
  have h1 : ContDiffAt ℝ ∞ (fun q : Space => axisRatio g (q 0)) q := by
    unfold axisRatio
    exact ContDiffAt.div (by fun_prop) (by fun_prop)
      (ne_of_gt (sub_pos.2 ((le_abs_self (q 0)).trans_lt hx)))
  exact h1.smul ((contDiffAt_doubleDirection h).comp q hv.contDiffAt)

/-- The coordinate is smooth on its domain. -/
theorem contMDiffOn_quarterMap (b : Bool) :
    ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ (quarterMap g b) (quarterDomain g) := by
  intro p hp
  obtain ⟨v, hv, hv0, he⟩ := exists_eventuallyEq_quarterMap b hp
  have hv' : ContDiff ℝ ∞ v := by
    rcases hv with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [contDiff_innerVec b, contDiff_outerVec b]
  exact ((((contDiffAt_coordinate hv' hv0 hp).contMDiffAt.comp p
    (contMDiff_incl p))).congr_of_eventuallyEq he).contMDiffWithinAt

/-- The derivative of the rounded profile in any direction. -/
theorem fderiv_rounded_apply (q w : Space) :
    fderiv ℝ (rounded g) q w = 4 * (∑ k, deriv bump (1 - 2 * factor g k q) *
      ((if k = none then -1 else 1) * ((q 0 - centre g k) * w 0 + q 1 * w 1))) -
      2 * q 2 * w 2 := by
  have hline : HasDerivAt (fun t : ℝ => q + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add q
  have hcoord : ∀ j, HasDerivAt (fun t : ℝ => q j + t * w j) (w j) 0 := fun j => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w j)).const_add (q j)
  have hfac : ∀ k, HasDerivAt (fun t : ℝ => factor g k (q + t • w))
      ((if k = none then -1 else 1) * (2 * ((q 0 - centre g k) * w 0 + q 1 * w 1))) 0 := fun k => by
    cases k with
    | none =>
      refine ((((hcoord 0).pow 2).add ((hcoord 1).pow 2)).const_sub
        ((3 * (g : ℝ) + 2) ^ 2)).congr_of_eventuallyEq (.of_forall fun t => by
          simp [factor]) |>.congr_deriv ?_
      simp [centre]
      ring
    | some i =>
      refine (((((hcoord 0).sub_const (3 * (((i : ℕ) : ℝ) + 1))).pow 2).add
        ((hcoord 1).pow 2)).sub_const 1).congr_of_eventuallyEq (.of_forall fun t => by
          simp [factor]) |>.congr_deriv ?_
      simp [centre]
      ring
  have hbump : ∀ k, HasDerivAt (fun t : ℝ => bump (1 - 2 * factor g k (q + t • w)))
      (deriv bump (1 - 2 * factor g k q) *
        -(2 * ((if k = none then -1 else 1) * (2 * ((q 0 - centre g k) * w 0 + q 1 * w 1)))))
      0 := fun k =>
    HasDerivAt.comp_of_eq (h₂ := bump) 0
      ((contDiff_bump.differentiable (by simp)) _).hasDerivAt
      (((hfac k).const_mul 2).const_sub 1) (by simp)
  have hprof : HasDerivAt (fun t : ℝ => rounded g (q + t • w))
      (-(∑ k, deriv bump (1 - 2 * factor g k q) * -(2 * ((if k = none then -1 else 1) *
        (2 * ((q 0 - centre g k) * w 0 + q 1 * w 1))))) - 2 * q 2 * w 2) 0 := by
    have h2 := ((hcoord 2).pow 2)
    refine (((HasDerivAt.fun_sum (u := Finset.univ) fun k _ => hbump k).const_sub edge).sub
      h2).congr_of_eventuallyEq
      (.of_forall fun t => by simp [rounded, profile]) |>.congr_deriv ?_
    simp [mul_assoc]
  have h3 := (((contDiff_rounded g).differentiable (by simp)) q).hasFDerivAt
  rw [(h3.comp_hasDerivAt_of_eq 0 hline (by simp)).unique hprof, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  exact congrArg (· - _) (Finset.sum_congr rfl fun k _ => by ring)

/-- A function on space read on the surface is an immersion where its differential kills no
vector tangent to the surface. -/
theorem injective_mfderiv_comp_incl {G : Space → ℂ} {p : Surface g}
    (hG : DifferentiableAt ℝ G (incl p))
    (h : ∀ w, fderiv ℝ (rounded g) (incl p) w = 0 → fderiv ℝ G (incl p) w = 0 → w = 0) :
    Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (fun x => G (incl x)) p) := by
  rw [show (fun x => G (incl x)) = G ∘ incl from rfl, mfderiv_comp p hG.mdifferentiableAt
    ((contMDiff_incl p).mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
  set w : Space := differential (𝓡 2) (𝓡 3) incl p u
  have hrw : fderiv ℝ (rounded g) (incl p) w = 0 := by
    have h0 : (rounded g ∘ incl : Surface g → ℝ) = fun _ => 0 := funext toFun_incl
    have h1 := mfderiv_comp (I := 𝓡 2) (I' := 𝓡 3) (I'' := 𝓘(ℝ)) p
      (((contDiff_rounded g).differentiable (by simp) (incl p)).mdifferentiableAt)
      ((contMDiff_incl p).mdifferentiableAt (by simp))
    rw [h0, mfderiv_const, mfderiv_eq_fderiv] at h1
    exact (DFunLike.congr_fun h1 u).symm
  exact injective_differential_incl p ((h w hrw hu).trans (map_zero _).symm)

/-- Where the differential of the coordinate attached to a vector vanishes, the abscissa does not
change and the vector moves along itself. -/
theorem eq_zero_of_fderiv_coordinate {v : Space → ℂ} (hv : ContDiff ℝ ∞ v) {q w : Space}
    (hv0 : v q ≠ 0) (hx : |q 0| < 3 * g + 2)
    (hu : fderiv ℝ (fun q : Space => axisRatio g (q 0) • doubleDirection (v q)) q w = 0) :
    w 0 = 0 ∧ (v q).im * (fderiv ℝ v q w).re = (v q).re * (fderiv ℝ v q w).im := by
  let F : Space → ℂ := fun q => axisRatio g (q 0) • doubleDirection (v q)
  have hF : DifferentiableAt ℝ F q :=
    (contDiffAt_coordinate hv hv0 hx).differentiableAt (by simp)
  have hline : HasDerivAt (fun t : ℝ => q + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add q
  have hFl : HasDerivAt (fun t : ℝ => F (q + t • w)) 0 0 :=
    (hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)).congr_deriv hu
  set c : ℂ := fderiv ℝ v q w
  have hvl : HasDerivAt (fun t : ℝ => v (q + t • w)) c 0 :=
    ((hv.differentiable (by simp)) q).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hN : HasDerivAt (fun t : ℝ => normSq (v (q + t • w)))
      (2 * ((v q).re * c.re + (v q).im * c.im)) 0 := by
    simp only [normSq_apply]
    have h1 := (reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hvl)
    have h2 := (imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hvl)
    refine ((h1.mul h1).add (h2.mul h2)).congr_deriv ?_
    simp only [Function.comp_apply, reCLM_apply, imCLM_apply, zero_smul, add_zero]
    ring
  have hR : HasDerivAt (fun t : ℝ => axisRatio g (q 0 + t * w 0))
      (2 * (3 * g + 2) * w 0 / (3 * g + 2 - q 0) ^ 2) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => q 0 + t * w 0) (w 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w 0)).const_add (q 0)
    refine ((h1.const_add _).div (h1.const_sub _) ?_).congr_deriv ?_
    · simpa using (by linarith [le_abs_self (q 0)] : (0 : ℝ) < 3 * g + 2 - q 0).ne'
    · simp only [zero_mul, add_zero]
      ring
  have hev : (fun t : ℝ => (normSq (v (q + t • w)) : ℂ) * F (q + t • w)) =ᶠ[𝓝 0]
      fun t => (axisRatio g (q 0 + t * w 0) : ℂ) * (v (q + t • w) * v (q + t • w)) := by
    have h0 : ∀ᶠ t : ℝ in 𝓝 0, v (q + t • w) ≠ 0 :=
      hvl.continuousAt.eventually_ne (by simpa using hv0)
    filter_upwards [h0] with t ht
    have h1 : (normSq (v (q + t • w)) : ℂ) ≠ 0 := ofReal_ne_zero.2 fun e => ht (normSq_eq_zero.1 e)
    simp only [F, doubleDirection, real_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
  have key := (((hN.ofReal_comp).mul hFl).congr_of_eventuallyEq hev.symm).unique
    ((hR.ofReal_comp).mul (hvl.mul hvl))
  simp only [zero_smul, add_zero, mul_zero, zero_mul] at key
  set r := axisRatio g (q 0) with hr
  set r' := 2 * (3 * (g : ℝ) + 2) * w 0 / (3 * g + 2 - q 0) ^ 2 with hr'
  set N := normSq (v q) with hN'
  have hN0 : N ≠ 0 := fun e => hv0 (normSq_eq_zero.1 e)
  have hkey : ((2 * ((v q).re * c.re + (v q).im * c.im) * r : ℝ) : ℂ) * v q =
      ((r' : ℂ) * v q + 2 * (r : ℂ) * c) * (N : ℂ) := by
    simp only [F, doubleDirection, real_smul, ← hr, ← hN'] at key
    refine mul_left_cancel₀ hv0 ?_
    field_simp at key
    push_cast at key ⊢
    rw [div_eq_iff (ofReal_ne_zero.2 hN0)] at key
    linear_combination v q * key
  have h1 := congrArg re hkey
  have h2 := congrArg im hkey
  simp at h1 h2
  have hr0 : r ≠ 0 := (axisRatio_pos hx).ne'
  have hN'' : N = (v q).re * (v q).re + (v q).im * (v q).im := normSq_apply _
  refine ⟨?_, ?_⟩
  · have : r' * N ^ 2 = 0 := by
      linear_combination -(v q).re * h1 - (v q).im * h2 + (r' * N - 2 * r *
        ((v q).re * c.re + (v q).im * c.im)) * hN''
    have hden : (3 * (g : ℝ) + 2 - q 0) ≠ 0 := by linarith [le_abs_self (q 0)]
    have hg : (3 * (g : ℝ) + 2) ≠ 0 := by positivity
    simpa [hr', hN0, hden, hg] using this
  · have : r * N * ((v q).im * c.re - (v q).re * c.im) = 0 := by
      linear_combination (-(v q).im / 2) * h1 + ((v q).re / 2) * h2
    simpa [hr0, hN0, sub_eq_zero] using this

/-- The coordinate is an immersion off the common points of the planes of symmetry. -/
theorem injective_mfderiv_quarterMap (b : Bool) {p : Surface g} (hp : p ∈ quarterDomain g)
    (hyz : incl p 1 ≠ 0 ∨ incl p 2 ≠ 0) :
    Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (quarterMap g b) p) := by
  obtain ⟨v, hv, hv0, he⟩ := exists_eventuallyEq_quarterMap b hp
  have hv' : ContDiff ℝ ∞ v := by
    rcases hv with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [contDiff_innerVec b, contDiff_outerVec b]
  set q := incl p
  let F : Space → ℂ := fun q => axisRatio g (q 0) • doubleDirection (v q)
  have hF : DifferentiableAt ℝ F q :=
    (contDiffAt_coordinate hv' hv0 hp).differentiableAt (by simp)
  rw [he.mfderiv_eq]
  refine injective_mfderiv_comp_incl (G := F) hF fun w hrw hu => ?_
  obtain ⟨hw0, hcross⟩ := eq_zero_of_fderiv_coordinate hv' hv0 hp (w := w) hu
  replace hrw : fderiv ℝ (rounded g) q w = 0 := hrw
  rw [fderiv_rounded_apply, Fintype.sum_option] at hrw
  simp only [reduceCtorEq, if_true, if_false, hw0, mul_zero, zero_add] at hrw
  -- the height and the distance from the axis
  have hline : HasDerivAt (fun t : ℝ => q + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add q
  have hvl : HasDerivAt (fun t : ℝ => v (q + t • w)) (fderiv ℝ v q w) 0 :=
    ((hv'.differentiable (by simp)) q).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hcre := reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hvl
  have hcim := imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hvl
  have hc : ∀ j, HasDerivAt (fun t : ℝ => (q + t • w) j) (w j) 0 := fun j => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w j)).const_add (q j)
  have hsb := sign_ne_zero b
  have hsum : ∀ i : Fin g, 0 ≤ deriv bump (1 - 2 * factor g (some i) q) := fun i =>
    monotone_bump.deriv_nonneg
  have key : ∃ s A : ℝ, q 2 * w 1 = -(s * q 1 * w 2) ∧ q 2 * w 2 = s * 2 * q 1 * A * w 1 ∧
      s * s = 1 ∧ 0 ≤ A ∧ (q 2 = 0 → 0 < A) := by
    rcases hv with ⟨rfl, hf⟩ | ⟨rfl, hf⟩
    · have e1 : (fderiv ℝ (innerVec b) q w).re = 0 :=
        hcre.unique (hasDerivAt_const 0 (1 : ℝ))
      have e2 : (fderiv ℝ (innerVec b) q w).im = sign b * w 1 * q 2 + sign b * q 1 * w 2 := by
        refine (hcim.unique ((((hc 1).const_mul (sign b)).mul (hc 2)).congr_deriv ?_))
        simp
      rw [e1, e2] at hcross
      simp [innerVec] at hcross
      have hout : deriv bump (1 - 2 * factor g none q) = 0 := deriv_bump_of_nonpos (by linarith)
      refine ⟨1, ∑ i : Fin g, deriv bump (1 - 2 * factor g (some i) q), ?_, ?_, by ring,
        Finset.sum_nonneg fun i _ => hsum i, fun hz => ?_⟩
      · refine mul_left_cancel₀ hsb ?_
        linear_combination -hcross
      · simp only [hout, zero_mul, zero_add, one_mul, ← Finset.sum_mul] at hrw
        linear_combination -hrw / 2
      · obtain ⟨k, hk⟩ := (height_eq_zero_iff p).1 hz
        cases k with
        | none => exact absurd hk (ne_of_gt (by linarith))
        | some i => exact Finset.sum_pos' (fun j _ => hsum j) ⟨i, Finset.mem_univ i, deriv_bump_pos
            (by rw [hk]; norm_num)⟩
    · have e1 : (fderiv ℝ (outerVec b) q w).re = w 2 := hcre.unique (hc 2)
      have e2 : (fderiv ℝ (outerVec b) q w).im = sign b * w 1 * edge :=
        hcim.unique (((hc 1).const_mul (sign b)).mul_const edge)
      rw [e1, e2] at hcross
      simp [outerVec] at hcross
      have hin : ∀ i : Fin g, deriv bump (1 - 2 * factor g (some i) q) = 0 := fun i =>
        deriv_bump_of_nonpos (by linarith [half_le_factor_of_lt_one hf i])
      simp only [hin, zero_mul, Finset.sum_const_zero, add_zero] at hrw
      refine ⟨-1, deriv bump (1 - 2 * factor g none q), ?_, ?_, by ring,
        monotone_bump.deriv_nonneg, fun hz => ?_⟩
      · refine mul_left_cancel₀ (mul_ne_zero hsb edge_pos.ne') ?_
        linear_combination -hcross
      · linear_combination -hrw / 2
      · obtain ⟨k, hk⟩ := (height_eq_zero_iff p).1 hz
        cases k with
        | none => exact deriv_bump_pos (by rw [hk]; norm_num)
        | some i => exact absurd hk (ne_of_gt (by linarith [half_le_factor_of_lt_one hf i]))
  obtain ⟨s, A, e1, e2, hs, hA, hA0⟩ := key
  have h3 : (q 2 ^ 2 + 2 * q 1 ^ 2 * A) * w 1 = 0 := by
    linear_combination q 2 * e1 - s * q 1 * e2 - 2 * q 1 ^ 2 * A * w 1 * hs
  have hpos : 0 < q 2 ^ 2 + 2 * q 1 ^ 2 * A := by
    rcases eq_or_ne (q 2) 0 with hz | hz
    · have hy : q 1 ≠ 0 := hyz.resolve_right (not_not.2 hz)
      have := hA0 hz
      positivity
    · positivity
  have hw1 : w 1 = 0 := (mul_eq_zero.1 h3).resolve_left hpos.ne'
  have hw2 : w 2 = 0 := by
    rcases eq_or_ne (q 2) 0 with hz | hz
    · have hy : q 1 ≠ 0 := hyz.resolve_right (not_not.2 hz)
      have hs0 : s ≠ 0 := fun e => by simp [e] at hs
      simpa [hw1, hy, hs0] using e1
    · simpa [hw1, hz] using e2
  ext j
  fin_cases j <;> simpa

/-- Off the common points of the planes of symmetry the coordinate is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_quarterMap (b : Bool) {p : Surface g} (hp : p ∈ quarterDomain g)
    (hyz : incl p 1 ≠ 0 ∨ incl p 2 ≠ 0) :
    IsLocalDiffeomorphAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ (quarterMap g b) p := by
  have hinj := injective_mfderiv_quarterMap b hp hyz
  refine isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint
    BoundarylessManifold.isInteriorPoint (isOpen_quarterDomain.mem_nhds hp)
    (contMDiffOn_quarterMap b) ⟨hinj, ?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (differential (𝓡 2) 𝓘(ℝ, ℂ) (quarterMap g b) p).toLinearMap)
    (by rw [finrank_euclideanSpace_fin, Complex.finrank_real_complex])).1 hinj

/-- The imaginary part of the coordinate has the sign of the product of the two side functions. -/
theorem im_quarterMap_pos_iff (b : Bool) {p : Surface g} (hp : p ∈ quarterDomain g) :
    0 < (quarterMap g b p).im ↔ 0 < sign b * incl p 1 * incl p 2 := by
  have hN : 0 < normSq (quarterVec g b (incl p)) := normSq_pos.2 (quarterVec_ne_zero b hp)
  rw [quarterMap, smul_im, smul_eq_mul, mul_pos_iff_of_pos_left (axisRatio_pos hp),
    doubleDirection_im, lt_div_iff₀ hN, zero_mul, quarterVec]
  split_ifs <;> simp only [innerVec, outerVec]
  · constructor <;> intro <;> linarith
  · rw [show 2 * incl p 2 * (sign b * incl p 1 * edge) =
      (2 * edge) * (sign b * incl p 1 * incl p 2) by ring,
      mul_pos_iff_of_pos_left (mul_pos two_pos edge_pos)]

/-- The coordinate is real exactly on the planes of symmetry. -/
theorem im_quarterMap_eq_zero_iff (b : Bool) {p : Surface g} (hp : p ∈ quarterDomain g) :
    (quarterMap g b p).im = 0 ↔ incl p 1 = 0 ∨ incl p 2 = 0 := by
  have hN := (normSq_pos.2 (quarterVec_ne_zero b hp)).ne'
  rw [quarterMap, smul_im, smul_eq_mul, doubleDirection_im, mul_eq_zero,
    or_iff_right (axisRatio_pos hp).ne', div_eq_zero_iff, or_iff_left hN, quarterVec]
  split_ifs <;> simp [innerVec, outerVec, sign_ne_zero, edge_pos.ne', or_comm]

/-- The abscissa is read from the modulus. -/
theorem norm_quarterMap (b : Bool) {p : Surface g} (hp : p ∈ quarterDomain g) :
    ‖quarterMap g b p‖ = axisRatio g (incl p 0) := by
  rw [quarterMap, norm_smul, norm_doubleDirection (quarterVec_ne_zero b hp), mul_one,
    Real.norm_of_nonneg (axisRatio_pos hp).le]

/-- The vector of the argument in terms of the outer factor, of the distance from the axis and of
the height, scaled so as to be continuous. -/
def fibreVec (f Y Z : ℝ) : ℂ := if 3 / 4 ≤ f then ⟨√edge, √edge * (Y * Z)⟩ else ⟨Z, Y * edge⟩

/-- In a quarter the argument is read from the scaled vector. -/
theorem doubleDirection_quarterVec (q : Bool × Bool) (x : Space) :
    doubleDirection (quarterVec g (q.1 == q.2) x) = doubleDirection
      (fibreVec (factor g none x) (sign q.1 * x 1) (sign q.2 * x 2)) := by
  have hs : sign (q.1 == q.2) = sign q.1 * sign q.2 := by
    rcases q with ⟨_ | _, _ | _⟩ <;> simp [sign]
  rw [quarterVec, fibreVec]
  split_ifs
  · rw [← doubleDirection_smul (Real.sqrt_pos.2 edge_pos).ne']
    congr 1
    refine Complex.ext (by simp [innerVec]) ?_
    simp only [innerVec, hs, smul_im, smul_eq_mul]
    ring
  · rw [← doubleDirection_smul (sign_ne_zero q.2)]
    congr 1
    refine Complex.ext ?_ ?_ <;> simp [outerVec, hs]
    linear_combination sign q.1 * x 1 * edge * sign_mul_self q.2

/-- The profile does not decrease outwards away from the outer circle. -/
theorem profile_le_of_inner {a c : Space} (hc : 1 / 2 ≤ factor g none c)
    (h : ∀ i : Fin g, factor g (some i) a ≤ factor g (some i) c) :
    profile g a ≤ profile g c := by
  refine sub_le_sub_left (Finset.sum_le_sum fun k _ => ?_) _
  cases k with
  | none => exact (bump_of_nonpos (by linarith)).trans_le (bump_nonneg _)
  | some i => exact monotone_bump (by linarith [h i])

/-- The profile does not increase outwards near the outer circle. -/
theorem profile_le_of_outer {a c : Space} (ha : factor g none a < 1)
    (h : factor g none c ≤ factor g none a) : profile g c ≤ profile g a := by
  refine sub_le_sub_left (Finset.sum_le_sum fun k _ => ?_) _
  cases k with
  | none => exact monotone_bump (by linarith)
  | some i =>
    rw [bump_of_nonpos (by linarith [half_le_factor_of_lt_one ha i])]
    exact bump_nonneg _

/-- A point of a closed quarter farther from the axis over the same abscissa has another
coordinate. -/
theorem doubleDirection_quarterVec_ne {q : Bool × Bool} {p p' : Surface g}
    (hp : p ∈ quarterDomain g) (hp' : p' ∈ quarterDomain g) (hq : p ∈ quarter g q)
    (hq' : p' ∈ quarter g q) (hx : incl p 0 = incl p' 0)
    (hlt : sign q.1 * incl p 1 < sign q.1 * incl p' 1) :
    doubleDirection (quarterVec g (q.1 == q.2) (incl p)) ≠
      doubleDirection (quarterVec g (q.1 == q.2) (incl p')) := by
  intro h
  have hne : ∀ x : Surface g, x ∈ quarterDomain g → fibreVec (factor g none (incl x))
      (sign q.1 * incl x 1) (sign q.2 * incl x 2) ≠ 0 := fun x hx e => by
    have h1 := norm_doubleDirection (quarterVec_ne_zero (q.1 == q.2) hx)
    rw [doubleDirection_quarterVec, e] at h1
    simp [doubleDirection] at h1
  rw [doubleDirection_quarterVec, doubleDirection_quarterVec] at h
  set Y := sign q.1 * incl p 1
  set Y' := sign q.1 * incl p' 1
  set Z := sign q.2 * incl p 2
  set Z' := sign q.2 * incl p' 2
  have hY0 : 0 ≤ Y := hq.1
  have hY0' : 0 ≤ Y' := hq'.1
  have hZ0 : 0 ≤ Z := hq.2
  have hZ0' : 0 ≤ Z' := hq'.2
  have hE := edge_pos
  have hnn : ∀ {f Y Z : ℝ}, 0 ≤ Y → 0 ≤ Z →
      0 ≤ (fibreVec f Y Z).re ∧ 0 ≤ (fibreVec f Y Z).im := fun {f Y Z} hY hZ => by
    unfold fibreVec
    split_ifs <;> exact ⟨by positivity, by positivity⟩
  have hc := cross_eq_zero_of_doubleDirection_eq (hne p hp) (hne p' hp') h
    (mul_nonneg (hnn hY0 hZ0).1 (hnn hY0' hZ0').1) (mul_nonneg (hnn hY0 hZ0).2 (hnn hY0' hZ0').2)
  have hys : ∀ x : ℝ, (sign q.1 * x) ^ 2 = x ^ 2 := fun x => by rw [mul_pow, sign_sq, one_mul]
  have hzs : ∀ x : Surface g, (sign q.2 * incl x 2) ^ 2 = profile g (incl x) := fun x => by
    rw [mul_pow, sign_sq, one_mul, sq_height]
  have hsq : incl p 1 ^ 2 < incl p' 1 ^ 2 := by
    rw [← hys (incl p 1), ← hys (incl p' 1)]
    exact pow_lt_pow_left₀ hlt hY0 two_ne_zero
  have hin : ∀ i : Fin g, factor g (some i) (incl p) < factor g (some i) (incl p') := fun i => by
    simp only [factor, hx]; linarith
  have hout : factor g none (incl p') < factor g none (incl p) := by
    simp only [factor, hx]; linarith
  have hzero : ∀ x : Surface g, sign q.2 * incl x 2 = 0 → ∃ k, factor g k (incl x) = 0 :=
    fun x e => (height_eq_zero_iff x).1 ((mul_eq_zero.1 e).resolve_left (sign_ne_zero _))
  by_cases h' : 3 / 4 ≤ factor g none (incl p')
  · have h0 : 3 / 4 ≤ factor g none (incl p) := by linarith
    simp only [fibreVec, h', h0, if_true] at hc
    replace hc : Y' * Z' = Y * Z := by
      refine mul_left_cancel₀ (mul_ne_zero (Real.sqrt_pos.2 hE).ne' (Real.sqrt_pos.2 hE).ne') ?_
      linear_combination hc
    have hZle : Z ≤ Z' := (pow_le_pow_iff_left₀ hZ0 hZ0' two_ne_zero).1 (by
      rw [hzs, hzs]; exact profile_le_of_inner (by linarith) fun i => (hin i).le)
    have hZpos : 0 < Z' := lt_of_le_of_ne hZ0' fun e => by
      obtain ⟨k, hk⟩ := hzero p' e.symm
      cases k with
      | none => linarith
      | some i => linarith [hin i, factor_incl_nonneg p (some i)]
    nlinarith [mul_lt_mul_of_pos_right hlt hZpos, mul_le_mul_of_nonneg_left hZle hY0]
  · by_cases h0 : 3 / 4 ≤ factor g none (incl p)
    · simp only [fibreVec, h', h0, if_true, if_false] at hc
      replace hc : Y' * edge = Z' * (Y * Z) := by
        refine mul_left_cancel₀ (Real.sqrt_pos.2 hE).ne' ?_
        linear_combination hc
      have hZ : ∀ x : Surface g, (sign q.2 * incl x 2) ^ 2 ≤ edge := fun x =>
        (hzs x).trans_le (profile_le_edge _ _)
      have hle : Z * Z' ≤ edge := by nlinarith [hZ p, hZ p', sq_nonneg (Z - Z')]
      nlinarith [mul_le_mul_of_nonneg_left hle hY0, mul_lt_mul_of_pos_right hlt hE]
    · simp only [fibreVec, h', h0, if_false] at hc
      replace hc : Z * Y' = Z' * Y := mul_right_cancel₀ hE.ne' (by linear_combination hc)
      have hZle : Z' ≤ Z := (pow_le_pow_iff_left₀ hZ0' hZ0 two_ne_zero).1 (by
        rw [hzs, hzs]; exact profile_le_of_outer (by linarith) hout.le)
      have hZpos : 0 < Z := lt_of_le_of_ne hZ0 fun e => by
        obtain ⟨k, hk⟩ := hzero p e.symm
        cases k with
        | none => linarith [factor_incl_nonneg p' none]
        | some i =>
          have h1 : factor g none (incl p) < 1 := by linarith
          linarith [half_le_factor_of_lt_one h1 i]
      nlinarith [mul_lt_mul_of_pos_left hlt hZpos, mul_le_mul_of_nonneg_right hZle hY0]

/-- The coordinate is injective on a closed quarter less the extreme points of the axis. -/
theorem injOn_quarterMap (q : Bool × Bool) :
    InjOn (quarterMap g (q.1 == q.2)) (quarter g q ∩ quarterDomain g) := by
  rintro p ⟨hq, hp⟩ p' ⟨hq', hp'⟩ h
  have hn := congrArg (‖·‖) h
  simp only [norm_quarterMap _ hp, norm_quarterMap _ hp'] at hn
  have hx : incl p 0 = incl p' 0 := by
    have h1 : (3 * (g : ℝ) + 2 - incl p 0) ≠ 0 := by
      linarith [le_abs_self (incl p 0), (show |incl p 0| < 3 * g + 2 from hp)]
    have h2 : (3 * (g : ℝ) + 2 - incl p' 0) ≠ 0 := by
      linarith [le_abs_self (incl p' 0), (show |incl p' 0| < 3 * g + 2 from hp')]
    rw [axisRatio, axisRatio, div_eq_div_iff h1 h2] at hn
    nlinarith [(by positivity : (0 : ℝ) < 3 * g + 2)]
  rw [quarterMap, quarterMap, ← hx] at h
  have hd := smul_right_injective ℂ (axisRatio_pos hp).ne' h
  have hY : sign q.1 * incl p 1 = sign q.1 * incl p' 1 := by
    rcases lt_trichotomy (sign q.1 * incl p 1) (sign q.1 * incl p' 1) with hlt | heq | hlt
    · exact absurd hd (doubleDirection_quarterVec_ne hp hp' hq hq' hx hlt)
    · exact heq
    · exact absurd hd.symm (doubleDirection_quarterVec_ne hp' hp hq' hq hx.symm hlt)
  rw [← lift_plane (b := q.2) hq.2, ← lift_plane (b := q.2) hq'.2]
  simp [plane, hx, mul_left_cancel₀ (sign_ne_zero q.1) hY]

/-- An open quarter is mapped one to one onto the upper half plane. -/
theorem bijOn_quarterMap (q : Bool × Bool) :
    BijOn (quarterMap g (q.1 == q.2)) (openQuarter g q) PlaneCurves.upperHalfSet := by
  set b := (q.1 == q.2)
  have hs : sign b = sign q.1 * sign q.2 := by
    rcases q with ⟨_ | _, _ | _⟩ <;> simp [b, sign]
  have hpos : ∀ p ∈ openQuarter g q, 0 < sign b * incl p 1 * incl p 2 := fun p hp => by
    rw [show sign b * incl p 1 * incl p 2 = (sign q.1 * incl p 1) * (sign q.2 * incl p 2) by
      rw [hs]; ring]
    exact mul_pos hp.1 hp.2
  refine ⟨fun p hp => (im_quarterMap_pos_iff b (openQuarter_subset_quarterDomain q hp)).2
    (hpos p hp), InjOn.mono
      (subset_inter (openQuarter_subset_quarter q) (openQuarter_subset_quarterDomain q))
    (injOn_quarterMap q), fun w hw => ?_⟩
  have hw : 0 < w.im := hw
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 fun e => by simp [e] at hw
  set R : ℝ := 3 * g + 2 with hR
  have hR0 : 0 < R := by positivity
  set x : ℝ := R * (‖w‖ - 1) / (‖w‖ + 1) with hxdef
  have hx : |x| < R := by
    rw [hxdef, abs_div, abs_mul, abs_of_pos hR0, abs_of_pos (by linarith : 0 < ‖w‖ + 1),
      div_lt_iff₀ (by linarith)]
    exact mul_lt_mul_of_pos_left (abs_lt.2 ⟨by linarith, by linarith⟩) hR0
  have hr : axisRatio g x = ‖w‖ := by
    rw [axisRatio, ← hR, hxdef]
    field_simp
    ring
  have hx2 : 0 < R ^ 2 - x ^ 2 := by
    nlinarith [sq_abs x, abs_nonneg x]
  set rm := rim g x with hrmdef
  have hrm : rm ^ 2 = R ^ 2 - x ^ 2 := Real.sq_sqrt hx2.le
  have hrm0 : 0 < rm := Real.sqrt_pos.2 hx2
  -- the vector along the fibre, continued by zero height
  let z : ℝ → ℝ := fun Y => √(profile g !₂[x, Y, 0])
  have hz : Continuous z := by
    have := (contDiff_profile g).continuous
    fun_prop
  let V : ℝ → ℂ := fun Y => fibreVec (rm ^ 2 - Y ^ 2) Y (z Y)
  have hout : ∀ Y, factor g none !₂[x, Y, 0] = rm ^ 2 - Y ^ 2 := fun Y => by
    simp [factor, hrm]; ring
  have hne : rm ^ 2 < 1 → 0 < z 0 := fun h => by
    refine Real.sqrt_pos.2 (profile_pos_iff.2 fun k => ?_)
    cases k with
    | none => rw [hout]; nlinarith
    | some i =>
      have h1 : factor g none !₂[x, (0 : ℝ), 0] < 1 := by rw [hout]; linarith
      linarith [half_le_factor_of_lt_one h1 i]
  have hV : ∀ Y ∈ Icc 0 rm, V Y ≠ 0 := fun Y hY e => by
    simp only [V, fibreVec] at e
    split_ifs at e with hh
    · exact (Real.sqrt_pos.2 edge_pos).ne' (congrArg re e)
    · have h1 : z Y = 0 := congrArg re e
      have h2 : Y * edge = 0 := congrArg im e
      obtain rfl := (mul_eq_zero.1 h2).resolve_right edge_pos.ne'
      exact (hne (by linarith)).ne' h1
  have hVc : Continuous V := by
    refine Continuous.if_le ?_ ?_ continuous_const (by fun_prop) fun Y hh => ?_
    · exact (equivRealProdCLM.symm.continuous.comp
        (show Continuous fun Y => (√edge, √edge * (Y * z Y))
        by fun_prop) :)
    · exact (equivRealProdCLM.symm.continuous.comp (show Continuous fun Y => (z Y, Y * edge)
        by fun_prop) :)
    · have : profile g !₂[x, Y, 0] = edge := profile_eq_edge fun k => by
        cases k with
        | none => linarith [hout Y]
        | some i => exact half_le_factor_of_lt_one (by rw [hout]; linarith) i
      simp only [z, this]
      exact Complex.ext (show √edge = √edge from rfl) (by
        show √edge * (Y * √edge) = Y * edge
        linear_combination Y * Real.mul_self_sqrt edge_pos.le)
  have hdir : ContinuousOn (fun Y => (doubleDirection (V Y)).re) (Icc 0 rm) := fun Y hY =>
    (continuous_re.continuousAt.comp ((contDiffAt_doubleDirection (hV Y hY)).continuousAt.comp
      hVc.continuousAt)).continuousWithinAt
  have hend : ∀ Y ∈ Icc 0 rm, (Y = 0 ∨ profile g !₂[x, Y, 0] ≤ 0) →
      (doubleDirection (V Y)).re = 1 ∨ (doubleDirection (V Y)).re = -1 := fun Y hY hYz => by
    have hv := hV Y hY
    have h0 : (V Y).re = 0 ∨ (V Y).im = 0 := by
      simp only [V, fibreVec]
      rcases hYz with rfl | hh
      · right; split_ifs <;> simp
      · have : z Y = 0 := Real.sqrt_eq_zero'.2 hh
        split_ifs <;> simp [this]
    rcases h0 with e | e
    · right
      have : (V Y).im ≠ 0 := fun e' => hv (Complex.ext e e')
      rw [doubleDirection_re, normSq_apply, e]
      field_simp
      ring
    · left
      have : (V Y).re ≠ 0 := fun e' => hv (Complex.ext e' e)
      rw [doubleDirection_re, normSq_apply, e]
      field_simp
      ring
  have h0 : (doubleDirection (V 0)).re = 1 := by
    have hv := hV 0 ⟨le_rfl, hrm0.le⟩
    have e : (V 0).im = 0 := by simp only [V, fibreVec]; split_ifs <;> simp
    have : (V 0).re ≠ 0 := fun e' => hv (Complex.ext e' e)
    rw [doubleDirection_re, normSq_apply, e]
    field_simp
    ring
  have h1 : (doubleDirection (V rm)).re = -1 := by
    have hv := hV rm ⟨hrm0.le, le_rfl⟩
    have e : (V rm).re = 0 := by
      have hz : z rm = 0 := Real.sqrt_eq_zero'.2 (profile_eq_zero (k := none)
        ((hout rm).trans (sub_self _))).le
      simp [V, fibreVec, hz, show ¬ (3 / 4 : ℝ) ≤ 0 by norm_num]
    have : (V rm).im ≠ 0 := fun e' => hv (Complex.ext e e')
    rw [doubleDirection_re, normSq_apply, e]
    field_simp
    ring
  obtain ⟨Y, hY, hYv⟩ := intermediate_value_Icc' hrm0.le hdir
    (show w.re / ‖w‖ ∈ Icc ((doubleDirection (V rm)).re) ((doubleDirection (V 0)).re) by
      rw [h0, h1, mem_Icc, le_div_iff₀ hw0, div_le_one hw0]
      exact ⟨by linarith [neg_abs_le w.re, abs_re_le_norm w],
        (le_abs_self _).trans (abs_re_le_norm w)⟩)
  replace hYv : (doubleDirection (V Y)).re = w.re / ‖w‖ := hYv
  have hlt : |w.re / ‖w‖| < 1 := by
    rw [abs_div, abs_of_pos hw0, div_lt_one hw0]
    exact abs_re_lt_norm.2 hw.ne'
  -- both coordinates are positive
  obtain ⟨hY1, hY2⟩ : 0 < Y ∧ 0 < profile g !₂[x, Y, 0] := by
    by_contra hcon
    rw [not_and_or, not_lt, not_lt] at hcon
    rcases hend Y hY (hcon.imp_left fun h => le_antisymm h hY.1) with e | e <;>
      rw [e] at hYv <;> simp [← hYv] at hlt
  have hs1 : |sign q.1| = 1 := by cases q.1 <;> simp [sign]
  have hreg : InRegion g (x, sign q.1 * Y) :=
    inRegion_of_le (w := (x, Y)) (fun k => factor_nonneg hY2.le k)
      (by simp [abs_mul, hs1])
      (by simp only [abs_mul, hs1, one_mul, abs_of_nonneg hY.1]; exact hY.2)
  have hprof : profile g !₂[x, sign q.1 * Y, 0] = profile g !₂[x, Y, 0] :=
    congrArg (edge - ·) (Finset.sum_congr rfl fun k _ => by
      cases k <;> simp [factor, mul_pow])
  set p := lift g q.2 (x, sign q.1 * Y)
  have hincl : incl p = !₂[x, sign q.1 * Y, sign q.2 * √(profile g !₂[x, Y, 0])] := by
    rw [incl_lift q.2 hreg, hprof]
  have hpQ : p ∈ openQuarter g q := by
    show 0 < _ ∧ 0 < _
    simp [hincl, ← mul_assoc, hY1, hY2]
  refine ⟨p, hpQ, ?_⟩
  have hp := openQuarter_subset_quarterDomain q hpQ
  have hre : (quarterMap g b p).re = w.re := by
    have hf : factor g none (incl p) = rm ^ 2 - Y ^ 2 := by
      rw [← hout]; simp [factor, hincl, mul_pow]
    have hx' : incl p 0 = x := by simp [hincl]
    rw [quarterMap, smul_re, smul_eq_mul, doubleDirection_quarterVec, hf, hx', hr,
      show sign q.1 * incl p 1 = Y by simp [hincl, ← mul_assoc],
      show sign q.2 * incl p 2 = z Y by simp [hincl, ← mul_assoc, z], hYv]
    field_simp
  have him : 0 < (quarterMap g b p).im := (im_quarterMap_pos_iff b hp).2 (hpos p hpQ)
  have hnorm : ‖quarterMap g b p‖ = ‖w‖ := by
    rw [norm_quarterMap b hp, show incl p 0 = x by simp [hincl], hr]
  refine Complex.ext hre ((pow_left_inj₀ him.le hw.le two_ne_zero).1 ?_)
  have := congrArg (· ^ 2) hnorm
  simp only [← normSq_eq_norm_sq, normSq_apply, hre] at this
  linear_combination this

end Canon.StandardSurface

end
