/-
Lemmas only: disks of the pushed diagram by their lifts, and the Maslov index of a bigon.
-/
import Canon.Models.FloerTheory.SuturedOddCount.PushedDiagram
import Canon.Models.FloerTheory.SuturedShellCount.Lifts

/-!
# Lifts of the disks of the pushed diagram

In the coordinate `w` with the point `exp (1 + w/2)` the two circles are `Re w = 0` and
`Re w = -cos (Im w)`, and two coordinates of one point differ by a multiple of `4 π i`.  A disk
lifts, lifts with the same ends give the same class, and a lift from `-i π/2` to `i π/2` has
index one.

## Main results

* `FloerTheory.SuturedOddCount.exists_coordLift`: every disk lifts.
* `FloerTheory.SuturedOddCount.mk_eq_mk_of_coordLift`: the ends of the lift determine the class.
* `FloerTheory.SuturedOddCount.hasMaslovIndex_of_coordLift`: the index.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Complex HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.PlaneModel
open Sutured.Shell FloerTheory.SuturedShellCount

noncomputable section

namespace FloerTheory.SuturedOddCount

attribute [local instance] finrank_real_complex_fact'
attribute [local instance 50] FirstPower.chartedSpace
attribute [local instance] FirstPower.isManifold

/-- The lower circle, as a family of one set. -/
abbrev lowerFamily : Fin 1 → Set Equator := fun _ => range (equatorCircle 0 1)

/-- The upper circle, as a family of one set. -/
abbrev upperFamily : Fin 1 → Set Equator := fun _ => range upperCircle

/-- The point with a given coordinate. -/
def coordPoint (w : ℂ) : Equator := expPoint (1 + w / 2)

/-- The tuple of the point with a given coordinate. -/
def coordTuple (w : ℂ) : SymmetricProductSpace Equator 1 := point (1 + w / 2)

theorem coordTuple_eq (w : ℂ) :
    coordTuple w = SymmetricProductSpace.mk fun _ => coordPoint w :=
  rfl

theorem continuous_coordPoint : Continuous coordPoint :=
  Continuous.subtype_mk (by fun_prop) _

theorem logRadius_coordPoint (w : ℂ) : logRadius (coordPoint w : ℂ) = 1 + w.re / 2 := by
  rw [coordPoint, logRadius_expPoint]
  simp

theorem cosArg_coordPoint_sq (w : ℂ) :
    cosArg (coordPoint w : ℂ) ^ 2 = (1 + Real.cos w.im) / 2 := by
  rw [coordPoint, cosArg_expPoint, show (1 + w / 2).im = w.im / 2 by simp, Real.cos_sq,
    show 2 * (w.im / 2) = w.im by ring]
  ring

theorem coordPoint_mem_lower_iff {w : ℂ} :
    coordPoint w ∈ range (equatorCircle 0 1) ↔ w.re = 0 := by
  rw [mem_range_equatorCircle, logRadius_coordPoint]
  constructor <;> intro h <;> linarith

theorem coordPoint_mem_upper_iff {w : ℂ} :
    coordPoint w ∈ range upperCircle ↔ w.re = -Real.cos w.im := by
  rw [mem_range_upperCircle, logRadius_coordPoint, cosArg_coordPoint_sq]
  constructor <;> intro h <;> linarith

theorem coordTuple_mem_lower_iff {w : ℂ} : coordTuple w ∈ torus lowerFamily ↔ w.re = 0 := by
  rw [← coordPoint_mem_lower_iff]
  refine ⟨fun ⟨p, hp, he⟩ => ?_, fun h => ⟨_, fun _ => h, rfl⟩⟩
  rw [show coordPoint w = p 0 from (congrFun (FirstPower.mk_injective he) 0).symm]
  exact hp 0

theorem coordTuple_mem_upper_iff {w : ℂ} :
    coordTuple w ∈ torus upperFamily ↔ w.re = -Real.cos w.im := by
  rw [← coordPoint_mem_upper_iff]
  refine ⟨fun ⟨p, hp, he⟩ => ?_, fun h => ⟨_, fun _ => h, rfl⟩⟩
  rw [show coordPoint w = p 0 from (congrFun (FirstPower.mk_injective he) 0).symm]
  exact hp 0

/-- Two coordinates of one point differ by a multiple of `4 π i`. -/
theorem coordTuple_eq_iff {w w' : ℂ} :
    coordTuple w = coordTuple w' ↔ ∃ m : ℤ, w = w' + m * (4 * π * I) := by
  rw [coordTuple, coordTuple, point_eq_iff]
  refine exists_congr fun m => ⟨fun h => ?_, fun h => ?_⟩
  · linear_combination (2 : ℂ) * h
  · linear_combination (1 / 2 : ℂ) * h

/-- A disk from the point with coordinate `w₀` has a continuous coordinate that starts at `w₀`. -/
theorem exists_coordLift {w₀ : ℂ}
    (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace Equator 1))
    (h0 : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = -I → v z = coordTuple w₀) :
    ∃ L : C(closedBall (0 : ℂ) 1, ℂ), (∀ z, v z = coordTuple (L z)) ∧
      ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = -I → L z = w₀ := by
  obtain ⟨L, hL, hL₀⟩ := SuturedShellCount.exists_lift v h0
  refine ⟨⟨fun z => 2 * (L z - 1), by fun_prop⟩, fun z => (hL z).trans ?_, fun z hz => ?_⟩
  · show point (L z) = point _
    congr 1
    show L z = 1 + 2 * (L z - 1) / 2
    ring
  · show 2 * (L z - 1) = w₀
    rw [hL₀ z hz]
    ring

/-- On the two boundary arcs a lift of a Whitney disk runs on the two curves. -/
theorem coordLift_boundary {x y : SymmetricProductSpace Equator 1}
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace Equator 1)}
    (hv : IsWhitneyDisk (torus lowerFamily) (torus upperFamily) x y v)
    {L : C(closedBall (0 : ℂ) 1, ℂ)} (hL : ∀ z, v z = coordTuple (L z))
    {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ = 1) :
    (0 ≤ (z : ℂ).re → (L z).re = 0) ∧
      ((z : ℂ).re ≤ 0 → (L z).re = -Real.cos (L z).im) :=
  ⟨fun h => coordTuple_mem_lower_iff.1 (hL z ▸ hv.2.2.1 z hz h),
    fun h => coordTuple_mem_upper_iff.1 (hL z ▸ hv.2.2.2 z hz h)⟩

/-- **The ends of a lift determine the class.** -/
theorem mk_eq_mk_of_coordLift {x y : SymmetricProductSpace Equator 1}
    {v v' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace Equator 1)}
    (hv : IsWhitneyDisk (torus lowerFamily) (torus upperFamily) x y v)
    (hv' : IsWhitneyDisk (torus lowerFamily) (torus upperFamily) x y v')
    {L L' : C(closedBall (0 : ℂ) 1, ℂ)} (hL : ∀ z, v z = coordTuple (L z))
    (hL' : ∀ z, v' z = coordTuple (L' z))
    (h₀ : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = -I → L z = L' z)
    (h₁ : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = I → L z = L' z) :
    (Quot.mk _ ⟨v, hv⟩ : WhitneyClass (torus lowerFamily) (torus upperFamily) x y) =
      Quot.mk _ ⟨v', hv'⟩ := by
  set Θ : unitInterval × closedBall (0 : ℂ) 1 → ℝ := fun p =>
    (1 - (p.1 : ℝ)) * (L p.2).im + p.1 * (L' p.2).im with hΘ
  set D : unitInterval × closedBall (0 : ℂ) 1 → ℝ := fun p => Real.cos (Θ p) -
    (1 - (p.1 : ℝ)) * Real.cos (L p.2).im - p.1 * Real.cos (L' p.2).im with hD
  set U : unitInterval × closedBall (0 : ℂ) 1 → ℝ := fun p => (1 - (p.1 : ℝ)) * (L p.2).re +
    p.1 * (L' p.2).re - FloerAnalysis.SineBigon.share (p.2 : ℂ) * D p with hU
  have hΘc : Continuous Θ := by fun_prop
  have hDc : Continuous D := by fun_prop
  have hcorner : ∀ p : unitInterval × closedBall (0 : ℂ) 1,
      ¬ 0 < 1 - (p.2 : ℂ).im ^ 2 → L p.2 = L' p.2 := fun p hp =>
    (FloerAnalysis.SineBigon.eq_corner hp).elim (h₁ _) (h₀ _)
  have hsame : ∀ p : unitInterval × closedBall (0 : ℂ) 1, L p.2 = L' p.2 →
      Θ p = (L' p.2).im ∧ D p = 0 := fun p h => by
    have e : Θ p = (L' p.2).im := by simp only [hΘ, h]; ring
    exact ⟨e, by simp only [hD, e, h]; ring⟩
  have hD0 : ∀ p : unitInterval × closedBall (0 : ℂ) 1, ¬ 0 < 1 - (p.2 : ℂ).im ^ 2 → D p = 0 :=
    fun p hp => (hsame p (hcorner p hp)).2
  have hUc : Continuous U := by
    have := FloerAnalysis.SineBigon.continuous_share_mul hDc hD0
    fun_prop
  have hbd : ∀ p : unitInterval × closedBall (0 : ℂ) 1, ‖(p.2 : ℂ)‖ = 1 →
      (0 ≤ (p.2 : ℂ).re → U p = 0) ∧
        ((p.2 : ℂ).re ≤ 0 → U p = -Real.cos (Θ p)) := by
    intro p hp
    have hcor : (p.2 : ℂ).re = 0 → D p = 0 := fun h => hD0 p fun h' => by
      have := Complex.normSq_eq_norm_sq (p.2 : ℂ)
      rw [hp, Complex.normSq_apply, h] at this
      nlinarith
    constructor <;> intro hre
    · have hs : FloerAnalysis.SineBigon.share (p.2 : ℂ) * D p = 0 := by
        rcases hre.eq_or_lt with h | h
        · rw [hcor h.symm, mul_zero]
        · rw [FloerAnalysis.SineBigon.share_of_norm_eq_one hp h.ne', if_pos h, zero_mul]
      simp only [hU, hs, (coordLift_boundary hv hL hp).1 hre,
        (coordLift_boundary hv' hL' hp).1 hre]
      ring
    · have hs : FloerAnalysis.SineBigon.share (p.2 : ℂ) * D p = D p := by
        rcases hre.eq_or_lt with h | h
        · rw [hcor h, mul_zero]
        · rw [FloerAnalysis.SineBigon.share_of_norm_eq_one hp h.ne, if_neg (not_lt.2 hre), one_mul]
      simp only [hU, hs, (coordLift_boundary hv hL hp).2 hre,
        (coordLift_boundary hv' hL' hp).2 hre]
      simp only [hD]
      ring
  refine Quot.sound ⟨⟨⟨⟨fun p => coordTuple ((U p : ℂ) + (Θ p : ℂ) * I), ?_⟩, fun z => ?_,
    fun z => ?_⟩, fun t => ?_⟩⟩
  · refine SymmetricProductSpace.isQuotientMap_mk.continuous.comp (continuous_pi fun _ => ?_)
    exact continuous_coordPoint.comp (by fun_prop)
  · refine (congrArg coordTuple ?_).trans (hL z).symm
    apply Complex.ext <;> simp [hU, hD, hΘ]
  · refine (congrArg coordTuple ?_).trans (hL' z).symm
    apply Complex.ext <;> simp [hU, hD, hΘ]
  · have hend : ∀ z : closedBall (0 : ℂ) 1, L z = L' z →
        coordTuple ((U (t, z) : ℂ) + (Θ (t, z) : ℂ) * I) = v' z := fun z h => by
      obtain ⟨e1, e2⟩ := hsame (t, z) h
      refine (congrArg coordTuple ?_).trans (hL' z).symm
      apply Complex.ext
      · simp [hU, e2, h]
        ring
      · simp [e1]
    refine ⟨fun z hz => (hend z (h₀ z hz)).trans (hv'.1 z hz),
      fun z hz => (hend z (h₁ z hz)).trans (hv'.2.1 z hz), fun z hz hre => ?_, fun z hz hre => ?_⟩
    · refine coordTuple_mem_lower_iff.2 ?_
      simpa using (hbd (t, z) hz).1 hre
    · refine coordTuple_mem_upper_iff.2 ?_
      simpa using (hbd (t, z) hz).2 hre

/-! ### The Maslov index -/

/-- The velocity of the lower circle in polar form. -/
theorem velocity_lower_exp (φ : ℝ) :
    velocity (equatorCircle 0 1) (Circle.exp φ) =
      ((Real.exp 1 : ℝ) : ℂ) * Complex.exp (((φ + π / 2 : ℝ) : ℂ) * I) := by
  rw [velocity_equatorCircle]
  simp only [graphCircle, zero_mul, zero_add, neg_zero, Complex.ofReal_zero]
  rw [Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add]
  push_cast
  rw [Complex.exp_pi_div_two_mul_I]
  ring

/-- The velocity of the pushed circle in polar form. -/
theorem velocity_upper_exp (φ : ℝ) :
    velocity upperCircle (Circle.exp φ) =
      ((Real.exp (3 / 2 - Real.cos φ ^ 2) *
        ‖(1 : ℂ) + ((-Real.sin (2 * φ) : ℝ) : ℂ) * I‖ : ℝ) : ℂ) *
        Complex.exp (((φ + π / 2 + Real.arctan (-Real.sin (2 * φ)) : ℝ) : ℂ) * I) := by
  have h := FloerAnalysis.SineBigon.one_add_mul_I (-Real.sin (2 * φ))
  have hI : (Real.sin (2 * φ) : ℂ) + I = I * (1 + ((-Real.sin (2 * φ) : ℝ) : ℂ) * I) := by
    rw [mul_add, mul_one, mul_left_comm, Complex.I_mul_I]
    push_cast
    ring
  rw [velocity_upperCircle, coe_upperCircle_exp, hI]
  conv_lhs => rw [h]
  rw [Complex.exp_add]
  push_cast
  rw [add_mul, add_mul, Complex.exp_add, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
  ring

/-- The point with coordinate `i y` on the lower circle. -/
theorem coordPoint_eq_lower {w : ℂ} (h : w.re = 0) :
    coordPoint w = equatorCircle 0 1 (Circle.exp (w.im / 2)) := by
  refine Subtype.ext ?_
  rw [coe_equatorCircle, graphCircle, Circle.coe_exp]
  show Complex.exp (1 + w / 2) = _
  rw [zero_mul, zero_add, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp [h]

/-- The point with coordinate on the upper graph. -/
theorem coordPoint_eq_upper {w : ℂ} (h : w.re = -Real.cos w.im) :
    coordPoint w = upperCircle (Circle.exp (w.im / 2)) := by
  refine Subtype.ext ?_
  rw [coe_upperCircle_exp]
  show Complex.exp (1 + w / 2) = _
  congr 1
  have hc : Real.cos (w.im / 2) ^ 2 = (1 + Real.cos w.im) / 2 := by
    rw [Real.cos_sq, show 2 * (w.im / 2) = w.im by ring]
    ring
  rw [hc]
  apply Complex.ext
  · simp only [add_re, one_re, div_ofNat_re, h, ofReal_re, mul_re, ofReal_im, I_re, I_im]
    ring
  · simp

theorem isTangentVector_lower (s : Circle) :
    IsTangentVector (range (equatorCircle 0 1)) (equatorCircle 0 1 s)
      (velocity (equatorCircle 0 1) s) := by
  have h := CurveFamily.isTangentVector_range_real_mul
    (diagram.isCurveFamily_lower.contMDiff (0 : Fin 1)) s 1
  change IsTangentVector (range (equatorCircle 0 1)) (equatorCircle 0 1 s)
    (((1 : ℝ) : ℂ) * velocity (equatorCircle 0 1) s) at h
  rwa [Complex.ofReal_one, one_mul] at h

/-- The circle `u = 3/2 - (cos θ)^2` is smoothly embedded. -/
theorem isSmoothEmbedding_upperCircle :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ upperCircle := by
  have h := diagram.upper_isSmoothEmbedding (0 : Fin 1)
  rw [upper_eq] at h
  exact h

theorem isTangentVector_upper (s : Circle) :
    IsTangentVector (range upperCircle) (upperCircle s) (velocity upperCircle s) := by
  have h := CurveFamily.isTangentVector_range_real_mul
    (diagram.isCurveFamily_upper.contMDiff (0 : Fin 1)) s 1
  rw [upper_eq] at h
  change IsTangentVector (range upperCircle) (upperCircle s)
    (((1 : ℝ) : ℂ) * velocity upperCircle s) at h
  rwa [Complex.ofReal_one, one_mul] at h

theorem velocity_ne_zero (φ : ℝ) :
    velocity (equatorCircle 0 1) (Circle.exp φ) ≠ 0 ∧
      velocity upperCircle (Circle.exp φ) ≠ 0 := by
  refine ⟨?_, ?_⟩
  · rw [velocity_lower_exp]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') (Complex.exp_ne_zero _)
  · rw [velocity_upperCircle]
    refine mul_ne_zero (Equator.ne_zero _) fun h => ?_
    have := congrArg Complex.im h
    rw [Complex.add_im, Complex.ofReal_im, Complex.I_im, zero_add, Complex.zero_im] at this
    exact one_ne_zero this

/-- The corner angles at `φ = ∓ π/4`. -/
theorem lineAngle_pushed {s : ℝ} (hs : s = 1 ∨ s = -1) :
    lineAngle (velocity (equatorCircle 0 1) (Circle.exp (s * (π / 4))))
      (velocity upperCircle (Circle.exp (s * (π / 4)))) = π / 2 + s * (π / 4) := by
  have hsin : Real.sin (2 * (s * (π / 4))) = s := by
    rw [show 2 * (s * (π / 4)) = s * (π / 2) by ring]
    rcases hs with rfl | rfl <;> simp [Real.sin_neg]
  have hP : graphCircle 0 1 (Circle.exp (s * (π / 4))) =
      (upperCircle (Circle.exp (s * (π / 4))) : ℂ) := by
    rw [coe_upperCircle_exp, graphCircle, Circle.coe_exp, Complex.exp_add, Complex.ofReal_exp]
    congr 2
    have : Real.cos (s * (π / 4)) ^ 2 = 1 / 2 := by
      rw [Real.cos_sq, show 2 * (s * (π / 4)) = s * (π / 2) by ring]
      rcases hs with rfl | rfl <;> simp [Real.cos_neg]
    rw [this]
    norm_num
  rw [velocity_equatorCircle, velocity_upperCircle, hP, hsin, HeegaardFloer.lineAngle,
    mul_div_mul_left _ _ (Equator.ne_zero _)]
  have hq : ((s : ℂ) + I) / (((-(0 * (Circle.exp (s * (π / 4)) : ℂ).im) : ℝ) : ℂ) + I) =
      1 - (s : ℂ) * I := by
    rw [zero_mul, neg_zero, Complex.ofReal_zero, zero_add, div_eq_iff Complex.I_ne_zero,
      sub_mul, mul_assoc, Complex.I_mul_I]
    ring
  rw [hq]
  have h2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt zero_le_two]
    norm_num
  rcases hs with rfl | rfl
  · rw [if_neg (by simp),
      show -(1 - ((1 : ℝ) : ℂ) * I) =
          (Real.sqrt 2 : ℂ) * (Real.cos (3 * π / 4) + Real.sin (3 * π / 4) * I) by
        rw [show 3 * π / 4 = π - π / 4 by ring, Real.cos_pi_sub, Real.sin_pi_sub,
          Real.cos_pi_div_four, Real.sin_pi_div_four]
        apply Complex.ext <;> simp <;> nlinarith,
      show π / 2 + 1 * (π / 4) = 3 * π / 4 by ring]
    simp only [Complex.ofReal_cos, Complex.ofReal_sin]
    exact Complex.arg_mul_cos_add_sin_mul_I (by positivity)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  · rw [if_pos (by simp),
      show (1 - ((-1 : ℝ) : ℂ) * I) =
          (Real.sqrt 2 : ℂ) * (Real.cos (π / 4) + Real.sin (π / 4) * I) by
        rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
        apply Complex.ext <;> simp <;> nlinarith,
      show π / 2 + -1 * (π / 4) = π / 4 by ring]
    simp only [Complex.ofReal_cos, Complex.ofReal_sin]
    exact Complex.arg_mul_cos_add_sin_mul_I (by positivity)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- The corner angle at the coordinate `s i π/2`. -/
theorem isCornerAngle_pushed {s : ℝ} (hs : s = 1 ∨ s = -1) :
    IsCornerAngle (fun p : Fin 1 → Equator => p) lowerFamily upperFamily
      (fun _ => coordPoint ((s * (π / 2) : ℝ) * I)) (π / 2 + s * (π / 4)) := by
  set w : ℂ := ((s * (π / 2) : ℝ) : ℂ) * I
  have hre : w.re = 0 := by simp [w]
  have him : w.im / 2 = s * (π / 4) := by simp [w]; ring
  have hl := coordPoint_eq_lower hre
  have hu := coordPoint_eq_upper (w := w) (by
    rw [hre]
    rcases hs with rfl | rfl <;> simp [w, Real.cos_neg])
  rw [him] at hl hu
  refine ⟨fun _ => coordPoint w,
    fun _ => velocity (equatorCircle 0 1) (Circle.exp (s * (π / 4))),
    fun _ => velocity upperCircle (Circle.exp (s * (π / 4))), rfl,
    fun k => ⟨hl ▸ mem_range_self _, hl ▸ isTangentVector_lower _, (velocity_ne_zero _).1, ?_,
      (velocity_ne_zero _).2⟩, ?_⟩
  · rw [iUnion_const, hu]
    exact isTangentVector_upper _
  · simp [lineAngle_pushed hs]

/-- **A lift from `-i π/2` to `i π/2` has index one.** -/
theorem hasMaslovIndex_of_coordLift {L : C(closedBall (0 : ℂ) 1, ℂ)}
    {u : C(closedBall (0 : ℂ) 1, Fin 1 → Equator)} (hu : ∀ z k, u z k = coordPoint (L z))
    (hα : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → 0 ≤ (z : ℂ).re → (L z).re = 0)
    (hβ : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re ≤ 0 →
      (L z).re = -Real.cos (L z).im)
    (h₀ : L (circlePt (-(π / 2))) = ((-1 * (π / 2) : ℝ) : ℂ) * I)
    (h₁ : L (circlePt (π / 2)) = ((1 * (π / 2) : ℝ) : ℂ) * I) :
    HasMaslovIndex (fun p : Fin 1 → Equator => p) lowerFamily upperFamily
      (fun _ => coordPoint (((-1 * (π / 2) : ℝ) : ℂ) * I))
      (fun _ => coordPoint (((1 * (π / 2) : ℝ) : ℂ) * I)) u 1 := by
  have hext : ∀ t : ℝ, diskExtension u (Complex.exp (t * I)) = u (circlePt t) := by
    intro t
    have h : Complex.exp (t * I) ∈ closedBall (0 : ℂ) 1 := (circlePt t).2
    unfold diskExtension
    rw [dif_pos h]
    rfl
  have hdet : ∀ (t : ℝ) (τ : ℂ),
      (Matrix.of fun i k : Fin 1 => (ContinuousLinearMap.id ℂ (Fin 1 → ℂ))
        (mfderiv (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℂ)) 𝓘(ℂ, Fin 1 → ℂ)
          (fun p : Fin 1 → Equator => p) (u (circlePt t)) (Pi.single k τ)) i).det = τ :=
    fun t τ => by
      rw [Matrix.det_fin_one, Matrix.of_apply, FirstPower.mfderiv_pi_id]
      exact Pi.single_eq_same (M := fun _ : Fin 1 => ℂ) 0 τ
  set φ : ℝ → ℝ := fun t => (L (circlePt t)).im / 2 with hφ
  have hφc : Continuous φ :=
    (Complex.continuous_im.comp (L.continuous.comp continuous_circlePt)).div_const 2
  refine ⟨fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ), fun t => 2 * (φ t + π / 2),
    fun t => 2 * (φ t + π / 2 + Real.arctan (-Real.sin (2 * φ t))), π / 2 + -1 * (π / 4),
    π / 2 + 1 * (π / 4), isTrivialization_id _,
    ⟨(by fun_prop), fun t => u (circlePt t),
      fun t _ => velocity (equatorCircle 0 1) (Circle.exp (φ t)),
      fun t => velocity (equatorCircle 0 1) (Circle.exp (φ t)), fun t ht => ?_⟩,
    ⟨(by fun_prop), fun t => u (circlePt t),
      fun t _ => velocity upperCircle (Circle.exp (φ t)),
      fun t => velocity upperCircle (Circle.exp (φ t)), fun t ht => ?_⟩,
    isCornerAngle_pushed (Or.inr rfl), isCornerAngle_pushed (Or.inl rfl), ?_⟩
  · have he : ∀ k, u (circlePt t) k = equatorCircle 0 1 (Circle.exp (φ t)) := fun k => by
      rw [hu]
      exact coordPoint_eq_lower
        (hα _ (norm_circlePt t) (by rw [re_circlePt]; exact cos_nonneg_of_mem ht))
    refine ⟨(hext t).symm, fun k => ⟨⟨_, (he k).symm⟩, ?_⟩, (hdet t _).symm,
      (velocity_ne_zero _).1, ?_⟩
    · show IsTangentVector _ (u (circlePt t) k) _
      rw [he k]
      exact isTangentVector_lower _
    · beta_reduce
      rw [velocity_lower_exp]
      exact sq_polar (Real.exp_pos _).le _
  · have he : ∀ k, u (circlePt t) k = upperCircle (Circle.exp (φ t)) := fun k => by
      rw [hu]
      exact coordPoint_eq_upper
        (hβ _ (norm_circlePt t) (by rw [re_circlePt]; exact cos_nonpos_of_mem ht))
    refine ⟨(hext t).symm, fun k => ⟨⟨_, (he k).symm⟩, ?_⟩, (hdet t _).symm,
      (velocity_ne_zero _).2, ?_⟩
    · show IsTangentVector _ (u (circlePt t) k) _
      rw [he k]
      exact isTangentVector_upper _
    · beta_reduce
      rw [velocity_upper_exp]
      exact sq_polar (by positivity) _
  · have e1 : φ (π / 2) = π / 4 := by simp [hφ, h₁]; ring
    have e2 : φ (-(π / 2)) = -(π / 4) := by simp [hφ, h₀]; ring
    have e3 : φ (3 * π / 2) = -(π / 4) := by
      simp only [hφ]
      rw [show circlePt (3 * π / 2) = circlePt (-(π / 2)) from
        Subtype.ext (coe_circlePt_three_pi_div_two.trans coe_circlePt_neg_pi_div_two.symm), h₀]
      simp
      ring
    simp only [e1, e2, e3, show 2 * (π / 4) = π / 2 by ring,
      show 2 * -(π / 4) = -(π / 2) by ring, Real.sin_neg, Real.sin_pi_div_two, neg_neg,
      Real.arctan_neg, Real.arctan_one]
    push_cast
    ring

end FloerTheory.SuturedOddCount
