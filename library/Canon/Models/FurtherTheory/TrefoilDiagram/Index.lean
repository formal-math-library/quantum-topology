/-
The Maslov index of the discs of the diagram of the trefoil.
-/
import Canon.Models.FurtherTheory.TrefoilDiagram.Diagram
import Canon.Models.FloerAnalysis.SineBigon
import Canon.Lemmas.FloerAnalysis.HAT.Conclusion

/-!
# The index of a disc between two crossings

The slopes of the waves turn by the arctangent, so the index is the difference of the heights of
the ends, the middle crossing having height one.

## Main results

* `FurtherTheory.TrefoilDiagram.isMaslovIndex_iff`: the index of every class.
-/

noncomputable section

namespace FurtherTheory.TrefoilDiagram

open Complex Metric Set Filter Topology HeegaardFloer HeegaardFloer.ModelDisk
open HeegaardFloer.PlaneModel FloerAnalysis
open scoped Manifold ContDiff Real

/-- The height of a crossing: one in the middle and zero outside. -/
def height : Fin 3 → ℤ := ![0, 1, 0]

/-- The slope of the lower wave over a point. -/
def lowerSlope (q : AngleTorus) : ℝ := 4 / 3 * (q.1 : ℂ).re

/-- The slope of the upper wave over a point. -/
def upperSlope (q : AngleTorus) : ℝ := 4 / 3 * (q.2 : ℂ).re

/-- The tangent of the lower wave. -/
def lowerTangent (q : AngleTorus) : ℂ := 1 + ((lowerSlope q : ℝ) : ℂ) * I

/-- The tangent of the upper wave. -/
def upperTangent (q : AngleTorus) : ℂ := ((upperSlope q : ℝ) : ℂ) + I

/-- The cosine of the angle `π + x` is `-cos x`. -/
theorem re_exp_pi_add (x : ℝ) : ((Circle.exp (π + x) : Circle) : ℂ).re = -Real.cos x := by
  rw [Circle.coe_exp, exp_ofReal_mul_I_re, add_comm, Real.cos_add_pi]

/-- The slope of a crossing. -/
theorem slope_crossing (i : Fin 3) :
    lowerSlope (crossing i) = -(4 / 3 * Real.cos (cornerCoord i)) ∧
      upperSlope (crossing i) = -(4 / 3 * Real.cos (cornerCoord i)) := by
  simp only [lowerSlope, upperSlope, crossing, pt, AngleTorus.mk, re_exp_pi_add, Real.cos_neg,
    mul_neg, and_self]

/-- The lower tangent is tangent to the lower wave. -/
theorem isTangentVector_lowerTangent {k : Fin 1} {q : AngleTorus}
    (h : q ∈ range (lowerCurve k)) : IsTangentVector (range (lowerCurve k)) q (lowerTangent q) := by
  obtain ⟨s, rfl⟩ := h
  obtain ⟨x, rfl⟩ := exists_exp_eq s
  have hv := CurveFamily.isTangentVector_range_real_mul (isCurveFamily_and_crosses.1.contMDiff k)
    (Circle.exp (π + x)) 1
  rw [velocity_lowerCurve, Complex.ofReal_one, one_mul] at hv
  simpa only [lowerTangent, lowerSlope, lowerCurve, AngleTorus.mk, re_exp_pi_add, mul_neg] using hv

/-- The upper tangent is tangent to the upper wave. -/
theorem isTangentVector_upperTangent {k : Fin 1} {q : AngleTorus}
    (h : q ∈ range (upperCurve k)) : IsTangentVector (range (upperCurve k)) q (upperTangent q) := by
  obtain ⟨s, rfl⟩ := h
  obtain ⟨x, rfl⟩ := exists_exp_eq s
  have hv := CurveFamily.isTangentVector_range_real_mul (isCurveFamily_and_crosses.2.1.contMDiff k)
    (Circle.exp (π + x)) 1
  rw [velocity_upperCurve, Complex.ofReal_one, one_mul] at hv
  simpa only [upperTangent, upperSlope, upperCurve, AngleTorus.mk, re_exp_pi_add, mul_neg] using hv

/-- The tangents do not vanish. -/
theorem tangent_ne_zero (q : AngleTorus) : lowerTangent q ≠ 0 ∧ upperTangent q ≠ 0 :=
  ⟨fun h => by simpa [lowerTangent] using congrArg Complex.re h,
    fun h => by simpa [upperTangent] using congrArg Complex.im h⟩

/-- `r + i` is `i (1 - r i)` in polar form. -/
theorem ofReal_add_I (r : ℝ) : (r : ℂ) + I =
    (‖(r : ℂ) + I‖ : ℂ) * Complex.exp (((π / 2 - Real.arctan r : ℝ) : ℂ) * I) := by
  have e : (r : ℂ) + I = I * (1 + ((-r : ℝ) : ℂ) * I) := by
    apply Complex.ext <;> simp
  have hn : ‖(r : ℂ) + I‖ = ‖(1 : ℂ) + ((-r : ℝ) : ℂ) * I‖ := by
    rw [e, norm_mul, Complex.norm_I, one_mul]
  rw [hn]
  refine e.trans ?_
  conv_lhs => rw [SineBigon.one_add_mul_I, Real.arctan_neg]
  rw [sub_eq_add_neg, Complex.ofReal_add, add_mul, Complex.exp_add,
    show Complex.exp (((π / 2 : ℝ) : ℂ) * I) = I by
      push_cast
      exact Complex.exp_pi_div_two_mul_I]
  ring

/-- The squares of the tangents measure twice their angles. -/
theorem tangent_sq (q : AngleTorus) :
    lowerTangent q ^ 2 = (‖lowerTangent q‖ ^ 2 : ℝ) *
        Complex.exp (((2 * Real.arctan (lowerSlope q) : ℝ) : ℂ) * I) ∧
      upperTangent q ^ 2 = (‖upperTangent q‖ ^ 2 : ℝ) *
        Complex.exp (((π - 2 * Real.arctan (upperSlope q) : ℝ) : ℂ) * I) := by
  constructor
  · simp only [lowerTangent]
    conv_lhs => rw [SineBigon.one_add_mul_I]
    rw [mul_pow, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  · simp only [upperTangent]
    conv_lhs => rw [ofReal_add_I]
    rw [mul_pow, ← Complex.exp_nat_mul]
    push_cast
    ring_nf

/-- The angle of a point of the circle given by a real angle in `(-π, π]`. -/
theorem arg_exp_ofReal {t : ℝ} (h : t ∈ Ioc (-π) π) :
    (Complex.exp ((t : ℂ) * I)).arg = t := by
  rw [← Circle.coe_exp]
  exact Circle.arg_exp h.1 h.2

/-- The angle from the lower to the upper wave at a crossing. -/
theorem lineAngle_crossing (i : Fin 3) :
    lineAngle (lowerTangent (crossing i)) (upperTangent (crossing i)) =
      π / 2 + 2 * Real.arctan (4 / 3 * Real.cos (cornerCoord i)) - π * height i := by
  obtain ⟨e1, e2⟩ := slope_crossing i
  set C := 4 / 3 * Real.cos (cornerCoord i) with hC
  set A := Real.arctan C with hA
  have hπ := Real.pi_pos
  have hv : lowerTangent (crossing i) =
      (‖lowerTangent (crossing i)‖ : ℂ) * Complex.exp (((-A : ℝ) : ℂ) * I) := by
    simp only [lowerTangent, e1]
    conv_lhs => rw [SineBigon.one_add_mul_I, Real.arctan_neg]
  have hw : upperTangent (crossing i) =
      (‖lowerTangent (crossing i)‖ : ℂ) * Complex.exp (((π / 2 + A : ℝ) : ℂ) * I) := by
    have hn : ‖lowerTangent (crossing i)‖ = ‖upperTangent (crossing i)‖ := by
      simp [lowerTangent, upperTangent, e1, e2, Complex.norm_def, Complex.normSq_apply]
      ring_nf
    rw [hn]
    simp only [upperTangent, e2]
    conv_lhs => rw [ofReal_add_I, Real.arctan_neg, sub_neg_eq_add]
  have hn0 : (‖lowerTangent (crossing i)‖ : ℂ) ≠ 0 := by simpa using (tangent_ne_zero _).1
  have hdiv : upperTangent (crossing i) / lowerTangent (crossing i) =
      Complex.exp (((π / 2 + 2 * A : ℝ) : ℂ) * I) := by
    rw [hw]
    conv_lhs => arg 2; rw [hv]
    rw [mul_div_mul_left _ _ hn0, ← Complex.exp_sub]
    push_cast
    ring_nf
  have hC0 : 0 ≤ C := mul_nonneg (by norm_num) (Real.cos_nonneg_of_mem_Icc
    ⟨(abs_lt.1 (abs_cornerCoord_lt i)).1.le, (abs_lt.1 (abs_cornerCoord_lt i)).2.le⟩)
  have hA0 : 0 ≤ A := Real.arctan_nonneg.2 hC0
  have hA1 := Real.arctan_lt_pi_div_two C
  rw [lineAngle, hdiv, Complex.exp_ofReal_mul_I_im]
  have hcases : (C < 1 ∧ height i = 0) ∨ (1 < C ∧ height i = 1) := by
    have hs := sigma_mem
    have hcos : Real.cos sigma < 1 / 2 := by
      rw [← Real.cos_pi_div_three]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith [hs.2]) hs.1
    fin_cases i <;> simp [hC, cornerCoord, height] <;> linarith
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hA2 : A < π / 4 := Real.arctan_one ▸ Real.arctan_strictMono h1
    rw [if_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)),
      arg_exp_ofReal ⟨by linarith, by linarith⟩, h2]
    simp
  · have hA2 : π / 4 < A := Real.arctan_one ▸ Real.arctan_strictMono h1
    have hneg : -Complex.exp (((π / 2 + 2 * A : ℝ) : ℂ) * I) =
        Complex.exp (((2 * A - π / 2 : ℝ) : ℂ) * I) := by
      rw [show π / 2 + 2 * A = 2 * A - π / 2 + π by ring, Complex.ofReal_add, add_mul,
        Complex.exp_add, Complex.exp_pi_mul_I]
      ring
    have hsin : Real.sin (π / 2 + 2 * A) < 0 := by
      rw [show π / 2 + 2 * A = 2 * A - π / 2 + π by ring, Real.sin_add_pi]
      linarith [Real.sin_pos_of_pos_of_lt_pi (show 0 < 2 * A - π / 2 by linarith) (by linarith)]
    rw [if_neg (not_lt.2 hsin.le), hneg, arg_exp_ofReal ⟨by linarith, by linarith⟩, h2]
    push_cast
    ring

/-- **A disc between two crossings has the index of its ends.** -/
theorem hasMaslovIndex_height {i j : Fin 3}
    {u : C(closedBall (0 : ℂ) 1, Fin 1 → AngleTorus)}
    (hu : IsWhitneyDisk (torus.model (fun p : Fin 1 → AngleTorus => p)
        fun k => range (lowerCurve k))
      (torus.model (fun p : Fin 1 → AngleTorus => p) fun k => range (upperCurve k))
      (fun _ => crossing i) (fun _ => crossing j) u) :
    HasMaslovIndex (fun p : Fin 1 → AngleTorus => p) (fun k => range (lowerCurve k))
      (fun k => range (upperCurve k)) (fun _ => crossing i) (fun _ => crossing j) u
      (height i - height j) := by
  have hα : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → 0 ≤ (z : ℂ).re → ∀ k,
      u z k ∈ range (lowerCurve k) := fun z h h' k => by
    obtain ⟨w, hw, he⟩ := hu.2.2.1 z h h'
    exact (show w = u z from he) ▸ hw k
  have hβ : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re ≤ 0 → ∀ k,
      u z k ∈ range (upperCurve k) := fun z h h' k => by
    obtain ⟨w, hw, he⟩ := hu.2.2.2 z h h'
    exact (show w = u z from he) ▸ hw k
  have hext : ∀ t : ℝ, diskExtension u (Complex.exp (t * I)) = u (circlePt t) := by
    intro t
    have h : Complex.exp (t * I) ∈ closedBall (0 : ℂ) 1 := (circlePt t).2
    unfold diskExtension
    rw [dif_pos h]
    rfl
  have hcorner : ∀ i : Fin 3, IsCornerAngle (fun p : Fin 1 → AngleTorus => p)
      (fun k => range (lowerCurve k)) (fun k => range (upperCurve k)) (fun _ => crossing i)
      (lineAngle (lowerTangent (crossing i)) (upperTangent (crossing i))) := fun i =>
    ⟨fun _ => crossing i, fun _ => lowerTangent (crossing i), fun _ => upperTangent (crossing i),
      rfl, fun k => ⟨crossing_mem_lower i k, isTangentVector_lowerTangent (crossing_mem_lower i k),
        (tangent_ne_zero _).1, MaslovUnique.isTangentVector_of_subset
          (Set.subset_iUnion (fun k => range (upperCurve k)) k)
          (isTangentVector_upperTangent (crossing_mem_upper i k)), (tangent_ne_zero _).2⟩,
      by simp⟩
  have hc : Continuous fun t : ℝ => u (circlePt t) 0 :=
    (continuous_apply 0).comp (u.continuous.comp continuous_circlePt)
  have hends : u (circlePt (π / 2)) = (fun _ => crossing j) ∧
      u (circlePt (3 * π / 2)) = fun _ => crossing i :=
    ⟨hu.2.1 _ coe_circlePt_pi_div_two, hu.1 _ coe_circlePt_three_pi_div_two⟩
  have hstart : u (circlePt (-(π / 2))) = fun _ => crossing i :=
    hu.1 _ coe_circlePt_neg_pi_div_two
  refine ⟨fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ),
    fun t => 2 * Real.arctan (lowerSlope (u (circlePt t) 0)),
    fun t => π - 2 * Real.arctan (upperSlope (u (circlePt t) 0)), _, _,
    (TorusModel.isTrivialization_iff _ _).2 fun _ _ =>
      ⟨⟨ContinuousLinearMap.id ℂ _, ContinuousLinearMap.comp_id _⟩, continuousWithinAt_const⟩,
    ⟨(continuous_const.mul (Real.continuous_arctan.comp (continuous_const.mul
        (Complex.continuous_re.comp (continuous_subtype_val.comp
          (AngleTorus.continuous_fst.comp hc)))))).continuousOn,
      fun t => u (circlePt t), fun t k => lowerTangent (u (circlePt t) k),
      fun t => lowerTangent (u (circlePt t) 0), fun t ht => ?_⟩,
    ⟨(continuous_const.sub (continuous_const.mul (Real.continuous_arctan.comp (continuous_const.mul
        (Complex.continuous_re.comp (continuous_subtype_val.comp
          (AngleTorus.continuous_snd.comp hc))))))).continuousOn,
      fun t => u (circlePt t), fun t k => upperTangent (u (circlePt t) k),
      fun t => upperTangent (u (circlePt t) 0), fun t ht => ?_⟩,
    hcorner i, hcorner j, ?_⟩
  · refine ⟨(hext t).symm, fun k => ?_, ?_, (tangent_ne_zero _).1, (tangent_sq _).1⟩
    · have := hα (circlePt t) (norm_circlePt t)
        (by rw [re_circlePt]; exact cos_nonneg_of_mem ht) k
      exact ⟨this, isTangentVector_lowerTangent this⟩
    · exact ((TorusModel.det_eq (fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ))
        (Complex.exp (t * I)) (u (circlePt t)) (fun k => lowerTangent (u (circlePt t) k))).trans
          (by simp [scalar])).symm
  · refine ⟨(hext t).symm, fun k => ?_, ?_, (tangent_ne_zero _).2, (tangent_sq _).2⟩
    · have := hβ (circlePt t) (norm_circlePt t)
        (by rw [re_circlePt]; exact cos_nonpos_of_mem ht) k
      exact ⟨this, isTangentVector_upperTangent this⟩
    · exact ((TorusModel.det_eq (fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ))
        (Complex.exp (t * I)) (u (circlePt t)) (fun k => upperTangent (u (circlePt t) k))).trans
          (by simp [scalar])).symm
  · simp only [hends.1, hends.2, hstart, lineAngle_crossing, (slope_crossing i).1,
      (slope_crossing i).2, (slope_crossing j).1, (slope_crossing j).2, Real.arctan_neg]
    push_cast
    ring

/-- **Every class has the index of its ends, and no other.** -/
theorem isMaslovIndex_iff {i j : Fin 3}
    (φ : WhitneyClass (torus (range ∘ lowerCurve)) (torus (range ∘ upperCurve))
      (gen i).1 (gen j).1) (μ : ℤ) :
    IsMaslovIndex (range ∘ lowerCurve) (range ∘ upperCurve) φ μ ↔ μ = height i - height j := by
  suffices h0 : IsMaslovIndex (range ∘ lowerCurve) (range ∘ upperCurve) φ (height i - height j) from
    ⟨fun h => FloerAnalysis.isMaslovIndex_unique (D := diagram) (x := gen i) (y := gen j) h h0,
      fun h => h ▸ h0⟩
  set Φ : (Fin 1 → AngleTorus) ≃ₘ^1⟮𝓘(ℂ, Fin 1 → ℂ), 𝓘(ℂ, Fin 1 → ℂ)⟯
      SymmetricProductSpace AngleTorus 1 :=
    ⟨TorusModel.symmDiffeomorph.toEquiv, TorusModel.symmDiffeomorph.contMDiff.of_le le_top,
      TorusModel.symmDiffeomorph.symm.contMDiff.of_le le_top⟩
  obtain ⟨ψ, rfl⟩ := (MaslovTransport.classEquiv (q := fun p : Fin 1 → AngleTorus => p)
    (q' := SymmetricProductSpace.mk) Φ.toHomeomorph (fun _ => rfl)
    (range ∘ lowerCurve) (range ∘ upperCurve) (fun _ => crossing i)
    (fun _ => crossing j)).surjective φ
  refine (MaslovTransport.hasClassMaslovIndex_classEquiv_iff Φ (fun _ => rfl) _ _ ψ _).2 ?_
  induction ψ using Quot.ind with
  | _ uh => exact ⟨uh.1, uh.2, rfl, hasMaslovIndex_height uh.2⟩

end FurtherTheory.TrefoilDiagram
