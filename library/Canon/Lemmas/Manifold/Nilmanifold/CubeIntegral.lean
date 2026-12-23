import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrals of derivatives over the unit cube

The iterated integral `Manifold.Nilmanifold.cubeIntegral F` of a function `F` on `ℝ³` over the unit
cube, and three functions of integral zero: the partial derivatives `∂F/∂y` and `∂F/∂z` of a
function of period one in that variable, and `∂F/∂x` for a function of period one in `z` with
`F (x + 1, y, z + y) = F (x, y, z)`.  These are the periods of a function on the quotient of `ℝ³` by
the integral Heisenberg group.
-/

open MeasureTheory intervalIntegral

noncomputable section

namespace Manifold.Nilmanifold

/-- Euclidean space of dimension three. -/
private abbrev V : Type := EuclideanSpace ℝ (Fin 3)

/-- The integral of a function on `ℝ³` over the unit cube, as an iterated integral. -/
def cubeIntegral (F : V → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, F !₂[x, y, z]

/-- A point of `ℝ³` depends continuously on its coordinates. -/
theorem continuous_point : Continuous fun q : ℝ × ℝ × ℝ => (!₂[q.1, q.2.1, q.2.2] : V) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

/-- The integral over the third variable of a continuous function of three variables is
continuous. -/
theorem continuous_integral_third {G : ℝ × ℝ × ℝ → ℝ} (hG : Continuous G) :
    Continuous fun q : ℝ × ℝ => ∫ z in (0 : ℝ)..1, G (q.1, q.2, z) :=
  continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (q : ℝ × ℝ) z => G (q.1, q.2, z)) (hG.comp (by fun_prop)) 0 1

/-- The integral over the second variable of a continuous function of two variables is
continuous. -/
theorem continuous_integral_second {G : ℝ × ℝ → ℝ} (hG : Continuous G) :
    Continuous fun x : ℝ => ∫ y in (0 : ℝ)..1, G (x, y) :=
  continuous_parametric_intervalIntegral_of_continuous' (f := fun x y => G (x, y)) hG 0 1

/-- The order of integration over the unit square can be exchanged. -/
theorem integral_swap {G : ℝ × ℝ → ℝ} (hG : Continuous G) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, G (x, y) =
      ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, G (x, y) := by
  refine intervalIntegral_intervalIntegral_swap (F := fun x y => G (x, y)) ?_
  refine (hG.continuousOn.integrableOn_compact ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)))).mono_set ?_
  rw [Set.uIoc_of_le zero_le_one]
  exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self

/-- The integral of a sum of continuous functions over the unit cube. -/
theorem cubeIntegral_add {F G : V → ℝ} (hF : Continuous F) (hG : Continuous G) :
    cubeIntegral (fun p => F p + G p) = cubeIntegral F + cubeIntegral G := by
  have hF' := hF.comp continuous_point
  have hG' := hG.comp continuous_point
  have hF₁ := continuous_integral_third hF'
  have hG₁ := continuous_integral_third hG'
  have hF₂ := continuous_integral_second hF₁
  have hG₂ := continuous_integral_second hG₁
  have h1 : ∀ x y : ℝ, ∫ z in (0 : ℝ)..1, (F !₂[x, y, z] + G !₂[x, y, z]) =
      (∫ z in (0 : ℝ)..1, F !₂[x, y, z]) + ∫ z in (0 : ℝ)..1, G !₂[x, y, z] := fun x y =>
    integral_add
      ((hF'.comp (by fun_prop : Continuous fun z : ℝ => (x, y, z))).intervalIntegrable 0 1)
      ((hG'.comp (by fun_prop : Continuous fun z : ℝ => (x, y, z))).intervalIntegrable 0 1)
  have h2 : ∀ x : ℝ, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, (F !₂[x, y, z] + G !₂[x, y, z]) =
      (∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, F !₂[x, y, z]) +
        ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, G !₂[x, y, z] := fun x => by
    simp only [h1]
    exact integral_add
      ((hF₁.comp (by fun_prop : Continuous fun y : ℝ => (x, y))).intervalIntegrable 0 1)
      ((hG₁.comp (by fun_prop : Continuous fun y : ℝ => (x, y))).intervalIntegrable 0 1)
  simp only [cubeIntegral, h2]
  exact integral_add (hF₂.intervalIntegrable 0 1) (hG₂.intervalIntegrable 0 1)

/-- The integral of a constant over the unit cube. -/
theorem cubeIntegral_const (c : ℝ) : cubeIntegral (fun _ => c) = c := by
  simp [cubeIntegral]

/-- The integral of a positive continuous function over the unit cube is positive. -/
theorem cubeIntegral_pos {F : V → ℝ} (hF : Continuous F) (h : ∀ p, 0 < F p) :
    0 < cubeIntegral F := by
  have hF' := hF.comp continuous_point
  have hF₁ := continuous_integral_third hF'
  have hF₂ := continuous_integral_second hF₁
  refine intervalIntegral_pos_of_pos (hF₂.intervalIntegrable 0 1) (fun x => ?_) zero_lt_one
  refine intervalIntegral_pos_of_pos
    ((hF₁.comp (by fun_prop : Continuous fun y : ℝ => (x, y))).intervalIntegrable 0 1)
    (fun y => ?_) zero_lt_one
  exact intervalIntegral_pos_of_pos
    ((hF'.comp (by fun_prop : Continuous fun z : ℝ => (x, y, z))).intervalIntegrable 0 1)
    (fun z => h _) zero_lt_one

/-- The derivative of a function on `ℝ³` along a line parallel to a coordinate axis. -/
theorem hasDerivAt_line {F : V → ℝ} (hF : ContDiff ℝ 1 F) (i : Fin 3) {c : ℝ → V}
    (hc : ∀ t, c t = c 0 + t • EuclideanSpace.single i 1) (t : ℝ) :
    HasDerivAt (fun t => F (c t)) (fderiv ℝ F (c t) (EuclideanSpace.single i 1)) t := by
  have h : HasDerivAt c (EuclideanSpace.single i (1 : ℝ)) t := by
    have h1 := ((hasDerivAt_id t).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add (c 0)
    rw [one_smul] at h1
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall hc)
  exact (hF.differentiable one_ne_zero (c t)).hasFDerivAt.comp_hasDerivAt t h

/-- The integral of the derivative of a function along a segment parallel to a coordinate axis. -/
theorem integral_line {F : V → ℝ} (hF : ContDiff ℝ 1 F) (i : Fin 3) {c : ℝ → V}
    (hc : ∀ t, c t = c 0 + t • EuclideanSpace.single i 1) :
    ∫ t in (0 : ℝ)..1, fderiv ℝ F (c t) (EuclideanSpace.single i 1) = F (c 1) - F (c 0) := by
  refine integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_line hF i hc t) ?_
  have hcont : Continuous c := by
    rw [funext hc]
    fun_prop
  exact Continuous.intervalIntegrable
    (((hF.continuous_fderiv one_ne_zero).comp hcont).clm_apply continuous_const) 0 1

/-- Let `F` be a function on `ℝ³` of period one in `z`.  Then the integral of `∂F/∂z` over the unit
cube is zero. -/
theorem cubeIntegral_single_two {F : V → ℝ} (hF : ContDiff ℝ 1 F)
    (hz : ∀ x y z, F !₂[x, y, z + 1] = F !₂[x, y, z]) :
    cubeIntegral (fun p => fderiv ℝ F p (EuclideanSpace.single 2 1)) = 0 := by
  have h : ∀ x y : ℝ,
      ∫ z in (0 : ℝ)..1, fderiv ℝ F !₂[x, y, z] (EuclideanSpace.single 2 1) = 0 := by
    intro x y
    refine (integral_line hF 2 (c := fun z => !₂[x, y, z]) fun t => ?_).trans ?_
    · ext i
      fin_cases i <;> simp
    · have := hz x y 0
      rw [zero_add] at this
      exact sub_eq_zero.2 this
  simp [cubeIntegral, h]

/-- Let `F` be a function on `ℝ³` of period one in `y`.  Then the integral of `∂F/∂y` over the unit
cube is zero. -/
theorem cubeIntegral_single_one {F : V → ℝ} (hF : ContDiff ℝ 1 F)
    (hy : ∀ x y z, F !₂[x, y + 1, z] = F !₂[x, y, z]) :
    cubeIntegral (fun p => fderiv ℝ F p (EuclideanSpace.single 1 1)) = 0 := by
  have hcont : Continuous fun p => fderiv ℝ F p (EuclideanSpace.single 1 1) :=
    (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h : ∀ x z : ℝ,
      ∫ y in (0 : ℝ)..1, fderiv ℝ F !₂[x, y, z] (EuclideanSpace.single 1 1) = 0 := by
    intro x z
    refine (integral_line hF 1 (c := fun y => !₂[x, y, z]) fun t => ?_).trans ?_
    · ext i
      fin_cases i <;> simp
    · have := hy x 0 z
      rw [zero_add] at this
      exact sub_eq_zero.2 this
  have h2 : ∀ x : ℝ, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1,
      fderiv ℝ F !₂[x, y, z] (EuclideanSpace.single 1 1) = 0 := by
    intro x
    rw [integral_swap (G := fun q => fderiv ℝ F !₂[x, q.1, q.2] (EuclideanSpace.single 1 1))
      (hcont.comp (continuous_point.comp
        (by fun_prop : Continuous fun q : ℝ × ℝ => (x, q.1, q.2))))]
    simp [h]
  simp [cubeIntegral, h2]

/-- Let `F` be a function on `ℝ³` of period one in `z` with `F (x + 1, y, z + y) = F (x, y, z)`.
Then the integral of `∂F/∂x` over the unit cube is zero. -/
theorem cubeIntegral_single_zero {F : V → ℝ} (hF : ContDiff ℝ 1 F)
    (hx : ∀ x y z, F !₂[x + 1, y, z + y] = F !₂[x, y, z])
    (hz : ∀ x y z, F !₂[x, y, z + 1] = F !₂[x, y, z]) :
    cubeIntegral (fun p => fderiv ℝ F p (EuclideanSpace.single 0 1)) = 0 := by
  have hcont : Continuous fun p => fderiv ℝ F p (EuclideanSpace.single 0 1) :=
    (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h : ∀ y z : ℝ, ∫ x in (0 : ℝ)..1, fderiv ℝ F !₂[x, y, z] (EuclideanSpace.single 0 1) =
      F !₂[0, y, z - y] - F !₂[0, y, z] := by
    intro y z
    refine (integral_line hF 0 (c := fun x => !₂[x, y, z]) fun t => ?_).trans ?_
    · ext i
      fin_cases i <;> simp
    · have := hx 0 y (z - y)
      rw [zero_add, sub_add_cancel] at this
      rw [← this]
  have h1 : ∀ y : ℝ, ∫ x in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1,
      fderiv ℝ F !₂[x, y, z] (EuclideanSpace.single 0 1) = 0 := by
    intro y
    rw [integral_swap (G := fun q => fderiv ℝ F !₂[q.1, y, q.2] (EuclideanSpace.single 0 1))
      (hcont.comp (continuous_point.comp
        (by fun_prop : Continuous fun q : ℝ × ℝ => (q.1, y, q.2))))]
    simp only [h]
    have hc : Continuous fun z : ℝ => F !₂[0, y, z] := hF.continuous.comp
      (continuous_point.comp (by fun_prop : Continuous fun z : ℝ => ((0 : ℝ), y, z)))
    have hc' : Continuous fun z : ℝ => F !₂[0, y, z - y] :=
      hc.comp (continuous_id.sub continuous_const)
    have hper : Function.Periodic (fun z : ℝ => F !₂[0, y, z]) 1 := fun z => hz 0 y z
    rw [integral_sub (hc'.intervalIntegrable 0 1) (hc.intervalIntegrable 0 1),
      integral_comp_sub_right (fun z : ℝ => F !₂[0, y, z]) y, sub_eq_zero]
    have := hper.intervalIntegral_add_eq (0 - y) 0
    rw [zero_add] at this
    rw [← this]
    congr 1
    ring
  refine (integral_swap (continuous_integral_third (hcont.comp continuous_point))).trans ?_
  simp [h1]

end Manifold.Nilmanifold
