/-
The integral of the density over screens.
-/
import Canon.Lemmas.Manifold3.KKT.Anomaly.Symmetry
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# The coefficient of a graph in the framing anomaly

The density of a graph on screens is a quadratic function of the curvature.  Half turns about the
axes and the cyclic exchange of the axes preserve screens and their measure, so the integral over
screens is one number times the sum of the squares of the components of the curvature.

## Main definitions

* `Manifold3.KKT.screenWindow`: one screen for each configuration up to translation and scale.
* `Manifold3.KKT.anomalyCoefficient`: the number.

## Main results

* `Manifold3.KKT.setIntegral_screenValue`: the integral.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory

noncomputable section

namespace Manifold3.KKT

variable {V : Type*} [Fintype V] [DecidableEq V] {P : Type*} [AddCommGroup P] [Module ℝ P]
  {p : V × Fin 3 → V × Fin 3} {T : Finset (V × Fin 3)}

/-- The screen of given positions of the vertices other than the anchor, which is at the origin. -/
def screenOf (a : V) (x : {v // v ≠ a} → R3) (v : V) : R3 :=
  if h : v = a then 0 else x ⟨v, h⟩

omit [Fintype V] in
@[simp]
theorem screenOf_anchor (a : V) (x : {v // v ≠ a} → R3) : screenOf a x a = 0 := by
  simp [screenOf]

/-- The gauge of a screen: half the logarithm of the sum of the squared lengths. -/
def screenGauge (u : V → R3) : ℝ :=
  Real.log (∑ v, ‖u v‖ ^ 2) / 2

/-- The screens with distinct points and gauge in the unit interval. -/
def screenWindow (a : V) : Set ({v // v ≠ a} → R3) :=
  {x | Function.Injective (screenOf a x) ∧ screenGauge (screenOf a x) ∈ Set.Ioo 0 1}

/-- A screen of the window is not zero. -/
theorem screenOf_ne_zero {a : V} {x : {v // v ≠ a} → R3} (hx : x ∈ screenWindow a) :
    screenOf a x ≠ 0 := by
  intro h
  have h1 := hx.2.1
  simp [screenGauge, h] at h1

/-- The window is measurable. -/
theorem measurableSet_screenWindow (a : V) : MeasurableSet (screenWindow a) := by
  have hcont : Continuous (screenOf a) := continuous_pi fun v => by
    by_cases h : v = a <;> simp only [screenOf, h, dite_true, dite_false] <;> fun_prop
  refine MeasurableSet.inter ?_ ?_
  · have : {x : {v // v ≠ a} → R3 | Function.Injective (screenOf a x)} =
        ⋂ v, ⋂ w, {x | screenOf a x v = screenOf a x w → v = w} := by
      ext x
      simp [Function.Injective]
    show MeasurableSet {x : {v // v ≠ a} → R3 | Function.Injective (screenOf a x)}
    rw [this]
    refine MeasurableSet.iInter fun v => MeasurableSet.iInter fun w => ?_
    by_cases h : v = w
    · simp [h]
    · simp only [h, imp_false]
      exact (isClosed_eq ((continuous_apply v).comp hcont)
        ((continuous_apply w).comp hcont)).isOpen_compl.measurableSet
  · have hsum : Continuous fun x => ∑ v, ‖screenOf a x v‖ ^ 2 := by fun_prop
    exact ((Real.measurable_log.comp hsum.measurable).div_const 2) measurableSet_Ioo

/-- An isometry applied to every position. -/
def turnScreens (a : V) (R : R3 ≃ₗᵢ[ℝ] R3) :
    ({v // v ≠ a} → R3) ≃ᵐ ({v // v ≠ a} → R3) :=
  MeasurableEquiv.piCongrRight fun _ => R.toMeasurableEquiv

omit [Fintype V] [DecidableEq V] in
@[simp]
theorem turnScreens_apply (a : V) (R : R3 ≃ₗᵢ[ℝ] R3) (x : {v // v ≠ a} → R3) (v : {v // v ≠ a}) :
    turnScreens a R x v = R (x v) := rfl

omit [Fintype V] in
theorem screenOf_turnScreens (a : V) (R : R3 ≃ₗᵢ[ℝ] R3) (x : {v // v ≠ a} → R3) :
    screenOf a (turnScreens a R x) = fun v => R (screenOf a x v) := by
  funext v
  by_cases h : v = a <;> simp [screenOf, h]

/-- Isometries preserve the measure on screens. -/
theorem measurePreserving_turnScreens (a : V) (R : R3 ≃ₗᵢ[ℝ] R3) :
    MeasurePreserving (turnScreens a R) :=
  volume_preserving_pi fun _ => R.measurePreserving

/-- Isometries preserve the window. -/
theorem turnScreens_preimage_screenWindow (a : V) (R : R3 ≃ₗᵢ[ℝ] R3) :
    turnScreens a R ⁻¹' screenWindow a = screenWindow a := by
  ext x
  simp only [Set.mem_preimage, screenWindow, Set.mem_ofPred_eq, screenOf_turnScreens, screenGauge,
    LinearIsometryEquiv.norm_map]
  exact and_congr_left fun _ => ⟨fun h v w e => h (congrArg R e),
    fun h v w e => h (R.injective e)⟩

variable (a : V) (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)

/-- The integral over the window of the coefficient of a test curvature. -/
def coefficientIntegral (k : ℝ) (i j : Fin 3) : ℝ :=
  ∫ x in screenWindow a, curvatureCoefficient a hp hT k (screenOf a x) i j

/-- The coefficient of the graph: half the integral of the density on the first test curvature. -/
def anomalyCoefficient (k : ℝ) : ℝ :=
  coefficientIntegral a hp hT k 0 0 / 2

variable {a}

include hp hT

/-- The integrals of the coefficients follow a signed permutation of the axes. -/
theorem coefficientIntegral_signedPerm (k : ℝ) {π : Equiv.Perm (Fin 3)} {ε : Fin 3 → ℤˣ}
    (hdet : ∀ y X Z : R3, Jacobi.Convergence.tripleDet (signedPerm π ε y) (signedPerm π ε X)
      (signedPerm π ε Z) = Jacobi.Convergence.tripleDet y X Z)
    (hsign : Equiv.Perm.sign π * ∏ i, ε i = 1) (i j : Fin 3) :
    coefficientIntegral a hp hT k (π i) (π j) =
      ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ) * coefficientIntegral a hp hT k i j := by
  have hwin := turnScreens_preimage_screenWindow a (signedPerm π ε)
  have hS := measurableSet_screenWindow a
  unfold coefficientIntegral
  calc ∫ x in screenWindow a, curvatureCoefficient a hp hT k (screenOf a x) (π i) (π j)
      = ∫ x in screenWindow a, ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ) *
          curvatureCoefficient a hp hT k (screenOf a (turnScreens a (signedPerm π ε) x)) i j :=
        setIntegral_congr_fun hS fun x hx => by
          rw [screenOf_turnScreens]
          exact curvatureCoefficient_signedPerm hp hT k hdet hsign (screenOf_anchor a x)
            (screenOf_ne_zero hx) i j
    _ = _ := by
        rw [integral_const_mul]
        refine congrArg (fun r : ℝ => ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ) * r) ?_
        conv_lhs => rw [← hwin]
        exact (measurePreserving_turnScreens a (signedPerm π ε)).setIntegral_preimage_emb
          (turnScreens a (signedPerm π ε)).measurableEmbedding
          (fun y => curvatureCoefficient a hp hT k (screenOf a y) i j) _

/-- The integrals of the coefficients are a multiple of the identity matrix. -/
theorem coefficientIntegral_eq (k : ℝ) (i j : Fin 3) :
    coefficientIntegral a hp hT k i j =
      if i = j then 2 * anomalyCoefficient a hp hT k else 0 := by
  have hhalf : ∀ ε : Fin 3 → ℤˣ, ε 0 * ε 1 * ε 2 = 1 → ∀ i j : Fin 3,
      coefficientIntegral a hp hT k i j =
        ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ) * coefficientIntegral a hp hT k i j := fun ε hε i j => by
    simpa using coefficientIntegral_signedPerm (a := a) hp hT k (π := 1) (ε := ε)
      (tripleDet_halfTurn hε) (by simp [Fin.prod_univ_three, hε]) i j
  have hcyc : ∀ i : Fin 3, coefficientIntegral a hp hT k (finRotate 3 i) (finRotate 3 i) =
      coefficientIntegral a hp hT k i i := fun i => by
    simpa using coefficientIntegral_signedPerm (a := a) hp hT k (π := finRotate 3) (ε := 1)
      tripleDet_cycle (by simp) i i
  have hneg : ∀ x : ℝ, x = -x → x = 0 := fun x h => by linarith
  have h0 : coefficientIntegral a hp hT k 0 0 = 2 * anomalyCoefficient a hp hT k := by
    rw [anomalyCoefficient]; ring
  have h11 := hcyc 0
  have h22 := hcyc 1
  rw [show finRotate 3 (0 : Fin 3) = 1 by decide] at h11
  rw [show finRotate 3 (1 : Fin 3) = 2 by decide] at h22
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    fin_cases i
    · exact h0
    · exact h11.trans h0
    · exact h22.trans (h11.trans h0)
  · rw [if_neg hij]
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | (refine hneg _ ((hhalf ![-1, 1, -1] (by decide) _ _).trans ?_); simp; done)
      | (refine hneg _ ((hhalf ![-1, -1, 1] (by decide) _ _).trans ?_); simp)

/-- The integral over the screens of the density is the coefficient of the graph times the sum
over the components of the curvature of their squares on the four directions. -/
theorem setIntegral_screenValue (k : ℝ) (F : Fin 3 → P →ₗ[ℝ] P →ₗ[ℝ] ℝ) (Y : Fin 4 → P)
    (hint : ∀ i j, IntegrableOn (fun x => curvatureCoefficient a hp hT k (screenOf a x) i j)
      (screenWindow a)) :
    ∫ x in screenWindow a,
        screenValue a hp hT (flatEdgeForm k p (screenOf a x) F) (gaugeSlope (screenOf a x)) Y =
      anomalyCoefficient a hp hT k * ∑ i, fourValue (F i) (F i) Y := by
  rw [setIntegral_congr_fun (measurableSet_screenWindow a) (g := fun x => (1 / 2) * ∑ i, ∑ j,
      curvatureCoefficient a hp hT k (screenOf a x) i j * fourValue (F i) (F j) Y) fun x hx =>
    screenValue_flatEdgeForm hp hT k (screenOf_anchor a x) (screenOf_ne_zero hx) _ F Y,
    integral_const_mul, integral_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => (hint i j).mul_const _]
  simp_rw [integral_finsetSum _ fun j _ => (hint _ j).mul_const _, integral_mul_const]
  have h : ∀ i j, ∫ x in screenWindow a, curvatureCoefficient a hp hT k (screenOf a x) i j =
      coefficientIntegral a hp hT k i j := fun i j => rfl
  simp only [h, coefficientIntegral_eq hp hT, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, ← Finset.mul_sum]
  ring

end Manifold3.KKT

end
