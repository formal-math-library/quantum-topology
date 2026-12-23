/-
One bulk point of configurations integrated out over a manifold with boundary.
-/
import Canon.FieldTheory.BVBFV.ConfigurationIntegral
import Canon.FieldTheory.BVBFV.PolarisedManifold
import Canon.FieldTheory.BVBFV.RegularFunctional
import Canon.Lemmas.FieldTheory.BVBFV.Faces.WedgeList
import Canon.Lemmas.Manifold.Integral.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Integrating bulk points out

A form on configurations of one bulk point more, its last arguments filled with vectors of the
last bulk point, is a density in this point with values in forms at the other points.  Its integral
over the manifold is a form on configurations of the other points; iterated, it gives a form on
configurations of boundary points alone.

## Main definitions

* `QuantisationTheory.BVBFV.pointDensity`: the density in the last bulk point.
* `QuantisationTheory.BVBFV.pointFibre`: its integral.
* `QuantisationTheory.BVBFV.bulkFibre`: all bulk points integrated out, the last one first.

## Main results

* `QuantisationTheory.BVBFV.frameSign_smul_pointContraction`: the density in another frame.

This file contains lemmas and auxiliary definitions only.
-/

open Module MeasureTheory
open BVBFV (ConfigurationVector PowerVector PolarisedManifold frameContraction)
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n K m q : ℕ} {Q : PolarisedManifold n}

variable (n K m) in
/-- Velocities of the last bulk point as velocities of all points. -/
def newPointVelocity : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ConfigurationVector n (K + 1) m :=
  (ContinuousLinearMap.single ℝ (fun _ : Fin (K + 1) => EuclideanSpace ℝ (Fin (n + 1)))
    (Fin.last K)).prod 0

variable (n K m) in
/-- Velocities of the other points as velocities of all points. -/
def oldPointsVelocity : ConfigurationVector n K m →L[ℝ] ConfigurationVector n (K + 1) m :=
  (ContinuousLinearMap.pi (Fin.lastCases 0 fun v : Fin K =>
    (ContinuousLinearMap.proj v).comp (ContinuousLinearMap.fst ℝ _ _))).prod
      (ContinuousLinearMap.snd ℝ _ _)

/-- The form `γ` with the last bulk point at `p` and the vectors `f` at it in the last
arguments. -/
def pointContraction
    (γ : (Fin (K + 1) → Q.M) → (Fin m → Q.N) →
      ConfigurationVector n (K + 1) m [⋀^Fin (q + (n + 1))]→L[ℝ] ℝ)
    (x : Fin K → Q.M) (y : Fin m → Q.N) (p : Q.M)
    (f : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) :
    ConfigurationVector n K m [⋀^Fin q]→L[ℝ] ℝ :=
  (frameContraction (newPointVelocity n K m ∘ f)
    (γ (Fin.snoc x p) y)).compContinuousLinearMap (oldPointsVelocity n K m)

/-- The standard frame, numbered for orientations. -/
def standardFrame (n : ℕ) :
    Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))) ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
  (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.reindex
    (finCongr finrank_euclideanSpace_fin.symm)

@[simp] theorem standardFrame_apply (a : Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))) :
    standardFrame n a = EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1 := by
  simp [standardFrame]

/-- The density of `γ` in the last bulk point, for the orientation. -/
def pointDensity
    (γ : (Fin (K + 1) → Q.M) → (Fin m → Q.N) →
      ConfigurationVector n (K + 1) m [⋀^Fin (q + (n + 1))]→L[ℝ] ℝ)
    (x : Fin K → Q.M) (y : Fin m → Q.N) (p : Q.M) : ConfigurationVector n K m [⋀^Fin q]→L[ℝ] ℝ :=
  Manifold.frameSign (Q.orientation.toFun p) (fun a => standardFrame n a) •
    pointContraction γ x y p fun l => EuclideanSpace.single l 1

/-- **The last bulk point integrated out.** -/
def pointFibre
    (γ : (Fin (K + 1) → Q.M) → (Fin m → Q.N) →
      ConfigurationVector n (K + 1) m [⋀^Fin (q + (n + 1))]→L[ℝ] ℝ)
    (x : Fin K → Q.M) (y : Fin m → Q.N) : ConfigurationVector n K m [⋀^Fin q]→L[ℝ] ℝ :=
  ∑ᶠ c, Manifold.chartIntegral (𝓡∂ (n + 1)) volume (pointDensity γ x y) c
    ((Manifold.chartPartition (𝓡∂ (n + 1)) Q.M).1 c)

variable (n) in
/-- The degree of a form on configurations of `K` bulk points with a form of degree `D` as its
integral over them. -/
def bulkDegree (D : ℕ) : ℕ → ℕ
  | 0 => D
  | K + 1 => bulkDegree D K + (n + 1)

theorem bulkDegree_eq (D K : ℕ) : bulkDegree n D K = D + K * (n + 1) := by
  induction K with
  | zero => simp [bulkDegree]
  | succ K ih => rw [bulkDegree, ih, Nat.succ_mul, Nat.add_assoc]

/-- **All bulk points integrated out**, the last one first. -/
def bulkFibre {D : ℕ} : ∀ K,
    ((Fin K → Q.M) → (Fin m → Q.N) → ConfigurationVector n K m [⋀^Fin (bulkDegree n D K)]→L[ℝ] ℝ) →
      (Fin m → Q.N) → PowerVector n m [⋀^Fin D]→L[ℝ] ℝ
  | 0, γ, y => (γ Fin.elim0 y).compContinuousLinearMap (ContinuousLinearMap.inr ℝ _ _)
  | K + 1, γ, y => bulkFibre K (pointFibre γ) y

/-- The density in the frame which a linear map makes of the standard one. -/
theorem frameSign_smul_pointContraction
    (γ : (Fin (K + 1) → Q.M) → (Fin m → Q.N) →
      ConfigurationVector n (K + 1) m [⋀^Fin (q + (n + 1))]→L[ℝ] ℝ)
    (x : Fin K → Q.M) (y : Fin m → Q.N) (p : Q.M)
    (T : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (hT : LinearMap.det T ≠ 0) :
    Manifold.frameSign (Q.orientation.toFun p) (fun a => T (standardFrame n a)) •
        pointContraction γ x y p (fun l => T (EuclideanSpace.single l 1)) =
      |LinearMap.det T| • pointDensity γ x y p := by
  have hsign : Manifold.frameSign (Q.orientation.toFun p) (fun a => T (standardFrame n a)) =
      SignType.sign (LinearMap.det T) *
        Manifold.frameSign (Q.orientation.toFun p) (fun a => standardFrame n a) :=
    haveI : FiniteDimensional ℝ (TangentSpace (𝓡∂ (n + 1)) p) :=
      (standardFrame n).finiteDimensional_of_finite
    Manifold.frameSign_comp_basis (V := TangentSpace (𝓡∂ (n + 1)) p)
      (Q.orientation.toFun p) (standardFrame n) T hT
  refine ContinuousAlternatingMap.ext fun w => ?_
  have h := _root_.BVBFV.apply_append_eq_det_mul (γ (Fin.snoc x p) y) (oldPointsVelocity n K m ∘ w)
    (newPointVelocity n K m).toLinearMap (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis T
  simp only [pointDensity, pointContraction, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    _root_.BVBFV.frameContraction_apply, smul_eq_mul, Function.comp_def] at h ⊢
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    ContinuousLinearMap.coe_coe] at h
  rw [hsign, h, ← sign_mul_self (LinearMap.det T)]
  ring

end QuantisationTheory.BVBFV

end
