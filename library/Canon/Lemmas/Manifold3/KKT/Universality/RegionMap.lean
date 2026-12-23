/-
The Jacobian of a partial diffeomorphism in the charts of configurations.
-/
import Canon.Lemmas.Gauge.KirkKlassen.FrameSign
import Canon.Lemmas.Jacobi.ConfigurationPartition
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.Integral.Parametrization
import Canon.Lemmas.Manifold3.KKT.Universality.RegionForm
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The Jacobian of a partial diffeomorphism in the charts of configurations

Orientation-preserving partial diffeomorphisms of the factors which carry one form of top degree
to another carry the coefficient of the one in a product of charts, times the absolute value of
the Jacobian, to that of the other.

## Main results

* `Jacobi.Diagram.hasFDerivAt_transfer`;
* `Jacobi.Diagram.transfer_integrand`.

This file contains lemmas and auxiliary definitions only.
-/

open Module Set
open Jacobi.ConfigurationPartition (slotBasis slotBasis_apply)
open scoped Manifold ContDiff

noncomputable section

namespace Jacobi.Diagram

private abbrev 𝔼 : Type := EuclideanSpace ℝ (Fin 3)

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace 𝔼 M] [IsManifold (𝓡 3) ∞ M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace 𝔼 M'] [IsManifold (𝓡 3) ∞ M']

/-- The derivative of a map from the chart at `c` to the chart at `c'` at the point `x`. -/
def transferDeriv (f : M → M') (c : M) (c' : M') (x : M) : 𝔼 →L[ℝ] 𝔼 :=
  (tangentCoordChange (𝓡 3) (f x) c' (f x)).comp
    ((show 𝔼 →L[ℝ] 𝔼 from mfderiv (𝓡 3) (𝓡 3) f x).comp (tangentCoordChange (𝓡 3) c x x))

theorem tangentCoordChange_transferDeriv (f : M → M') {c : M} {c' : M'} {x : M}
    (hx' : f x ∈ (extChartAt (𝓡 3) c').source) (v : 𝔼) :
    tangentCoordChange (𝓡 3) c' (f x) (f x) (transferDeriv f c c' x v) =
      mfderiv (𝓡 3) (𝓡 3) f x (tangentCoordChange (𝓡 3) c x x v) := by
  refine (tangentCoordChange_comp (I := 𝓡 3)
    ⟨⟨mem_extChartAt_source (I := 𝓡 3) (f x), hx'⟩, mem_extChartAt_source (I := 𝓡 3) (f x)⟩).trans
      ?_
  exact tangentCoordChange_self (I := 𝓡 3) (mem_extChartAt_source (I := 𝓡 3) (f x))

/-- The derivative of a partial diffeomorphism read in two charts. -/
theorem hasFDerivAt_transfer (Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) M M' ∞) {c : M} {c' : M'}
    {z : 𝔼} (hz : z ∈ (extChartAt (𝓡 3) c).target)
    (hx : (extChartAt (𝓡 3) c).symm z ∈ Φ.source)
    (hx' : Φ ((extChartAt (𝓡 3) c).symm z) ∈ (extChartAt (𝓡 3) c').source) :
    HasFDerivAt (extChartAt (𝓡 3) c' ∘ (Φ ∘ (extChartAt (𝓡 3) c).symm))
      (transferDeriv Φ c c' ((extChartAt (𝓡 3) c).symm z)) z := by
  have hd : MDifferentiableAt 𝓘(ℝ, 𝔼) (𝓡 3) (extChartAt (𝓡 3) c).symm z := by
    have h := mdifferentiableWithinAt_extChartAt_symm (I := 𝓡 3) hz
    rwa [ModelWithCorners.range_eq_univ, mdifferentiableWithinAt_univ] at h
  have hf := Φ.mdifferentiableAt (by simp) hx
  refine (Manifold.hasFDerivAt_extChartAt_comp (𝓡 3) (hf.comp z hd) hx').congr_fderiv ?_
  unfold transferDeriv
  congr 1
  refine (mfderiv_comp z hf hd).trans ?_
  congr 1
  set x := (extChartAt (𝓡 3) c).symm z
  have hxc : x ∈ (chartAt 𝔼 c).source := by
    rw [← extChartAt_source (𝓡 3)]
    exact (extChartAt (𝓡 3) c).map_target hz
  rw [← Manifold.mfderivWithin_extChartAt_symm_eq_tangentCoordChange hxc,
    ModelWithCorners.range_eq_univ, mfderivWithin_univ, (extChartAt (𝓡 3) c).right_inv hz]

/-- The sign of a frame of a chart followed by a linear map of the coordinates. -/
theorem frameSign_tangentCoordChange_comp (o : Manifold.Orientation (𝓡 3) M) {c x : M}
    (hx : x ∈ (extChartAt (𝓡 3) c).source) (T : 𝔼 →ₗ[ℝ] 𝔼) (hT : LinearMap.det T ≠ 0) :
    Manifold.frameSign (o.toFun x)
        (fun i => (tangentCoordChange (𝓡 3) c x x (T (slotBasis i)) : TangentSpace (𝓡 3) x)) =
      SignType.sign (LinearMap.det T) *
        Manifold.frameSign (o.toFun x)
          (fun i => (tangentCoordChange (𝓡 3) c x x (slotBasis i) : TangentSpace (𝓡 3) x)) := by
  set C : 𝔼 →ₗ[ℝ] 𝔼 := (tangentCoordChange (𝓡 3) c x x).toLinearMap
  have hC : LinearMap.det C ≠ 0 := Manifold.det_tangentCoordChange_ne_zero (𝓡 3) hx
  have hCT : LinearMap.det (C ∘ₗ T) ≠ 0 := by
    rw [LinearMap.det_comp]; exact mul_ne_zero hC hT
  have : FiniteDimensional ℝ (TangentSpace (𝓡 3) x) :=
    inferInstanceAs (FiniteDimensional ℝ 𝔼)
  let e : Basis (Fin (finrank ℝ 𝔼)) ℝ (TangentSpace (𝓡 3) x) := slotBasis
  have h1 := Manifold.frameSign_comp_basis (V := TangentSpace (𝓡 3) x) (o.toFun x) e (C ∘ₗ T) hCT
  have h2 := Manifold.frameSign_comp_basis (V := TangentSpace (𝓡 3) x) (o.toFun x) e C hC
  refine h1.trans (Eq.trans ?_ (congrArg _ h2.symm))
  rw [← mul_assoc]
  refine congrArg (· * Manifold.frameSign (o.toFun x) ⇑e) ?_
  refine (congrArg (fun d => (SignType.sign d : ℝ)) (LinearMap.det_comp C T)).trans ?_
  rw [sign_mul, SignType.coe_mul]
  exact mul_comm _ _

/-- Partial diffeomorphisms of the factors which preserve orientation and carry one form of top
degree to another carry the signed coefficient of the one, times the absolute value of the
Jacobian, to that of the other. -/
theorem transfer_integrand {o : Manifold.Orientation (𝓡 3) M}
    {o' : Manifold.Orientation (𝓡 3) M'} {f : Fin m → M → M'}
    {F : (Fin m → M) → (Fin m × Fin 3 → 𝔼) → ℝ} {F' : (Fin m → M') → (Fin m × Fin 3 → 𝔼) → ℝ}
    (hF' : IsLinearTopForm F') {c : Fin m → M} {c' : Fin m → M'} {x : Fin m → M}
    (hx : ∀ v, x v ∈ (extChartAt (𝓡 3) (c v)).source)
    (hx' : ∀ v, f v (x v) ∈ (extChartAt (𝓡 3) (c' v)).source)
    (ho : ∀ v, o.PreservesAt o' (f v) (x v))
    (hFF : ∀ u : Fin m × Fin 3 → 𝔼, F' (fun v => f v (x v))
      (fun a => mfderiv (𝓡 3) (𝓡 3) (f a.1) (x a.1) (u a)) = F x u) :
    |∏ v, (transferDeriv (f v) (c v) (c' v) (x v)).det| *
        (configurationSign o' c' (fun v => f v (x v)) *
          F' (fun v => f v (x v)) (configurationChartFrame c' fun v => f v (x v))) =
      configurationSign o c x * F x (configurationChartFrame c x) := by
  set x' : Fin m → M' := fun v => f v (x v)
  let L : Fin m → 𝔼 →ₗ[ℝ] 𝔼 := fun v => (transferDeriv (f v) (c v) (c' v) (x v)).toLinearMap
  let C : Fin m → 𝔼 →ₗ[ℝ] 𝔼 := fun v =>
    (tangentCoordChange (𝓡 3) (c' v) (x' v) (x' v)).toLinearMap
  have hCL : ∀ v w, C v (L v w) =
      mfderiv (𝓡 3) (𝓡 3) (f v) (x v) (tangentCoordChange (𝓡 3) (c v) (x v) (x v) w) :=
    fun v w => tangentCoordChange_transferDeriv (f v) (hx' v) w
  have hL : ∀ v, LinearMap.det (L v) ≠ 0 := fun v => by
    obtain ⟨A, hA, -⟩ := ho v
    have hLi : Function.Injective (L v) := by
      intro a b hab
      have h := congrArg (C v) hab
      rw [hCL, hCL] at h
      have h2 : tangentCoordChange (𝓡 3) (c v) (x v) (x v) a =
          tangentCoordChange (𝓡 3) (c v) (x v) (x v) b :=
        A.injective ((hA _).trans (h.trans (hA _).symm))
      have h3 := congrArg (tangentCoordChange (𝓡 3) (x v) (c v) (x v)) h2
      rwa [tangentCoordChange_comp (I := 𝓡 3) ⟨⟨hx v, mem_extChartAt_source (x v)⟩, hx v⟩,
        tangentCoordChange_comp (I := 𝓡 3) ⟨⟨hx v, mem_extChartAt_source (x v)⟩, hx v⟩,
        tangentCoordChange_self (I := 𝓡 3) (hx v),
        tangentCoordChange_self (I := 𝓡 3) (hx v)] at h3
    exact ((LinearMap.isUnit_iff_isUnit_det (L v)).1 ((Module.End.isUnit_iff _).2
      ⟨hLi, LinearMap.injective_iff_surjective.1 hLi⟩)).ne_zero
  have hform : F x (configurationChartFrame c x) =
      (∏ v, LinearMap.det (L v)) * F' x' (configurationChartFrame c' x') := by
    rw [← hFF (configurationChartFrame c x)]
    let e : Fin m × Fin 3 → 𝔼 := fun a => EuclideanSpace.single a.2 1
    have h1 : (fun a : Fin m × Fin 3 => (mfderiv (𝓡 3) (𝓡 3) (f a.1) (x a.1)
        (configurationChartFrame c x a) : 𝔼)) = fun a => (C a.1 ∘ₗ L a.1) (e a) :=
      funext fun a => (hCL a.1 (e a)).symm
    refine (congrArg (F' x') h1).trans ?_
    rw [hF' x' e fun v => C v ∘ₗ L v,
      show configurationChartFrame c' x' = fun a => C a.1 (e a) from rfl, hF' x' e C]
    simp only [LinearMap.det_comp, Finset.prod_mul_distrib]
    ring
  have hsign : configurationSign o c x =
      (∏ v, (SignType.sign (LinearMap.det (L v)) : ℝ)) * configurationSign o' c' x' := by
    rw [configurationSign, configurationSign, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    have h1 : (fun i => configurationChartFrame c' x' (v, Fin.cast finrank_euclideanSpace_fin i)) =
        fun i => tangentCoordChange (𝓡 3) (c' v) (x' v) (x' v) (slotBasis i) := by
      funext i; rw [slotBasis_apply]; rfl
    rw [h1, ← frameSign_tangentCoordChange_comp o' (hx' v) (L v) (hL v),
      ← Manifold.frameSign_mfderiv_of_preservesAt (ho v) rfl
        (fun i => configurationChartFrame c x (v, Fin.cast finrank_euclideanSpace_fin i))]
    congr 1
    funext i
    rw [slotBasis_apply]
    exact (hCL v (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) 1)).symm
  rw [hform, hsign]
  have : |∏ v, (transferDeriv (f v) (c v) (c' v) (x v)).det| =
      (∏ v, (SignType.sign (LinearMap.det (L v)) : ℝ)) * ∏ v, LinearMap.det (L v) := by
    rw [Finset.abs_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ => (sign_mul_self _).symm
  rw [this]
  ring

end Jacobi.Diagram
