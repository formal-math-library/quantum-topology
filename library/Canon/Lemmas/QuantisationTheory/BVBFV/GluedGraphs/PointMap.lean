/-
Maps of manifolds of one dimension in coordinates.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ConfigurationChange
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.Integral.Properties

/-!
# Maps of points in coordinates

A smooth map between manifolds of one dimension which on an open set is injective, has invertible
differentials and changes the signs of frames by a constant gives changes of coordinates of the
points of configurations, with the sign of the Jacobian in the signs of frames.  The gluing map on
the interior of a piece is one.

## Main definitions

* `QuantisationTheory.BVBFV.IsPointMap`: these maps.
* `QuantisationTheory.BVBFV.pointTransition`, `QuantisationTheory.BVBFV.pointTransitionDeriv`: the
  change of coordinates and its differential.

## Main results

* `QuantisationTheory.BVBFV.IsPointMap.hasFDerivWithinAt_pointTransition`
* `QuantisationTheory.BVBFV.IsPointMap.frameSign_pointTransition`

This file contains lemmas and auxiliary definitions only.
-/

open Module Set Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open Manifold (mfderiv_extChartAt_eq_tangentCoordChange
  mfderivWithin_extChartAt_symm_eq_tangentCoordChange)

variable {d : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) H}
  {A : Type*} [TopologicalSpace A] [ChartedSpace H A] [IsManifold I ∞ A]
  {B : Type*} [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B]

/-- The frame of the chart at `c` at the point `x`. -/
def chartFrame (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) H) {A : Type*}
    [TopologicalSpace A] [ChartedSpace H A] [IsManifold I ∞ A] (c x : A)
    (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin d)))) : TangentSpace I x :=
  tangentCoordChange I c x x (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) 1)

/-- A smooth map, injective on the open set `U`, with invertible differentials there, which
changes the signs of the frames of charts by the constant `ε`. -/
structure IsPointMap (oA : Manifold.Orientation I A) (oB : Manifold.Orientation I B) (f : A → B)
    (U : Set A) (ε : ℝ) : Prop where
  /-- The set is open. -/
  isOpen : IsOpen U
  /-- The map is smooth. -/
  smooth : ContMDiff I I ∞ f
  /-- It is injective on the set. -/
  injOn : InjOn f U
  /-- Its differentials there are invertible. -/
  bijective : ∀ x ∈ U, Bijective (mfderiv I I f x)
  /-- The constant is a sign. -/
  mul_self : ε * ε = 1
  /-- The signs of frames change by the constant. -/
  frameSign : ∀ c, ∀ x ∈ (extChartAt I c).source ∩ U,
    Manifold.frameSign (oB.toFun (f x)) (fun i => mfderiv I I f x (chartFrame I c x i)) =
      ε * Manifold.frameSign (oA.toFun x) (chartFrame I c x)

/-- The map between the charts at `a` and at `b`. -/
def pointTransition (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) H) {A B : Type*}
    [TopologicalSpace A] [ChartedSpace H A] [TopologicalSpace B] [ChartedSpace H B]
    (f : A → B) (a : A) (b : B) (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  extChartAt I b (f ((extChartAt I a).symm z))

/-- The differential of the map between two charts. -/
def pointTransitionDeriv (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) H) {A B : Type*}
    [TopologicalSpace A] [ChartedSpace H A] [IsManifold I ∞ A] [TopologicalSpace B]
    [ChartedSpace H B] [IsManifold I ∞ B] (f : A → B) (a : A) (b : B)
    (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  let x := (extChartAt I a).symm z
  (tangentCoordChange I (f x) b (f x)).comp
    ((show EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) from mfderiv I I f x).comp
      (tangentCoordChange I a x x))

variable {oA : Manifold.Orientation I A} {oB : Manifold.Orientation I B} {f : A → B} {U : Set A}
  {ε : ℝ} {a : A} {b : B} {z : EuclideanSpace ℝ (Fin d)}

/-- The differential of the map between two charts carries frames to frames. -/
theorem tangentCoordChange_pointTransitionDeriv
    (hb : f ((extChartAt I a).symm z) ∈ (extChartAt I b).source)
    (w : EuclideanSpace ℝ (Fin d)) :
    tangentCoordChange I b (f ((extChartAt I a).symm z)) (f ((extChartAt I a).symm z))
        (pointTransitionDeriv I f a b z w) =
      mfderiv I I f ((extChartAt I a).symm z)
        (tangentCoordChange I a ((extChartAt I a).symm z) ((extChartAt I a).symm z) w) := by
  set x := (extChartAt I a).symm z
  exact (tangentCoordChange_comp (I := I)
    ⟨⟨mem_extChartAt_source (I := I) (f x), hb⟩, mem_extChartAt_source (I := I) (f x)⟩).trans
      (tangentCoordChange_self (I := I) (mem_extChartAt_source (I := I) (f x)))

/-- **The differential of the map between two charts.** -/
theorem IsPointMap.hasFDerivWithinAt_pointTransition (h : IsPointMap oA oB f U ε)
    (hz : z ∈ (extChartAt I a).target)
    (hb : f ((extChartAt I a).symm z) ∈ (extChartAt I b).source) :
    HasFDerivWithinAt (pointTransition I f a b) (pointTransitionDeriv I f a b z) (range I) z := by
  set x := (extChartAt I a).symm z with hx
  have hsrc : x ∈ (chartAt H a).source := by
    rw [← extChartAt_source (I := I)]
    exact (extChartAt I a).map_target hz
  have h1 := (mdifferentiableWithinAt_extChartAt_symm (I := I) (x := a) hz).hasMFDerivWithinAt
  have e1 := mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := I) hsrc
  rw [hx, (extChartAt I a).right_inv hz] at e1
  replace h1 := h1.congr_mfderiv e1
  have h2 := (h.smooth.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
  have hbc : f x ∈ (chartAt H b).source := by rwa [← extChartAt_source (I := I)]
  have h3 := ((contMDiffAt_extChartAt' (I := I) (n := ∞) (x := b) hbc).mdifferentiableAt
    (by simp)).hasMFDerivAt
  have e3 : mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (extChartAt I b) (f x) =
      tangentCoordChange I (f x) b (f x) := by
    rw [mfderiv_extChartAt_eq_tangentCoordChange hbc]
  replace h3 := h3.congr_mfderiv e3
  exact ((h3.comp x h2).comp_hasMFDerivWithinAt z h1).hasFDerivWithinAt

/-- The differential of the map between two charts is invertible. -/
theorem IsPointMap.det_pointTransitionDeriv_ne_zero (h : IsPointMap oA oB f U ε)
    (hz : z ∈ (extChartAt I a).target) (hU : (extChartAt I a).symm z ∈ U)
    (hb : f ((extChartAt I a).symm z) ∈ (extChartAt I b).source) :
    (pointTransitionDeriv I f a b z).det ≠ 0 := by
  set x := (extChartAt I a).symm z
  set L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := mfderiv I I f x
  have hL : LinearMap.det L.toLinearMap ≠ 0 :=
    (LinearEquiv.ofBijective L.toLinearMap (h.bijective x hU)).isUnit_det'.ne_zero
  show LinearMap.det ((tangentCoordChange I (f x) b (f x)).toLinearMap ∘ₗ
    (L.toLinearMap ∘ₗ (tangentCoordChange I a x x).toLinearMap)) ≠ 0
  rw [LinearMap.det_comp, LinearMap.det_comp]
  exact mul_ne_zero (Manifold.det_tangentCoordChange_ne_zero' _ (mem_extChartAt_source _) hb)
    (mul_ne_zero hL (Manifold.det_tangentCoordChange_ne_zero' _
      ((extChartAt I a).map_target hz) (mem_extChartAt_source _)))

/-- **The frame sign changes by `ε` and the sign of the Jacobian.** -/
theorem IsPointMap.frameSign_pointTransition (h : IsPointMap oA oB f U ε)
    (hz : z ∈ (extChartAt I a).target) (hU : (extChartAt I a).symm z ∈ U)
    (hb : f ((extChartAt I a).symm z) ∈ (extChartAt I b).source) :
    Manifold.frameSign (oA.toFun ((extChartAt I a).symm z))
        (chartFrame I a ((extChartAt I a).symm z)) =
      ε * SignType.sign (pointTransitionDeriv I f a b z).det *
        Manifold.frameSign (oB.toFun (f ((extChartAt I a).symm z)))
          (chartFrame I b (f ((extChartAt I a).symm z))) := by
  set x := (extChartAt I a).symm z
  let bE := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)
  have hbE : ∀ i, bE i = EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) 1 :=
    fun i => by simp [bE]
  set T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (tangentCoordChange I b (f x) (f x)).toLinearMap
  set J : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (pointTransitionDeriv I f a b z).toLinearMap
  have hT : LinearMap.det T ≠ 0 :=
    Manifold.det_tangentCoordChange_ne_zero' _ hb (mem_extChartAt_source _)
  have hTJ : LinearMap.det (T ∘ₗ J) ≠ 0 := by
    rw [LinearMap.det_comp]
    exact mul_ne_zero hT (h.det_pointTransitionDeriv_ne_zero hz hU hb)
  have : FiniteDimensional ℝ (TangentSpace I (f x)) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin d)))
  have h1 := Manifold.frameSign_comp_basis (V := TangentSpace I (f x)) (oB.toFun (f x)) bE
    (T ∘ₗ J) hTJ
  have h2 := Manifold.frameSign_comp_basis (V := TangentSpace I (f x)) (oB.toFun (f x)) bE T hT
  have hsign := h.frameSign a x ⟨(extChartAt I a).map_target hz, hU⟩
  have e1 : (fun i => mfderiv I I f x (chartFrame I a x i)) =
      (⇑(T ∘ₗ J) ∘ ⇑bE : _ → TangentSpace I (f x)) := funext fun i => by
    show mfderiv I I f x (tangentCoordChange I a x x _) = T (J (bE i))
    rw [hbE i]
    exact (tangentCoordChange_pointTransitionDeriv hb _).symm
  have e2 : chartFrame I b (f x) = (⇑T ∘ ⇑bE : _ → TangentSpace I (f x)) := funext fun i => by
    show _ = T (bE i)
    rw [hbE i]
    rfl
  have key : ε * Manifold.frameSign (oB.toFun (f x))
      (fun i => mfderiv I I f x (chartFrame I a x i)) = _ :=
    (congrArg (ε * ·) hsign).trans (by rw [← mul_assoc, h.mul_self, one_mul])
  refine key.symm.trans ?_
  rw [e1, e2]
  refine (congrArg (ε * ·) h1).trans (Eq.trans ?_ (congrArg (_ * ·) h2).symm)
  have hcoe : ((SignType.sign (LinearMap.det (T ∘ₗ J)) : SignType) : ℝ) =
      (SignType.sign (LinearMap.det T) : ℝ) * (SignType.sign (LinearMap.det J) : ℝ) :=
    (congrArg (fun u : ℝ => ((SignType.sign u : SignType) : ℝ)) (LinearMap.det_comp T J)).trans
      (by rw [sign_mul, SignType.coe_mul])
  refine (congrArg (fun u : ℝ => ε * (u * _)) hcoe).trans ?_
  show ε * ((SignType.sign (LinearMap.det T) : ℝ) * SignType.sign (LinearMap.det J) * _) =
    ε * SignType.sign (LinearMap.det J) * (SignType.sign (LinearMap.det T) * _)
  simp only [mul_assoc, mul_left_comm]

end QuantisationTheory.BVBFV
