/-
Angular coordinates on solid tori and the orientation of gluing maps.
-/
import Canon.Lemmas.Manifold3.SolidTorusOrientation
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.Opens
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Gluing solid tori along their angular coordinates

The solid torus `ℝ × ℂ` minus its core has the exponential coordinates `(t, u + θ i) ↦
(t, exp (u + θ i))`.  In these coordinates a map that winds the two angular directions `t` and
`θ` around each other is linear, and whether it preserves orientation is read off from a two by
two determinant.

## Main results

* `Manifold3.angleChange`, `Manifold3.expCoord`: the linear change of the angular coordinates and
  the exponential coordinates.
* `Manifold3.det_angleChange`: the determinant of the change `(t, θ) ↦ (b θ + a t, d θ + c t)`
  is `a d - b c`.
* `Manifold3.det_pos_of_gluing`: if two orientation-preserving parametrizations of solid tori
  are matched, off their cores, by an orientation-preserving map and an invertible change of the
  angular coordinates, then the determinant of the change is positive.
-/

open Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3

/-- The linear change of the angular coordinates of a solid torus: in the coordinates
`(t, u + θ i)` of `ℝ × ℂ` it is `(t, u, θ) ↦ (b θ + a t, u, d θ + c t)`. -/
def angleChange (a b c d : ℝ) : (ℝ × ℂ) →L[ℝ] (ℝ × ℂ) :=
  ((b • Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) +
      a • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
    (Complex.ofRealCLM.comp (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) +
      (Complex.I • Complex.ofRealCLM).comp
        ((d • Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) +
          c • ContinuousLinearMap.fst ℝ ℝ ℂ))

theorem angleChange_apply (a b c d : ℝ) (x : ℝ × ℂ) :
    angleChange a b c d x =
      (b * x.2.im + a * x.1, (x.2.re : ℂ) + ((d * x.2.im + c * x.1 : ℝ) : ℂ) * Complex.I) := by
  refine Prod.ext ?_ ?_
  · simp [angleChange]
  · simp [angleChange]
    ring

theorem det_angleChange (a b c d : ℝ) :
    LinearMap.det (angleChange a b c d : (ℝ × ℂ) →ₗ[ℝ] (ℝ × ℂ)) = a * d - b * c := by
  rw [det_eq_det_matrix, Matrix.det_fin_three]
  simp [realComplexBasis_repr_zero, realComplexBasis_repr_one, realComplexBasis_repr_two,
    realComplexBasis_zero, realComplexBasis_one, realComplexBasis_two, angleChange_apply]

/-- The change of angular coordinates that reverses both of them is the half turn
`(t, w) ↦ (-t, conj w)` of the solid torus. -/
theorem angleChange_neg_one_neg_one (x : ℝ × ℂ) :
    angleChange (-1) 0 0 (-1) x = (-x.1, (starRingEnd ℂ) x.2) := by
  rw [angleChange_apply]
  refine Prod.ext (by simp) ?_
  apply Complex.ext <;> simp

/-- The change of angular coordinates that reverses the angle of the disc is the reflection
`(t, w) ↦ (t, conj w)` of the solid torus. -/
theorem angleChange_one_neg_one (x : ℝ × ℂ) :
    angleChange 1 0 0 (-1) x = (x.1, (starRingEnd ℂ) x.2) := by
  rw [angleChange_apply]
  refine Prod.ext (by simp) ?_
  apply Complex.ext <;> simp

/-- The change of angular coordinates that reverses the angle of the core circle is the
reflection `(t, w) ↦ (-t, w)` of the solid torus. -/
theorem angleChange_neg_one_one (x : ℝ × ℂ) : angleChange (-1) 0 0 1 x = (-x.1, x.2) := by
  rw [angleChange_apply]
  refine Prod.ext (by simp) ?_
  apply Complex.ext <;> simp

/-- The half turn of the solid torus is an involution. -/
theorem angleChange_neg_one_neg_one_involutive (x : ℝ × ℂ) :
    angleChange (-1) 0 0 (-1) (angleChange (-1) 0 0 (-1) x) = x := by
  rw [angleChange_neg_one_neg_one, angleChange_neg_one_neg_one]
  simp

/-- The reflection of the solid torus is an involution. -/
theorem angleChange_one_neg_one_involutive (x : ℝ × ℂ) :
    angleChange 1 0 0 (-1) (angleChange 1 0 0 (-1) x) = x := by
  rw [angleChange_one_neg_one, angleChange_one_neg_one]
  simp

/-- Exponential coordinates on the solid torus minus its core: the disc coordinate is written as
the exponential of a complex number. -/
def expCoord (x : ℝ × ℂ) : ℝ × ℂ := (x.1, Complex.exp x.2)

theorem expCoord_angleChange (a b c d t u θ : ℝ) :
    expCoord (angleChange a b c d (t, (u : ℂ) + (θ : ℂ) * Complex.I)) =
      (b * θ + a * t, Complex.exp ((u : ℂ) + ((d * θ + c * t : ℝ) : ℂ) * Complex.I)) := by
  simp [expCoord, angleChange_apply]


/-- The derivative of the exponential coordinates. -/
def expCoordDeriv (x : ℝ × ℂ) : (ℝ × ℂ) →L[ℝ] (ℝ × ℂ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℂ).prod
    ((Complex.exp x.2 • (1 : ℂ →L[ℝ] ℂ)) ∘L ContinuousLinearMap.snd ℝ ℝ ℂ)

theorem hasFDerivAt_expCoord (x : ℝ × ℂ) : HasFDerivAt expCoord (expCoordDeriv x) x := by
  have h1 : HasFDerivAt (fun y : ℝ × ℂ => y.1) (ContinuousLinearMap.fst ℝ ℝ ℂ) x := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun y : ℝ × ℂ => Complex.exp y.2)
      ((Complex.exp x.2 • (1 : ℂ →L[ℝ] ℂ)) ∘L ContinuousLinearMap.snd ℝ ℝ ℂ) x :=
    (Complex.hasStrictFDerivAt_exp_real x.2).hasFDerivAt.comp x hasFDerivAt_snd
  exact h1.prodMk h2

theorem det_expCoordDeriv (x : ℝ × ℂ) :
    LinearMap.det (expCoordDeriv x : (ℝ × ℂ) →ₗ[ℝ] (ℝ × ℂ)) = Complex.normSq (Complex.exp x.2) := by
  rw [det_eq_det_matrix, Matrix.det_fin_three]
  simp [realComplexBasis_repr_zero, realComplexBasis_repr_one, realComplexBasis_repr_two,
    realComplexBasis_zero, realComplexBasis_one, realComplexBasis_two, expCoordDeriv,
    Complex.normSq_apply]


end Manifold3

namespace Manifold

/-- A map of a finite-dimensional real vector space with negative Jacobian determinant at `z`
reverses, at `z`, every constant orientation of the space. -/
theorem Orientation.preservesAt_ofModel_neg_of_det_neg {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (oV : _root_.Orientation ℝ V (Fin (finrank ℝ V))) {F : V → V} {z : V}
    (hdet : (fderiv ℝ F z).det < 0) :
    (Orientation.ofModel 𝓘(ℝ, V) oV).PreservesAt (-Orientation.ofModel 𝓘(ℝ, V) oV) F z := by
  let A : V ≃ₗ[ℝ] V := LinearMap.equivOfDetNeZero (fderiv ℝ F z : V →ₗ[ℝ] V) hdet.ne
  have hA : (A : V →ₗ[ℝ] V) = (fderiv ℝ F z : V →ₗ[ℝ] V) := LinearEquiv.coe_ofIsUnitDet _
  refine ⟨A, fun v => ?_, ?_⟩
  · rw [mfderiv_eq_fderiv]
    exact congrArg (fun L : V →ₗ[ℝ] V => L v) hA
  · have h1 : _root_.Orientation.map (Fin (finrank ℝ V)) A oV = -oV :=
      (_root_.Orientation.map_eq_neg_iff_det_neg oV A (by simp)).mpr (by rw [hA]; exact hdet)
    exact (Orientation.reindex_finCongr_self _ _).trans h1

end Manifold

namespace Manifold3

open Manifold

/-- The exponential coordinates preserve the standard orientation of `ℝ × ℂ`. -/
theorem preservesAt_expCoord (x : ℝ × ℂ) :
    (Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt
      (Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex) expCoord x := by
  refine Orientation.preservesAt_ofModel_of_det_pos _ ?_
  rw [(hasFDerivAt_expCoord x).fderiv]
  change 0 < LinearMap.det (expCoordDeriv x : (ℝ × ℂ) →ₗ[ℝ] (ℝ × ℂ))
  rw [det_expCoordDeriv]
  exact Complex.normSq_pos.mpr (Complex.exp_ne_zero _)

/-- A linear change of the angular coordinates with positive determinant preserves the standard
orientation of `ℝ × ℂ`. -/
theorem preservesAt_angleChange {a b c d : ℝ} (h : 0 < a * d - b * c) (x : ℝ × ℂ) :
    (Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt
      (Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex) (angleChange a b c d) x := by
  refine Orientation.preservesAt_ofModel_of_det_pos _ ?_
  rw [(angleChange a b c d).hasFDerivAt.fderiv]
  change 0 < LinearMap.det (angleChange a b c d : (ℝ × ℂ) →ₗ[ℝ] (ℝ × ℂ))
  rw [det_angleChange]
  exact h

/-- A linear change of the angular coordinates with negative determinant reverses the standard
orientation of `ℝ × ℂ`. -/
theorem preservesAt_neg_angleChange {a b c d : ℝ} (h : a * d - b * c < 0) (x : ℝ × ℂ) :
    (Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt
      (-Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex) (angleChange a b c d) x := by
  refine Orientation.preservesAt_ofModel_neg_of_det_neg _ ?_
  rw [(angleChange a b c d).hasFDerivAt.fderiv]
  change LinearMap.det (angleChange a b c d : (ℝ × ℂ) →ₗ[ℝ] (ℝ × ℂ)) < 0
  rw [det_angleChange]
  exact h

end Manifold3

namespace Manifold3

open Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y]
  [IsManifold I ∞ Y]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I' ∞ M]

/-- Orientations force the sign of a gluing matrix.  Let `T` parametrize a solid torus in `Y` and
`h` one in `M`, both preserving orientation, and let `e` be an orientation-preserving smooth map
of an open subset `U` of `Y` into `M`.  If, in exponential coordinates on the solid tori minus
their cores, `e ∘ T` is `h` up to the linear change `(t, θ) ↦ (b θ + a t, d θ + c t)` of the
angular coordinates, and this change is invertible, then its determinant `a d - b c` is
positive. -/
theorem det_pos_of_gluing {oY : Orientation I Y} {oM : Orientation I' M}
    {U : TopologicalSpace.Opens Y} {oU : Orientation I U} {T : ℝ × ℂ → Y} {e : U → M}
    {h : ℝ × ℂ → M} {a b c d : ℝ} {x : ℝ × ℂ}
    (hT : (Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt oY T
      (expCoord (angleChange a b c d x)))
    (hTd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) I T (expCoord (angleChange a b c d x)))
    (hU : oU.Preserves oY Subtype.val) (he : oU.Preserves oM e) (hes : ContMDiff I I' ∞ e)
    (hh : (Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt oM h
      (expCoord x))
    (hhd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) I' h (expCoord x))
    (hmem : T (expCoord (angleChange a b c d x)) ∈ U)
    (hcompat : ∀ (x' : ℝ × ℂ) (y : U), (y : Y) = T (expCoord (angleChange a b c d x')) →
      e y = h (expCoord x'))
    (hdet : a * d - b * c ≠ 0) : 0 < a * d - b * c := by
  by_contra hneg
  have hlt : a * d - b * c < 0 := lt_of_le_of_ne (not_lt.mp hneg) hdet
  classical
  let e' : Y → M := fun y => if hy : y ∈ U then e ⟨y, hy⟩ else h (expCoord x)
  have he'e : (fun y : U => e' y) = e := by
    funext y
    simp [e', y.2]
  have he's : ContMDiffAt I I' ∞ e' (T (expCoord (angleChange a b c d x))) := by
    have h1 : ContMDiffAt I I' ∞ (fun y : U => e' y)
        ⟨T (expCoord (angleChange a b c d x)), hmem⟩ := by
      rw [he'e]
      exact hes _
    exact (contMDiffAt_subtype_iff (U := U) (f := e')
      (x := ⟨T (expCoord (angleChange a b c d x)), hmem⟩)).mp h1
  have he'd : MDifferentiableAt I I' e' (T (expCoord (angleChange a b c d x))) :=
    he's.mdifferentiableAt (by simp)
  have he'o : oY.PreservesAt oM e' (T (expCoord (angleChange a b c d x))) := by
    have h1 : oU.PreservesAt oY Subtype.val
        (⟨T (expCoord (angleChange a b c d x)), hmem⟩ : U) := hU _
    have h2 : oU.PreservesAt oM (e' ∘ Subtype.val)
        (⟨T (expCoord (angleChange a b c d x)), hmem⟩ : U) := by
      have h3 : e' ∘ (Subtype.val : U → Y) = e := he'e
      rw [h3]
      exact he _
    exact Orientation.PreservesAt.of_comp_right (j := (Subtype.val : U → Y))
      (w := (⟨T (expCoord (angleChange a b c d x)), hmem⟩ : U)) h1 h2 he'd
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
  have hdB : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (angleChange a b c d) x :=
    (angleChange a b c d).differentiableAt.mdifferentiableAt
  have hdE : ∀ z, MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) expCoord z := fun z =>
    (hasFDerivAt_expCoord z).differentiableAt.mdifferentiableAt
  have hdEB : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (expCoord ∘ angleChange a b c d) x :=
    (hdE _).comp x hdB
  have hdTEB : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) I (T ∘ (expCoord ∘ angleChange a b c d)) x :=
    hTd.comp x hdEB
  have h1 : (Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt
      (-Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex)
      (expCoord ∘ angleChange a b c d) x :=
    Orientation.PreservesAt.comp (Orientation.preservesAt_neg_neg_iff.mpr (preservesAt_expCoord _))
      (preservesAt_neg_angleChange hlt x) (hdE _) hdB
  have h2 : (Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt (-oY)
      (T ∘ (expCoord ∘ angleChange a b c d)) x :=
    Orientation.PreservesAt.comp (Orientation.preservesAt_neg_neg_iff.mpr hT) h1 hTd hdEB
  have h3 : (Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt (-oM)
      (e' ∘ (T ∘ (expCoord ∘ angleChange a b c d))) x :=
    Orientation.PreservesAt.comp (Orientation.preservesAt_neg_neg_iff.mpr he'o) h2 he'd hdTEB
  have h4 : (Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt oM
      (h ∘ expCoord) x :=
    Orientation.PreservesAt.comp hh (preservesAt_expCoord x) hhd (hdE x)
  have hev : h ∘ expCoord =ᶠ[𝓝 x] e' ∘ (T ∘ (expCoord ∘ angleChange a b c d)) := by
    have hc : ContinuousAt (T ∘ (expCoord ∘ angleChange a b c d)) x := hdTEB.continuousAt
    have hmem' : ∀ᶠ x' in 𝓝 x, (T ∘ (expCoord ∘ angleChange a b c d)) x' ∈ U :=
      hc.eventually_mem (U.isOpen.mem_nhds hmem)
    filter_upwards [hmem'] with x' hx'
    have h5 := hcompat x' ⟨_, hx'⟩ rfl
    simp only [Function.comp_apply] at hx' ⊢
    simp only [e', dif_pos hx']
    exact h5.symm
  exact (h4.congr_of_eventuallyEq hev).not_neg h3

end Manifold3
