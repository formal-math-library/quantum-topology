import Canon.Other.Proofs.Lemmas.Manifold.FanMap
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.LinearAlgebra.Complex.Determinant

/-!
# Positive maps to oriented surfaces

Affine maps `z ↦ a * z + b` with `a ≠ 0` preserve the orientation of the plane, conjugation does
not, and positive maps may be composed with maps that preserve the orientation of the plane.
-/

open Filter Topology Set Function

noncomputable section

namespace Canon

variable {f g : ℂ → ℂ} {p : ℂ}

/-- The coordinates of the plane by the real and the imaginary part. -/
private abbrev coords : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr

/-- Preserving orientation at a point only depends on the germ there. -/
theorem IsPlaneOrientationPreservingAt.congr (hf : IsPlaneOrientationPreservingAt f p)
    (hfg : f =ᶠ[𝓝 p] g) : IsPlaneOrientationPreservingAt g p :=
  HasLocalClass.congr hf
    (((LinearIsometryEquiv.continuous (LinearIsometryEquiv.symm coords)).tendsto' (coords p) p
      (LinearIsometryEquiv.symm_apply_apply coords p)).eventually hfg |>.mono fun _ h => congrArg coords h)

/-- The identity preserves the orientation of the plane. -/
theorem isPlaneOrientationPreservingAt_id (p : ℂ) : IsPlaneOrientationPreservingAt id p :=
  HasLocalClass.congr (isOrientationPreservingAt_id _)
    (Eventually.of_forall fun y => (LinearIsometryEquiv.apply_symm_apply coords y).symm)

/-- An affine map with non-zero complex factor preserves the orientation of the plane. -/
theorem isPlaneOrientationPreservingAt_affine {a : ℂ} (ha : a ≠ 0) (b p : ℂ) :
    IsPlaneOrientationPreservingAt (fun z => a * z + b) p := by
  refine isPlaneOrientationPreservingAt_of_isotopy
    (fun t z => Complex.exp (t * Complex.log a) * z + t * b) (by fun_prop) ?_ ?_ ?_ p
  · intro t _ z w h
    simpa [Complex.exp_ne_zero] using h
  · ext z
    simp
  · ext z
    simp [Complex.exp_log ha]

/-- A map with a non-zero complex derivative at a point, continuous near it, preserves the
orientation of the plane there. -/
theorem isPlaneOrientationPreservingAt_of_hasDerivAt {a : ℂ} (hf : HasDerivAt f a p) (ha : a ≠ 0)
    (hc : ∀ᶠ z in 𝓝 p, ContinuousAt f z) : IsPlaneOrientationPreservingAt f p := by
  let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ((LinearIsometryEquiv.symm coords).toContinuousLinearEquiv.trans
      (((ContinuousLinearEquiv.smulLeft (Units.mk0 a ha) : ℂ ≃L[ℂ] ℂ).restrictScalars ℝ).trans
        coords.toContinuousLinearEquiv))
  have hL : IsOrientationPreservingAt L (coords p) :=
    HasLocalClass.congr (isPlaneOrientationPreservingAt_affine ha 0 p)
      (Eventually.of_forall fun y => by simp [L, Units.smul_def, coords, mul_add])
  refine (isOrientationPreservingAt_iff_det_pos (L := L) ?_ ?_).2
    ((isOrientationPreservingAt_linear_iff L _).1 hL)
  · have h1 := (hf.hasFDerivAt.restrictScalars ℝ)
    have h2 := coords.toContinuousLinearEquiv.hasFDerivAt.comp p h1
    have h3 := HasFDerivAt.comp (coords p)
      (f := (LinearIsometryEquiv.symm coords).toContinuousLinearEquiv)
      (by simpa [coords] using h2)
        (LinearIsometryEquiv.symm coords).toContinuousLinearEquiv.hasFDerivAt
    refine h3.congr_fderiv ?_
    ext v i
    simp [L, Units.smul_def, coords, mul_comm]
    fin_cases i <;> simp <;> ring
  · refine ((LinearIsometryEquiv.continuous (LinearIsometryEquiv.symm coords)).tendsto' (coords p)
      p (LinearIsometryEquiv.symm_apply_apply coords p)).eventually hc |>.mono fun y hy => ?_
    exact (LinearIsometryEquiv.continuous coords).continuousAt.comp
      (hy.comp (LinearIsometryEquiv.continuous (LinearIsometryEquiv.symm coords)).continuousAt)

/-- Complex conjugation does not preserve the orientation of the plane. -/
theorem not_isPlaneOrientationPreservingAt_conj (p : ℂ) :
    ¬ IsPlaneOrientationPreservingAt (starRingEnd ℂ) p := by
  let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ((LinearIsometryEquiv.symm coords).trans (Complex.conjLIE.trans coords)).toContinuousLinearEquiv
  intro h
  have h' : IsOrientationPreservingAt L (coords p) :=
    HasLocalClass.congr h (Eventually.of_forall fun y => rfl)
  rw [isOrientationPreservingAt_linear_iff] at h'
  have hd : LinearMap.det (L.toLinearEquiv : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) = -1 := by
    have : (L.toLinearEquiv : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) =
        (LinearIsometryEquiv.toLinearEquiv coords).toLinearMap ∘ₗ
          (Complex.conjAe.toLinearEquiv.toLinearMap) ∘ₗ
          (LinearIsometryEquiv.toLinearEquiv coords).symm.toLinearMap := by
      ext v
      rfl
    rw [this, LinearMap.det_conj, Complex.det_conjAe]
  have : (0 : ℝ) < -1 := hd ▸ h'
  linarith

namespace SurfaceOrientation

variable {S : Type*} [TopologicalSpace S] {o : SurfaceOrientation S} {h h' : ℂ → S}

/-- Being positive at a point only depends on the germ there. -/
theorem IsPositiveAt.congr (hh : o.IsPositiveAt h p) (e : h =ᶠ[𝓝 p] h') : o.IsPositiveAt h' p :=
  ⟨e.eq_of_nhds ▸ hh.1, hh.2.1.congr_of_eventuallyEq e.symm, fun c hc hp =>
    (hh.2.2 c hc (e.eq_of_nhds.symm ▸ hp)).congr (e.mono fun _ hz => congrArg c hz)⟩

/-- A positive map after a map that preserves the orientation of the plane is positive. -/
theorem IsPositiveAt.comp (hh : o.IsPositiveAt h (f p)) (hf : IsPlaneOrientationPreservingAt f p)
    (hfc : ContinuousAt f p) {U : Set ℂ} (hU : U ∈ 𝓝 (f p)) (hc : ContinuousOn h U)
    (hi : InjOn h U) : o.IsPositiveAt (h ∘ f) p := by
  refine ⟨hh.1, hh.2.1.comp hfc, fun c hc' hp => ?_⟩
  have hq : Tendsto (LinearIsometryEquiv.symm coords) (𝓝 (coords (f p))) (𝓝 (f p)) :=
    (LinearIsometryEquiv.continuous (LinearIsometryEquiv.symm coords)).tendsto' _ _
      (LinearIsometryEquiv.symm_apply_apply coords _)
  have hV : ∀ᶠ y in 𝓝 (f p), h y ∈ c.source ∧ y ∈ interior U :=
    ((hc.continuousAt hU).eventually (c.open_source.eventually_mem hp)).and
      (interior_mem_nhds.2 hU)
  have hfc' : ContinuousAt (coords ∘ f ∘ LinearIsometryEquiv.symm coords) (coords p) :=
    (LinearIsometryEquiv.continuous coords).continuousAt.comp
      (ContinuousAt.comp (g := f) (by rwa [LinearIsometryEquiv.symm_apply_apply coords])
        (LinearIsometryEquiv.continuous (LinearIsometryEquiv.symm coords)).continuousAt)
  have := IsOrientationPreservingAt.comp (g := coords ∘ (c ∘ h) ∘ LinearIsometryEquiv.symm coords)
    (f := coords ∘ f ∘ LinearIsometryEquiv.symm coords) (p := coords p) ?_ hf hfc' ?_ ?_
  · exact HasLocalClass.congr this (Eventually.of_forall fun y => by simp)
  · rw [Function.comp_apply, Function.comp_apply, LinearIsometryEquiv.symm_apply_apply]
    exact hh.2.2 c hc' hp
  · simp only [Function.comp_apply, LinearIsometryEquiv.symm_apply_apply]
    refine (hq.eventually (hV.eventually_nhds)).mono fun y hy => ?_
    refine (LinearIsometryEquiv.continuous coords).continuousAt.comp
      (ContinuousAt.comp (g := c ∘ h) ?_
      (LinearIsometryEquiv.continuous (LinearIsometryEquiv.symm coords)).continuousAt)
    obtain ⟨h1, h2⟩ := hy.self_of_nhds
    exact (c.continuousAt h1).comp (hc.continuousAt (mem_interior_iff_mem_nhds.1 h2))
  · simp only [Function.comp_apply, LinearIsometryEquiv.symm_apply_apply]
    refine eventually_nhdsWithin_iff.2 ((hq.eventually hV).mono fun y hy hne e => hne ?_)
    have e' := c.injOn hy.1 hp ((LinearIsometryEquiv.injective coords) e)
    have := hi (interior_subset hy.2) (mem_of_mem_nhds hU) e'
    exact (LinearIsometryEquiv.apply_symm_apply coords y).symm.trans (congrArg coords this)

/-- In the standard orientation of the plane the positive maps are the continuous ones that
preserve orientation. -/
theorem isPositiveAt_plane_iff :
    plane.IsPositiveAt f p ↔ ContinuousAt f p ∧ IsPlaneOrientationPreservingAt f p := by
  refine ⟨fun h => ⟨h.2.1, (h.2.2 (OpenPartialHomeomorph.refl ℂ) rfl (mem_univ _)).congr
    (Eventually.of_forall fun z => rfl)⟩, fun h => ⟨?_, h.1, ?_⟩⟩
  · exact ⟨(LinearIsometryEquiv.toHomeomorph coords).toOpenPartialHomeomorph, mem_univ _⟩
  · rintro c hc -
    rw [show c = OpenPartialHomeomorph.refl ℂ from hc]
    exact h.2.congr (Eventually.of_forall fun z => rfl)

/-- A continuous map of the plane that preserves orientation is positive. -/
theorem isPositiveAt_plane (hc : ContinuousAt f p) (hf : IsPlaneOrientationPreservingAt f p) :
    plane.IsPositiveAt f p :=
  isPositiveAt_plane_iff.2 ⟨hc, hf⟩

/-- A positive map of the plane preserves orientation. -/
theorem IsPositiveAt.preserves (hh : plane.IsPositiveAt f p) :
    IsPlaneOrientationPreservingAt f p :=
  (isPositiveAt_plane_iff.1 hh).2

end SurfaceOrientation

end Canon
