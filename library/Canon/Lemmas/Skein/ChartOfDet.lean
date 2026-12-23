/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.ChartFamily
import Canon.Lemmas.Skein.OpensRestrict
import Canon.Lemmas.Manifold3.FlatCrossing
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Charts from injective maps with invertible derivative

A smooth map of a normed space which is injective on an open set `Z` and has invertible
derivative at every point of `Z` is a chart on `Z`: its image is open and its inverse is smooth
(the inverse function theorem).  For maps of `ℝ³` with values in an open subset `U` and positive
Jacobian determinant this gives a chart of the manifold `U` in the sense of `Skein.IsChartOn`,
which preserves the orientation.

## Main results

* `Skein.isOpen_image_of_contDiffOn`, `Skein.exists_contDiffOn_leftInverse`: the inverse function
  theorem on an open set.
* `Skein.IsChartOn.exists_of_contDiffOn_opens`: a map of `ℝ³` which on the open set `Z` is
  smooth and injective, has positive Jacobian determinant and takes its values in the open
  subset `U`, is on `Z` an orientation-preserving chart of `U`.
-/

open Set Function Filter

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein

section Inverse

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {Z : Set V} {χ : V → W}

/-- A map which is smooth on an open set, with invertible derivative at each of its points, maps
the open set onto an open set. -/
theorem isOpen_image_of_contDiffOn (hZ : IsOpen Z) (hχ : ContDiffOn ℝ ∞ χ Z)
    (hinv : ∀ p ∈ Z, ∃ e : V ≃L[ℝ] W, (e : V →L[ℝ] W) = fderiv ℝ χ p) : IsOpen (χ '' Z) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨e, he⟩ := hinv p hp
  have hcd : ContDiffAt ℝ ∞ χ p := hχ.contDiffAt (hZ.mem_nhds hp)
  have hd : HasFDerivAt χ (e : V →L[ℝ] W) p := by
    rw [he]
    exact (hcd.differentiableAt (by simp)).hasFDerivAt
  have hs : HasStrictFDerivAt χ (e : V →L[ℝ] W) p := hcd.hasStrictFDerivAt' hd (by simp)
  rw [← hs.map_nhds_eq_of_equiv]
  exact image_mem_map (hZ.mem_nhds hp)

/-- **The inverse function theorem on an open set.**  A map which is smooth and injective on an
open set, with invertible derivative at each of its points, has a left inverse which is smooth
on the image of the open set. -/
theorem exists_contDiffOn_leftInverse (hZ : IsOpen Z) (hχ : ContDiffOn ℝ ∞ χ Z)
    (hinv : ∀ p ∈ Z, ∃ e : V ≃L[ℝ] W, (e : V →L[ℝ] W) = fderiv ℝ χ p) (hχi : InjOn χ Z) :
    ∃ ψ : W → V, ContDiffOn ℝ ∞ ψ (χ '' Z) ∧ ∀ p ∈ Z, ψ (χ p) = p := by
  have hleft : ∀ p ∈ Z, invFunOn χ Z (χ p) = p := fun p hp => hχi.leftInvOn_invFunOn hp
  refine ⟨invFunOn χ Z, ?_, hleft⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨e, he⟩ := hinv p hp
  have hcd : ContDiffAt ℝ ∞ χ p := hχ.contDiffAt (hZ.mem_nhds hp)
  have hd : HasFDerivAt χ (e : V →L[ℝ] W) p := by
    rw [he]
    exact (hcd.differentiableAt (by simp)).hasFDerivAt
  have hs : HasStrictFDerivAt χ (e : V →L[ℝ] W) p := hcd.hasStrictFDerivAt' hd (by simp)
  have hev : ∀ᶠ x in 𝓝 p, invFunOn χ Z (χ x) = x := by
    filter_upwards [hZ.mem_nhds hp] with x hx
    exact hleft x hx
  have h1 : ContDiffAt ℝ ∞ (hcd.localInverse hd (by simp)) (χ p) :=
    hcd.to_localInverse hd (by simp)
  exact (h1.congr_of_eventuallyEq (hs.localInverse_unique hev)).contDiffWithinAt

end Inverse

/-- **Charts of an open subset of `ℝ³` from maps with positive Jacobian determinant.**  Let `χ`
be a map of `ℝ³` which, on the non-empty open set `Z`, is smooth and injective, has positive
Jacobian determinant and takes its values in the open subset `U`.  Then `χ` is on `Z` a chart of
the manifold `U`, with a smooth inverse on its open image, and it preserves the orientation. -/
theorem IsChartOn.exists_of_contDiffOn_opens
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
    {Z : Set (EuclideanSpace ℝ (Fin 3))} (hZ : IsOpen Z) (hne : Z.Nonempty)
    {χ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hχ : ContDiffOn ℝ ∞ χ Z)
    (hχU : MapsTo χ Z (U : Set (EuclideanSpace ℝ (Fin 3))))
    (hχdet : ∀ p ∈ Z, 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      fun j => fderiv ℝ χ p (EuclideanSpace.single j (1 : ℝ)))
    (hχi : InjOn χ Z) :
    ∃ (c : EuclideanSpace ℝ (Fin 3) → U) (c' : U → EuclideanSpace ℝ (Fin 3)),
      (∀ p ∈ Z, (c p : EuclideanSpace ℝ (Fin 3)) = χ p) ∧ IsChartOn (𝓡 3) c c' Z ∧
      ∀ p ∈ Z, (Manifold.Orientation.euclidean 3).PreservesAt
        ((Manifold.Orientation.euclidean 3).restrictOpens U) c p := by
  classical
  obtain ⟨z₀, hz₀⟩ := hne
  have hinv : ∀ p ∈ Z, ∃ e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      (e : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) = fderiv ℝ χ p := by
    intro p hp
    have h1 := hχdet p hp
    have h2 : (fun j => fderiv ℝ χ p (EuclideanSpace.single j (1 : ℝ))) =
        ((fderiv ℝ χ p : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
          EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ∘
          (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis := by
      funext j
      simp
    rw [h2, Module.Basis.det_comp, Module.Basis.det_self, mul_one] at h1
    exact ⟨(fderiv ℝ χ p).toContinuousLinearEquivOfDetNeZero h1.ne',
      ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _⟩
  have hopen : IsOpen (χ '' Z) := isOpen_image_of_contDiffOn hZ hχ hinv
  obtain ⟨ψ, hψ, hψχ⟩ := exists_contDiffOn_leftInverse hZ hχ hinv hχi
  set u₀ : U := ⟨χ z₀, hχU hz₀⟩ with hu₀
  set c : EuclideanSpace ℝ (Fin 3) → U := fun p =>
    if h : χ p ∈ (U : Set (EuclideanSpace ℝ (Fin 3))) then ⟨χ p, h⟩ else u₀ with hcdef
  have hcχ : ∀ p ∈ Z, (c p : EuclideanSpace ℝ (Fin 3)) = χ p := fun p hp => by
    simp only [hcdef, dif_pos (hχU hp)]
  have hc : ContMDiffOn (𝓡 3) (𝓡 3) ∞ c Z := fun p hp =>
    (ContMDiffWithinAt.subtypeVal_comp_iff U c Z p).1
      ((hχ.contMDiffOn p hp).congr (fun q hq => hcχ q hq) (hcχ p hp))
  have himg : c '' Z = Subtype.val ⁻¹' (χ '' Z) := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, (hcχ p hp).symm⟩
    · rintro ⟨p, hp, hpx⟩
      exact ⟨p, hp, Subtype.ext ((hcχ p hp).trans hpx)⟩
  refine ⟨c, fun x => ψ x, hcχ, ⟨hZ, ?_, hc, ?_, fun p hp => ?_⟩, fun p hp => ?_⟩
  · rw [himg]
    exact hopen.preimage continuous_subtype_val
  · have h1 : ContMDiffOn (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (Subtype.val : U → EuclideanSpace ℝ (Fin 3)) (c '' Z) :=
      contMDiff_subtype_val.contMDiffOn
    refine hψ.contMDiffOn.comp h1 ?_
    rw [himg]
  · show ψ (c p) = p
    rw [hcχ p hp, hψχ p hp]
  · refine preservesAt_restrictOpens_of_comp
      ((hc.contMDiffAt (hZ.mem_nhds hp)).mdifferentiableAt (by simp)) ?_
    rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
    have hev : (fun y => (c y : EuclideanSpace ℝ (Fin 3))) =ᶠ[𝓝 p] χ := by
      filter_upwards [hZ.mem_nhds hp] with y hy
      exact hcχ y hy
    rw [hev.fderiv_eq]
    exact hχdet p hp

end Skein
