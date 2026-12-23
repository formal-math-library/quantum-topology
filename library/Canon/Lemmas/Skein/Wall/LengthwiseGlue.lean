/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Bands glued from lengthwise pieces

A band which is glued from pieces of other bands, each run through by an affine change of the
lengthwise variable, is smooth and an immersion wherever the pieces are: both properties are
local, and an affine change of the lengthwise variable is a diffeomorphism of the plane.

## Main results

* `Skein.KRel.contMDiffWithinAt_of_eventually_lengthwise`: a map which agrees near a point of a
  set `R`, within `R`, with `x ↦ A (α x.1 + β, x.2)` is smooth within `R` at the point if `A`
  is smooth within a set which contains the images of these points.
* `Skein.KRel.injective_mfderivWithin_of_eventually_lengthwise`: its differential within `R` is
  injective if that of `A` is and `α ≠ 0`.
-/

open scoped Manifold ContDiff Topology
open Set Function

namespace Skein.KRel

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {M : Type*} [TopologicalSpace M] [ChartedSpace G M]
  {A b : ℝ × ℝ → M} {D R : Set (ℝ × ℝ)} {p : ℝ × ℝ} {α β : ℝ}

private theorem contDiff_lengthwise (α β : ℝ) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ => (α * x.1 + β, x.2) := by
  fun_prop

/-- A map which agrees near the point `p` of `R`, within `R`, with the map `A` after an affine
change of the lengthwise variable is smooth within `R` at `p` if `A` is smooth, within a set
which contains the images of these points, at the image of `p`. -/
theorem contMDiffWithinAt_of_eventually_lengthwise
    (hA : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) J ∞ A D (α * p.1 + β, p.2)) (hp : p ∈ R)
    (heq : ∀ᶠ x in 𝓝[R] p, (α * x.1 + β, x.2) ∈ D ∧ b x = A (α * x.1 + β, x.2)) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) J ∞ b R p := by
  obtain ⟨U, hU, hUR⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 heq
  have hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun x : ℝ × ℝ => (α * x.1 + β, x.2) :=
    (contDiff_lengthwise α β).contMDiff
  have h1 : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) J ∞ (A ∘ fun x : ℝ × ℝ => (α * x.1 + β, x.2))
      (R ∩ U) p :=
    hA.comp p hφ.contMDiffAt.contMDiffWithinAt fun x hx => (hUR ⟨hx.2, hx.1⟩).1
  have h2 : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) J ∞ b (R ∩ U) p :=
    h1.congr (fun x hx => (hUR ⟨hx.2, hx.1⟩).2) (hUR ⟨mem_of_mem_nhds hU, hp⟩).2
  exact (contMDiffWithinAt_inter hU).1 h2

/-- A map which agrees near the point `p` of `R`, within `R`, with the map `A` after an affine
change of the lengthwise variable has an injective differential within `R` at `p` if the
differential of `A`, within a set which contains the images of these points, is injective at
the image of `p`. -/
theorem injective_mfderivWithin_of_eventually_lengthwise (hα : α ≠ 0)
    (hA : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) J ∞ A D (α * p.1 + β, p.2))
    (hAd : Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) J A D (α * p.1 + β, p.2))) (hp : p ∈ R)
    (hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) R p)
    (heq : ∀ᶠ x in 𝓝[R] p, (α * x.1 + β, x.2) ∈ D ∧ b x = A (α * x.1 + β, x.2)) :
    Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) J b R p) := by
  obtain ⟨U, hU, hUR⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 heq
  have hφ : ContDiff ℝ ∞ fun x : ℝ × ℝ => (α * x.1 + β, x.2) := contDiff_lengthwise α β
  have hφd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
      (fun x : ℝ × ℝ => (α * x.1 + β, x.2)) p :=
    hφ.contMDiff.mdifferentiableAt (by simp)
  have hu' : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (R ∩ U) p := hu.inter hU
  -- the differential of the change of the lengthwise variable is injective
  have hinj : Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
      (fun x : ℝ × ℝ => (α * x.1 + β, x.2)) (R ∩ U) p) := by
    rw [mfderivWithin_eq_mfderiv hu' hφd, mfderiv_eq_fderiv]
    have hd : HasFDerivAt (fun x : ℝ × ℝ => (α * x.1 + β, x.2))
        ((α • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
      refine HasFDerivAt.prodMk ?_ hasFDerivAt_snd
      exact (hasFDerivAt_fst.const_mul α).add_const β
    rw [hd.fderiv]
    rintro ⟨v₁, v₂⟩ ⟨w₁, w₂⟩ hvw
    have e1 : α * v₁ = α * w₁ := congrArg Prod.fst hvw
    have e2 : v₂ = w₂ := congrArg Prod.snd hvw
    exact Prod.ext (mul_left_cancel₀ hα e1) e2
  have hcomp := mfderivWithin_comp (I'' := J) (g := A) (u := D)
    (f := fun x : ℝ × ℝ => (α * x.1 + β, x.2)) (s := R ∩ U) (x := p)
    (hA.mdifferentiableWithinAt (by simp)) hφd.mdifferentiableWithinAt
    (fun x hx => (hUR ⟨hx.2, hx.1⟩).1) hu'
  have hcongr : mfderivWithin 𝓘(ℝ, ℝ × ℝ) J b (R ∩ U) p =
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) J (A ∘ fun x : ℝ × ℝ => (α * x.1 + β, x.2)) (R ∩ U) p :=
    mfderivWithin_congr (fun x hx => (hUR ⟨hx.2, hx.1⟩).2) (hUR ⟨mem_of_mem_nhds hU, hp⟩).2
  rw [← mfderivWithin_inter hU, hcongr, hcomp]
  exact hAd.comp hinj

end Skein.KRel
