/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.PlaneChartBand

/-!
# Maps into a thickened surface with global plane coordinates

Let `par`, `pl` be global plane coordinates of a surface `S` (`Skein.IsPlaneCoordinates`).  A map
`a` into the thickened surface `S × ℝ` has the plane coordinates `pl (a p).1` and the height
`(a p).2`.  This file reads the injectivity of its differential in the plane: on an arbitrary
set of a normed space, so that the statement applies to strips and to rectangles.

## Main statement

* `Skein.IsPlaneCoordinates.eq_zero_of_fderivWithin_pl_eq_zero`: if the differential of a map
  into the thickened surface is injective, the differentials of its plane coordinates and of
  its height have no common kernel.
-/

open scoped Manifold

noncomputable section

namespace Skein

namespace IsPlaneCoordinates

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {K D : Set (EuclideanSpace ℝ (Fin 2))} {par : EuclideanSpace ℝ (Fin 2) → S}
  {pl : S → EuclideanSpace ℝ (Fin 2)}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {T : Set E₁}

/-- **An injective differential read in the plane.**  If the differential, within a set, of a
map into the thickened surface is injective at a point, the differentials of its plane
coordinates and of its height have no common kernel there. -/
theorem eq_zero_of_fderivWithin_pl_eq_zero (hc : IsPlaneCoordinates K D par pl) {a : E₁ → S × ℝ}
    {p : E₁} (hda : MDifferentiableWithinAt 𝓘(ℝ, E₁) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) a T p)
    (hT : UniqueDiffWithinAt ℝ T p)
    (hinj : Function.Injective (mfderivWithin 𝓘(ℝ, E₁) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) a T p)) (v : E₁)
    (h1 : fderivWithin ℝ (fun q => pl (a q).1) T p v = 0)
    (h2 : fderivWithin ℝ (fun q => (a q).2) T p v = 0) : v = 0 := by
  have hpl : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) pl (a p).1 :=
    (hc.contMDiff_pl (a p).1).mdifferentiableAt (by simp)
  have hfst : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) (Prod.fst : S × ℝ → S) (a p) :=
    mdifferentiableAt_fst
  have hcomp : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (pl ∘ Prod.fst) (a p) := hpl.comp (a p) hfst
  have hsnd : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (Prod.snd : S × ℝ → ℝ) (a p) :=
    mdifferentiableAt_snd
  have hU : UniqueMDiffWithinAt 𝓘(ℝ, E₁) T p := hT.uniqueMDiffWithinAt
  have e1 := mfderiv_comp_mfderivWithin p hcomp hda hU
  rw [mfderivWithin_eq_fderivWithin] at e1
  have e2 := mfderiv_comp_mfderivWithin p hsnd hda hU
  rw [mfderivWithin_eq_fderivWithin] at e2
  set w := mfderivWithin 𝓘(ℝ, E₁) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) a T p v with hw
  have k1 : mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) pl (a p).1 w.1 = 0 := by
    have e1' : fderivWithin ℝ (fun q => pl (a q).1) T p v = _ := DFunLike.congr_fun e1 v
    rw [e1', mfderiv_comp (a p) hpl hfst, mfderiv_fst] at h1
    exact h1
  have k2 : w.2 = 0 := by
    have e2' : fderivWithin ℝ (fun q => (a q).2) T p v = _ := DFunLike.congr_fun e2 v
    rw [e2', mfderiv_snd] at h2
    exact h2
  have k3 : w.1 = 0 := by
    apply hc.injective_mfderiv_pl (a p).1
    rw [k1]
    exact (map_zero _).symm
  have k4 : w = 0 := Prod.ext k3 k2
  apply hinj
  rw [← hw, k4]
  exact (map_zero _).symm

end IsPlaneCoordinates

end Skein
