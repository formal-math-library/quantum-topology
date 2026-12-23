/-
The curvatures of smooth families of connections, for moving frames.
-/
import Mathlib.LinearAlgebra.CrossProduct
import Canon.Lemmas.SeibergWitten.LargeField.FrameFamily

/-!
# Curvatures and covariant derivatives of smooth families

Let the frames of a three-manifold and the spin-c structures depend smoothly on a parameter.  Then
the curvatures of a smooth family of connections, and the covariant derivatives of a smooth family
of spinors, are smooth families.

## Main results

* `SeibergWitten.LargeField.IsFrameFamily.starCurvature`: the curvatures.
* `SeibergWitten.LargeField.IsFrameFamily.spinorDeriv`: the covariant derivatives.
-/

open scoped ContDiff Manifold Quaternion
open Manifold FurtherProofs.MonopoleKnot Set

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e : W → Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : ∀ w, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e w) univ}
  {u : W → (x : Y) → TangentSpace (𝓡 3) x} {a : W → Y → Fin 3 → ℝ} {φ : W → Y → ℍ[ℝ]}
  (hE : IsFrameFamily e) (hdir : IsSmoothFunctionFamily fun w => direction (he w) (u w))
  (ha : IsSmoothFunctionFamily a)

include hE hdir ha

/-- The curvatures of a smooth family of connections. -/
theorem IsFrameFamily.starCurvature :
    IsSmoothFunctionFamily fun w => MonopoleFloer.starCurvature (he w) (u w) (a w) := by
  have hi {f : W → Y → Fin 3 → ℝ} (hf : IsSmoothFunctionFamily f) (i : Fin 3) :
      IsSmoothFunctionFamily fun w y => f w y i :=
    hf.clm_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i)
  have hd (i j : Fin 3) := hi (hE.frameDeriv hdir i) j
  have h1 (k : Fin 3) (i j : Fin 3) := ((hd (k + 1) i).smul (hd (k + 2) j)).sub
    ((hd (k + 1) j).smul (hd (k + 2) i))
  refine contMDiff_pi_space.2 fun k => ((((hE.frameDeriv (hi ha (k + 2)) (k + 1)).sub
    (hE.frameDeriv (hi ha (k + 1)) (k + 2))).sub (.sum (s := Finset.univ) fun j =>
      (hE.structureFunction he (k + 1) (k + 2) j).smul (hi ha j))).sub
        ((((hi hdir 0).smul (h1 k 1 2)).add ((hi hdir 1).smul (h1 k 2 0))).add
          ((hi hdir 2).smul (h1 k 0 1)))).congr fun p => ?_
  simp [MonopoleFloer.starCurvature, curvature, dotProduct, cross_apply, Fin.sum_univ_three]

/-- The covariant derivatives of a smooth family of spinors. -/
theorem IsFrameFamily.spinorDeriv (hφ : IsSmoothFunctionFamily φ) (i : Fin 3) :
    IsSmoothFunctionFamily fun w y => SeibergWitten.spinorDeriv (he w) (u w) y (a w y) (φ w y)
      (fun j => Manifold.frameDeriv (e w) j (φ w) y) i := by
  have hN : IsSmoothFunctionFamily fun w y => imQ (direction (he w) (u w) y) :=
    hdir.clm_comp imQCLM
  have hm {f g : W → Y → ℍ[ℝ]} (hf : IsSmoothFunctionFamily f) (hg : IsSmoothFunctionFamily g) :
      IsSmoothFunctionFamily fun w y => f w y * g w y :=
    isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hf hg
  refine ((((hE.frameDeriv hφ i).add ((hm (hE.spinCoeff he i) hφ).const_smul (1 / 2))).sub
    ((hm (hm hφ (hE.frameDeriv hN i)) hN).const_smul (1 / 2))).sub
      (((ha.clm_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i)).const_smul
        (1 / 2)).smul (hm hφ hN))).congr fun p => ?_
  simp only [SeibergWitten.spinorDeriv, ContinuousLinearMap.proj_apply, smul_eq_mul, div_eq_inv_mul,
    mul_one]

/-- The values of the Dirac operators. -/
theorem IsFrameFamily.dirac (hφ : IsSmoothFunctionFamily φ) :
    IsSmoothFunctionFamily fun w y => SeibergWitten.dirac (he w) (u w) y (a w y) (φ w y)
      fun j => Manifold.frameDeriv (e w) j (φ w) y :=
  .sum (s := Finset.univ) fun i => (hE.spinorDeriv hdir ha hφ i).clm_comp
    (ContinuousLinearMap.mul ℝ ℍ[ℝ] (imQ (Pi.single i 1)))


end SeibergWitten.LargeField
