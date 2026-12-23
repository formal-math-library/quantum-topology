/-
Functions on a product with bounded derivatives in two frames of a three-manifold.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CarriedDerivatives

/-!
# Bounded derivatives in another frame

The derivatives of functions on the product of a line and a closed three-manifold are taken along a
frame of the manifold. If all of them are bounded, then this holds for every frame.

## Main result

* `SeibergWitten.VortexSurface.HasBoundedDerivs.of_frame`
-/

open Manifold Set
open scoped ContDiff

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] {e e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- **Functions with bounded derivatives** in a frame of a closed manifold have bounded derivatives
in every frame. -/
theorem HasBoundedDerivs.of_frame {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → Y → V} (hf : HasBoundedDerivs e f)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ) : HasBoundedDerivs e' f :=
  hf.clm_comp_map he he' (j := id) contMDiff_id (R := fun y i k => he.coeff k y (e' i y))
    (fun i k => contMDiff_pi_space.1
      ((contMDiff_frame_coeff_totalSpace he).comp (contMDiffOn_univ.1 (he'.contMDiffOn i))) k)
    (fun y i => by
      rw [mfderiv_id]
      exact he.coeff_sum_eq (e' i) (mem_univ y))
    (c := fun _ => .id ℝ V) contMDiff_const

end SeibergWitten.VortexSurface
