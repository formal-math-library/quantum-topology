/-
The orientation of the real line and the segment `[0, 1]` in it.
-/
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Interval
import Canon.Manifold.Orientation.Interval
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# The oriented real line

* `Manifold.lineOrientation`: the orientation of the real line for which `1` is positive.
* `Manifold.Orientation.preservesAt_subtypeVal_icc`: the inclusion of `[0, 1]` preserves
  orientation away from the right end point.
* `Manifold.Orientation.preservesAt_projIcc`: the projection of the line onto `[0, 1]` preserves
  orientation at the points strictly between `0` and `1`.
-/

open Set Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- The orientation of the real line for which `1` is positive. -/
abbrev lineOrientation : Orientation 𝓘(ℝ, ℝ) ℝ :=
  Orientation.ofModel 𝓘(ℝ, ℝ)
    ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation

/-- The inclusion of the segment `[0, 1]` into the real line preserves orientation at every
point other than the right end point. -/
theorem Orientation.preservesAt_subtypeVal_icc {z : Icc (0 : ℝ) 1} (hz : (z : ℝ) < 1) :
    (Orientation.icc 0 1).PreservesAt lineOrientation (Subtype.val : Icc (0 : ℝ) 1 → ℝ) z := by
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  have hn' : finrank ℝ ℝ = 1 := finrank_self ℝ
  have hdet : (Basis.singleton (Fin 1) ℝ).det (fun i =>
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
        ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis i)) = 1 := by
    simp [Basis.det_apply, Matrix.det_unique, Basis.toMatrix_apply]
  refine Orientation.preservesAt_of_basis_det_pos hn hn'
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis (Basis.singleton (Fin 1) ℝ) (if_pos hz) rfl ?_
  rw [(hasMFDerivAt_subtypeVal_Icc_of_lt 0 1 hz).mfderiv]
  exact hdet.symm ▸ one_pos

/-- The projection of the real line onto the segment `[0, 1]` preserves orientation at the
points strictly between `0` and `1`. -/
theorem Orientation.preservesAt_projIcc {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    lineOrientation.PreservesAt (Orientation.icc 0 1) (Set.projIcc (0 : ℝ) 1 zero_le_one) t := by
  have hmem : Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds h0 h1
  have hev : (Subtype.val ∘ Set.projIcc (0 : ℝ) 1 zero_le_one) =ᶠ[𝓝 t] id := by
    filter_upwards [hmem] with s hs
    simp [Set.projIcc_of_mem _ hs]
  have hproj : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 1) 1 (Set.projIcc (0 : ℝ) 1 zero_le_one) t :=
    (contMDiffOn_projIcc t ⟨h0.le, h1.le⟩).contMDiffAt hmem
  have hval : (Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ) < 1 := by
    rw [Set.projIcc_of_mem _ ⟨h0.le, h1.le⟩]
    exact h1
  refine Orientation.PreservesAt.of_comp_left (g := Subtype.val)
    (Orientation.preservesAt_subtypeVal_icc hval) ?_
    ((contMDiff_subtypeVal_Icc (n := 1) _).mdifferentiableAt one_ne_zero)
    (hproj.mdifferentiableAt one_ne_zero)
  exact (Orientation.preservesAt_id lineOrientation t).congr_of_eventuallyEq hev.symm

end Manifold
