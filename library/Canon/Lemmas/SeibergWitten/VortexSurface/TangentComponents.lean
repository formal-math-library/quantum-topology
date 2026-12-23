/-
The components of the derivatives of a surface in a framed product are continuous.
-/
import Canon.Lemmas.Manifold.FrameCoeff
import Canon.Lemmas.SeibergWitten.VortexSurface.PathDeriv

/-!
# Components of derivatives

Tangent vectors of the product of the line with a framed three-manifold are quaternions.  Those of
a smooth surface in the product depend continuously on the point.

## Main result

* `SeibergWitten.VortexSurface.continuousOn_of_mfderiv_eq`: the quaternions are continuous.
-/

open Manifold Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- **The components of the derivatives** of a smooth surface are continuous. -/
theorem continuousOn_of_mfderiv_eq (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℝ × Y}
    (hF : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ F U) {c : ℂ} {h : ℂ → ℍ[ℝ]}
    (hh : ∀ z ∈ U, mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z c = tangentVector e (F z) (h z)) :
    ContinuousOn h U := by
  have hd (z : ℂ) (hz : z ∈ U) : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z :=
    (hF.contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt (by simp)
  have hm (z : ℂ) (hz : z ∈ U) : tangentVector e (F z) (h z) =
      ((mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun z => (F z).1) U z c : ℝ),
        (mfderivWithin 𝓘(ℝ, ℂ) (𝓡 3) (fun z => (F z).2) U z c : EuclideanSpace ℝ (Fin 3))) := by
    rw [← hh z hz, mfderivWithin_of_isOpen hU hz, mfderivWithin_of_isOpen hU hz]
    exact DFunLike.congr_fun (mfderiv_prodMk (hd z hz).fst (hd z hz).snd) c
  have h1 : ContinuousOn (fun z => (h z).re) U := by
    have k1 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun z => (F z).1) U :=
      contMDiff_fst.comp_contMDiffOn hF
    have k2 := (contMDiffOn_iff_contDiffOn.1 k1).continuousOn_fderivWithin hU.uniqueDiffOn (by simp)
    refine (k2.clm_apply (continuousOn_const (c := c))).congr fun z hz => ?_
    refine (congrArg Prod.fst (hm z hz)).trans ?_
    rw [mfderivWithin_eq_fderivWithin]
    rfl
  have h2 : ContinuousOn (fun z k => he.coeff k (F z).2 (tangentVector e (F z) (h z)).2) U := by
    have k1 : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ (fun z => (F z).2) U := contMDiff_snd.comp_contMDiffOn hF
    have k2 : Continuous fun z : ℂ => (⟨z, c⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ) :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm.continuous.comp
        (continuous_id.prodMk continuous_const)
    refine ((contMDiff_frame_coeff_totalSpace he).continuous.comp_continuousOn
      ((k1.continuousOn_tangentMapWithin (by simp) hU.uniqueMDiffOn).comp k2.continuousOn
        fun z hz => hz)).congr fun z hz => ?_
    rw [hm z hz]
    rfl
  have h3 (z : ℂ) : (fun k => he.coeff k (F z).2 (tangentVector e (F z) (h z)).2) =
      ![(h z).imI, (h z).imJ, (h z).imK] := by
    have k1 : (tangentVector e (F z) (h z)).2 = (he.toBasisAt (mem_univ (F z).2)).equivFun.symm
        ![(h z).imI, (h z).imJ, (h z).imK] := by
      rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_three]
      simp only [he.toBasisAt_coe]
      rfl
    funext k
    rw [k1, IsLocalFrameOn.coeff, dif_pos (mem_univ _), Module.Basis.coord_apply]
    exact congrFun ((he.toBasisAt (mem_univ (F z).2)).equivFun.apply_symm_apply _) k
  rw [show (fun z k => he.coeff k (F z).2 (tangentVector e (F z) (h z)).2) = _ from funext h3] at h2
  have h4 (z : ℂ) : h z = ((h z).re : ℍ[ℝ]) + imQ ![(h z).imI, (h z).imJ, (h z).imK] := by
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  rw [funext h4]
  exact (Quaternion.continuous_coe.comp_continuousOn h1).add
    (imQCLM.continuous.comp_continuousOn h2)

end SeibergWitten.VortexSurface
