/-
The isometries of the upper half-plane that preserve its orientation.
-/
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Teichmuller.Penner.IsometryPlane
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Orientations and isometries of the upper half-plane

A real matrix that acts on the upper half-plane preserves the orientation exactly when its
determinant is positive.  So a covering transformation of a map from the upper half-plane to an
orientable surface has positive determinant.

* `Teichmuller.preservesAt_smul`, `Teichmuller.preservesAt_neg_smul`: the sign of the determinant
  decides whether the matrix preserves the orientation.
* `Teichmuller.det_pos_of_comp_smul`: covering transformations of orientable surfaces.
-/

open UpperHalfPlane Filter
open scoped Manifold ContDiff Topology MatrixGroups

noncomputable section

namespace Teichmuller

/-- The derivative of the action of a real matrix on the upper half-plane. -/
theorem hasMFDerivAt_smul (g : GL (Fin 2) ℝ) (z : ℍ) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℍ => g • w) z (smulFDeriv g z) := by
  refine ⟨(continuous_const_smul g).continuousAt, ?_⟩
  simp only [mfld_simps]
  refine ((hasStrictFDerivAt_smul g z).hasFDerivAt.congr_of_eventuallyEq ?_).hasFDerivWithinAt
  filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ, ℂ)) z] with w hw
  have h : ((extChartAt 𝓘(ℝ, ℂ) z).symm w : ℂ) = w := (extChartAt 𝓘(ℝ, ℂ) z).right_inv hw
  have hw' : (extChartAt 𝓘(ℝ, ℂ) z).symm w = ofComplex w :=
    (ofComplex_apply _).symm.trans (congrArg ofComplex h)
  exact congrArg (fun u : ℍ => ((g • u : ℍ) : ℂ)) hw'

/-- The upper half-plane is a real surface. -/
theorem isManifold_real {n : WithTop ℕ∞} : IsManifold 𝓘(ℝ, ℂ) n ℍ :=
  isOpenEmbedding_coe.isManifold_singleton

attribute [local instance] isManifold_real

/-- The orientations of the upper half-plane are constant. -/
theorem toFun_eq_toFun (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℍ) (z w : ℍ) :
    (o.toFun z : Orientation ℝ ℂ (Fin (Module.finrank ℝ ℂ))) = o.toFun w := by
  have : ContractibleSpace ℍ := inferInstance
  let c : Manifold.Orientation 𝓘(ℝ, ℂ) ℍ :=
    { toFun := fun _ => o.toFun z
      locally_const := fun x₀ => .of_forall fun x => ⟨LinearEquiv.refl ℝ ℂ, fun v =>
        (tangentCoordChange_self (I := 𝓘(ℝ, ℂ)) (x := x₀) (z := x) (v := v) (by simp)).symm,
        DFunLike.congr_fun (_root_.Orientation.map_refl (R := ℝ) (M := ℂ) _) _⟩ }
  rcases o.eq_or_eq_neg c with h | h
  · exact (congrArg (fun o : Manifold.Orientation 𝓘(ℝ, ℂ) ℍ => o.toFun z) h).trans
      (congrArg (fun o : Manifold.Orientation 𝓘(ℝ, ℂ) ℍ => o.toFun w) h).symm
  · exact (congrArg (fun o : Manifold.Orientation 𝓘(ℝ, ℂ) ℍ => o.toFun z) h).trans
      (congrArg (fun o : Manifold.Orientation 𝓘(ℝ, ℂ) ℍ => o.toFun w) h).symm

/-- A matrix of positive determinant preserves the orientations of the upper half-plane. -/
theorem preservesAt_smul (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℍ) {g : GL (Fin 2) ℝ}
    (hg : 0 < g.det.val) (z : ℍ) : o.PreservesAt o (fun w : ℍ => g • w) z := by
  refine Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl
    (toFun_eq_toFun o _ _) (hasMFDerivAt_smul g z).mfderiv ?_
  have h := det_smulFDeriv g z
  rw [ContinuousLinearMap.det] at h
  rw [h, sign_pos hg]
  have := denom_ne_zero g z
  have := hg.ne'
  simp
  positivity

/-- A matrix of negative determinant reverses the orientations of the upper half-plane. -/
theorem preservesAt_neg_smul (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℍ) {g : GL (Fin 2) ℝ}
    (hg : g.det.val < 0) (z : ℍ) : o.PreservesAt (-o) (fun w : ℍ => g • w) z := by
  refine Manifold.Orientation.preservesAt_neg_of_det_mfderiv_neg rfl
    (toFun_eq_toFun o _ _) (hasMFDerivAt_smul g z).mfderiv ?_
  have h := det_smulFDeriv g z
  rw [ContinuousLinearMap.det] at h
  have h1 : 0 < g.det.val ^ 2 / ‖denom g z‖ ^ 4 :=
    div_pos (by have := hg.ne; positivity) (pow_pos (norm_pos_iff.2 (denom_ne_zero g z)) 4)
  rw [h, sign_neg hg]
  simpa [neg_div] using h1

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) 1 S] {p : ℍ → S}

/-- A covering transformation of an orientable surface has positive determinant. -/
theorem det_pos_of_comp_smul (o : Manifold.Orientation (𝓡 2) S)
    (hp : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) 1 p)
    (hbij : ∀ z, Function.Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) p z)) {g : GL (Fin 2) ℝ}
    (hg : ∀ z, p (g • z) = p z) : 0 < g.det.val := by
  refine (g.det_ne_zero.lt_or_gt).resolve_left fun hneg => ?_
  have hpo := Manifold.Orientation.preserves_comap o p hp hbij
  have h := (hpo (g • I)).neg_neg.comp (preservesAt_neg_smul _ hneg I)
    (hp.mdifferentiableAt one_ne_zero) (hasMFDerivAt_smul g I).mdifferentiableAt
  rw [show p ∘ (fun w : ℍ => g • w) = p from funext hg] at h
  exact (hpo I).not_neg h

end Teichmuller
