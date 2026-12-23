/-
The paths of a balanced diagram are joined through the complex structure.
-/
import Canon.Lemmas.FloerAnalysis.CONT.JoiningFamily
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.Families
import Canon.Lemmas.Sutured.Orientations.TamedPaths
import Canon.Lemmas.Sutured.Orientations.JoiningPaths.Basic

/-!
# Joining the paths of the data of a balanced diagram

A path of the data scales continuously down to the path that is the complex structure, so that
path belongs to the data and any two paths are joined through it.

## Main results

* `Sutured.SurfaceFloerData.exists_path_eq_I`: the complex structure is a path.
* `Sutured.SurfaceFloerData.exists_joiningPath`: two paths are joined.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis

noncomputable section

namespace Sutured.SurfaceFloerData

open FloerAnalysis.Orientation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface]
  (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper))

/-- The complex structure of the symmetric product is a path of the data. -/
theorem exists_path_eq_I : ∃ J ∈ T.paths, ∀ (s : ℝ) (q : D.SymProduct) (v : Fin D.size → ℂ),
    J s q v = (Complex.I • v : Fin D.size → ℂ) := by
  obtain ⟨J₀, ⟨-, -, -, hdiag, -⟩, -⟩ := T.exists_isNearlySymmetric
  exact ⟨_, ⟨nearlySymmetricPaths_structures.symm.subset
    (ComplexStructurePath.isNearlySymmetricPathFor_smul_I hdiag T.metric), fun _ => rfl⟩,
    fun _ _ _ => rfl⟩

variable {T}

/-- Scaling a path of the data by one gives it back. -/
theorem scaledPath_one {J : EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) D.SymProduct}
    (hJ : J ∈ T.paths) : Scaling.scaledPath (fun _ _ => (1 : ℝ)) J = J := by
  funext s x
  rw [hJ.2 s]
  set s₀ : ℝ := (projIcc 0 1 zero_le_one s : ℝ)
  obtain ⟨β, hβ, -⟩ := (isTamedPath hJ).exists_form x
  have h := hβ s₀ (projIcc 0 1 zero_le_one s).2
  show Scaling.scaleToI 1 (Scaling.modelMap (J s x)) = _
  rw [congrFun (hJ.2 s) x]
  exact Scaling.scaleToI_one h.sq (h.isUnit (right_mem_Icc.2 zero_le_one)).1

/-- **Two paths of the data are joined** by a continuous family of paths of the data. -/
theorem exists_joiningPath {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) D.SymProduct}
    (h₀ : J₀ ∈ T.paths) (h₁ : J₁ ∈ T.paths) :
    ∃ K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) D.SymProduct,
      (∀ τ ∈ Icc (0 : ℝ) 1, K τ ∈ T.paths) ∧ ContinuousOn K (Icc 0 1) ∧ K 0 = J₀ ∧ K 1 = J₁ := by
  classical
  have h01 : ∀ t, Real.smoothTransition t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  let K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) D.SymProduct := fun τ =>
    if τ ≤ 1 / 2 then Scaling.scaledPath (fun _ _ => Real.smoothTransition (1 - 2 * τ)) J₀
    else Scaling.scaledPath (fun _ _ => Real.smoothTransition (2 * τ - 1)) J₁
  refine ⟨K, fun τ _ => ?_, Continuous.continuousOn ?_, ?_, ?_⟩
  · by_cases hτ : τ ≤ 1 / 2
    · rw [show K τ = _ from if_pos hτ]; exact scaledPath_mem_paths h₀ (h01 _)
    · rw [show K τ = _ from if_neg hτ]; exact scaledPath_mem_paths h₁ (h01 _)
  · refine continuous_if_le continuous_id continuous_const
      ((isTamedPath h₀).continuous_scaledPath.comp
        (continuous_const.sub (continuous_const.mul continuous_id))).continuousOn
      ((isTamedPath h₁).continuous_scaledPath.comp
        ((continuous_const.mul continuous_id).sub continuous_const)).continuousOn fun τ hτ => ?_
    funext s x
    simp [Scaling.scaledPath, show τ = 1 / 2 from hτ, Scaling.scaleToI_zero,
      Real.smoothTransition.zero_of_nonpos le_rfl]
    rfl
  · refine (if_pos (show (0 : ℝ) ≤ 1 / 2 by norm_num) : K 0 = _).trans ?_
    rw [mul_zero, sub_zero, Real.smoothTransition.one_of_one_le le_rfl]
    exact scaledPath_one h₀
  · refine (if_neg (show ¬(1 : ℝ) ≤ 1 / 2 by norm_num) : K 1 = _).trans ?_
    rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num, Real.smoothTransition.one_of_one_le le_rfl]
    exact scaledPath_one h₁

end Sutured.SurfaceFloerData

end
