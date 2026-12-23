import Canon.Lemmas.Geometry.Conifold.HolomorphicVolume
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# The standard holomorphic volume form as a smooth form

The standard holomorphic volume form of the resolved conifold is the restriction of a smooth
alternating form of the ambient space.
-/

open ConifoldTransition Function
open scoped Matrix ContDiff

noncomputable section

namespace StatementNotions.HolomorphicVolumeForm

/-- A family of alternating maps on a finite-dimensional space is smooth when its values are. -/
theorem contDiff_of_apply {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {k : ℕ}
    {F : E → V [⋀^Fin k]→L[ℝ] ℂ} (h : ∀ v : Fin k → V, ContDiff ℝ ∞ fun y => F y v) :
    ContDiff ℝ ∞ F := by
  let b := Module.finBasis ℝ V
  let val : (V [⋀^Fin k]→L[ℝ] ℂ) →L[ℝ] (Fin k → Fin (Module.finrank ℝ V)) → ℂ :=
    ContinuousLinearMap.pi fun l => ContinuousAlternatingMap.apply ℝ V ℂ fun i => b (l i)
  have hinj : Function.Injective val := fun M N hMN =>
    ContinuousAlternatingMap.toContinuousMultilinearMap_injective
      (ContinuousMultilinearMap.toMultilinearMap_injective
        (Module.Basis.ext_multilinear (fun _ => b) fun l => congrFun hMN l))
  obtain ⟨L, hL⟩ := val.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hinj)
  have hF : F = fun y => LinearMap.toContinuousLinearMap L (val (F y)) :=
    funext fun y => (DFunLike.congr_fun hL (F y)).symm
  rw [hF]
  exact (LinearMap.toContinuousLinearMap L).contDiff.comp (contDiff_pi.2 fun l => h _)

/-- The ordered term of the standard holomorphic volume form. -/
def orderedTerm (x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) :
    MultilinearMap ℝ (fun _ : Fin 3 => (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) ℂ :=
  MultilinearMap.mk' (fun v => (lineProjection x.1 *ᵥ fun i => (v 1).2 i 0) ⬝ᵥ
      ((!![0, 1; -1, 0] * lineProjectionDeriv (v 0).1) *ᵥ
        (lineProjection x.1 *ᵥ fun i => (v 2).2 i 1)))
    (fun m i a b => by
      fin_cases i <;> simp [lineProjectionDeriv, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.mul_apply] <;> ring)
    (fun m i c a => by
      fin_cases i <;> simp [lineProjectionDeriv, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.mul_apply] <;> ring)

/-- The alternating sum of the ordered terms is the standard holomorphic volume form. -/
theorem alternatization_orderedTerm (x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ))
    (v : Fin 3 → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) :
    MultilinearMap.alternatization (orderedTerm x) v = holomorphicVolume x v := by
  rw [MultilinearMap.alternatization_apply, holomorphicVolume]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  rfl

/-- The standard holomorphic volume form as a form of the ambient space. -/
def standardVolume (x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) :
    ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 3]→L[ℝ] ℂ where
  toMultilinearMap := (MultilinearMap.alternatization (orderedTerm x)).toMultilinearMap
  cont := (continuous_holomorphicVolume.comp (continuous_const (y := x).prodMk continuous_id)).congr
    fun v => (alternatization_orderedTerm x v).symm
  map_eq_zero_of_eq' := (MultilinearMap.alternatization (orderedTerm x)).map_eq_zero_of_eq'

theorem standardVolume_apply (x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ))
    (v : Fin 3 → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) :
    standardVolume x v = holomorphicVolume x v :=
  alternatization_orderedTerm x v

/-- The standard holomorphic volume form is smooth. -/
theorem contDiff_standardVolume : ContDiff ℝ ∞ standardVolume := by
  refine contDiff_of_apply fun v => ?_
  simp only [standardVolume_apply]
  unfold holomorphicVolume lineProjection
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply]
  simp
  have h : ∀ k, ContDiff ℝ ∞ fun x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) => ((x.1 k : ℝ) : ℂ) :=
    fun k => Complex.ofRealCLM.contDiff.comp ((contDiff_apply ℝ ℝ k).comp contDiff_fst)
  fun_prop

end StatementNotions.HolomorphicVolumeForm
