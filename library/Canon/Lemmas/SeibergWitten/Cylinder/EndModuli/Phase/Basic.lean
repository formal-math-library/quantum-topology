/-
First lemmas: phases and compositions of conjugations.
-/
import Canon.Lemmas.SeibergWitten.ConjugationChain
import Canon.Lemmas.SeibergWitten.DirectionHomotopy
import Canon.Lemmas.SeibergWitten.Reduction.Conjugation.Basic

/-!
# Phases and compositions of conjugations: first lemmas
-/

open scoped Manifold ContDiff Topology Quaternion Matrix
open Set Filter Quaternion Manifold

noncomputable section

namespace SeibergWitten.Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u u' : (x : M) → TangentSpace I x}

/-- The trivial conjugation does not move the one-form. -/
theorem conjugationForm_one (x : M) :
    conjugationForm he u (fun _ => (1 : ℍ[ℝ])) x = 0 := by
  funext i
  simp [conjugationForm, mulFrameVec, frameDeriv_fun_const, imVec, dotProduct,
    Fin.sum_univ_three]

/-- A smooth unit combination of the frame has itself as direction. -/
theorem exists_field_direction {v : M → Fin 3 → ℝ} (hv : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
    (hv1 : ∀ x, v x ⬝ᵥ v x = 1) (he : IsLocalFrameOn I E ∞ e univ) :
    ∃ w : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => (⟨x, w x⟩ : TangentBundle I M)) ∧ (∀ x, w x ≠ 0) ∧
        direction he w = v := by
  classical
  have hcoeff : ∀ x j, he.coeff j x (∑ k, v x k • e k x) = v x j := fun x j => by
    rw [map_sum, Finset.sum_eq_single j]
    · rw [map_smul, he.coeff_self (mem_univ x), if_pos rfl, smul_eq_mul, mul_one]
    · intro k _ hk
      rw [map_smul, he.coeff_self (mem_univ x), if_neg hk, smul_zero]
    · simp
  have hdir : direction he (fun x => ∑ k, v x k • e k x) = v := funext fun x => by
    unfold direction
    simp only [hcoeff]
    have h1 : ∑ j, v x j ^ 2 = 1 := by rw [← dotProduct_self_eq_sum_sq, hv1]
    rw [h1, Real.sqrt_one, inv_one, one_smul]
  refine ⟨fun x => ∑ k, v x k • e k x, ?_, fun x hx => ?_, hdir⟩
  · exact ContMDiff.sum_section fun k _ =>
      (contMDiff_pi_space.1 hv k).smul_section (contMDiff_totalSpace_of_isLocalFrameOn he k)
  · have h0 : v x = 0 := funext fun j => by
      rw [← hcoeff x j, show ∑ k, v x k • e k x = 0 from hx, map_zero]
      rfl
    have := hv1 x
    rw [h0] at this
    simp at this

end SeibergWitten.Cylinder
