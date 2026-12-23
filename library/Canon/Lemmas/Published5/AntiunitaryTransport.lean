import Canon.Lemmas.VonNeumann.NormalHom.Basic
import Canon.Lemmas.VonNeumann.TransposeBimodule.Basic

/-!
# Transport of a right action along an antiunitary map

## Main results

* `VonNeumannAlgebra.exists_left_of_right`: an antiunitary map turns a right action into a left one.
-/

open scoped InnerProductSpace

namespace VonNeumannAlgebra

universe u

variable {H K L : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

/-- A normal right action on one space becomes a normal left action on another one through an
antiunitary map. -/
theorem exists_left_of_right {M : VonNeumannAlgebra H}
    (g : M.toStarSubalgebra →⋆ₐ[ℂ] (L →L[ℂ] L)ᵐᵒᵖ) (hg : IsNormalMap fun x => (g x).unop)
    (C : K ≃ₗᵢ⋆[ℂ] L) : ∃ f : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K),
      IsNormalMap (fun x => f x) ∧ ∀ x v, C (f x v) = (g (star x)).unop (C v) := by
  obtain ⟨j, hj⟩ := exists_conjugation L
  let U : K ≃ₗᵢ[ℂ] L := C.trans j
  refine ⟨U.symm.conjStarAlgEquiv.toStarAlgHom.comp ((transposeHom hj).comp g), ?_, fun x v => ?_⟩
  · have h := (IsNormalMap.transpose hj hg).compress U.toLinearIsometry.toContinuousLinearMap
      U.toLinearIsometry.norm_toContinuousLinearMap_le
    convert h using 2 with x
    refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    exact (U.inner_map_map _ _).symm.trans (congrArg (inner ℂ _) (U.apply_symm_apply _))
  · have h : ∀ w, U.symm (j w) = C.symm w := fun w =>
      U.injective ((U.apply_symm_apply _).trans (congrArg j (C.apply_symm_apply w).symm))
    refine (congrArg C (h _)).trans ((C.apply_symm_apply _).trans ?_)
    rw [map_star, MulOpposite.unop_star]
    exact congrArg (star (g x).unop : L →L[ℂ] L) (hj (C v))

end VonNeumannAlgebra
