/-
Representations carried to a fusion from its second factor.
-/
import Canon.Lemmas.VonNeumann.AdjunctionExpectation

/-!
# Representations on the second factor of a fusion

A normal representation on the second factor that commutes with the left action gives a normal
representation on the fusion.

## Main results

* `VonNeumannAlgebra.RelativeTensorProduct.exists_rep_second`: this representation.
-/

universe u

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra.RelativeTensorProduct

variable {H₀ H K L : Type u} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {P : VonNeumannAlgebra L}
  {S : StandardForm N} {X : Bimodule M N} {Y : Bimodule N P} (F : RelativeTensorProduct S X Y)

/-- **A representation on the second factor acts on the fusion.** -/
theorem exists_rep_second {Q : VonNeumannAlgebra H₀}
    (π : Q.toStarSubalgebra →⋆ₐ[ℂ] (Y.space →L[ℂ] Y.space)) (hπ : IsNormalMap fun a => π a)
    (hc : ∀ a n, π a ∘L Y.left n = Y.left n ∘L π a) :
    ∃ Φ : Q.toStarSubalgebra →⋆ₐ[ℂ] (F.toBimodule.space →L[ℂ] F.toBimodule.space),
      IsNormalMap (fun a => Φ a) ∧ ∀ a ξ η, Φ a (F.tmul ξ η) = F.tmul ξ (π a η) := by
  let Φ : Q.toStarSubalgebra →⋆ₐ[ℂ] (F.toBimodule.space →L[ℂ] F.toBimodule.space) :=
    { toFun := fun a => F.mapSecond F (π a) (hc a)
      map_one' := F.ext_tmul fun ξ η => by simp
      map_mul' := fun a b => F.ext_tmul fun ξ η => by simp [mul_apply_eq_comp]
      map_zero' := F.ext_tmul fun ξ η => by
        rw [mapSecond_tmul, map_zero, zero_apply]
        exact (F.tmulₗ ξ).map_zero
      map_add' := fun a b => F.ext_tmul fun ξ η => by
        simp only [mapSecond_tmul, add_apply, map_add, F.tmul_add]
      commutes' := fun c => F.ext_tmul fun ξ η => by
        simp [Algebra.algebraMap_eq_smul_one, F.tmul_smul]
      map_star' := fun a => ((F.adjoint_mapSecond (π a) (hc a) (fun n => by
        rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star]
        exact hc (star a) n)).trans
          (F.mapSecond_congr (by rw [← ContinuousLinearMap.star_eq_adjoint, map_star]) _ _)).symm }
  refine ⟨Φ, isNormalMap_of_dense _ (fun a => norm_starAlgHom_le Φ a) F.dense_span
    fun a ha v hv w hw => ?_, fun a ξ η => F.mapSecond_tmul F _ _ ξ η⟩
  obtain ⟨⟨ξ', η'⟩, rfl⟩ := hv
  obtain ⟨⟨ξ, η⟩, rfl⟩ := hw
  show Tendsto (fun b => ⟪F.tmul ξ η, F.mapSecond F (π b) (hc b) (F.tmul ξ' η')⟫_ℂ) _
    (𝓝 ⟪F.tmul ξ η, F.mapSecond F (π a) (hc a) (F.tmul ξ' η')⟫_ℂ)
  simp only [mapSecond_tmul, F.inner_tmul]
  simp only [← ContinuousLinearMap.adjoint_inner_left (Y.left (StandardForm.innerN ξ ξ'))]
  exact ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1 (hπ.2 a ha) η'
    (ContinuousLinearMap.adjoint (Y.left (StandardForm.innerN ξ ξ')) η)

end VonNeumannAlgebra.RelativeTensorProduct
