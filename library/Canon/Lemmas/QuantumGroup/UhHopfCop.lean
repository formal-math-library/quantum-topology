/-
The co-opposite Hopf structure of the h-adic quantum group.
-/
import Canon.Lemmas.Hadic.Antipode

/-!
# The co-opposite Hopf structure of `U_h(𝔤)`

The opposite coproduct `Δ' = τ ∘ Δ` of `QuantumGroup.UhB k C t`, for the flip `τ` of the
completed tensor square, is again coassociative and has the same counit, and the inverse of the
antipode is an antipode for it: `U_h(𝔤)` with `Δ'`, `ε` and `S⁻¹` is again a topological Hopf
algebra (`QuantumGroup.UhB.isAntipode_antipodeInv_cop`).

The antipode axiom for `S⁻¹` is deduced from the one for `S`: as `S` reverses products,
`S(S⁻¹(b) a) = S(a) b` and `S(b S⁻¹(a)) = a S(b)`, so `S` carries the two contractions of `Δ' x`
with `S⁻¹` to those of `Δ x` with `S`, which are `ε(x) 1 = S(ε(x) 1)`, and `S` is injective.
-/

open PowerSeries

namespace QuantumGroup.UhB

variable (k : Type*) [CommRing k] [Algebra ℚ k] {I : Type*} (C : CartanDatum I) (t : k⟦X⟧)

/-- The opposite coproduct `τ ∘ Δ` of `U_h(𝔤)` is coassociative. -/
theorem comul_cop_isCoassociative :
    Hadic.IsCoassociative k (UhB k C t)
      ((Hadic.completedTensorComm k (UhB k C t) (UhB k C t)).comp (comul k C t)) := by
  refine hom_ext (fun i => ?_) (fun i => ?_) fun i => ?_
  · simp only [AlgHom.comp_apply, comul_E, map_add, Hadic.completedTensorComm_tmul,
      Hadic.completedTensorMap_tmul, AlgHom.id_apply, comul_K, Hadic.add_tmul, Hadic.tmul_add,
      Hadic.completedTensorAssoc_tmul, map_one, ← Hadic.tmul_one_one, add_assoc]
  · simp only [AlgHom.comp_apply, comul_F, map_add, Hadic.completedTensorComm_tmul,
      Hadic.completedTensorMap_tmul, AlgHom.id_apply, comul_K_inv, Hadic.add_tmul,
      Hadic.tmul_add, Hadic.completedTensorAssoc_tmul, map_one, ← Hadic.tmul_one_one, add_assoc]
  · simp only [AlgHom.comp_apply, comul_H, map_add, Hadic.completedTensorComm_tmul,
      Hadic.completedTensorMap_tmul, AlgHom.id_apply, Hadic.add_tmul, Hadic.tmul_add,
      Hadic.completedTensorAssoc_tmul, map_one, ← Hadic.tmul_one_one, add_assoc]

/-- The counit on the first factor after the flip is the counit on the second factor. -/
theorem counitLeft_completedTensorComm
    (z : Hadic.completedTensor k (UhB k C t) (UhB k C t)) :
    counitLeft k C t (Hadic.completedTensorComm k (UhB k C t) (UhB k C t) z) =
      counitRight k C t z := by
  have h : (counitLeft k C t).toLinearMap ∘ₗ
      (Hadic.completedTensorComm k (UhB k C t) (UhB k C t)).toLinearMap =
        (counitRight k C t).toLinearMap :=
    Hadic.completedTensor_linearMap_ext k fun a b => by
      rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
        AlgHom.toLinearMap_apply, Hadic.completedTensorComm_tmul, counitLeft_tmul,
        counitRight_tmul]
  exact LinearMap.congr_fun h z

/-- The counit on the second factor after the flip is the counit on the first factor. -/
theorem counitRight_completedTensorComm
    (z : Hadic.completedTensor k (UhB k C t) (UhB k C t)) :
    counitRight k C t (Hadic.completedTensorComm k (UhB k C t) (UhB k C t) z) =
      counitLeft k C t z := by
  have h : (counitRight k C t).toLinearMap ∘ₗ
      (Hadic.completedTensorComm k (UhB k C t) (UhB k C t)).toLinearMap =
        (counitLeft k C t).toLinearMap :=
    Hadic.completedTensor_linearMap_ext k fun a b => by
      rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
        AlgHom.toLinearMap_apply, Hadic.completedTensorComm_tmul, counitLeft_tmul,
        counitRight_tmul]
  exact LinearMap.congr_fun h z

/-- The opposite coproduct `τ ∘ Δ` and the counit of `U_h(𝔤)` satisfy the bialgebra axioms. -/
theorem isBialgebra_cop :
    Hadic.IsBialgebra k ((Hadic.completedTensorComm k (UhB k C t) (UhB k C t)).comp (comul k C t))
      (counit k C t) :=
  Hadic.IsBialgebra.of_counitMaps k (comul_cop_isCoassociative k C t) (counitLeft k C t)
    (counitRight k C t) (counitLeft_tmul k C t) (counitRight_tmul k C t)
    (fun a => by
      rw [AlgHom.comp_apply, counitLeft_completedTensorComm]
      exact AlgHom.congr_fun (counitRight_comp_comul k C t) a)
    fun a => by
      rw [AlgHom.comp_apply, counitRight_completedTensorComm]
      exact AlgHom.congr_fun (counitLeft_comp_comul k C t) a

/-- `S(m'(τ z)) = m(z)` for the maps `m' : a ⊗̂ b ↦ S⁻¹(a) b` and `m : a ⊗̂ b ↦ S(a) b`. -/
theorem antipode_mulMap_antipodeInv_id_completedTensorComm
    (z : Hadic.completedTensor k (UhB k C t) (UhB k C t)) :
    antipode k C t (Hadic.mulMap k (antipodeInv k C t) LinearMap.id
        (Hadic.completedTensorComm k (UhB k C t) (UhB k C t) z)) =
      Hadic.mulMap k (antipode k C t) LinearMap.id z := by
  have h : antipode k C t ∘ₗ Hadic.mulMap k (antipodeInv k C t) LinearMap.id ∘ₗ
      (Hadic.completedTensorComm k (UhB k C t) (UhB k C t)).toLinearMap =
        Hadic.mulMap k (antipode k C t) LinearMap.id :=
    Hadic.completedTensor_linearMap_ext k fun a b => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        Hadic.completedTensorComm_tmul, Hadic.mulMap_tmul, Hadic.mulMap_tmul, antipode_mul,
        antipode_antipodeInv, LinearMap.id_apply, LinearMap.id_apply]
  exact LinearMap.congr_fun h z

/-- `S(m'(τ z)) = m(z)` for the maps `m' : a ⊗̂ b ↦ a S⁻¹(b)` and `m : a ⊗̂ b ↦ a S(b)`. -/
theorem antipode_mulMap_id_antipodeInv_completedTensorComm
    (z : Hadic.completedTensor k (UhB k C t) (UhB k C t)) :
    antipode k C t (Hadic.mulMap k LinearMap.id (antipodeInv k C t)
        (Hadic.completedTensorComm k (UhB k C t) (UhB k C t) z)) =
      Hadic.mulMap k LinearMap.id (antipode k C t) z := by
  have h : antipode k C t ∘ₗ Hadic.mulMap k LinearMap.id (antipodeInv k C t) ∘ₗ
      (Hadic.completedTensorComm k (UhB k C t) (UhB k C t)).toLinearMap =
        Hadic.mulMap k LinearMap.id (antipode k C t) :=
    Hadic.completedTensor_linearMap_ext k fun a b => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        Hadic.completedTensorComm_tmul, Hadic.mulMap_tmul, Hadic.mulMap_tmul, antipode_mul,
        antipode_antipodeInv, LinearMap.id_apply, LinearMap.id_apply]
  exact LinearMap.congr_fun h z

/-- The antipode fixes the scalars: `S(r 1) = r 1`. -/
theorem antipode_algebraMap (r : k⟦X⟧) :
    antipode k C t (algebraMap k⟦X⟧ (UhB k C t) r) = algebraMap k⟦X⟧ (UhB k C t) r := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, antipode_one]

/-- **The co-opposite Hopf structure.**  The inverse of the antipode of `U_h(𝔤)` is an antipode
for the opposite coproduct `τ ∘ Δ` and the counit: these satisfy the bialgebra axioms, the
antipode axiom `∑ S⁻¹(x₂) x₁ = ε(x) 1 = ∑ x₂ S⁻¹(x₁)` holds and `S⁻¹` is bijective. -/
theorem isAntipode_antipodeInv_cop :
    Hadic.IsAntipode k ((Hadic.completedTensorComm k (UhB k C t) (UhB k C t)).comp (comul k C t))
      (counit k C t) (antipodeInv k C t) := by
  refine ⟨isBialgebra_cop k C t, fun x => ⟨?_, ?_⟩,
    Function.bijective_iff_has_inverse.2 ⟨antipode k C t, antipode_antipodeInv k C t,
      antipodeInv_antipode k C t⟩⟩
  · refine (antipode_bijective k C t).1 ?_
    rw [AlgHom.comp_apply, antipode_mulMap_antipodeInv_id_completedTensorComm,
      antipode_algebraMap]
    exact (isAntipode_antipode k C t).mul_antipode_comul x
  · refine (antipode_bijective k C t).1 ?_
    rw [AlgHom.comp_apply, antipode_mulMap_id_antipodeInv_completedTensorComm,
      antipode_algebraMap]
    exact (isAntipode_antipode k C t).mul_comul_antipode x

end QuantumGroup.UhB
