import Canon.Lemmas.AffineGroup.Torsor.LiftTrivialisation
import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.TorsorOrder

/-!
# Frames of torsors and expansions

Let the functions on a torsor be given by functions on a trivial torsor.  A map to a torsor with a
frame whose section is given by the values at the identity of the group sends a function to its
value in the frame.

## Main results

* `SatakeTheory.CoarseFunctor.apply_eq_sum_frame`
-/

noncomputable section

universe u

open Coalgebra HopfAlgebra RightComodule TensorProduct WithConv
open HopfAlgebra.AffineTorsor (homPoint)

namespace SatakeTheory.CoarseFunctor

variable {k H B B' : Type u} {K : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B]
  [Algebra k B] [CommRing B'] [Algebra k B'] [CommRing K] [Algebra k K] {ψ : B →ₐ[k] B'}
  {P : AffineTorsor k H B} {P' : AffineTorsor k H B'}

/-- **Functions in a frame.** -/
theorem apply_eq_sum_frame (f : AffineTorsor.Hom ψ P P') {s : P'.A →ₐ[k] B'}
    {t : AffineTorsor.Hom (Algebra.ofId k B') (AffineTorsor.unit k H) P'}
    (ht : P'.isAlgebraCoaction.act (P'.baseMap.comp s) (homPoint t : WithConv (H →ₐ[k] P'.A)) =
      AlgHom.id k P'.A) {ε : P.A →ₐ[k] K ⊗[k] H}
    (hε : P.coaction.IsEquivariant (cofree k H K) ε.toLinearMap) {v : K →ₗ[k] B'}
    (hs : ∀ a, s (f.toAlgHom a) = v (legContract (counit (R := k)) (ε a))) {a : P.A} {n : ℕ}
    {y : Fin n → K} {g : Fin n → H} (ha : ε a = ∑ i, y i ⊗ₜ g i) :
    f.toAlgHom a = ∑ i, algebraMap B' P'.A (v (y i)) * t.toAlgHom (g i) := by
  let Ω : (K ⊗[k] H) ⊗[k] H →ₗ[k] P'.A := LinearMap.mul' k P'.A ∘ₗ TensorProduct.map
    (P'.baseMap.toLinearMap ∘ₗ v ∘ₗ legContract (counit (R := k))) t.toAlgHom.toLinearMap
  have hΩ (z : P.A ⊗[k] H) : Algebra.TensorProduct.lift (P'.baseMap.comp s) t.toAlgHom
      (fun _ _ => Commute.all _ _) (f.toAlgHom.toLinearMap.rTensor H z) =
        Ω (ε.toLinearMap.rTensor H z) := by
    induction z with
    | zero => simp
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul b g => simp [Ω, hs]
  have hc (y : K) (g : H) : Ω ((cofree k H K).coact (y ⊗ₜ g)) =
      algebraMap B' P'.A (v y) * t.toAlgHom g := by
    have key (z : H ⊗[k] H) : Ω ((y ⊗ₜ 1) ⊗ₜ 1 * Algebra.TensorProduct.map
        (Algebra.TensorProduct.includeRight : H →ₐ[k] K ⊗[k] H) (AlgHom.id k H) z) =
          algebraMap B' P'.A (v y) *
            t.toAlgHom (TensorProduct.lid k H ((counit (R := k)).rTensor H z)) := by
      induction z with
      | zero => simp
      | add x z hx hz => simp only [map_add, mul_add, hx, hz]
      | tmul h h' =>
        simp only [Ω, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.TensorProduct.includeRight_apply, one_mul, mul_one, AlgHom.id_apply,
          LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply, legContract_tmul,
          map_smul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, smul_mul_assoc, mul_smul_comm]
        rfl
    have e : (cofree k H K).coact (y ⊗ₜ g) = (y ⊗ₜ 1) ⊗ₜ 1 * Algebra.TensorProduct.map
        (Algebra.TensorProduct.includeRight : H →ₐ[k] K ⊗[k] H) (AlgHom.id k H) (comul g) := by
      rw [← cofree_coact_tmul_one, ← cofree_coact_one_tmul,
        ← (isAlgebraCoaction_cofree k H K).coact_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        one_mul]
    rw [e, key, rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]
  rw [← AlgHom.id_apply (R := k) (f.toAlgHom a), ← ht, IsAlgebraCoaction.act_apply]
  refine (congrArg _ (f.isEquivariant.apply a).symm).trans ((hΩ _).trans ?_)
  rw [hε.apply]
  simp only [AlgHom.toLinearMap_apply, ha, map_sum, hc]

end SatakeTheory.CoarseFunctor

end
