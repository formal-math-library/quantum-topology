import Canon.Comodule.Forgetful
import Canon.Lemmas.Comodule.ExternalTensor
import Canon.Lemmas.MainEquivalence.ParabolicComodules.ConeDegrees
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.CharacterRepresentations

/-!
# Exterior products of representations with characters

The representation `V ⊠ χⁿ` of `G × 𝔾ₘ` restricts to the graph of a character `g` of a subgroup of
`G` as `V`, twisted by `g⁻ⁿ`.

## Main results

* `MainEquivalence.nonempty_restrict_externalTensor_iso`: the restriction.
* `MainEquivalence.lTensor_graphHom_coact`: the vectors that the graph fixes.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory HopfAlgebra DerivedGeometry SatakeTheory FDComod
open Functor.LaxMonoidal (μ)
open scoped TensorProduct

namespace MainEquivalence

variable {k A B H : Type u} [Field k] [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  [CommRing H] [HopfAlgebra k H]

/-- Values of products on the graph of a character. -/
theorem lTensor_graphHom_mulTensor {V : Type u} [AddCommGroup V] [Module k V] (π : H →ₐc[k] A)
    (g : GroupLike k A) (n : ℤ) (x : V ⊗[k] H) (c : k) :
    let i : H →ₐc[k] H ⊗[k] AddMonoidAlgebra k ℤ := includeLeftBialgHom k H _
    (graphHom π g : _ →ₐ[k] A).toLinearMap.lTensor (V ⊗[k] k) (mulTensor k V k _
      (i.toCoalgHom.toLinearMap.lTensor V x ⊗ₜ (c ⊗ₜ (1 ⊗ₜ AddMonoidAlgebra.single n 1)))) =
      Comod.mulTensor k V k A ((π : H →ₐ[k] A).toLinearMap.lTensor V x ⊗ₜ
        (c ⊗ₜ (((g ^ n)⁻¹ : GroupLike k A) : A))) := by
  intro i
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
  | tmul v h =>
    have h₁ : i.toCoalgHom.toLinearMap h = h ⊗ₜ 1 := rfl
    have h₂ : graphHom π g (h ⊗ₜ AddMonoidAlgebra.single n 1) =
        π h * (((g ^ n)⁻¹ : GroupLike k A) : A) :=
      congrArg (π h * ·) ((groupLikeHom_single g⁻¹ n).trans (congrArg _ (inv_zpow g n)))
    rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, h₁, mulTensor_tmul, Comod.mulTensor_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, LinearMap.lTensor_tmul]
    exact congrArg _ h₂

/-- The representation `V ⊠ χⁿ` of `G × 𝔾ₘ` on the graph of a character `g` of a subgroup. -/
theorem nonempty_restrict_externalTensor_iso (V : FDComod.{u, u} k H) (π : H →ₐc[k] A)
    (g : GroupLike k A) {n : ℤ} (hn : IsGroupLikeElem k (AddMonoidAlgebra.single n (1 : k))) :
    Nonempty (ComoduleComplex.restrictComod (graphHom π g)
        (externalTensor V (characterComodule _ hn)).toComod ≅
      Comod.tensorObj (ComoduleComplex.restrictComod π V.toComod)
        (characterLine ((g ^ n)⁻¹ : GroupLike k A).1 ((g ^ n)⁻¹ : GroupLike k A).2 0).toComod) := by
  refine ⟨Comod.isoOfLinearEquiv (LinearEquiv.refl k _) ?_⟩
  refine TensorProduct.ext' fun v c => ?_
  refine ((lTensor_graphHom_mulTensor π g n (V.coact v) c).symm.trans ?_)
  exact (LinearMap.congr_fun (LinearMap.rTensor_id (R := k) (M := A) (N := V ⊗[k] k)) _).symm

/-- The graph of a character `g` fixes the vectors on which the subgroup acts by `gⁿ`. -/
theorem lTensor_graphHom_coact {V : FDComod.{u, u} k H} {π : H →ₐc[k] A} {g : GroupLike k A} {n : ℤ}
    (hn : IsGroupLikeElem k (AddMonoidAlgebra.single n (1 : k))) {v : V}
    (hv : (π : H →ₐ[k] A).toLinearMap.lTensor V (V.coact v) = v ⊗ₜ ((g ^ n : GroupLike k A) : A)) :
    (graphHom π g : _ →ₐ[k] A).toLinearMap.lTensor _
      ((externalTensor V (characterComodule _ hn)).coact (v ⊗ₜ[k] (1 : k))) = (v ⊗ₜ 1) ⊗ₜ 1 := by
  refine (lTensor_graphHom_mulTensor π g n (V.coact v) 1).trans ?_
  rw [hv, Comod.mulTensor_tmul, ← GroupLike.val_mul, mul_inv_cancel, GroupLike.val_one]

/-- Products of characters. -/
def characterProduct {g g' : B} (hg : IsGroupLikeElem k g) (hg' : IsGroupLikeElem k g') :
    characterComodule g hg ⊗ characterComodule g' hg' ≅ characterComodule (g * g') (hg.mul hg') :=
  isoOfLinearEquiv (TensorProduct.lid k k) (TensorProduct.ext' fun _ _ => rfl)

end MainEquivalence

end
