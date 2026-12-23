import Canon.Lemmas.MainEquivalence.ParabolicComodules.Proofs.ExteriorCharacters
import Canon.Lemmas.MainEquivalence.ParabolicComodules.SemiInvariants

/-!
# Vectors that the graph of a character fixes

The graph of a character `g` of a parabolic subgroup `P` of a reductive group `G` lies in `G × 𝔾ₘ`.
It fixes a vector of `V ⊠ χⁿ` if and only if `P` acts on the vector of `V` by `gⁿ`.  If `V` is
irreducible and such a vector is not zero, it can be sent to every other one.

## Main results

* `MainEquivalence.lTensor_coact_of_graphHom`: the vectors that the graph fixes.
* `MainEquivalence.exists_hom_apply_eq_of_graphHom`: the maps.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory HopfAlgebra DerivedGeometry SatakeTheory SatakeTheory.Parabolic
  FDComod
open scoped TensorProduct

namespace MainEquivalence

variable {k A B H : Type u} [Field k] [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  [CommRing H] [HopfAlgebra k H]

/-- The subgroup acts by `gⁿ` on the vectors of `V ⊠ χⁿ` that the graph of `g` fixes. -/
theorem lTensor_coact_of_graphHom {V : FDComod.{u, u} k H} {π : H →ₐc[k] A} {g : GroupLike k A}
    {n : ℤ} (hn : IsGroupLikeElem k (AddMonoidAlgebra.single n (1 : k))) {v : V}
    (hv : (graphHom π g : _ →ₐ[k] A).toLinearMap.lTensor _
      ((externalTensor V (characterComodule _ hn)).coact (v ⊗ₜ[k] (1 : k))) = (v ⊗ₜ 1) ⊗ₜ 1) :
    (π : H →ₐ[k] A).toLinearMap.lTensor V (V.coact v) = v ⊗ₜ ((g ^ n : GroupLike k A) : A) := by
  let F : (V ⊗[k] k) ⊗[k] A →ₗ[k] V ⊗[k] A := TensorProduct.map (TensorProduct.rid k V).toLinearMap
    (LinearMap.mulRight k ((g ^ n : GroupLike k A) : A))
  have hF : ∀ x : V ⊗[k] A, F (Comod.mulTensor k V k A
      (x ⊗ₜ (1 ⊗ₜ (((g ^ n)⁻¹ : GroupLike k A) : A)))) = x := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [TensorProduct.add_tmul, map_add, map_add, hx, hy]
    | tmul v a =>
      rw [Comod.mulTensor_tmul, TensorProduct.map_tmul, LinearEquiv.coe_coe,
        TensorProduct.rid_tmul, one_smul, LinearMap.mulRight_apply, mul_assoc, ← GroupLike.val_mul,
        inv_mul_cancel, GroupLike.val_one, mul_one]
  have h := (hF _).symm.trans (congrArg F
    ((lTensor_graphHom_mulTensor π g n (V.coact v) 1).symm.trans hv))
  rw [h, TensorProduct.map_tmul, LinearEquiv.coe_coe, TensorProduct.rid_tmul, one_smul,
    LinearMap.mulRight_apply, one_mul]

/-- Exterior products of representations are natural in the first one. -/
theorem exists_externalTensor_hom {V U : FDComod.{u, u} k H} (i : V ⟶ U) (L : FDComod.{u, u} k B) :
    ∃ j : externalTensor V L ⟶ externalTensor U L, ∀ (v : V) (x : L),
      Hom.toLinearMap j (v ⊗ₜ[k] x) = Hom.toLinearMap i v ⊗ₜ[k] x :=
  ⟨(corestrict (includeLeftBialgHom k H B).toCoalgHom).map i ▷ _, fun _ _ => rfl⟩

variable [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {T : BorelTorus k H Λ}
  {l : Λ →+ ℤ} {g : GroupLike k (ParabolicFunctions T.torus l)}

/-- **Maps of exterior products with a character.** If `V` is irreducible, each vector of `V ⊠ χⁿ`
that the graph of `g` fixes and that is not zero can be sent to each one of `U ⊠ χⁿ`. -/
theorem exists_hom_apply_eq_of_graphHom (hH : IsReductive k H) (hl : T.IsDominant l)
    {V U : FDComod.{u, u} k H} [Simple V] {n : ℤ}
    (hn : IsGroupLikeElem k (AddMonoidAlgebra.single n (1 : k)))
    {v : externalTensor V (characterComodule _ hn)} {w : externalTensor U (characterComodule _ hn)}
    (hv₀ : v ≠ 0)
    (hv : (graphHom (Bialgebra.Quotient.mkBialgHom (R := k)
        (attractorIdeal (innerAction T.torus) l)) g : H ⊗[k] AddMonoidAlgebra k ℤ →ₐ[k]
      ParabolicFunctions T.torus l).toLinearMap.lTensor _ ((externalTensor V _).coact v) = v ⊗ₜ 1)
    (hw : (graphHom (Bialgebra.Quotient.mkBialgHom (R := k)
        (attractorIdeal (innerAction T.torus) l)) g : H ⊗[k] AddMonoidAlgebra k ℤ →ₐ[k]
      ParabolicFunctions T.torus l).toLinearMap.lTensor _ ((externalTensor U _).coact w) = w ⊗ₜ 1) :
    ∃ i : externalTensor V (characterComodule _ hn) ⟶ externalTensor U (characterComodule _ hn),
      Hom.toLinearMap i v = w := by
  obtain ⟨v, rfl⟩ : ∃ v' : V, v' ⊗ₜ[k] (1 : k) = v := (TensorProduct.rid k V).symm.surjective v
  obtain ⟨w, rfl⟩ : ∃ w' : U, w' ⊗ₜ[k] (1 : k) = w := (TensorProduct.rid k U).symm.surjective w
  have h₁ := lTensor_coact_of_graphHom (π := Bialgebra.Quotient.mkBialgHom (R := k)
    (attractorIdeal (innerAction T.torus) l)) hn hv
  have h₂ := lTensor_coact_of_graphHom (π := Bialgebra.Quotient.mkBialgHom (R := k)
    (attractorIdeal (innerAction T.torus) l)) hn hw
  have h₀ : v ≠ 0 := fun h => hv₀ (by rw [h, TensorProduct.zero_tmul])
  obtain ⟨i, rfl⟩ := exists_hom_apply_eq_of_semiInvariant hH hl h₀ h₁ h₂
  obtain ⟨j, hj⟩ := exists_externalTensor_hom i (characterComodule _ hn)
  exact ⟨j, hj v 1⟩

end MainEquivalence

end
