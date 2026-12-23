import Canon.Lemmas.Comodule.ActComm
import Canon.Lemmas.Comodule.WeightDecomposition
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Subgroup.Cosets
import Canon.Lemmas.MainEquivalence.LeviWeights.GroupContraction
import Canon.Lemmas.MainEquivalence.Parabolic.LeviData

/-!
# Weights of central one-parameter groups

The weight spaces of a central one-parameter group are subrepresentations, so an irreducible
representation has only one weight. The one-parameter group of a Levi subgroup is central.

## Main results

* `MainEquivalence.exists_weightSpace_eq_top`: irreducible representations have one weight.
* `MainEquivalence.IsLeviDatum.isCentralCocharacter`: Levi subgroups.
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra FDComod DerivedGeometry SatakeTheory.Parabolic
  PositiveGradedBialgebra SatakeTheory.MainEquivalence
open scoped TensorProduct

namespace MainEquivalence

section Central

variable {k L : Type u} [Field k] [CommRing L] [HopfAlgebra k L]
  {ζ : L →ₐc[k] AddMonoidAlgebra k ℤ} (hζ : IsCentralCocharacter ζ)

include hζ

/-- The projection to a weight space of a central one-parameter group is a map of
representations. -/
theorem act_weightFunctional_mem_homSubmodule (n : ℤ) (U : FDComod k L) :
    act (weightFunctional ζ n) U ∈ homSubmodule U U := by
  refine act_mem_homSubmodule _ (LinearMap.ext fun a => ?_) U
  let R := AddMonoidAlgebra k ℤ ⊗[k] L
  let u : Points k (AddMonoidAlgebra k ℤ) R := Points.ofAlgHom k _ Algebra.TensorProduct.includeLeft
  let m : Points k L R := Points.ofAlgHom k _ Algebra.TensorProduct.includeRight
  let c : R →ₗ[k] L := (TensorProduct.lid k L).toLinearMap ∘ₗ
    (Finsupp.lapply n ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap).rTensor L
  have h := congrArg (fun x => c (pointHom x a)) (hζ (.of k R) u m).eq
  simp only [pointHom_mul] at h
  refine Eq.trans ?_ (h.symm.trans ?_)
  · change TensorProduct.rid k L ((weightFunctional ζ n).lTensor L (Coalgebra.comul (R := k) a)) = _
    induction Coalgebra.comul (R := k) a using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      rw [Algebra.TensorProduct.lift_tmul]
      change _ = c (((1 : AddMonoidAlgebra k ℤ) ⊗ₜ[k] x) * (ζ y ⊗ₜ[k] (1 : L)))
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      rfl
  · change _ = TensorProduct.lid k L ((weightFunctional ζ n).rTensor L (Coalgebra.comul (R := k) a))
    induction Coalgebra.comul (R := k) a using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      rw [Algebra.TensorProduct.lift_tmul]
      change c ((ζ x ⊗ₜ[k] (1 : L)) * ((1 : AddMonoidAlgebra k ℤ) ⊗ₜ[k] y)) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      rfl

/-- An irreducible representation has one weight under a central one-parameter group. -/
theorem exists_weightSpace_eq_top (U : FDComod k L) [Simple U] : ∃ w, weightSpace ζ U w = ⊤ := by
  classical
  by_contra! h
  have h0 (w : ℤ) : weightSpace ζ U w = ⊥ := by
    refine (eq_bot_or_eq_top_of_simple U _ fun θ v hv => ?_).resolve_right (h w)
    have h1 := LinearMap.congr_fun (act_comm θ (ofHom (M := U) (N := U) _
      (act_weightFunctional_mem_homSubmodule hζ w U))) v
    change act (weightFunctional ζ w) U (act θ U v) = act θ U (act (weightFunctional ζ w) U v) at h1
    rw [act_weightFunctional_eq ζ U hv, if_pos rfl] at h1
    exact h1 ▸ act_weightFunctional_mem ζ U w _
  have h1 := iSup_weightSpace ζ U
  simp only [h0, iSup_bot] at h1
  exact h 0 ((h0 0).trans h1)

end Central

section Levi

variable {k H Λ A L : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  [CommRing A] [HopfAlgebra k A] [CommRing L] [HopfAlgebra k L]
  {φ : H →ₐc[k] AddMonoidAlgebra k Λ} {l : Λ →+ ℤ} {π : H →ₐc[k] A}
  {ι : A →ₐc[k] L} {ρ : L →ₐc[k] A} {ζ : L →ₐc[k] AddMonoidAlgebra k ℤ}

/-- The one-parameter group is central in the Levi subgroup. -/
theorem IsLeviDatum.isCentralCocharacter (hD : IsLeviDatum φ l π ι ρ ζ) :
    IsCentralCocharacter ζ := by
  let κ := quotientHom (I := fixedIdeal (innerAction φ) l) (ι.comp π) hD.ker_comp_eq.ge
  have hκ : Function.Surjective κ := fun b => by
    obtain ⟨a, rfl⟩ := hD.surjective_comp b
    exact ⟨Ideal.Quotient.mk _ a, rfl⟩
  have h : ζ.comp κ = leviCocharacter φ l := BialgHom.ext fun b => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact DFunLike.congr_fun hD.comp_comp_eq a
  intro R u m
  have h1 : pointsPrecomp κ R (pointsPrecomp ζ R u) = pointsPrecomp (leviCocharacter φ l) R u := by
    rw [← h]
    rfl
  refine pointsPrecomp_injective κ hκ R ?_
  rw [map_mul, map_mul, h1]
  exact isCentralCocharacter_leviCocharacter φ l R u _

end Levi

end MainEquivalence
