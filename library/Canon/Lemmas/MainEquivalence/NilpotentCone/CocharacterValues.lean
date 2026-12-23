import Canon.Lemmas.LanglandsSpectral.LS.HorizontalValues
import Canon.Lemmas.MainEquivalence.NilpotentCone.ContractionFamily

/-!
# Values of coadjoint sections at translates by a cocharacter

Let a coadjoint section have at a point of the torsor a value that kills the Lie algebra of the
attractor of a cocharacter `l`.  Then its value at the translate by `l(u)⁻¹` is divisible by `u`.

## Main results

* `LanglandsSpectral.pointValue_cocharacterValue_mem`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
  PositiveGradedBialgebra SatakeTheory.Parabolic WithConv ClassicalLanglands
open scoped TensorProduct MonObj

namespace LanglandsSpectral

variable {k H X₀ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X₀]
  {φ : H →ₐc[k] AddMonoidAlgebra k X₀} {l : X₀ →+ ℤ} {B : Type u} [CommRing B] [Algebra k B]

/-- The inverse of the value of a cocharacter. -/
theorem cocharacterValue_inv (u : Bˣ) :
    (cocharacterValue φ l B u)⁻¹ = cocharacterValue φ l B u⁻¹ := by
  have h : torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X₀) (cocharacterAt l u⁻¹) =
      (torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X₀) (cocharacterAt l u))⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← torusPoint_mul, ← torusPoint_one φ]
    congr 1
    refine MonoidHom.ext fun x => ?_
    change ((u⁻¹ ^ l x.toAdd : Bˣ) : B) * ((u ^ l x.toAdd : Bˣ) : B) = 1
    rw [← Units.val_mul, inv_zpow, inv_mul_cancel, Units.val_one]
  exact ((congrArg (pointsHom k H B) h).trans (map_inv _ _)).symm

variable [Algebra.FiniteType k H] {Y : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y}
  {s : totalSections Y.hom P.proj.left ⊤ ⊗[k] coadjointComodule k H}

/-- The value on a vector of weight `χ` at the translate by a cocharacter. -/
theorem pointValue_cocharacterValue
    (hs : s ∈ equivariantSections Y.hom P.proj.left P.schemeAct P.schemeAct_proj
      (coadjointComodule k H) ⊤)
    (p : (Spec (.of B)).asOver (Spec (.of k)) ⟶ P.tot) (u : Bˣ) {χ : X₀} {ξ : PointDerivation k H}
    (hξ : ξ ∈ FDComod.weightSpace φ (adjointComodule k H) χ) :
    pointValue s (lift p (cocharacterValue φ l B u) ≫ P.act) ξ =
      pointValue s p ξ * ((u ^ l χ : Bˣ) : B) := by
  refine (pointValue_act hs p (toConv (pointHom (torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X₀)
    (cocharacterAt l u)))) ξ).trans ?_
  have h := FDComod.mem_weightSpace.1 hξ
  have key : ∀ z : PointDerivation k H ⊗[k] H, TensorProduct.lift ((LinearMap.mul k B).compl₁₂
      (pointValue s p) (pointHom (torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X₀)
        (cocharacterAt l u))).toLinearMap) z = TensorProduct.lift ((LinearMap.mul k B).compl₁₂
      (pointValue s p) (AddMonoidAlgebra.lift k B X₀ (cocharacterAt l u)).toLinearMap)
        ((φ : H →ₐ[k] AddMonoidAlgebra k X₀).toLinearMap.lTensor _ z) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b => rfl
  refine (key _).trans ((congrArg _ h).trans ((TensorProduct.lift.tmul _ _).trans ?_))
  change pointValue s p ξ * AddMonoidAlgebra.lift k B X₀ (cocharacterAt l u)
    (AddMonoidAlgebra.single χ 1) = _
  rw [AddMonoidAlgebra.lift_single, one_smul]
  rfl

variable [CharZero k] [Module.Free ℤ X₀]

/-- **A value that kills the Lie algebra of the attractor of a cocharacter is divisible by the
parameter at the translate.** -/
theorem pointValue_cocharacterValue_mem
    (hs : s ∈ equivariantSections Y.hom P.proj.left P.schemeAct P.schemeAct_proj
      (coadjointComodule k H) ⊤)
    (p : (Spec (.of B)).asOver (Spec (.of k)) ⟶ P.tot)
    (hp : ∀ ξ ∈ idealLie k (attractorIdeal (innerAction φ) l), pointValue s p ξ = 0) (u : Bˣ)
    {M : AddSubgroup B} (hM : ∀ (n : ℕ) ξ, (u : B) ^ (n + 1) * pointValue s p ξ ∈ M)
    (ξ : PointDerivation k H) :
    pointValue s (lift p (cocharacterValue φ l B u)⁻¹ ≫ P.act) ξ ∈ M := by
  obtain ⟨f, hf, rfl⟩ := exists_finsupp_torusWeight φ ξ
  rw [Finsupp.sum, map_sum, cocharacterValue_inv]
  refine M.sum_mem fun χ _ => ?_
  rw [pointValue_cocharacterValue hs p u⁻¹ (mem_weightSpace_adjointComodule_iff.2 (hf χ))]
  rcases le_or_gt 0 (l χ) with h | h
  · rw [hp, zero_mul]
    · exact M.zero_mem
    · refine (mem_idealLie_attractorIdeal _ l).2 fun x hx a ha =>
        toForm_eq_zero_of_weight (hf χ) ?_ ha
      rintro rfl
      omega
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -l χ - 1 by omega)
    rw [inv_zpow', show -l χ = (n + 1 : ℕ) by push_cast; omega, zpow_natCast,
      Units.val_pow_eq_pow_val, mul_comm]
    exact hM n _

end LanglandsSpectral

end
