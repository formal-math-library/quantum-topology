/-
The contraction of coalgebra cochains by a normalised integral on a Hopf algebra.
-/
import Canon.Hopf.Integral
import Canon.Lemmas.Hopf.Antipode
import Canon.Lemmas.Hopf.Maschke

/-!
# Contracting coalgebra cochains with an integral

Let `H` be a Hopf algebra over a commutative ring `k`, `σ` an anticomultiplicative linear map
inverse to the antipode in the sense `∑ σ(a₂) a₁ = ε a = ∑ a₂ σ(a₁)`, and `φ` a right integral on
`H` with `φ 1 = 1`. For a linear map `D : H → H ⊗ X` put
`contract φ σ D a = ∑ φ (D' a₂ * σ a₁) • D'' a₂`.

* `contract_lTensor_comp_comul`, `contract_coface_first`, `contract_comp_lTensor`,
  `contract_coface_last`: the contraction of the four kinds of cofaces.
* `eq_coboundary_of_cocycle`: a linear map `D : H → H ⊗ (H ⊗ H)` with vanishing coboundary is the
  coboundary of its contraction. This is the vanishing of the third cohomology of a cosemisimple
  coalgebra that the lifting theorem of Etingof and Gelaki uses.
* `contract_derivation`: if `φ (a₂ y σ a₁) = ε a φ y`, the contraction of a derivation along
  `(1 ⊗ P) Δ` is a derivation along `P`.
-/

open Coalgebra HopfAlgebra
open scoped TensorProduct

namespace StandardForms.FrobeniusSchur

variable {k H X Y : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]

/-- `(u₁ ⊗ u₂) ↦ φ u₁ • u₂`, the contraction of the first tensor factor by a linear form. -/
noncomputable def contractFirst (φ : H →ₗ[k] k) : H ⊗[k] X →ₗ[k] X :=
  (TensorProduct.lid k X).toLinearMap ∘ₗ φ.rTensor X

@[simp]
theorem contractFirst_tmul (φ : H →ₗ[k] k) (x : H) (m : X) :
    contractFirst φ (x ⊗ₜ[k] m) = φ x • m := by
  simp [contractFirst]

/-- `s ⊗ (x ⊗ m) ↦ φ (x * s) • m`. -/
noncomputable def contractPair (φ : H →ₗ[k] k) : H ⊗[k] (H ⊗[k] X) →ₗ[k] X :=
  contractFirst φ ∘ₗ
    (LinearMap.mul' k H ∘ₗ (TensorProduct.comm k H H).toLinearMap).rTensor X ∘ₗ
      (TensorProduct.assoc k H H X).symm.toLinearMap

@[simp]
theorem contractPair_tmul (φ : H →ₗ[k] k) (s x : H) (m : X) :
    contractPair φ (s ⊗ₜ[k] (x ⊗ₜ[k] m)) = φ (x * s) • m := by
  simp [contractPair]

/-- The contraction `a ↦ ∑ φ (D' a₂ * σ a₁) • D'' a₂` of a linear map `D : H → H ⊗ X`. -/
noncomputable def contract (φ : H →ₗ[k] k) (σ : H →ₗ[k] H) (D : H →ₗ[k] H ⊗[k] X) :
    H →ₗ[k] X :=
  contractPair φ ∘ₗ TensorProduct.map σ D ∘ₗ comul

variable {φ : H →ₗ[k] k} {σ : H →ₗ[k] H}

theorem contract_eq_sum (D : H →ₗ[k] H ⊗[k] X) (a : H) :
    contract φ σ D a = ∑ i ∈ (ℛ k a).index,
      contractPair φ (σ ((ℛ k a).left i) ⊗ₜ[k] D ((ℛ k a).right i)) := by
  rw [contract, LinearMap.comp_apply, LinearMap.comp_apply]
  conv_lhs => rw [← (ℛ k a).eq]
  simp

theorem contract_sub (D D' : H →ₗ[k] H ⊗[k] X) :
    contract φ σ (D - D') = contract φ σ D - contract φ σ D' := by
  ext a
  simp [contract_eq_sum, TensorProduct.tmul_sub, Finset.sum_sub_distrib]

theorem contract_add (D D' : H →ₗ[k] H ⊗[k] X) :
    contract φ σ (D + D') = contract φ σ D + contract φ σ D' := by
  ext a
  simp [contract_eq_sum, TensorProduct.tmul_add, Finset.sum_add_distrib]

theorem contract_zero : contract φ σ (0 : H →ₗ[k] H ⊗[k] X) = 0 := by
  ext a
  simp [contract_eq_sum]

/-- The contraction commutes with maps of the coefficients. -/
theorem contract_comp_lTensor (f : X →ₗ[k] Y) (D : H →ₗ[k] H ⊗[k] X) :
    contract φ σ (f.lTensor H ∘ₗ D) = f ∘ₗ contract φ σ D := by
  have h : ∀ (s : H) (u : H ⊗[k] X),
      contractPair φ (s ⊗ₜ[k] f.lTensor H u) = f (contractPair φ (s ⊗ₜ[k] u)) := by
    intro s u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul x m => simp
    | add u v hu hv => simp only [map_add, TensorProduct.tmul_add, hu, hv]
  ext a
  simp [contract_eq_sum, h]

section Cofaces

variable (hφ1 : φ 1 = 1) (hφr : Hopf.IsRightIntegralOn k φ)
  (hσΔ : ∀ a, comul (R := k) (σ a) =
    ∑ i ∈ (ℛ k a).index, σ ((ℛ k a).right i) ⊗ₜ[k] σ ((ℛ k a).left i))
  (hσa : ∀ a, ∑ i ∈ (ℛ k a).index, (ℛ k a).right i * σ ((ℛ k a).left i) =
    counit (R := k) a • (1 : H))
  (hσb : ∀ a, ∑ i ∈ (ℛ k a).index, σ ((ℛ k a).right i) * (ℛ k a).left i =
    counit (R := k) a • (1 : H))

include hφ1 hσa in
/-- Contracting the coproduct gives the identity. -/
theorem contract_comul : contract φ σ (comul : H →ₗ[k] H ⊗[k] H) = LinearMap.id := by
  ext a
  have h := congrArg (contractPair φ ∘ₗ σ.rTensor (H ⊗[k] H))
    (sum_tmul_tmul_eq (ℛ k a) (fun i => ℛ k ((ℛ k a).left i)) (fun i => ℛ k ((ℛ k a).right i)))
  rw [contract_eq_sum, LinearMap.id_apply]
  simp only [map_sum, LinearMap.comp_apply, LinearMap.rTensor_tmul, contractPair_tmul] at h
  calc _ = ∑ i ∈ (ℛ k a).index, ∑ j ∈ (ℛ k ((ℛ k a).right i)).index,
        φ ((ℛ k ((ℛ k a).right i)).left j * σ ((ℛ k a).left i)) •
          (ℛ k ((ℛ k a).right i)).right j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_lhs => rw [← (ℛ k ((ℛ k a).right i)).eq]
        simp [TensorProduct.tmul_sum]
    _ = ∑ i ∈ (ℛ k a).index, counit (R := k) ((ℛ k a).left i) • (ℛ k a).right i := by
        rw [← h]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_smul, ← map_sum, hσa, map_smul, hφ1, smul_eq_mul, mul_one]
    _ = a := sum_counit_smul (ℛ k a)

include hφ1 hσa in
/-- Contraction undoes the coface `D ↦ (1 ⊗ D) Δ`. -/
theorem contract_lTensor_comp_comul (D : H →ₗ[k] X) :
    contract φ σ (D.lTensor H ∘ₗ comul) = D := by
  rw [contract_comp_lTensor, contract_comul hφ1 hσa, LinearMap.comp_id]

include hφr hσΔ hσb in
/-- `∑ φ (x₁ * σ a) • x₂ = ∑ φ (x * σ a₂) • a₁`. -/
theorem contractFirst_comul_mul (x a : H) :
    contractFirst φ (comul x * (σ a ⊗ₜ[k] (1 : H))) =
      ∑ i ∈ (ℛ k a).index, φ (x * σ ((ℛ k a).right i)) • (ℛ k a).left i := by
  let Ψ : H ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] H :=
    TensorProduct.map σ (LinearMap.mul' k H ∘ₗ σ.rTensor H) ∘ₗ
      (TensorProduct.comm k (H ⊗[k] H) H).toLinearMap ∘ₗ
      ((TensorProduct.comm k H H).toLinearMap.rTensor H) ∘ₗ
        (TensorProduct.assoc k H H H).symm.toLinearMap
  have hΨ : ∀ p q r : H, Ψ (p ⊗ₜ[k] (q ⊗ₜ[k] r)) = σ r ⊗ₜ[k] (σ q * p) := by simp [Ψ]
  have h := congrArg Ψ
    (sum_tmul_tmul_eq (ℛ k a) (fun i => ℛ k ((ℛ k a).left i)) (fun i => ℛ k ((ℛ k a).right i)))
  simp only [map_sum, hΨ] at h
  have key : σ a ⊗ₜ[k] (1 : H) = ∑ i ∈ (ℛ k a).index,
      comul (σ ((ℛ k a).right i)) * ((1 : H) ⊗ₜ[k] (ℛ k a).left i) := by
    calc σ a ⊗ₜ[k] (1 : H) = ∑ i ∈ (ℛ k a).index,
          σ ((ℛ k a).right i) ⊗ₜ[k] (counit (R := k) ((ℛ k a).left i) • (1 : H)) := by
          conv_lhs => rw [← sum_counit_smul (ℛ k a)]
          simp [TensorProduct.sum_tmul, TensorProduct.smul_tmul]
      _ = _ := by
          simp only [← hσb, TensorProduct.tmul_sum, h]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hσΔ, Finset.sum_mul]
          simp
  rw [key, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, ← Bialgebra.comul_mul]
  have hr : ∀ (w : H ⊗[k] H) (c : H),
      contractFirst φ (w * ((1 : H) ⊗ₜ[k] c)) = contractFirst φ w * c := by
    intro w c
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simp
    | add u v hu hv => simp only [add_mul, map_add, hu, hv]
  rw [hr, show contractFirst φ (comul (x * σ ((ℛ k a).right i))) = _ from hφr _, smul_mul_assoc,
    one_mul]

include hφr hσΔ hσb in
/-- Contraction commutes with the coface `D ↦ (Δ ⊗ 1) D` up to a shift. -/
theorem contract_coface_first (D : H →ₗ[k] H ⊗[k] X) :
    contract φ σ ((TensorProduct.assoc k H H X).toLinearMap ∘ₗ
        (comul (R := k) (A := H)).rTensor X ∘ₗ D) =
      (contract φ σ D).lTensor H ∘ₗ comul := by
  have key : ∀ (a : H) (u : H ⊗[k] X),
      contractPair φ (σ a ⊗ₜ[k] TensorProduct.assoc k H H X
          ((comul (R := k) (A := H)).rTensor X u)) =
        ∑ i ∈ (ℛ k a).index, (ℛ k a).left i ⊗ₜ[k]
          contractPair φ (σ ((ℛ k a).right i) ⊗ₜ[k] u) := by
    intro a u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv =>
      simp only [map_add, TensorProduct.tmul_add, hu, hv, Finset.sum_add_distrib]
    | tmul x m =>
      simp only [LinearMap.rTensor_tmul, contractPair_tmul, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', ← TensorProduct.sum_tmul]
      rw [← contractFirst_comul_mul hφr hσΔ hσb x a]
      generalize comul (R := k) x = w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul u v => simp [TensorProduct.smul_tmul']
      | add u v hu hv =>
        simp only [TensorProduct.add_tmul, map_add, TensorProduct.tmul_add, add_mul, hu, hv]
  ext a
  have h := congrArg ((contractPair φ ∘ₗ TensorProduct.map σ D).lTensor H)
    (sum_tmul_tmul_eq (ℛ k a) (fun i => ℛ k ((ℛ k a).left i)) (fun i => ℛ k ((ℛ k a).right i)))
  simp only [map_sum, LinearMap.lTensor_tmul, LinearMap.comp_apply, TensorProduct.map_tmul] at h
  rw [contract_eq_sum]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, key]
  rw [h]
  conv_rhs => rw [← (ℛ k a).eq]
  simp [contract_eq_sum, TensorProduct.tmul_sum]

/-- Contraction commutes with the coface `D ↦ (D ⊗ 1) Δ`. -/
theorem contract_coface_last (D : H →ₗ[k] H ⊗[k] X) :
    contract φ σ ((TensorProduct.assoc k H X H).toLinearMap ∘ₗ D.rTensor H ∘ₗ comul) =
      (contract φ σ D).rTensor H ∘ₗ comul := by
  have key : ∀ (s c : H) (u : H ⊗[k] X),
      contractPair φ (s ⊗ₜ[k] TensorProduct.assoc k H X H (u ⊗ₜ[k] c)) =
        contractPair φ (s ⊗ₜ[k] u) ⊗ₜ[k] c := by
    intro s c u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul x m => simp [TensorProduct.smul_tmul']
    | add u v hu hv => simp only [TensorProduct.add_tmul, map_add, TensorProduct.tmul_add, hu, hv]
  ext a
  have h := congrArg ((contractPair φ ∘ₗ TensorProduct.map σ D).rTensor H ∘ₗ
      (TensorProduct.assoc k H H H).symm.toLinearMap)
    (sum_tmul_tmul_eq (ℛ k a) (fun i => ℛ k ((ℛ k a).left i)) (fun i => ℛ k ((ℛ k a).right i)))
  simp only [map_sum, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_symm_tmul,
    LinearMap.rTensor_tmul, TensorProduct.map_tmul] at h
  rw [contract_eq_sum]
  calc _ = ∑ i ∈ (ℛ k a).index, ∑ j ∈ (ℛ k ((ℛ k a).right i)).index,
        contractPair φ (σ ((ℛ k a).left i) ⊗ₜ[k] D ((ℛ k ((ℛ k a).right i)).left j)) ⊗ₜ[k]
          (ℛ k ((ℛ k a).right i)).right j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [LinearMap.comp_apply, LinearMap.comp_apply]
        conv_lhs => rw [← (ℛ k ((ℛ k a).right i)).eq]
        simp [TensorProduct.tmul_sum, key]
    _ = _ := by
        rw [← h]
        conv_rhs => rw [LinearMap.comp_apply, ← (ℛ k a).eq]
        simp [contract_eq_sum, TensorProduct.sum_tmul]

include hφ1 hφr hσΔ hσa hσb in
/-- A linear map `D : H → H ⊗ (H ⊗ H)` whose coboundary vanishes is the coboundary of its
contraction. -/
theorem eq_coboundary_of_cocycle (D : H →ₗ[k] H ⊗[k] (H ⊗[k] H))
    (hD : D.lTensor H ∘ₗ comul -
        (TensorProduct.assoc k H H (H ⊗[k] H)).toLinearMap ∘ₗ
          (comul (R := k) (A := H)).rTensor (H ⊗[k] H) ∘ₗ D +
        ((TensorProduct.assoc k H H H).toLinearMap ∘ₗ
          (comul (R := k) (A := H)).rTensor H).lTensor H ∘ₗ D -
        ((comul (R := k) (A := H)).lTensor H).lTensor H ∘ₗ D +
        (TensorProduct.assoc k H H H).toLinearMap.lTensor H ∘ₗ
          (TensorProduct.assoc k H (H ⊗[k] H) H).toLinearMap ∘ₗ D.rTensor H ∘ₗ comul = 0) :
    D = (contract φ σ D).lTensor H ∘ₗ comul -
      (TensorProduct.assoc k H H H).toLinearMap ∘ₗ
        (comul (R := k) (A := H)).rTensor H ∘ₗ contract φ σ D +
      (comul (R := k) (A := H)).lTensor H ∘ₗ contract φ σ D -
      (TensorProduct.assoc k H H H).toLinearMap ∘ₗ (contract φ σ D).rTensor H ∘ₗ comul := by
  have h := congrArg (contract φ σ) hD
  rw [contract_add, contract_sub, contract_add, contract_sub, contract_zero,
    contract_lTensor_comp_comul hφ1 hσa, contract_coface_first hφr hσΔ hσb,
    contract_comp_lTensor, contract_comp_lTensor, contract_comp_lTensor,
    contract_coface_last, LinearMap.comp_assoc] at h
  rw [← sub_eq_zero]
  refine Eq.trans ?_ h
  abel

end Cofaces

section Derivation

variable {X : Type*} [Ring X] [Algebra k X]
  (hσm : ∀ a b, σ (a * b) = σ b * σ a)
  (hσa : ∀ a, ∑ i ∈ (ℛ k a).index, (ℛ k a).right i * σ ((ℛ k a).left i) =
    counit (R := k) a • (1 : H))
  (hinv : ∀ a y, ∑ i ∈ (ℛ k a).index, φ ((ℛ k a).right i * (y * σ ((ℛ k a).left i))) =
    counit (R := k) a * φ y)

theorem contract_apply_eq_contractFirst_sum (D : H →ₗ[k] H ⊗[k] X) (a : H) :
    contract φ σ D a = contractFirst φ (∑ i ∈ (ℛ k a).index,
      D ((ℛ k a).right i) * (σ ((ℛ k a).left i) ⊗ₜ[k] (1 : X))) := by
  have key : ∀ (s : H) (u : H ⊗[k] X),
      contractPair φ (s ⊗ₜ[k] u) = contractFirst φ (u * (s ⊗ₜ[k] (1 : X))) := by
    intro s u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul x m => simp
    | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, add_mul, hu, hv]
  simp only [contract_eq_sum, key, map_sum]

include hσm hσa hinv in
/-- The contraction of a derivation along `(1 ⊗ P) Δ` is a derivation along `P`. -/
theorem contract_derivation (P : H →ₐ[k] X) (D : H →ₗ[k] H ⊗[k] X)
    (hD : ∀ a b, D (a * b) =
      D a * P.toLinearMap.lTensor H (comul b) + P.toLinearMap.lTensor H (comul a) * D b) (a b : H) :
    contract φ σ D (a * b) = contract φ σ D a * P b + P a * contract φ σ D b := by
  set Q : H →ₐ[k] H ⊗[k] X :=
    (Algebra.TensorProduct.map (AlgHom.id k H) P).comp (Bialgebra.comulAlgHom k H) with hQdef
  have hQ : ∀ x, P.toLinearMap.lTensor H (comul x) = Q x := fun x => by
    simp only [hQdef, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]
    generalize comul (R := k) x = w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simp
    | add u v hu hv => simp only [map_add, hu, hv]
  have hassoc : ∀ c : H, (∑ i ∈ (ℛ k c).index,
      ∑ j ∈ (ℛ k ((ℛ k c).right i)).index, ((ℛ k ((ℛ k c).right i)).left j *
        σ ((ℛ k c).left i)) ⊗ₜ[k] P ((ℛ k ((ℛ k c).right i)).right j)) = (1 : H) ⊗ₜ[k] P c := by
    intro c
    let Ψ : H ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] X :=
      (TensorProduct.map (LinearMap.mul' k H ∘ₗ (TensorProduct.comm k H H).toLinearMap ∘ₗ
        σ.rTensor H) P.toLinearMap) ∘ₗ (TensorProduct.assoc k H H H).symm.toLinearMap
    have hΨ : ∀ p q r : H, Ψ (p ⊗ₜ[k] (q ⊗ₜ[k] r)) = (q * σ p) ⊗ₜ[k] P r := by simp [Ψ]
    have h := congrArg Ψ (sum_tmul_tmul_eq (ℛ k c) (fun i => ℛ k ((ℛ k c).left i))
      (fun i => ℛ k ((ℛ k c).right i)))
    simp only [map_sum, hΨ] at h
    rw [← h]
    simp only [← TensorProduct.sum_tmul, hσa, ← TensorProduct.smul_tmul', ← TensorProduct.tmul_smul,
      ← map_smul, ← TensorProduct.tmul_sum, ← map_sum, sum_counit_smul (ℛ k c)]
  have hQσ : ∀ c : H, ∑ i ∈ (ℛ k c).index,
      Q ((ℛ k c).right i) * (σ ((ℛ k c).left i) ⊗ₜ[k] (1 : X)) = (1 : H) ⊗ₜ[k] P c := by
    intro c
    rw [← hassoc c]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hQdef, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]
    conv_lhs => rw [← (ℛ k ((ℛ k c).right i)).eq]
    simp [Finset.sum_mul]
  have hleft : ∀ (w : H ⊗[k] X) (m : X),
      contractFirst φ (w * ((1 : H) ⊗ₜ[k] m)) = contractFirst φ w * m := by
    intro w m
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul x u => simp
    | add u v hu hv => simp only [add_mul, map_add, hu, hv]
  have hright : ∀ (c : H) (u : H ⊗[k] X),
      ∑ i ∈ (ℛ k c).index,
        contractFirst φ (Q ((ℛ k c).right i) * (u * (σ ((ℛ k c).left i) ⊗ₜ[k] (1 : X)))) =
      P c * contractFirst φ u := by
    intro c u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [add_mul, mul_add, map_add, Finset.sum_add_distrib, hu, hv]
    | tmul y m =>
      let Ψ : H ⊗[k] (H ⊗[k] H) →ₗ[k] X :=
        contractFirst φ ∘ₗ TensorProduct.map
          (LinearMap.mul' k H ∘ₗ (TensorProduct.comm k H H).toLinearMap ∘ₗ
            (LinearMap.mulLeft k y ∘ₗ σ).rTensor H) (LinearMap.mulRight k m ∘ₗ P.toLinearMap) ∘ₗ
          (TensorProduct.assoc k H H H).symm.toLinearMap
      have hΨ : ∀ p q r : H,
          Ψ (p ⊗ₜ[k] (q ⊗ₜ[k] r)) = φ (q * (y * σ p)) • (P r * m) := by simp [Ψ]
      have h := congrArg Ψ (sum_tmul_tmul_eq (ℛ k c) (fun i => ℛ k ((ℛ k c).left i))
        (fun i => ℛ k ((ℛ k c).right i)))
      simp only [map_sum, hΨ] at h
      calc _ = ∑ i ∈ (ℛ k c).index, ∑ j ∈ (ℛ k ((ℛ k c).right i)).index,
            φ ((ℛ k ((ℛ k c).right i)).left j * (y * σ ((ℛ k c).left i))) •
              (P ((ℛ k ((ℛ k c).right i)).right j) * m) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hQdef, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]
            conv_lhs => rw [← (ℛ k ((ℛ k c).right i)).eq]
            simp [Finset.sum_mul]
        _ = ∑ i ∈ (ℛ k c).index, (counit (R := k) ((ℛ k c).left i) * φ y) •
              (P ((ℛ k c).right i) * m) := by
            rw [← h]
            simp only [← Finset.sum_smul, hinv]
        _ = P c * contractFirst φ (y ⊗ₜ[k] m) := by
            simp only [contractFirst_tmul, mul_comm _ (φ y), mul_smul, ← Finset.smul_sum,
              ← smul_mul_assoc, ← map_smul, ← Finset.sum_mul, ← map_sum,
              sum_counit_smul (ℛ k c), mul_smul_comm]
  have hsum : ∑ i ∈ (ℛ k a).index, ∑ j ∈ (ℛ k b).index,
      ((ℛ k a).left i * (ℛ k b).left j) ⊗ₜ[k] ((ℛ k a).right i * (ℛ k b).right j) =
        comul (R := k) (a * b) := by
    rw [Bialgebra.comul_mul, ← (ℛ k a).eq, ← (ℛ k b).eq, Finset.sum_mul_sum]
    simp
  have hab : contract φ σ D (a * b) = ∑ i ∈ (ℛ k a).index, ∑ j ∈ (ℛ k b).index,
      contractFirst φ (D ((ℛ k a).right i * (ℛ k b).right j) *
        ((σ ((ℛ k b).left j) * σ ((ℛ k a).left i)) ⊗ₜ[k] (1 : X))) := by
    have key : ∀ (s : H) (u : H ⊗[k] X),
        contractPair φ (s ⊗ₜ[k] u) = contractFirst φ (u * (s ⊗ₜ[k] (1 : X))) := by
      intro s u
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul x m => simp
      | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, add_mul, hu, hv]
    rw [contract, LinearMap.comp_apply, LinearMap.comp_apply, ← hsum]
    simp [hσm, key]
  rw [hab, contract_apply_eq_contractFirst_sum D a, contract_apply_eq_contractFirst_sum D b,
    ← hleft]
  simp only [hD, hQ, add_mul, map_add, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : ∀ j, Q ((ℛ k b).right j) *
        ((σ ((ℛ k b).left j) * σ ((ℛ k a).left i)) ⊗ₜ[k] (1 : X)) =
        Q ((ℛ k b).right j) * (σ ((ℛ k b).left j) ⊗ₜ[k] (1 : X)) *
          (σ ((ℛ k a).left i) ⊗ₜ[k] (1 : X)) := fun j => by simp [mul_assoc]
    rw [← map_sum]
    simp only [mul_assoc (D _), h, ← Finset.mul_sum, ← Finset.sum_mul, hQσ]
    simp
  · rw [Finset.sum_comm, map_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hright]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_assoc]

end Derivation

end StandardForms.FrobeniusSchur
