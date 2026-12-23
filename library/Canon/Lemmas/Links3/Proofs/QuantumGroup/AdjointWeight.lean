/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Links3.Proofs.QuantumGroup.GenericSpecialisation
import Canon.Lemmas.Links3.QuantumGroup.GenericSpecialisation
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixEveryParameter.Homogeneous
import Canon.Published3.QuantumGroup.AdjointWeight

/-!
# Homogeneous elements of the form with divided powers

`Canon.LusztigSpecialisation.IsHomogeneous` says that an element of the form with divided powers of
the quantum group over `ℚ(q)` is multiplied by `q ^ (α_j, δ)` under conjugation by every `K_j`.

## Main results

* `Published3.Links.AdjointWeight.isHomogeneous_iff_mem`: this means that the value of the element
  at a transcendental parameter lies in the official weight space of the weight `δ`.
* `Published3.Links.AdjointWeight.ofForm_mem`: then its value at every parameter does.
-/

namespace Published3.Links.AdjointWeight

open _root_.QuantumGroup
open Canon.LusztigSpecialisation (IsHomogeneous ofForm)

variable {I : Type} (C : CartanDatum I)

/-- The element `δ` of the root lattice as a weight: its value at `μ` is `(μ, δ)`. -/
noncomputable def weight (δ : I →₀ ℤ) : (I →₀ ℤ) →+ ℤ :=
  δ.sum fun i c => c • (RootDatum.rootLattice C).pairing i

/-- The value of a weight at a simple root. -/
theorem weight_single (δ : I →₀ ℤ) (j : I) :
    weight C δ (Finsupp.single j 1) = (C.d j : ℤ) * C.toOther.weightLattice.rootHom δ j := by
  have h : C.toOther.weightLattice.rootHom δ j = δ.sum fun i c => c * C.cartan j i :=
    Canon.CartanDatum.weightLattice_rootHom_apply δ j
  rw [h, weight, Finsupp.sum, AddMonoidHom.finsetSum_apply, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [AddMonoidHom.zsmul_apply, smul_eq_mul]
  simp [RootDatum.rootLattice]
  ring

variable {C}

/-- An element is homogeneous when every `K_μ` acts on it by conjugation through the degree. -/
theorem isHomogeneous_iff (u : Canon.lusztigForm C.toOther) (δ : I →₀ ℤ) :
    IsHomogeneous C.toOther u δ ↔ ∀ μ,
      Canon.QuantumGroup.K μ * (u : Canon.GenericQuantumGroup C.toOther) =
        ((Canon.qVar ^ weight C δ μ : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
          ((u : Canon.GenericQuantumGroup C.toOther) * Canon.QuantumGroup.K μ) := by
  have hs : ∀ j, (Canon.qVar ^ weight C δ (Finsupp.single j 1) : (RatFunc ℚ)ˣ) =
      (Canon.qVar ^ C.toOther.d j) ^ C.toOther.weightLattice.rootHom δ j := fun j => by
    rw [weight_single, zpow_mul, zpow_natCast]
    rfl
  refine ⟨fun h => ?_, fun h j => hs j ▸ h _⟩
  let S : AddSubgroup (I →₀ ℤ) :=
    { carrier := {μ | Canon.QuantumGroup.K μ * (u : Canon.GenericQuantumGroup C.toOther) =
        ((Canon.qVar ^ weight C δ μ : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
          ((u : Canon.GenericQuantumGroup C.toOther) * Canon.QuantumGroup.K μ)}
      zero_mem' := by
        simp
      add_mem' := fun {a b} ha hb => by
        change _ = _ at ha hb ⊢
        rw [← Canon.QuantumGroup.K_mul_K, mul_assoc, hb, mul_smul_comm, ← mul_assoc, ha,
          smul_mul_assoc, smul_smul, ← Units.val_mul, ← zpow_add, map_add, mul_assoc, add_comm]
      neg_mem' := fun {a} ha => by
        change _ = _ at ha ⊢
        have e := congrArg (fun z => Canon.QuantumGroup.K (-a) * z * Canon.QuantumGroup.K (-a)) ha
        simp only [← mul_assoc, Canon.QuantumGroup.K_neg_mul_K, one_mul, mul_smul_comm,
          smul_mul_assoc] at e
        rw [mul_assoc _ (Canon.QuantumGroup.K a), Canon.QuantumGroup.K_mul_K_neg, mul_one] at e
        rw [e, smul_smul, ← Units.val_mul, ← zpow_add, map_neg, neg_add_cancel, zpow_zero,
          Units.val_one, one_smul] }
  have hS : ∀ μ, μ ∈ S := fun μ => by
    induction μ using Finsupp.induction_linear with
    | zero => exact S.zero_mem
    | add a b ha hb => exact S.add_mem ha hb
    | single j n =>
      rw [← Finsupp.smul_single_one]
      exact S.zsmul_mem (show _ = _ by rw [hs]; exact h j) n
  exact hS

variable {k : Type*} [Field k] [CharZero k]

/-- The value at `ζ` of a homogeneous element lies in the weight space of its degree, for every
`ζ`. -/
theorem ofForm_mem {u : Canon.lusztigForm C.toOther} {δ : I →₀ ℤ}
    (h : IsHomogeneous C.toOther u δ) (ζ : kˣ) :
    (RestrictedUq.otherEquiv C k ζ).symm (ofForm C.toOther ζ u) ∈
      adjointWeightSpace (RootDatum.rootLattice C) k ζ (weight C δ) := by
  intro μ
  have e : Canon.lusztigForm.K C.toOther μ * u =
      (LaurentPolynomial.T (weight C δ μ) : LaurentPolynomial ℚ) •
        (u * Canon.lusztigForm.K C.toOther μ) := Subtype.ext (by
    rw [Subalgebra.coe_smul, Canon.QuantumGroup.laurent_smul_def, Canon.rationalLaurentHom_T]
    exact (isHomogeneous_iff u δ).1 h μ)
  refine (RestrictedUq.otherEquiv C k ζ).injective ?_
  rw [map_mul, map_smul, map_mul, AlgEquiv.apply_symm_apply, RestrictedUq.otherEquiv_K, ← map_mul,
    ← map_mul, e, Canon.LusztigSpecialisation.ofForm_smul, Canon.evalLaurent_T]

/-- An element of the form is homogeneous of degree `δ` exactly when its value at a transcendental
parameter lies in the official weight space of the weight `δ`. -/
theorem isHomogeneous_iff_mem (u : Canon.lusztigForm C.toOther) (δ : I →₀ ℤ) {ζ : kˣ}
    (hζ : Transcendental ℤ (ζ : k)) :
    IsHomogeneous C.toOther u δ ↔
      (RestrictedUq.otherEquiv C k ζ).symm (ofForm C.toOther ζ u) ∈
        adjointWeightSpace (RootDatum.rootLattice C) k ζ (weight C δ) := by
  refine ⟨fun h => ofForm_mem h ζ, fun h => (isHomogeneous_iff u δ).2 fun μ => ?_⟩
  set f := genericSpecialisation (RootDatum.rootLattice C) ζ hζ
  have hu : f ((Uq.genericEquiv C).symm u) =
      (RestrictedUq.otherEquiv C k ζ).symm (ofForm C.toOther ζ u) := by
    rw [AlgEquiv.eq_symm_apply, GenericSpecialisation.otherEquiv_genericSpecialisation,
      AlgEquiv.apply_symm_apply]
    exact Canon.LusztigSpecialisation.genericHom_coe _ u
  have hX : ∀ n : ℤ, ratFuncEval ζ hζ ((Canon.qVar ^ n : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
      ((ζ ^ n : kˣ) : k) := GenericSpecialisation.ratFuncEval_zpow ζ hζ
  refine (Uq.genericEquiv C).symm.injective
    (GenericSpecialisation.injective_genericSpecialisation (RootDatum.rootLattice C) ζ hζ ?_)
  have hK : (Uq.genericEquiv C).symm (Canon.QuantumGroup.K μ) =
      Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) μ := by
    rw [AlgEquiv.symm_apply_eq, Uq.genericEquiv_K]
  simp only [map_mul, map_smul, hK, GenericSpecialisation.genericSpecialisation_smul,
    GenericSpecialisation.genericSpecialisation_K, hX, f] at hu ⊢
  rw [hu]
  exact h μ

end Published3.Links.AdjointWeight
