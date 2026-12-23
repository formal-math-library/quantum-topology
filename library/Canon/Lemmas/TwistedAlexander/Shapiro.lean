import Canon.Lemmas.TwistedAlexander.Regular
import Mathlib.RepresentationTheory.Homological.GroupHomology.Shapiro
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Shapiro's lemma for twisted coefficients on the cosets of a subgroup

Let `φ : π → ℤ` be a homomorphism, `S` a subgroup of `π` and `R` a commutative ring. The group
`π` acts on `R[t^{±1}] ⊗_R R[π/S]` by `g • (p ⊗ x) = t^{φ(g)} p ⊗ g x`. This module is the free
`R[t^{±1}]`-module on the cosets of `S`, and the latter is the module induced from `S` by the
representation of `S` on `R[t^{±1}]` in which `s` acts as multiplication by `t^{φ(s)}`: the coset
of `g` with coefficient `p` corresponds to the class of `g⁻¹ ⊗ t^{-φ(g)} p`
(`TwistedAlexanderB.cosetEquivInduced`). By Shapiro's lemma the homology of `π` with coefficients
in `R[t^{±1}] ⊗_R R[π/S]` is therefore the homology of `S` with coefficients in `R[t^{±1}]`, as
modules over `R[t^{±1}]` and in every degree (`TwistedAlexanderB.cosetHomologyEquiv`). For the
fundamental group of a space this is the passage to the covering that belongs to `S`.
-/

open scoped LaurentPolynomial TensorProduct

open LaurentPolynomial

noncomputable section

namespace TwistedAlexanderB

variable {π R : Type} [Group π] [CommRing R] (φ : π →* Multiplicative ℤ) (S : Subgroup π)

/-- The representation of `π` on `R[t^{±1}]` in which `g` acts as multiplication by
`t^{φ(g)}`. -/
def weightRep : Representation R[T;T⁻¹] π R[T;T⁻¹] where
  toFun g := (T (φ g).toAdd : R[T;T⁻¹]) • LinearMap.id
  map_one' := by
    rw [φ.map_one, toAdd_one, T_zero, one_smul]
    rfl
  map_mul' g g' := by
    rw [φ.map_mul, toAdd_mul, T_add, smul_mul_smul_comm]
    rfl

/-- In the representation `weightRep φ`, the element `g` sends `p` to `t^{φ(g)} p`. -/
theorem weightRep_apply (g : π) (p : R[T;T⁻¹]) :
    weightRep φ g p = T (φ g).toAdd * p := rfl

/-- The module induced from the subgroup `S` by the representation of `S` on `R[t^{±1}]` in
which `s` acts as multiplication by `t^{φ(s)}`. -/
abbrev InducedModule : Type :=
  Representation.IndV S.subtype (weightRep (R := R) (φ.comp S.subtype))

/-- The class of `g ⊗ p` in the induced module. -/
abbrev inducedMk (g : π) : R[T;T⁻¹] →ₗ[R[T;T⁻¹]] InducedModule (R := R) φ S :=
  Representation.IndV.mk S.subtype (weightRep (R := R) (φ.comp S.subtype)) g

/-- In the induced module, `s g ⊗ t^{φ(s)} p` and `g ⊗ p` have the same class, for `s` in the
subgroup. -/
theorem inducedMk_mul (s : S) (g : π) (p : R[T;T⁻¹]) :
    inducedMk φ S ((s : π) * g) (T (φ s).toAdd * p) = inducedMk φ S g p := by
  have h := Representation.Coinvariants.mk_self_apply
    (Representation.tprod ((Representation.leftRegular R[T;T⁻¹] π).comp S.subtype)
      (weightRep (R := R) (φ.comp S.subtype))) s
    ((MonoidAlgebra.single g 1 : MonoidAlgebra R[T;T⁻¹] π) ⊗ₜ[R[T;T⁻¹]] p)
  rw [Representation.tprod_apply, TensorProduct.map_tmul] at h
  simpa [weightRep_apply] using h

/-- The map from the free `R[t^{±1}]`-module on the cosets of `S` to the induced module: the
coset of `g` with coefficient `p` goes to the class of `g⁻¹ ⊗ t^{-φ(g)} p`. -/
def cosetToInduced : ((π ⧸ S) →₀ R[T;T⁻¹]) →ₗ[R[T;T⁻¹]] InducedModule (R := R) φ S :=
  Finsupp.lsum R[T;T⁻¹] fun x : π ⧸ S =>
    inducedMk φ S (x.out)⁻¹ ∘ₗ ((T (-(φ x.out).toAdd) : R[T;T⁻¹]) • LinearMap.id)

/-- The map `cosetToInduced` sends the coset of `g` with coefficient `p` to the class of
`g⁻¹ ⊗ t^{-φ(g)} p`, for every representative `g` of the coset. -/
theorem cosetToInduced_single_mk (g : π) (p : R[T;T⁻¹]) :
    cosetToInduced φ S (Finsupp.single (QuotientGroup.mk g : π ⧸ S) p)
      = inducedMk φ S g⁻¹ (T (-(φ g).toAdd) * p) := by
  have hs : ((QuotientGroup.mk g : π ⧸ S).out)⁻¹ * g ∈ S :=
    QuotientGroup.eq.mp (QuotientGroup.out_eq' _)
  have h := inducedMk_mul φ S ⟨_, S.inv_mem hs⟩ ((QuotientGroup.mk g : π ⧸ S).out)⁻¹
    (T (-(φ (QuotientGroup.mk g : π ⧸ S).out).toAdd) * p)
  rw [cosetToInduced, Finsupp.lsum_single, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.id_apply, smul_eq_mul, ← h]
  congr 1
  · simp
  · rw [← mul_assoc, ← T_add]
    congr 2
    simp only [map_inv, map_mul, toAdd_inv, toAdd_mul]
    ring

/-- The map from the induced module to the free `R[t^{±1}]`-module on the cosets of `S`: the
class of `g ⊗ p` goes to the coset of `g⁻¹` with coefficient `t^{-φ(g)} p`. -/
def inducedToCoset : InducedModule (R := R) φ S →ₗ[R[T;T⁻¹]] ((π ⧸ S) →₀ R[T;T⁻¹]) :=
  Representation.Coinvariants.lift _
    (TensorProduct.lift
      ((Finsupp.lsum R[T;T⁻¹] fun g : π =>
        LinearMap.toSpanSingleton R[T;T⁻¹] (R[T;T⁻¹] →ₗ[R[T;T⁻¹]] ((π ⧸ S) →₀ R[T;T⁻¹]))
          (Finsupp.lsingle (QuotientGroup.mk g⁻¹ : π ⧸ S) ∘ₗ
            ((T (-(φ g).toAdd) : R[T;T⁻¹]) • LinearMap.id))) ∘ₗ
        (MonoidAlgebra.coeffLinearEquiv R[T;T⁻¹]).toLinearMap))
    (fun s => by
      refine TensorProduct.ext' fun x a => ?_
      induction x using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy =>
        rw [TensorProduct.add_tmul, map_add, map_add, hx, hy]
      | single g c =>
        have hq : (QuotientGroup.mk ((s : π) * g)⁻¹ : π ⧸ S) = QuotientGroup.mk g⁻¹ :=
          QuotientGroup.eq.mpr (by simp)
        have hc : ∀ (g : π) (c : R[T;T⁻¹]), MonoidAlgebra.coeffLinearEquiv R[T;T⁻¹]
            (MonoidAlgebra.single g c) = Finsupp.single g c := fun _ _ => rfl
        simp only [LinearMap.comp_apply, Representation.tprod_apply, TensorProduct.map_tmul,
          MonoidHom.comp_apply, Subgroup.coe_subtype, Representation.ofMulAction_single,
          smul_eq_mul, TensorProduct.lift.tmul, LinearEquiv.coe_coe,
          hc, Finsupp.lsum_single,
          LinearMap.toSpanSingleton_apply, LinearMap.smul_apply, LinearMap.id_apply,
          Finsupp.lsingle_apply, weightRep_apply, hq, map_mul, toAdd_mul]
        rw [← mul_assoc, ← T_add, neg_add_rev, neg_add_cancel_right])

/-- The map `inducedToCoset` sends the class of `g ⊗ p` to the coset of `g⁻¹` with coefficient
`t^{-φ(g)} p`. -/
theorem inducedToCoset_mk (g : π) (p : R[T;T⁻¹]) :
    inducedToCoset φ S (inducedMk φ S g p)
      = Finsupp.single (QuotientGroup.mk g⁻¹ : π ⧸ S) (T (-(φ g).toAdd) * p) := by
  have hc : MonoidAlgebra.coeffLinearEquiv R[T;T⁻¹]
      (MonoidAlgebra.single g (1 : R[T;T⁻¹])) = Finsupp.single g 1 := rfl
  simp only [inducedToCoset, inducedMk, Representation.IndV.mk, LinearMap.comp_apply,
    TensorProduct.mk_apply, Representation.Coinvariants.lift_mk, TensorProduct.lift.tmul,
    LinearEquiv.coe_coe, hc, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul,
    LinearMap.smul_apply, LinearMap.id_apply, Finsupp.lsingle_apply, smul_eq_mul]

/-- The free `R[t^{±1}]`-module on the cosets of `S` is the module induced from `S` by
`R[t^{±1}]`. -/
def cosetEquivInduced : ((π ⧸ S) →₀ R[T;T⁻¹]) ≃ₗ[R[T;T⁻¹]] InducedModule (R := R) φ S :=
  LinearEquiv.ofLinearMap (cosetToInduced φ S) (inducedToCoset φ S)
    (by
      refine Representation.IndV.hom_ext _ _ fun g => LinearMap.ext fun p => ?_
      change cosetToInduced φ S (inducedToCoset φ S (inducedMk φ S g p)) = inducedMk φ S g p
      rw [inducedToCoset_mk, cosetToInduced_single_mk, inv_inv, map_inv, toAdd_inv, neg_neg,
        ← mul_assoc, ← T_add, add_neg_cancel, T_zero, one_mul])
    (by
      refine Finsupp.lhom_ext fun x p => ?_
      induction x using QuotientGroup.induction_on with
      | H g =>
        rw [LinearMap.comp_apply, LinearMap.id_apply, cosetToInduced_single_mk,
          inducedToCoset_mk, inv_inv, map_inv, toAdd_inv, neg_neg, ← mul_assoc, ← T_add,
          add_neg_cancel, T_zero, one_mul])

/-- The equivalence `cosetEquivInduced` sends the coset of `g` with coefficient `p` to the class of
`g⁻¹ ⊗ t^{-φ(g)} p`. -/
theorem cosetEquivInduced_single_mk (g : π) (p : R[T;T⁻¹]) :
    cosetEquivInduced φ S (Finsupp.single (QuotientGroup.mk g : π ⧸ S) p)
      = inducedMk φ S g⁻¹ (T (-(φ g).toAdd) * p) :=
  cosetToInduced_single_mk φ S g p

/-- **Shapiro's lemma for the cosets of a subgroup.**  The homology of `π` with coefficients in
`R[t^{±1}] ⊗_R R[π/S]`, for an action that is given on pure tensors by
`g • (p ⊗ x) = t^{φ(g)} p ⊗ g x`, is the homology of the subgroup `S` with coefficients in
`R[t^{±1}]`, on which `s` acts as multiplication by `t^{φ(s)}`; in every degree. -/
def cosetHomologyEquiv
    (ρ : Representation R[T;T⁻¹] π (R[T;T⁻¹] ⊗[R] MonoidAlgebra R (π ⧸ S)))
    (hρ : ∀ (g : π) (p : R[T;T⁻¹]) (x : π ⧸ S), ρ g (p ⊗ₜ[R] MonoidAlgebra.single x 1) =
      (T (φ g).toAdd * p) ⊗ₜ[R] MonoidAlgebra.single (g • x) 1) (n : ℕ) :
    groupHomology (Rep.of ρ) n ≃ₗ[R[T;T⁻¹]]
      groupHomology (Rep.of (weightRep (R := R) (φ.comp S.subtype))) n :=
  (CategoryTheory.Iso.trans (groupHomology.mapIso (A := Rep.of ρ)
      (B := Rep.ind S.subtype (Rep.of (weightRep (R := R) (φ.comp S.subtype))))
      (MulEquiv.refl π) ((tensorFinsuppEquiv R (π ⧸ S)).trans (cosetEquivInduced φ S))
      (fun g => by
        apply tensor_monoidAlgebra_hom_ext
        intro p x
        induction x using QuotientGroup.induction_on with
        | H h =>
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, MulEquiv.refl_apply,
            LinearEquiv.trans_apply]
          change cosetEquivInduced φ S (tensorFinsuppEquiv R (π ⧸ S)
              (ρ g (p ⊗ₜ[R] MonoidAlgebra.single (QuotientGroup.mk h) 1)))
            = Representation.ind S.subtype (weightRep (R := R) (φ.comp S.subtype)) g
              (cosetEquivInduced φ S (tensorFinsuppEquiv R (π ⧸ S)
                (p ⊗ₜ[R] MonoidAlgebra.single (QuotientGroup.mk h) 1)))
          rw [hρ, MulAction.Quotient.smul_mk, tensorFinsuppEquiv_tmul_single,
            tensorFinsuppEquiv_tmul_single, one_smul, one_smul, cosetEquivInduced_single_mk,
            cosetEquivInduced_single_mk, Representation.ind_mk, smul_eq_mul, mul_inv_rev,
            φ.map_mul, toAdd_mul, ← mul_assoc, ← T_add, neg_add_rev, neg_add_cancel_right]) n)
    (by
      classical
      exact groupHomology.indIso S
        (Rep.of (weightRep (R := R) (φ.comp S.subtype))) n)).toLinearEquiv

end TwistedAlexanderB
