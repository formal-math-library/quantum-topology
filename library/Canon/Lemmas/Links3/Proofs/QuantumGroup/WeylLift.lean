import Canon.Lemmas.Links3.Proofs.QuantumGroup.WeylVector
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.Universal
import Canon.Published3.QuantumGroup.WeylLift

/-!
# The universal property of Weyl modules in rank one

For a Cartan datum of rank one, `Canon.LusztigSpecialisation.weylDesc` is the homomorphism from the
Weyl module of highest weight `n` to a finite-dimensional module that sends the highest weight
vector to a given vector of weight `n` which is killed by the divided powers of `E`.  It is the
official homomorphism `Published3.weylLift`; the condition of the latter on the divided powers of
`F` holds in every finite-dimensional module.

## Main results

* `exists_equiv_weylDesc_eq_weylLift`
-/

namespace Published3.Links.WeylLift

open QuantumGroup
open Canon (LusztigSpecialisation lusztigForm)
open Canon.LusztigSpecialisation (ofForm weylDesc)

/-- A Cartan datum of rank one is of finite type. -/
theorem isFiniteType_of_subsingleton {I : Type*} [Fintype I] [Subsingleton I] (C : CartanDatum I) :
    C.IsFiniteType := fun β hβ => by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hβ
  have hd : (0 : ℤ) < C.d i := Int.natCast_pos.2 (C.d_pos i)
  have h : C.rootNorm β = 2 * C.d i * β i ^ 2 := by
    rw [CartanDatum.rootNorm, CartanDatum.form, Fintype.sum_subsingleton _ i,
      CartanDatum.toWeight, Fintype.sum_subsingleton _ i, Pi.smul_apply, CartanDatum.simpleRoot,
      C.cartan_diag, smul_eq_mul]
    ring
  replace hi : β i ≠ 0 := hi
  rw [h]
  positivity

variable {I : Type} [Fintype I] [DecidableEq I] [Subsingleton I] (C : CartanDatum I)
  {k : Type*} [Field k] [CharZero k] {ζ : kˣ} {M : Type*} [AddCommGroup M] [Module k M]
  [Module (LusztigSpecialisation C.toOther ζ) M]
  [IsScalarTower k (LusztigSpecialisation C.toOther ζ) M] [FiniteDimensional k M]
  {i : I} {n : I → ℕ} {v : M}

/-- **The universal property of Weyl modules in rank one.**  The homomorphism of the proofs,
composed with an isomorphism of Weyl modules, is the official one. -/
theorem exists_equiv_weylDesc_eq_weylLift
    (hv : v ∈ Canon.LusztigSpecialisation.weightSpace C.toOther ζ M fun l => (n l : ℤ))
    (hE : ∀ r, r ≠ 0 → ofForm C.toOther ζ (lusztigForm.dividedE C.toOther i r) • v = 0) :
    ∃ e : Tilting.WeylModule C k ζ (fun i => (n i : ℤ)) ≃ₗ[k]
        LusztigSpecialisation.WeylModule C.toOther ζ n,
      (e (weylVector C k ζ fun i => (n i : ℤ)) =
          Canon.LusztigSpecialisation.weylVector C.toOther ζ n ∧
        ∀ u w, e (u • w) = RestrictedUq.otherEquiv C k ζ u • e w) ∧
      ∃ hC hx hv' hE' hF', ∀ w, weylDesc hv hE (e w) =
        weylLift (C := C) hC hx (RestrictedUq.otherRep C ζ M) (v := v) hv' hE' hF' w := by
  obtain ⟨e, he, -⟩ := existsUnique_weylModule_equiv C ζ n
  have hx : C.IsDominant fun l => (n l : ℤ) := fun l => Int.natCast_nonneg _
  have hE' : ∀ j (r : ℕ), r ≠ 0 → RestrictedUq.otherRep C ζ M
      (RestrictedUq.E (RootDatum.rootLattice C) k ζ j r) v = 0 := fun j r hr => by
    obtain rfl := Subsingleton.elim i j
    rw [RestrictedUq.otherRep_apply, RestrictedUq.otherEquiv_E]
    exact hE r hr
  have hF' : ∀ j (r : ℕ), (n j : ℤ) < r → RestrictedUq.otherRep C ζ M
      (RestrictedUq.F (RootDatum.rootLattice C) k ζ j r) v = 0 := fun j r hr => by
    obtain rfl := Subsingleton.elim i j
    rw [RestrictedUq.otherRep_apply, RestrictedUq.otherEquiv_F]
    exact Canon.LusztigSpecialisation.dividedF_smul_eq_zero
      (Canon.LusztigSpecialisation.mem_weightSpace_nat hv) hE hr
  refine ⟨e, he, isFiniteType_of_subsingleton C, hx,
    (RestrictedUq.weightSpace_otherRep C ζ M _).ge hv, hE', hF', fun w => ?_⟩
  obtain ⟨h₁, h₂⟩ := (FurtherTheory.TiltingRibbon.exists_isRepHom_weylModule C
    (isFiniteType_of_subsingleton C) ζ hx (RestrictedUq.otherRep C ζ M)
    ((RestrictedUq.weightSpace_otherRep C ζ M _).ge hv) hE' hF').choose_spec
  obtain ⟨u, rfl⟩ := Submodule.mem_span_singleton.1
    ((Tilting.WeylModule.span_highestWeightVector C k ζ fun i => (n i : ℤ)).ge
      (Submodule.mem_top (x := w)))
  refine Eq.trans ?_ ((LinearMap.congr_fun (h₁ u) _).trans
    (congrArg (RestrictedUq.otherRep C ζ M u) h₂)).symm
  rw [he.2]
  refine (map_smul _ _ _).trans (congrArg _ ((congrArg _ he.1).trans ?_))
  exact Canon.LusztigSpecialisation.weylDesc_weylVector hv hE

end Published3.Links.WeylLift
