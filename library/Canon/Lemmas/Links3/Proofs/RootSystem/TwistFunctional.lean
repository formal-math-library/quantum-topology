/-
Functionals and characters on the group ring of the root lattice.
-/
import Canon.Lemmas.Links3.Proofs.QuantumGroup.LevelCharacter
import Canon.Lemmas.Links3.Proofs.RootSystem.RootCharacter
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.TwistCharacter
import Canon.Published3.RootSystem.GaussianEvaluation
import Canon.Published3.RootSystem.PochhammerIdeal
import Canon.Published3.RootSystem.RootLatticeCharacter
import Canon.Published3.RootSystem.TwistExponent
import Canon.Published3.RootSystem.WeylDenominatorSquare

/-!
# The group ring of the root lattice

Some proofs compute the twists of the quantum invariants in the group ring of the root lattice,
whose elements they give by functions of finite support on the simple roots.  Forgetting that the
support is finite turns their functionals and elements into the official ones.  The ideals are the
same.

## Main results

* `Published3.Links.TwistFunctional.gaussianEvaluation_mapDomain`: the Gauss functional.
* `Published3.Links.TwistFunctional.mapDomain_denominatorSquare`: the square of the Weyl
  denominator.
* `Published3.Links.TwistFunctional.rootPochhammerIdeal_toOther`: the Pochhammer ideals.
* `Published3.Links.TwistFunctional.twistExponentOfRoot_eq`: the exponents of the twists.
* `Published3.Links.TwistFunctional.mapDomain_rootCharacter`: the characters.
-/

open QuantumGroup AddMonoidAlgebra

namespace Published3.Links.TwistFunctional

variable {I : Type*} [Fintype I] (C : CartanDatum I) {R : Type*} [CommRing R]

/-- The Gauss functional of the proofs is the Gaussian evaluation, for the framings `1` and `-1`. -/
theorem gaussianEvaluation_mapDomain (ε : ℤˣ) (q : Rˣ) (f : AddMonoidAlgebra R (I →₀ ℤ)) :
    gaussianEvaluation C ε q (f.mapDomain (⇑)) = C.toOther.gaussValue q ε f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [mapDomain_add, map_add, map_add, hf, hg]
  | single β c =>
    rw [mapDomain_single, Canon.CartanDatum.gaussValue_single, Canon.CartanDatum.halfNorm,
      C.form_toOther_self]
    simp [gaussianEvaluation, AddMonoidAlgebra.coeffLinearEquiv]

/-- The positive roots are the same. -/
theorem bijOn_positiveRoots :
    Set.BijOn (fun β : I →₀ ℤ => ⇑β) C.toOther.positiveRoots C.positiveRoots :=
  ⟨fun _ hβ => C.mem_positiveRoots_toOther.1 hβ, DFunLike.coe_injective.injOn, fun β hβ =>
    ⟨Finsupp.equivFunOnFinite.symm β, C.mem_positiveRoots_toOther.2 hβ, rfl⟩⟩

/-- The squares of the Weyl denominator are the same. -/
theorem mapDomain_denominatorSquare :
    mapDomain (⇑) (C.toOther.denominatorSquare (R := R)) = weylDenominatorSquare R C := by
  have hinj : Function.Injective (mapDomainRingHom R (Finsupp.coeFnAddHom (ι := I) (M := ℤ))) :=
    mapDomain_injective DFunLike.coe_injective
  change (mapDomainRingHom R (Finsupp.coeFnAddHom (ι := I) (M := ℤ))).toMonoidHom _ = _
  rw [Canon.CartanDatum.denominatorSquare, MonoidHom.map_finprod_of_injective _ hinj]
  simp_rw [MonoidHom.map_finprod_of_injective _ hinj]
  refine finprod_mem_eq_of_bijOn _ (bijOn_positiveRoots C) fun β _ => ?_
  change mapDomainRingHom R (Finsupp.coeFnAddHom (ι := I) (M := ℤ)) _ = _
  rw [map_add, map_sub, map_ofNat]
  simp only [mapDomainRingHom_apply, mapDomain_single, map_neg]
  rfl

omit [Fintype I] in
/-- The Pochhammer ideals are the same.  Their generators differ by the sign `(-1) ^ M`. -/
theorem rootPochhammerIdeal_toOther (q : Rˣ) (M : ℕ) :
    C.toOther.rootPochhammerIdeal q M = rootPochhammerIdeal C (q : R) M := by
  rw [Canon.CartanDatum.rootPochhammerIdeal, rootPochhammerIdeal, Ideal.span, Ideal.span,
    Submodule.span_range_eq_iSup, Submodule.span_range_eq_iSup]
  refine iSup_congr fun i => .trans (congrArg (fun x => Ideal.span {x}) ?_)
    (Ideal.span_singleton_mul_right_unit (isUnit_neg_one.pow M) _)
  rw [Canon.CartanDatum.rootPochhammer, Ring.qPochhammer]
  conv_rhs => rw [← Finset.card_range M, ← Finset.prod_const, Finset.card_range,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← map_pow, mul_neg_one, neg_sub, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
    single_mul_single, add_zero, one_mul]
  rfl

/-- The exponents of the twists are the same. -/
theorem twistExponentOfRoot_eq (β : I →₀ ℤ) :
    C.toOther.twistExponentOfRoot β = twistExponent C β := by
  have h : C.form β (C.toWeight β + 2 • C.rho) = C.rootNorm β + 2 * C.form β C.rho := by
    rw [C.form_add_right, two_smul, C.form_add_right, two_mul, CartanDatum.rootNorm]
  rw [Canon.CartanDatum.twistExponentOfRoot, Canon.CartanDatum.halfNorm, C.form_toOther_self,
    C.weightPairing_toOther, C.weylVector_toOther, twistExponent, h,
    Int.add_mul_ediv_left _ _ two_ne_zero]

omit [Fintype I] C in
/-- The characters of the proofs, over any ring `R`, are the images of those with integral
coefficients, for all dominant weights in the root lattice. -/
theorem mapDomain_rootCharacter {I : Type} [Fintype I] {C : CartanDatum I} (hC : C.IsFiniteType)
    {β : I →₀ ℤ} (hβ : 0 ≤ C.toWeight β) :
    mapDomain (⇑) (C.toOther.rootCharacter R β) =
      mapRingHom (I → ℤ) (Int.castRingHom R) (rootLatticeCharacter hC β) := by
  have hD := C.isFiniteType_toOther hC
  have hl : C.toOther.weightLattice.IsDominant (C.toOther.weightLattice.rootHom β) := by
    rw [RootCharacter.rootHom_eq]
    exact hβ
  obtain ⟨χ, hχ⟩ := hD.exists_mapDomain_eq_weylCharacter hl
  rw [Canon.CartanDatum.IsFiniteType.rootCharacter_eq hD hχ]
  have h : C.toOther.weylCharacter (C.toWeight β) = C.weylCharacter (C.toWeight β) := by
    have := LevelCharacter.weylCharacter_toOther hC fun i => (C.toWeight β i).toNat
    simpa [Int.toNat_of_nonneg (hβ _)] using this
  have hχ' : mapDomain (⇑) χ = rootLatticeCharacter hC β := by
    ext γ
    obtain ⟨γ, rfl⟩ : ∃ γ' : I →₀ ℤ, ⇑γ' = γ := ⟨Finsupp.equivFunOnFinite.symm γ, rfl⟩
    rw [rootLatticeCharacter, coeff_comapDomain, Finsupp.comapDomain_apply, ← h,
      ← RootCharacter.rootHom_eq, ← hχ, ← RootCharacter.rootHom_eq, coeff_mapDomain,
      coeff_mapDomain, Finsupp.mapDomain_apply hD.rootHom_injective,
      Finsupp.mapDomain_apply DFunLike.coe_injective]
  rw [← hχ']
  exact congrArg (· χ) (mapRingHom_comp_mapDomainRingHom (Int.castRingHom R)
    (Finsupp.coeFnAddHom (ι := I) (M := ℤ))).symm

end Published3.Links.TwistFunctional
