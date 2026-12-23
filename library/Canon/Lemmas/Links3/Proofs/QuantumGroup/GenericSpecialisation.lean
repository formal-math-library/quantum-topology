import Canon.Bridge.Proofs.QuantumGroup.Specialisation
import Canon.Other.Proofs.Lemmas.QuantumGroup.GenericSpecialisation
import Canon.Published3.QuantumGroup.GenericSpecialisation

/-!
# Specialisation of the quantum group at a transcendental parameter

The proofs use the quantum group of the root lattice over `ℚ(q)`, its Lusztig form over `ℚ[q, q⁻¹]`
and the specialisation of this form at a unit `ζ` of a field of characteristic zero. All three are
isomorphic to the official versions. Under these isomorphisms the extension of scalars of the
Lusztig form to `ℚ(q)`, and the homomorphism from the quantum group over `ℚ(q)` to the one at a
transcendental `ζ`, are the official ones.

## Main results

* `genericEquiv_lusztigFormBaseChange`: the extension of scalars.
* `injective_evalLaurent_iff`: the condition on `ζ`.
* `otherEquiv_genericSpecialisation`: the specialisation at a transcendental parameter.
-/

noncomputable section

namespace Published3.Links.GenericSpecialisation

open _root_.QuantumGroup
open scoped TensorProduct

section BaseChange

variable {I : Type*} (C : CartanDatum I)

attribute [local instance] Canon.LusztigSpecialisation.laurentRatFuncAlgebra

/-- The isomorphism of the extensions of scalars to `ℚ(q)` of the two versions of the Lusztig form
over `ℚ[q, q⁻¹]`. -/
def tensorEquiv :
    RatFunc ℚ ⊗[laurentSubalgebra ℚ ℚ] Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C) ≃ₐ[RatFunc ℚ]
      RatFunc ℚ ⊗[LaurentPolynomial ℚ] Canon.lusztigForm C.toOther :=
  Algebra.TensorProduct.semilinearCongr genericLaurentEquiv.symm
    (fun a => (coe_genericLaurent_eq a).symm)
    (Uq.lusztigFormOtherEquiv C) (Uq.lusztigFormOtherEquiv_algebraMap C)

/-- The isomorphism sends `c ⊗ x` to `c ⊗ x'`, for the element `x'` that corresponds to `x`. -/
theorem tensorEquiv_tmul (c : RatFunc ℚ) (x : Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C)) :
    tensorEquiv C (c ⊗ₜ x) = c ⊗ₜ Uq.lusztigFormOtherEquiv C x :=
  Algebra.TensorProduct.semilinearCongr_tmul _ _ _ _ c x

/-- **Extension of scalars.** The map `c ⊗ x ↦ c x` of the proofs, from the extension of scalars of
the Lusztig form to the quantum group over `ℚ(q)`, is the official one. -/
theorem genericEquiv_lusztigFormBaseChange
    (y : RatFunc ℚ ⊗[laurentSubalgebra ℚ ℚ] Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C)) :
    Uq.genericEquiv C (lusztigFormBaseChange ℚ ℚ (RootDatum.rootLattice C) y) =
      Canon.LusztigSpecialisation.formBaseChange C.toOther (tensorEquiv C y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul c x =>
    refine (congrArg _ (lusztigFormMul_tmul ℚ ℚ (RootDatum.rootLattice C) c x)).trans ?_
    rw [map_smul, tensorEquiv_tmul, Canon.LusztigSpecialisation.formBaseChange_tmul]
    rfl
  | add a b ha hb => simp only [map_add, ha, hb]

end BaseChange

section Specialisation

variable {k : Type*} [Field k] [CharZero k] (ζ : kˣ)

/-- **The condition on the parameter.** Evaluation of Laurent polynomials at `ζ` is injective
exactly when `ζ` is transcendental. -/
theorem injective_evalLaurent_iff :
    Function.Injective (Canon.evalLaurent ζ) ↔ Transcendental ℤ (ζ : k) := by
  have h : Transcendental ℤ (ζ : k) ↔ Transcendental ℚ (ζ : k) :=
    not_congr (IsFractionRing.isAlgebraic_iff ℤ ℚ k)
  have he : ⇑(Canon.evalLaurent ζ) = laurentAEval (R₀ := ℚ) ζ := by
    ext f
    induction f using LaurentPolynomial.induction_on' with
    | add p r hp hr => rw [map_add, map_add, hp, hr]
    | C_mul_T n a =>
      rw [map_mul, map_mul, laurentAEval_T, laurentAEval_C, Canon.evalLaurent_T,
        Canon.evalLaurent, LaurentPolynomial.eval₂_C]
      rfl
  rw [h]
  refine ⟨fun hi => ?_, fun ht => he ▸ laurentAEval_injective ζ ht⟩
  have hp : ⇑(Polynomial.aeval (R := ℚ) (ζ : k)) = Canon.evalLaurent ζ ∘ Polynomial.toLaurent :=
    funext fun p => (LaurentPolynomial.eval₂_toLaurent _ _ p).symm
  rw [transcendental_iff_injective, hp]
  exact hi.comp Polynomial.toLaurent_injective

/-- Two ring homomorphisms on the quantum group over `ℚ(q)` that agree on Lusztig's form over
`ℤ[q, q⁻¹]` are equal. -/
theorem ringHom_ext {I Λ A : Type*} [AddCommGroup Λ] [Ring A] {C : CartanDatum I}
    {R : LatticeDatum C Λ} {f g : Uq (RatFunc ℚ) (genericParameter ℚ) R →+* A}
    (h : ∀ x : Uq.lusztigForm ℤ ℚ R, f x = g x) : f = g := by
  have hc : f.comp (algebraMap (RatFunc ℚ) _) = g.comp (algebraMap (RatFunc ℚ) _) :=
    IsLocalization.ringHom_ext (nonZeroDivisors (laurentSubalgebra ℤ ℚ))
      (RingHom.ext fun a => h (algebraMap _ _ a))
  refine RingHom.ext fun y => ?_
  induction (span_lusztigForm ℤ ℚ R).ge (Submodule.mem_top (x := y)) using
    Submodule.span_induction with
  | mem x hx => exact h ⟨x, hx⟩
  | zero => rw [map_zero, map_zero]
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
  | smul c x _ hx =>
    rw [Algebra.smul_def, map_mul, map_mul, hx]
    exact congrArg (· * _) (DFunLike.congr_fun hc c)

variable {I : Type} (C : CartanDatum I)

/-- **Specialisation at a transcendental parameter.** The homomorphism of the proofs from the
quantum group over `ℚ(q)` to the one at a transcendental `ζ` is the official one. -/
theorem otherEquiv_genericSpecialisation (hζ : Transcendental ℤ (ζ : k))
    (x : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) :
    RestrictedUq.otherEquiv C k ζ (genericSpecialisation (RootDatum.rootLattice C) ζ hζ x) =
      Canon.LusztigSpecialisation.genericHom C.toOther ((injective_evalLaurent_iff ζ).2 hζ)
        (Uq.genericEquiv C x) := by
  refine DFunLike.congr_fun (ringHom_ext
    (f := (RestrictedUq.otherEquiv C k ζ).toAlgHom.toRingHom.comp
      (genericSpecialisation (RootDatum.rootLattice C) ζ hζ))
    (g := (Canon.LusztigSpecialisation.genericHom C.toOther
      ((injective_evalLaurent_iff ζ).2 hζ)).comp (Uq.genericEquiv C).toAlgHom.toRingHom)
    fun x => ?_) x
  have h : genericSpecialisation (RootDatum.rootLattice C) ζ hζ x =
      RestrictedUq.ofLusztigForm (RootDatum.rootLattice C) k ζ x := by
    let := specializationAlgebra k ζ
    have e := (lusztigFormBaseChange ℤ ℚ (RootDatum.rootLattice C)).symm_apply_apply (1 ⊗ₜ x)
    rw [show lusztigFormBaseChange ℤ ℚ (RootDatum.rootLattice C) (1 ⊗ₜ x) = _ from
      (lusztigFormMul_tmul ℤ ℚ (RootDatum.rootLattice C) 1 x).trans (one_smul _ _)] at e
    refine (congrArg _ e).trans ((Algebra.TensorProduct.map_tmul _ _ _ _).trans ?_)
    rw [map_one]
    rfl
  refine (congrArg (RestrictedUq.otherEquiv C k ζ) h).trans ?_
  rw [RestrictedUq.otherEquiv_ofLusztigForm]
  exact (Canon.LusztigSpecialisation.genericHom_coe _ (Uq.lusztigFormOtherEquiv C
    ⟨x.1, Uq.lusztigForm_le_of_algebra ℤ ℚ _ x.2⟩)).symm

end Specialisation

end Published3.Links.GenericSpecialisation
