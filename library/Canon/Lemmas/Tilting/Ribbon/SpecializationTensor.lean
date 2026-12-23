/-
The specialisation of the lattice of a tensor product of two integrable highest weight modules.
-/
import Canon.Lemmas.Tilting.LatticeTensor
import Canon.Lemmas.Tilting.Ribbon.GlobalFamily
import Canon.Lemmas.Tilting.Ribbon.Specialization
import Canon.Lemmas.Tilting.Ribbon.TensorTransportFiltration

/-!
# Specialisation of the lattice `V_A'(n) ⊗ V_A'(m)`

Let `U_A'` be Lusztig's form of the generic quantum group over `A' = ℚ[q, q⁻¹]`, and let `ζ` be a
unit of a commutative `ℚ`-algebra `B`.  The lattice `V_A'(n) ⊗ V_A'(m)` of the tensor product
module `V(n) ⊗ V(m)` is the tensor product over `A'` of the lattices `V_A'(n)` and `V_A'(m)`
(`Tilting.latticeTensorEquiv`: `A'` is a Dedekind domain with field of fractions `ℚ(q)`), and
base change commutes with tensor products.

* `Tilting.rationalWeylEquivRationalForm C n`: the lattice `V_A'(n) = U_A' v_n`, as a module
  over `A'`, is the rational form of `V(n)`.
* `Tilting.tensorModuleRationalFormEquivSpan C n m`: the lattice of the tensor product module,
  as a module over `A'`, is the span of the tensors of two vectors of the rational forms.
* `Tilting.specializationTensorEquiv C B ζ n m`: the specialisation of the lattice
  `V_A'(n) ⊗ V_A'(m)` is the tensor product over `B` of the specialisations of `V_A'(n)` and
  `V_A'(m)`, by `c ⊗ (x ⊗ y) ↦ (c ⊗ x) ⊗ (1 ⊗ y)` (`Tilting.specializationTensorEquiv_mk`).
-/

universe u

namespace Tilting

open QuantumGroup IntegrableModule
open scoped TensorProduct

variable {I : Type*} (C : CartanDatum I)

/-- The lattice `V_A'(n) = U_A' v_n`, as a module over `A' = ℚ[q, q⁻¹]`, is the rational form of
`V(n)`: the two have the same vectors. -/
noncomputable def rationalWeylEquivRationalForm (n : I → ℕ) :
    letI := lusztigFormLaurentModule C (RationalWeyl C n)
    RationalWeyl C n ≃ₗ[laurentSubalgebra ℚ ℚ] RootForm.rationalForm C n :=
  letI := lusztigFormLaurentModule C (RationalWeyl C n)
  { toFun := fun x => ⟨x.1, (RootForm.mem_rationalForm_iff_mem_span_lusztigForm C n x.1).2 x.2⟩
    invFun := fun x => ⟨x.1, (RootForm.mem_rationalForm_iff_mem_span_lusztigForm C n x.1).1 x.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun a x => Subtype.ext
      (Uq.algebraMap_smul_eq (laurentSubalgebra ℚ ℚ) (genericParameter ℚ)
        (RootDatum.rootLattice C) a x.1) }

/-- The lattice `V_A'(n) ⊗ V_A'(m)` of the tensor product module, as a module over
`A' = ℚ[q, q⁻¹]`, is the span of the tensors of a vector of the rational form of `V(n)` with a
vector of the rational form of `V(m)`: the two have the same vectors. -/
noncomputable def tensorModuleRationalFormEquivSpan (n m : I → ℕ) :
    letI := lusztigFormLaurentModule C (tensorModuleRationalForm C n m)
    tensorModuleRationalForm C n m ≃ₗ[laurentSubalgebra ℚ ℚ]
      ↥(Submodule.span (laurentSubalgebra ℚ ℚ) (Set.image2 (fun x y => x ⊗ₜ[RatFunc ℚ] y)
        (RootForm.rationalForm C n : Set (RootForm C n))
        (RootForm.rationalForm C m : Set (RootForm C m)))) :=
  letI := lusztigFormLaurentModule C (tensorModuleRationalForm C n m)
  { toFun := fun t => ⟨(TensorModule.mk (RatFunc ℚ)
        (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
        (RootForm C n) (RootForm C m)).symm t.1, t.2⟩
    invFun := fun t => ⟨TensorModule.mk (RatFunc ℚ)
        (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
        (RootForm C n) (RootForm C m) t.1, t.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun a t => Subtype.ext
      (Uq.algebraMap_smul_eq (laurentSubalgebra ℚ ℚ) (genericParameter ℚ)
        (RootDatum.rootLattice C) a t.1) }

section Specialization

variable (B : Type*) [CommRing B] [Algebra ℚ B] (ζ : Bˣ)

/-- The specialisation at `ζ` of the lattice `V_A'(n) ⊗ V_A'(m)` of the tensor product module is
the tensor product over `B` of the specialisations of the lattices `V_A'(n)` and `V_A'(m)`, as a
module over `B`: the lattice is the tensor product of the two lattices over `A' = ℚ[q, q⁻¹]`,
and base change commutes with tensor products. -/
noncomputable def specializationTensorEquiv (n m : I → ℕ) :
    Specialization C B ζ (tensorModuleRationalForm C n m) ≃ₗ[B]
      Specialization C B ζ (RationalWeyl C n) ⊗[B] Specialization C B ζ (RationalWeyl C m) :=
  letI := fieldSpecializationAlgebra ℚ B ζ
  letI := lusztigFormLaurentModule C (tensorModuleRationalForm C n m)
  letI := lusztigFormLaurentModule C (RationalWeyl C n)
  letI := lusztigFormLaurentModule C (RationalWeyl C m)
  ((LinearEquiv.baseChange (laurentSubalgebra ℚ ℚ) B _ _
      ((tensorModuleRationalFormEquivSpan C n m).trans
        (latticeTensorEquiv (k := RatFunc ℚ) (RootForm.rationalForm C n)
          (RootForm.rationalForm C m)).symm)).trans
    (TensorProduct.AlgebraTensorModule.distribBaseChange (laurentSubalgebra ℚ ℚ) B
      (RootForm.rationalForm C n) (RootForm.rationalForm C m))).trans
    (TensorProduct.congr
      (LinearEquiv.baseChange (laurentSubalgebra ℚ ℚ) B _ _
        (rationalWeylEquivRationalForm C n).symm)
      (LinearEquiv.baseChange (laurentSubalgebra ℚ ℚ) B _ _
        (rationalWeylEquivRationalForm C m).symm))

/-- The identification of the specialisation of the lattice `V_A'(n) ⊗ V_A'(m)` with the tensor
product of the specialisations sends `c ⊗ (x ⊗ y)` to `(c ⊗ x) ⊗ (1 ⊗ y)`. -/
theorem specializationTensorEquiv_mk (n m : I → ℕ) (c : B) (t : tensorModuleRationalForm C n m)
    (x : RationalWeyl C n) (y : RationalWeyl C m)
    (h : (t : TensorModule (RatFunc ℚ)
        (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
        (RootForm C n) (RootForm C m)) =
      TensorModule.mk (RatFunc ℚ)
        (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
        (RootForm C n) (RootForm C m) (x.1 ⊗ₜ[RatFunc ℚ] y.1)) :
    specializationTensorEquiv C B ζ n m (Specialization.mk C B ζ _ c t) =
      Specialization.mk C B ζ _ c x ⊗ₜ[B] Specialization.mk C B ζ _ 1 y := by
  let _ := fieldSpecializationAlgebra ℚ B ζ
  let _ := lusztigFormLaurentModule C (tensorModuleRationalForm C n m)
  let _ := lusztigFormLaurentModule C (RationalWeyl C n)
  let _ := lusztigFormLaurentModule C (RationalWeyl C m)
  have h₁ : (latticeTensorEquiv (k := RatFunc ℚ) (RootForm.rationalForm C n)
      (RootForm.rationalForm C m)).symm (tensorModuleRationalFormEquivSpan C n m t) =
      rationalWeylEquivRationalForm C n x ⊗ₜ[laurentSubalgebra ℚ ℚ]
        rationalWeylEquivRationalForm C m y :=
    (LinearEquiv.symm_apply_eq _).2 (Subtype.ext h)
  change TensorProduct.congr
      (LinearEquiv.baseChange (laurentSubalgebra ℚ ℚ) B _ _
        (rationalWeylEquivRationalForm C n).symm)
      (LinearEquiv.baseChange (laurentSubalgebra ℚ ℚ) B _ _
        (rationalWeylEquivRationalForm C m).symm)
    (TensorProduct.AlgebraTensorModule.distribBaseChange (laurentSubalgebra ℚ ℚ) B
      (RootForm.rationalForm C n) (RootForm.rationalForm C m)
      (c ⊗ₜ[laurentSubalgebra ℚ ℚ]
        ((latticeTensorEquiv (k := RatFunc ℚ) (RootForm.rationalForm C n)
          (RootForm.rationalForm C m)).symm (tensorModuleRationalFormEquivSpan C n m t)))) = _
  rw [h₁]
  change (c ⊗ₜ[laurentSubalgebra ℚ ℚ] (rationalWeylEquivRationalForm C n).symm
      (rationalWeylEquivRationalForm C n x)) ⊗ₜ[B]
    ((1 : B) ⊗ₜ[laurentSubalgebra ℚ ℚ] (rationalWeylEquivRationalForm C m).symm
      (rationalWeylEquivRationalForm C m y)) = _
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  rfl

end Specialization

section Tensor

variable {k : Type u} [Field k] [Algebra ℚ k] (ζ : kˣ)

/-- The specialisation of the lattice `V_A'(n) ⊗ V_A'(m)` is the tensor product over `k` of the
specialisations of the two lattices, as a vector space: there is a linear isomorphism with
`c ⊗ (x ⊗ y) ↦ (c ⊗ x) ⊗ (1 ⊗ y)`. -/
theorem exists_linearEquiv_specialization_tensorModuleRationalForm [Fintype I]
    (_hC : C.IsFiniteType) (n m : I → ℕ) :
    ∃ j : Specialization C k ζ (tensorModuleRationalForm C n m) ≃ₗ[k]
        Specialization C k ζ (RationalWeyl C n) ⊗[k] Specialization C k ζ (RationalWeyl C m),
      ∀ (c : k) (t : tensorModuleRationalForm C n m) (x : RationalWeyl C n)
        (y : RationalWeyl C m),
        (t : TensorModule (RatFunc ℚ)
            (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
            (IntegrableModule.RootForm C n) (IntegrableModule.RootForm C m)) =
          TensorModule.mk (RatFunc ℚ)
            (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
            (IntegrableModule.RootForm C n) (IntegrableModule.RootForm C m)
            (x.1 ⊗ₜ[RatFunc ℚ] y.1) →
        j (Specialization.mk C k ζ _ c t) =
          Specialization.mk C k ζ _ c x ⊗ₜ[k] Specialization.mk C k ζ _ 1 y :=
  ⟨specializationTensorEquiv C k ζ n m, specializationTensorEquiv_mk C k ζ n m⟩

end Tensor

end Tilting
