/-
The tensor product of graded factorizations distributes over direct sums.
-/
import Canon.Lemmas.MatrixFactorization.TensorIso
import Canon.MatrixFactorization.Complex
import Mathlib.LinearAlgebra.DirectSum.TensorProduct

/-!
# The tensor product of graded factorizations distributes over direct sums

For a family `F` of graded factorizations and a graded factorization `N`, the tensor products
`(⨁ F) ⊗ N` and `N ⊗ (⨁ F)` are the direct sums of the `F j ⊗ N` and of the `N ⊗ F j`.  Hence a
homomorphism out of such a tensor product is determined by its restrictions to the summands.

## Main definitions

* `MatrixFactorization.GradedFactorization.tensorDirectSumLeft`,
  `MatrixFactorization.GradedFactorization.tensorDirectSumRight`: the two isomorphisms.
* `MatrixFactorization.GradedFactorization.tensor_directSum_hom_ext_left`,
  `MatrixFactorization.GradedFactorization.tensor_directSum_hom_ext_right`: the extensionality
  principles.
-/

open CategoryTheory TensorProduct

namespace MatrixFactorization

namespace GradedFactorization

variable {ι : Type} {n : ℕ} {w w₁ w₂ : MvPolynomial ι ℚ} {J : Type} [DecidableEq J]

/-- The differential of a direct sum acts on each summand by its differential. -/
theorem directSum_d_apply_single (F : J → GradedFactorization ι n w) (j : J) (x : (F j).carrier) :
    (directSum F).d (DFinsupp.single j x) = DFinsupp.single j ((F j).d x) := by
  show DFinsupp.mapRange.linearMap (fun j => (F j).d) (DFinsupp.single j x) = _
  rw [DFinsupp.mapRange.linearMap_apply, DFinsupp.mapRange_single]

/-- The parity operator of a direct sum acts on each summand by its parity operator. -/
theorem sign_directSum_single (F : J → GradedFactorization ι n w) (j : J) (x : (F j).carrier) :
    (directSum F).sign (DFinsupp.single j x) = DFinsupp.single j ((F j).sign x) := by
  have key : (directSum F).sign ∘ₗ
        DFinsupp.lsingle (R := MvPolynomial ι ℚ) (M := fun j => (F j).carrier) j
      = DFinsupp.lsingle (R := MvPolynomial ι ℚ) (M := fun j => (F j).carrier) j ∘ₗ
        (F j).sign := by
    refine (F j).basis.ext fun g => ?_
    show (directSum F).sign (DFinsupp.single j ((F j).basis g))
      = DFinsupp.single j ((F j).sign ((F j).basis g))
    rw [sign_basis, ← directSum_basis_apply]
    refine (sign_basis (directSum F) ⟨j, g⟩).trans ?_
    show paritySign ((F j).parity g) • (DFinsupp.basis fun j => (F j).basis) ⟨j, g⟩ = _
    rw [directSum_basis_apply]
    exact (map_zsmul (DFinsupp.singleAddHom (fun j => (F j).carrier) j) _ _).symm
  exact LinearMap.congr_fun key x

/-- The tensor product distributes over direct sums in the first factor:
`(⨁ F) ⊗ N ≅ ⨁ (F j ⊗ N)`. -/
noncomputable def tensorDirectSumLeft (F : J → GradedFactorization ι n w₁)
    (N : GradedFactorization ι n w₂) :
    (directSum F).tensor N ≅ directSum fun j => (F j).tensor N :=
  isoOfLinearEquiv (M := (directSum F).tensor N) (N := directSum fun j => (F j).tensor N)
    (TensorProduct.directSumLeft (MvPolynomial ι ℚ) (MvPolynomial ι ℚ)
      (fun j => (F j).carrier) N.carrier)
    (isGradedMap_of_apply_basis
      (b := (DFinsupp.basis fun j => (F j).basis).tensorProduct N.basis)
      (c := DFinsupp.basis fun j => (F j).basis.tensorProduct N.basis)
      (fun x => ⟨x.1.1, (x.1.2, x.2)⟩)
      (fun x => by
        obtain ⟨⟨j, g⟩, h⟩ := x
        rw [Module.Basis.tensorProduct_apply, directSum_basis_apply]
        refine (TensorProduct.directSumLeft_tmul_lof (MvPolynomial ι ℚ) (MvPolynomial ι ℚ)
          (M₁ := fun j => (F j).carrier) (M₂' := N.carrier) j ((F j).basis g) (N.basis h)).trans ?_
        refine Eq.trans ?_ (directSum_basis_apply (fun j => (F j).tensor N) j (g, h)).symm
        show (DFinsupp.single j ((F j).basis g ⊗ₜ[MvPolynomial ι ℚ] N.basis h) :
            Π₀ j, (F j).carrier ⊗[MvPolynomial ι ℚ] N.carrier)
          = DFinsupp.single j (((F j).basis.tensorProduct N.basis) (g, h))
        rw [Module.Basis.tensorProduct_apply])
      (fun _ => rfl) (fun _ => rfl))
    (isGradedMap_of_apply_basis
      (b := DFinsupp.basis fun j => (F j).basis.tensorProduct N.basis)
      (c := (DFinsupp.basis fun j => (F j).basis).tensorProduct N.basis)
      (fun x => (⟨x.1, x.2.1⟩, x.2.2))
      (fun x => by
        obtain ⟨j, g, h⟩ := x
        rw [Module.Basis.tensorProduct_apply, directSum_basis_apply]
        refine Eq.trans ?_ (TensorProduct.directSumLeft_symm_lof_tmul (MvPolynomial ι ℚ)
          (MvPolynomial ι ℚ) (M₁ := fun j => (F j).carrier) (M₂' := N.carrier) j
          ((F j).basis g) (N.basis h))
        refine congrArg _ ((directSum_basis_apply (fun j => (F j).tensor N) j (g, h)).trans ?_)
        show (DFinsupp.single j (((F j).basis.tensorProduct N.basis) (g, h)) :
            Π₀ j, (F j).carrier ⊗[MvPolynomial ι ℚ] N.carrier)
          = DFinsupp.single j ((F j).basis g ⊗ₜ[MvPolynomial ι ℚ] N.basis h)
        rw [Module.Basis.tensorProduct_apply])
      (fun _ => rfl) (fun _ => rfl))
    (fun t => by
      have key : (TensorProduct.directSumLeft (MvPolynomial ι ℚ) (MvPolynomial ι ℚ)
            (fun j => (F j).carrier) N.carrier).toLinearMap ∘ₗ ((directSum F).tensor N).d
          = (directSum fun j => (F j).tensor N).d ∘ₗ
            (TensorProduct.directSumLeft (MvPolynomial ι ℚ) (MvPolynomial ι ℚ)
              (fun j => (F j).carrier) N.carrier).toLinearMap := by
        refine TensorProduct.ext (DFinsupp.lhom_ext' fun j => LinearMap.ext₂ fun x y => ?_)
        show TensorProduct.directSumLeft (MvPolynomial ι ℚ) (MvPolynomial ι ℚ)
              (fun j => (F j).carrier) N.carrier
              (((directSum F).tensor N).d (DFinsupp.single j x ⊗ₜ[MvPolynomial ι ℚ] y))
          = (directSum fun j => (F j).tensor N).d
              (TensorProduct.directSumLeft (MvPolynomial ι ℚ) (MvPolynomial ι ℚ)
                (fun j => (F j).carrier) N.carrier
                (DFinsupp.single j x ⊗ₜ[MvPolynomial ι ℚ] y))
        have h1 : ((directSum F).tensor N).d (DFinsupp.single j x ⊗ₜ[MvPolynomial ι ℚ] y)
            = (DFinsupp.single j ((F j).d x) : Π₀ j, (F j).carrier) ⊗ₜ[MvPolynomial ι ℚ] y
              + (DFinsupp.single j ((F j).sign x) : Π₀ j, (F j).carrier)
                ⊗ₜ[MvPolynomial ι ℚ] N.d y := by
          refine (tensor_d_tmul (directSum F) N (DFinsupp.single j x) y).trans ?_
          rw [sign_directSum_single, directSum_d_apply_single]
          rfl
        have h2 : ∀ (x : (F j).carrier) (y : N.carrier),
            TensorProduct.directSumLeft (MvPolynomial ι ℚ) (MvPolynomial ι ℚ)
              (fun j => (F j).carrier) N.carrier
              ((DFinsupp.single j x : Π₀ j, (F j).carrier) ⊗ₜ[MvPolynomial ι ℚ] y)
            = DFinsupp.single j (x ⊗ₜ[MvPolynomial ι ℚ] y) := fun x y =>
          TensorProduct.directSumLeft_tmul_lof (MvPolynomial ι ℚ) (MvPolynomial ι ℚ)
            (M₁ := fun j => (F j).carrier) (M₂' := N.carrier) j x y
        rw [h1, map_add, h2, h2, h2]
        refine Eq.trans ?_ (directSum_d_apply_single (fun j => (F j).tensor N) j
          (x ⊗ₜ[MvPolynomial ι ℚ] y)).symm
        exact (DFinsupp.single_add (β := fun j => ((F j).tensor N).carrier) j _ _).symm
      exact LinearMap.congr_fun key t)

/-- The isomorphism `(⨁ F) ⊗ N ≅ ⨁ (F j ⊗ N)` restricts on `F j ⊗ N` to the inclusion of the
summand. -/
theorem tensorMap_directSumι_comp_tensorDirectSumLeft_hom (F : J → GradedFactorization ι n w₁)
    (N : GradedFactorization ι n w₂) (j : J) :
    tensorMap (directSumι F j) (𝟙 N) ≫ (tensorDirectSumLeft F N).hom
      = directSumι (fun j => (F j).tensor N) j :=
  Subtype.ext (TensorProduct.ext' fun x y =>
    TensorProduct.directSumLeft_tmul_lof (MvPolynomial ι ℚ) (MvPolynomial ι ℚ)
      (M₁ := fun j => (F j).carrier) (M₂' := N.carrier) j x y)

/-- A homomorphism out of `(⨁ F) ⊗ N` with given restrictions to the `F j ⊗ N`. -/
theorem tensorMap_directSumι_comp_tensorDirectSumLeft_hom_desc
    (F : J → GradedFactorization ι n w₁) (N : GradedFactorization ι n w₂)
    {Q : GradedFactorization ι n (w₁ + w₂)} (φ : ∀ j, (F j).tensor N ⟶ Q) (j : J) :
    tensorMap (directSumι F j) (𝟙 N) ≫ (tensorDirectSumLeft F N).hom ≫
        directSumDesc (fun j => (F j).tensor N) φ = φ j := by
  rw [← Category.assoc, tensorMap_directSumι_comp_tensorDirectSumLeft_hom, directSumι_desc]

/-- Two homomorphisms out of `(⨁ F) ⊗ N` are equal when they agree on every `F j ⊗ N`. -/
theorem tensor_directSum_hom_ext_left {F : J → GradedFactorization ι n w₁}
    {N : GradedFactorization ι n w₂} {Q : GradedFactorization ι n (w₁ + w₂)}
    {f g : (directSum F).tensor N ⟶ Q}
    (h : ∀ j, tensorMap (directSumι F j) (𝟙 N) ≫ f = tensorMap (directSumι F j) (𝟙 N) ≫ g) :
    f = g := by
  rw [← cancel_epi (tensorDirectSumLeft F N).inv]
  refine directSum_hom_ext _ fun j => ?_
  have e : directSumι (fun j => (F j).tensor N) j ≫ (tensorDirectSumLeft F N).inv
      = tensorMap (directSumι F j) (𝟙 N) := by
    rw [← tensorMap_directSumι_comp_tensorDirectSumLeft_hom, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  rw [← Category.assoc, ← Category.assoc, e, h]

/-- The tensor product distributes over direct sums in the second factor:
`M ⊗ (⨁ F) ≅ ⨁ (M ⊗ F j)`. -/
noncomputable def tensorDirectSumRight (M : GradedFactorization ι n w₁)
    (F : J → GradedFactorization ι n w₂) :
    M.tensor (directSum F) ≅ directSum fun j => M.tensor (F j) :=
  isoOfLinearEquiv (M := M.tensor (directSum F)) (N := directSum fun j => M.tensor (F j))
    (TensorProduct.directSumRight (MvPolynomial ι ℚ) (MvPolynomial ι ℚ) M.carrier
      (fun j => (F j).carrier))
    (isGradedMap_of_apply_basis
      (b := M.basis.tensorProduct (DFinsupp.basis fun j => (F j).basis))
      (c := DFinsupp.basis fun j => M.basis.tensorProduct (F j).basis)
      (fun x => ⟨x.2.1, (x.1, x.2.2)⟩)
      (fun x => by
        obtain ⟨g, j, h⟩ := x
        rw [Module.Basis.tensorProduct_apply, directSum_basis_apply]
        refine (TensorProduct.directSumRight_tmul_lof (MvPolynomial ι ℚ) (MvPolynomial ι ℚ)
          (M₁' := M.carrier) (M₂ := fun j => (F j).carrier) (M.basis g) j
          ((F j).basis h)).trans ?_
        refine Eq.trans ?_ (directSum_basis_apply (fun j => M.tensor (F j)) j (g, h)).symm
        show (DFinsupp.single j (M.basis g ⊗ₜ[MvPolynomial ι ℚ] (F j).basis h) :
            Π₀ j, M.carrier ⊗[MvPolynomial ι ℚ] (F j).carrier)
          = DFinsupp.single j ((M.basis.tensorProduct (F j).basis) (g, h))
        rw [Module.Basis.tensorProduct_apply])
      (fun _ => rfl) (fun _ => rfl))
    (isGradedMap_of_apply_basis
      (b := DFinsupp.basis fun j => M.basis.tensorProduct (F j).basis)
      (c := M.basis.tensorProduct (DFinsupp.basis fun j => (F j).basis))
      (fun x => (x.2.1, ⟨x.1, x.2.2⟩))
      (fun x => by
        obtain ⟨j, g, h⟩ := x
        rw [Module.Basis.tensorProduct_apply, directSum_basis_apply]
        refine Eq.trans ?_ (TensorProduct.directSumRight_symm_lof_tmul (MvPolynomial ι ℚ)
          (MvPolynomial ι ℚ) (M₁' := M.carrier) (M₂ := fun j => (F j).carrier) (M.basis g) j
          ((F j).basis h))
        refine congrArg _ ((directSum_basis_apply (fun j => M.tensor (F j)) j (g, h)).trans ?_)
        show (DFinsupp.single j ((M.basis.tensorProduct (F j).basis) (g, h)) :
            Π₀ j, M.carrier ⊗[MvPolynomial ι ℚ] (F j).carrier)
          = DFinsupp.single j (M.basis g ⊗ₜ[MvPolynomial ι ℚ] (F j).basis h)
        rw [Module.Basis.tensorProduct_apply])
      (fun _ => rfl) (fun _ => rfl))
    (fun t => by
      have key : (TensorProduct.directSumRight (MvPolynomial ι ℚ) (MvPolynomial ι ℚ) M.carrier
            (fun j => (F j).carrier)).toLinearMap ∘ₗ (M.tensor (directSum F)).d
          = (directSum fun j => M.tensor (F j)).d ∘ₗ
            (TensorProduct.directSumRight (MvPolynomial ι ℚ) (MvPolynomial ι ℚ) M.carrier
              (fun j => (F j).carrier)).toLinearMap := by
        refine TensorProduct.ext (LinearMap.ext fun x => DFinsupp.lhom_ext' fun j =>
          LinearMap.ext fun y => ?_)
        show TensorProduct.directSumRight (MvPolynomial ι ℚ) (MvPolynomial ι ℚ) M.carrier
              (fun j => (F j).carrier)
              ((M.tensor (directSum F)).d
                (x ⊗ₜ[MvPolynomial ι ℚ] (DFinsupp.single j y : Π₀ j, (F j).carrier)))
          = (directSum fun j => M.tensor (F j)).d
              (TensorProduct.directSumRight (MvPolynomial ι ℚ) (MvPolynomial ι ℚ) M.carrier
                (fun j => (F j).carrier)
                (x ⊗ₜ[MvPolynomial ι ℚ] (DFinsupp.single j y : Π₀ j, (F j).carrier)))
        have h1 : (M.tensor (directSum F)).d
              (x ⊗ₜ[MvPolynomial ι ℚ] (DFinsupp.single j y : Π₀ j, (F j).carrier))
            = M.d x ⊗ₜ[MvPolynomial ι ℚ] (DFinsupp.single j y : Π₀ j, (F j).carrier)
              + M.sign x ⊗ₜ[MvPolynomial ι ℚ]
                (DFinsupp.single j ((F j).d y) : Π₀ j, (F j).carrier) := by
          refine (tensor_d_tmul M (directSum F) x (DFinsupp.single j y)).trans ?_
          rw [directSum_d_apply_single]
          rfl
        have h2 : ∀ (x : M.carrier) (y : (F j).carrier),
            TensorProduct.directSumRight (MvPolynomial ι ℚ) (MvPolynomial ι ℚ) M.carrier
              (fun j => (F j).carrier)
              (x ⊗ₜ[MvPolynomial ι ℚ] (DFinsupp.single j y : Π₀ j, (F j).carrier))
            = DFinsupp.single j (x ⊗ₜ[MvPolynomial ι ℚ] y) := fun x y =>
          TensorProduct.directSumRight_tmul_lof (MvPolynomial ι ℚ) (MvPolynomial ι ℚ)
            (M₁' := M.carrier) (M₂ := fun j => (F j).carrier) x j y
        rw [h1, map_add, h2, h2, h2]
        refine Eq.trans ?_ (directSum_d_apply_single (fun j => M.tensor (F j)) j
          (x ⊗ₜ[MvPolynomial ι ℚ] y)).symm
        exact (DFinsupp.single_add (β := fun j => (M.tensor (F j)).carrier) j _ _).symm
      exact LinearMap.congr_fun key t)

/-- The isomorphism `M ⊗ (⨁ F) ≅ ⨁ (M ⊗ F j)` restricts on `M ⊗ F j` to the inclusion of the
summand. -/
theorem tensorMap_directSumι_comp_tensorDirectSumRight_hom (M : GradedFactorization ι n w₁)
    (F : J → GradedFactorization ι n w₂) (j : J) :
    tensorMap (𝟙 M) (directSumι F j) ≫ (tensorDirectSumRight M F).hom
      = directSumι (fun j => M.tensor (F j)) j :=
  Subtype.ext (TensorProduct.ext' fun x y =>
    TensorProduct.directSumRight_tmul_lof (MvPolynomial ι ℚ) (MvPolynomial ι ℚ)
      (M₁' := M.carrier) (M₂ := fun j => (F j).carrier) x j y)

/-- A homomorphism out of `M ⊗ (⨁ F)` with given restrictions to the `M ⊗ F j`. -/
theorem tensorMap_directSumι_comp_tensorDirectSumRight_hom_desc
    (M : GradedFactorization ι n w₁) (F : J → GradedFactorization ι n w₂)
    {Q : GradedFactorization ι n (w₁ + w₂)} (φ : ∀ j, M.tensor (F j) ⟶ Q) (j : J) :
    tensorMap (𝟙 M) (directSumι F j) ≫ (tensorDirectSumRight M F).hom ≫
        directSumDesc (fun j => M.tensor (F j)) φ = φ j := by
  rw [← Category.assoc, tensorMap_directSumι_comp_tensorDirectSumRight_hom, directSumι_desc]

/-- Two homomorphisms out of `M ⊗ (⨁ F)` are equal when they agree on every `M ⊗ F j`. -/
theorem tensor_directSum_hom_ext_right {M : GradedFactorization ι n w₁}
    {F : J → GradedFactorization ι n w₂} {Q : GradedFactorization ι n (w₁ + w₂)}
    {f g : M.tensor (directSum F) ⟶ Q}
    (h : ∀ j, tensorMap (𝟙 M) (directSumι F j) ≫ f = tensorMap (𝟙 M) (directSumι F j) ≫ g) :
    f = g := by
  rw [← cancel_epi (tensorDirectSumRight M F).inv]
  refine directSum_hom_ext _ fun j => ?_
  have e : directSumι (fun j => M.tensor (F j)) j ≫ (tensorDirectSumRight M F).inv
      = tensorMap (𝟙 M) (directSumι F j) := by
    rw [← tensorMap_directSumι_comp_tensorDirectSumRight_hom, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  rw [← Category.assoc, ← Category.assoc, e, h]

end GradedFactorization

end MatrixFactorization
