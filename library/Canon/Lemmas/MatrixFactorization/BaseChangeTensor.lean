/-
Base change of graded factorizations commutes with tensor products.
-/
import Canon.Lemmas.MatrixFactorization.BaseChange
import Canon.Lemmas.MatrixFactorization.BasisIso
import Canon.Lemmas.MatrixFactorization.DirectSumFunctor
import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# Base change and tensor products of graded factorizations

The base change of graded factorizations along a homomorphism of polynomial algebras commutes
with the tensor product: the base change of `M ⊗ N` is isomorphic to the tensor product of the
base changes of `M` and `N`, by an isomorphism that is natural in both factors.  Hence the base
change of a tensor product of complexes of graded factorizations is the tensor product of the
base changes.

## Main definitions

* `MatrixFactorization.GradedFactorization.baseChangeTensorIso`: the base change of `M ⊗ N` is
  the tensor product of the base changes.
* `MatrixFactorization.GradedFactorization.baseChangeTensorIso_naturality`: it is natural.

## Main results

* `MatrixFactorization.nonempty_iso_baseChange_tensorComplex`: the base change of a tensor
  product of complexes.
-/

open CategoryTheory

open scoped TensorProduct

namespace MatrixFactorization

variable {ι κ : Type}

section Coordinates

variable (ψ : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial κ ℚ)
  {M N : Type} [AddCommGroup M] [Module (MvPolynomial ι ℚ) M] [AddCommGroup N]
  [Module (MvPolynomial ι ℚ) N] {G H : Type}

/-- The coordinates of a sum after a change of variables. -/
theorem baseChangeCoordinates_add (b : Module.Basis G (MvPolynomial ι ℚ) M) (x y : M) :
    baseChangeCoordinates ψ b (x + y) = baseChangeCoordinates ψ b x + baseChangeCoordinates ψ b y :=
  map_add _ x y

/-- The coordinates of a pure tensor after a change of variables: the tensor product of the
coordinates of its factors, as a function on the pairs of indices. -/
theorem finsuppTensorFinsupp'_baseChangeCoordinates (b : Module.Basis G (MvPolynomial ι ℚ) M)
    (c : Module.Basis H (MvPolynomial ι ℚ) N) (x : M) (y : N) :
    finsuppTensorFinsupp' (MvPolynomial κ ℚ) G H
        (baseChangeCoordinates ψ b x ⊗ₜ[MvPolynomial κ ℚ] baseChangeCoordinates ψ c y) =
      baseChangeCoordinates ψ (b.tensorProduct c) (x ⊗ₜ[MvPolynomial ι ℚ] y) := by
  ext ⟨g, h⟩
  rw [finsuppTensorFinsupp'_apply_apply, baseChangeCoordinates_apply, baseChangeCoordinates_apply,
    baseChangeCoordinates_apply, Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, map_mul,
    mul_comm]

/-- The tensor product of the coordinates of two elements after a change of variables, from the
coordinates of their pure tensor. -/
theorem finsuppTensorFinsupp'_symm_baseChangeCoordinates
    (b : Module.Basis G (MvPolynomial ι ℚ) M) (c : Module.Basis H (MvPolynomial ι ℚ) N) (x : M)
    (y : N) :
    (finsuppTensorFinsupp' (MvPolynomial κ ℚ) G H).symm
        (baseChangeCoordinates ψ (b.tensorProduct c) (x ⊗ₜ[MvPolynomial ι ℚ] y)) =
      baseChangeCoordinates ψ b x ⊗ₜ[MvPolynomial κ ℚ] baseChangeCoordinates ψ c y :=
  (LinearEquiv.symm_apply_eq _).2 (finsuppTensorFinsupp'_baseChangeCoordinates ψ b c x y).symm

end Coordinates

namespace GradedFactorization

variable {n : ℕ} (ψ : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial κ ℚ)
  (hψ : ∀ i, HasDegree (ψ (MvPolynomial.X i)) 2)

/-- The basis element of a base change is the coordinate vector of the basis element. -/
theorem baseChange_basis {w : MvPolynomial ι ℚ} (M : GradedFactorization ι n w) (g : M.Gen) :
    (M.baseChange ψ hψ).basis g = baseChangeCoordinates ψ M.basis (M.basis g) := by
  rw [baseChangeCoordinates_basis]
  show (Finsupp.basisSingleOne (R := MvPolynomial κ ℚ) (ι := M.Gen)) g = _
  rw [Finsupp.coe_basisSingleOne]

/-- The parity operator of a base change on the coordinates of an element. -/
theorem baseChange_sign_coordinates {w : MvPolynomial ι ℚ} (M : GradedFactorization ι n w)
    (x : M.carrier) :
    (M.baseChange ψ hψ).sign (baseChangeCoordinates ψ M.basis x) =
      baseChangeCoordinates ψ M.basis (M.sign x) := by
  refine Finsupp.ext fun h => ?_
  refine (repr_sign (M.baseChange ψ hψ) (baseChangeCoordinates ψ M.basis x) h).trans ?_
  show (paritySign (M.parity h) : MvPolynomial κ ℚ) * ψ (M.basis.repr x h) =
    ψ (M.basis.repr (M.sign x) h)
  rw [repr_sign, map_mul, map_intCast]

variable {w₁ w₂ : MvPolynomial ι ℚ}

/-- The basis element of the base change of a tensor product is the coordinate vector of the
pure tensor of the basis elements. -/
theorem baseChange_tensor_basis (M : GradedFactorization ι n w₁)
    (N : GradedFactorization ι n w₂) (g : M.Gen × N.Gen) :
    ((M.tensor N).baseChange ψ hψ).basis g =
      baseChangeCoordinates ψ (M.basis.tensorProduct N.basis)
        (M.basis g.1 ⊗ₜ[MvPolynomial ι ℚ] N.basis g.2) :=
  (baseChange_basis ψ hψ (M.tensor N) g).trans
    (congrArg (baseChangeCoordinates ψ (M.basis.tensorProduct N.basis))
      (tensor_basis M N g.1 g.2))

/-- The basis element of the tensor product of two base changes is the pure tensor of the
coordinate vectors of the basis elements. -/
theorem tensor_baseChange_basis (M : GradedFactorization ι n w₁)
    (N : GradedFactorization ι n w₂) (g : M.Gen × N.Gen) :
    ((M.baseChange ψ hψ).tensor (N.baseChange ψ hψ)).basis g =
      baseChangeCoordinates ψ M.basis (M.basis g.1) ⊗ₜ[MvPolynomial κ ℚ]
        baseChangeCoordinates ψ N.basis (N.basis g.2) :=
  (tensor_basis (M.baseChange ψ hψ) (N.baseChange ψ hψ) g.1 g.2).trans
    (congrArg₂ (· ⊗ₜ[MvPolynomial κ ℚ] ·) (baseChange_basis ψ hψ M g.1)
      (baseChange_basis ψ hψ N g.2))

/-- The differential of the tensor product of two base changes on a pure tensor of coordinate
vectors. -/
theorem tensor_baseChange_d_tmul (M : GradedFactorization ι n w₁)
    (N : GradedFactorization ι n w₂) (x : M.carrier) (y : N.carrier) :
    ((M.baseChange ψ hψ).tensor (N.baseChange ψ hψ)).d
        (baseChangeCoordinates ψ M.basis x ⊗ₜ[MvPolynomial κ ℚ] baseChangeCoordinates ψ N.basis y) =
      baseChangeCoordinates ψ M.basis (M.d x) ⊗ₜ[MvPolynomial κ ℚ] baseChangeCoordinates ψ N.basis y
        + baseChangeCoordinates ψ M.basis (M.sign x) ⊗ₜ[MvPolynomial κ ℚ]
          baseChangeCoordinates ψ N.basis (N.d y) :=
  (tensor_d_tmul (M.baseChange ψ hψ) (N.baseChange ψ hψ) _ _).trans
    (congrArg₂ (· + ·)
      (congrArg (· ⊗ₜ[MvPolynomial κ ℚ] baseChangeCoordinates ψ N.basis y)
        (baseChange_d_coordinates ψ hψ M x))
      (congrArg₂ (· ⊗ₜ[MvPolynomial κ ℚ] ·) (baseChange_sign_coordinates ψ hψ M x)
        (baseChange_d_coordinates ψ hψ N y)))

/-- The differential of the base change of a tensor product and the differential of the tensor
product of the base changes agree on the basis. -/
theorem baseChange_tensor_d_basis (M : GradedFactorization ι n w₁)
    (N : GradedFactorization ι n w₂) (g : M.Gen × N.Gen) :
    ((M.tensor N).baseChange ψ hψ).d (((M.tensor N).baseChange ψ hψ).basis g) =
      finsuppTensorFinsupp' (MvPolynomial κ ℚ) M.Gen N.Gen
        (((M.baseChange ψ hψ).tensor (N.baseChange ψ hψ)).d
          (((M.baseChange ψ hψ).tensor (N.baseChange ψ hψ)).basis g)) := by
  refine (congrArg ((M.tensor N).baseChange ψ hψ).d (baseChange_tensor_basis ψ hψ M N g)).trans ?_
  refine (baseChange_d_coordinates ψ hψ (M.tensor N) _).trans ?_
  refine Eq.trans ?_ (congrArg (fun z => finsuppTensorFinsupp' (MvPolynomial κ ℚ) M.Gen N.Gen
    (((M.baseChange ψ hψ).tensor (N.baseChange ψ hψ)).d z))
    (tensor_baseChange_basis ψ hψ M N g).symm)
  refine Eq.trans ?_ (congrArg (finsuppTensorFinsupp' (MvPolynomial κ ℚ) M.Gen N.Gen)
    (tensor_baseChange_d_tmul ψ hψ M N _ _).symm)
  refine Eq.trans ?_ (map_add (finsuppTensorFinsupp' (MvPolynomial κ ℚ) M.Gen N.Gen) _ _).symm
  rw [finsuppTensorFinsupp'_baseChangeCoordinates, finsuppTensorFinsupp'_baseChangeCoordinates,
    ← baseChangeCoordinates_add]
  exact congrArg (baseChangeCoordinates ψ (M.basis.tensorProduct N.basis))
    (tensor_d_tmul M N _ _)

/-- The basis of the base change of a tensor product corresponds to the basis of the tensor
product of the base changes. -/
theorem finsuppTensorFinsupp'_symm_baseChange_tensor_basis (M : GradedFactorization ι n w₁)
    (N : GradedFactorization ι n w₂) (g : M.Gen × N.Gen) :
    (finsuppTensorFinsupp' (MvPolynomial κ ℚ) M.Gen N.Gen).symm
        (((M.tensor N).baseChange ψ hψ).basis g) =
      ((M.baseChange ψ hψ).tensor (N.baseChange ψ hψ)).basis g :=
  (LinearEquiv.symm_apply_eq _).2
    ((baseChange_tensor_basis ψ hψ M N g).trans
      ((finsuppTensorFinsupp'_baseChangeCoordinates ψ M.basis N.basis _ _).symm.trans
        (congrArg (finsuppTensorFinsupp' (MvPolynomial κ ℚ) M.Gen N.Gen)
          (tensor_baseChange_basis ψ hψ M N g).symm)))

/-- The differential of the base change of a tensor product corresponds to the differential of
the tensor product of the base changes. -/
theorem finsuppTensorFinsupp'_symm_baseChange_tensor_d (M : GradedFactorization ι n w₁)
    (N : GradedFactorization ι n w₂) (x : ((M.tensor N).baseChange ψ hψ).carrier) :
    (finsuppTensorFinsupp' (MvPolynomial κ ℚ) M.Gen N.Gen).symm
        (((M.tensor N).baseChange ψ hψ).d x) =
      ((M.baseChange ψ hψ).tensor (N.baseChange ψ hψ)).d
        ((finsuppTensorFinsupp' (MvPolynomial κ ℚ) M.Gen N.Gen).symm x) := by
  have h : (finsuppTensorFinsupp' (MvPolynomial κ ℚ) M.Gen N.Gen).symm.toLinearMap ∘ₗ
      ((M.tensor N).baseChange ψ hψ).d =
      ((M.baseChange ψ hψ).tensor (N.baseChange ψ hψ)).d ∘ₗ
        (finsuppTensorFinsupp' (MvPolynomial κ ℚ) M.Gen N.Gen).symm.toLinearMap :=
    Module.Basis.ext ((M.tensor N).baseChange ψ hψ).basis fun (g : M.Gen × N.Gen) =>
      ((LinearEquiv.symm_apply_eq _).2 (baseChange_tensor_d_basis ψ hψ M N g)).trans
        (congrArg ((M.baseChange ψ hψ).tensor (N.baseChange ψ hψ)).d
          (finsuppTensorFinsupp'_symm_baseChange_tensor_basis ψ hψ M N g).symm)
  exact LinearMap.congr_fun h x

/-- **Base change commutes with the tensor product.**  The base change of the tensor product of
two graded factorizations is isomorphic to the tensor product of their base changes: both are
free on the pairs of generators, with the same differential. -/
noncomputable def baseChangeTensorIso (M : GradedFactorization ι n w₁)
    (N : GradedFactorization ι n w₂) :
    ((M.tensor N).baseChange ψ hψ).ofEq (map_add ψ w₁ w₂) ≅
      (M.baseChange ψ hψ).tensor (N.baseChange ψ hψ) :=
  isoOfBasisEquiv (finsuppTensorFinsupp' (MvPolynomial κ ℚ) M.Gen N.Gen).symm.toLinearMap
    (Equiv.refl _) (finsuppTensorFinsupp'_symm_baseChange_tensor_basis ψ hψ M N)
    (fun _ => rfl) (fun _ => rfl) (finsuppTensorFinsupp'_symm_baseChange_tensor_d ψ hψ M N)

/-- The isomorphism between the base change of a tensor product and the tensor product of the
base changes is natural in both factors. -/
theorem baseChangeTensorIso_naturality {M M' : GradedFactorization ι n w₁}
    {N N' : GradedFactorization ι n w₂} (f : M ⟶ M') (g : N ⟶ N') :
    (ofEqFunctor (map_add ψ w₁ w₂)).map (baseChangeMap ψ hψ (tensorMap f g)) ≫
        (baseChangeTensorIso ψ hψ M' N').hom =
      (baseChangeTensorIso ψ hψ M N).hom ≫
        tensorMap (baseChangeMap ψ hψ f) (baseChangeMap ψ hψ g) := by
  refine Subtype.ext (Module.Basis.ext ((M.tensor N).baseChange ψ hψ).basis
    fun (x : M.Gen × N.Gen) => ?_)
  have h1 : (baseChangeMap ψ hψ (tensorMap f g)).1 (((M.tensor N).baseChange ψ hψ).basis x) =
      baseChangeCoordinates ψ (M'.basis.tensorProduct N'.basis)
        (f.1 (M.basis x.1) ⊗ₜ[MvPolynomial ι ℚ] g.1 (N.basis x.2)) :=
    (congrArg (baseChangeMap ψ hψ (tensorMap f g)).1 (baseChange_tensor_basis ψ hψ M N x)).trans
      (baseChangeMap_coordinates ψ hψ (tensorMap f g) _)
  have h2 : (finsuppTensorFinsupp' (MvPolynomial κ ℚ) M.Gen N.Gen).symm
      (((M.tensor N).baseChange ψ hψ).basis x) =
      baseChangeCoordinates ψ M.basis (M.basis x.1) ⊗ₜ[MvPolynomial κ ℚ]
        baseChangeCoordinates ψ N.basis (N.basis x.2) :=
    (congrArg (finsuppTensorFinsupp' (MvPolynomial κ ℚ) M.Gen N.Gen).symm
      (baseChange_tensor_basis ψ hψ M N x)).trans
      (finsuppTensorFinsupp'_symm_baseChangeCoordinates ψ M.basis N.basis _ _)
  show (finsuppTensorFinsupp' (MvPolynomial κ ℚ) M'.Gen N'.Gen).symm
      ((baseChangeMap ψ hψ (tensorMap f g)).1 (((M.tensor N).baseChange ψ hψ).basis x)) =
    TensorProduct.map (baseChangeMap ψ hψ f).1 (baseChangeMap ψ hψ g).1
      ((finsuppTensorFinsupp' (MvPolynomial κ ℚ) M.Gen N.Gen).symm
        (((M.tensor N).baseChange ψ hψ).basis x))
  rw [h1, h2, finsuppTensorFinsupp'_symm_baseChangeCoordinates]
  refine Eq.trans ?_ (TensorProduct.map_tmul (baseChangeMap ψ hψ f).1 (baseChangeMap ψ hψ g).1
    (baseChangeCoordinates ψ M.basis (M.basis x.1))
    (baseChangeCoordinates ψ N.basis (N.basis x.2))).symm
  rw [baseChangeMap_coordinates, baseChangeMap_coordinates]
  rfl

end GradedFactorization

open GradedFactorization in
/-- The base change of a tensor product of complexes of graded factorizations is isomorphic to
the tensor product of the base changes. -/
theorem nonempty_iso_baseChange_tensorComplex {n : ℕ} {w₁ w₂ : MvPolynomial ι ℚ}
    (ψ : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial κ ℚ) (hψ : ∀ i, HasDegree (ψ (MvPolynomial.X i)) 2)
    (X : CochainComplex (GradedFactorization ι n w₁) ℤ)
    (Y : CochainComplex (GradedFactorization ι n w₂) ℤ) :
    Nonempty
      (((baseChangeFunctor ψ hψ n (w₁ + w₂) ⋙ ofEqFunctor (map_add ψ w₁ w₂)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj (tensorComplex X Y) ≅
        tensorComplex
          (((baseChangeFunctor ψ hψ n w₁).mapHomologicalComplex (ComplexShape.up ℤ)).obj X)
          (((baseChangeFunctor ψ hψ n w₂).mapHomologicalComplex (ComplexShape.up ℤ)).obj Y)) :=
  nonempty_iso_map_tensorComplex
    (baseChangeFunctor ψ hψ n (w₁ + w₂) ⋙ ofEqFunctor (map_add ψ w₁ w₂))
    ((preservesDirectSums_baseChangeFunctor ψ hψ (w₁ + w₂)).comp
      (preservesDirectSums_ofEqFunctor (map_add ψ w₁ w₂)))
    X Y _ _ (fun i j => baseChangeTensorIso ψ hψ (X.X i) (Y.X j))
    (fun i j => by
      refine (baseChangeTensorIso_naturality ψ hψ (X.d i (i + 1)) (𝟙 (Y.X j))).trans ?_
      rw [show baseChangeMap ψ hψ (𝟙 (Y.X j)) = 𝟙 _ from
        (baseChangeFunctor ψ hψ n w₂).map_id (Y.X j)]
      rfl)
    (fun i j => by
      refine (baseChangeTensorIso_naturality ψ hψ (𝟙 (X.X i)) (Y.d j (j + 1))).trans ?_
      rw [show baseChangeMap ψ hψ (𝟙 (X.X i)) = 𝟙 _ from
        (baseChangeFunctor ψ hψ n w₁).map_id (X.X i)]
      rfl)

end MatrixFactorization
