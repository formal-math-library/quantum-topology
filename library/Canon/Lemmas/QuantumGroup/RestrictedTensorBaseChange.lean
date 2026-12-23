/-
Tensor products of base changes of modules of the restricted quantum group.
-/
import Canon.Lemmas.QuantumGroup.RestrictedBaseChange
import Canon.Lemmas.QuantumGroup.RestrictedTensor
import Mathlib.LinearAlgebra.TensorProduct.Matrix

/-!
# Tensor products of base changes of modules of the restricted quantum group

Let `φ : B₀ →+* B` be a homomorphism of commutative `ℚ`-algebras, `ζ₀` a unit of `B₀` and `ζ`
its image.  A module `ρ` of the restricted quantum group at `ζ` over `B`, with a basis `b`, is a
base change of a module `ρ₀` at `ζ₀` over `B₀`, with a basis `b₀` indexed by the same type, when
the matrix of `1 ⊗ u` on `ρ` is the image under `φ` of its matrix on `ρ₀`, for all `u` in
Lusztig's integral form (`Canon.Lemmas.QuantumGroup.RestrictedBaseChange`).

* `tensorMatrix`: the tensor product of two matrix representations, `a ↦ (m ⊗ m') (Δ a)`, with
  values in the tensor product of the matrix algebras; its values on the divided powers
  `E_i^(n)`, `F_i^(n)` and on the `K_μ` (`tensorMatrix_E`, `tensorMatrix_F`, `tensorMatrix_K`),
  which `mapMatrixTensor φ` carries to those of the base changes
  (`tensorMatrix_E_of_generators`, `tensorMatrix_F_of_generators`,
  `tensorMatrix_K_of_generators`).
* `toMatrixAlgEquiv_endTensorEndAlgHom`, `toMatrixAlgEquiv_tensorRep`: the matrix of the action
  on a tensor product of two modules, in the tensor product of two bases, is the matrix indexed
  by pairs of the tensor product of the matrix representations.
* `toMatrixAlgEquiv_tensorRep_of_baseChange`, `toMatrixAlgEquiv_tensorRep_of_generators`: the
  tensor product of two base changes, with the tensor product of the bases, is a base change of
  the tensor product.

All of this holds at every unit, roots of unity included.
-/

open scoped Kronecker TensorProduct

namespace QuantumGroup

namespace RestrictedUq

open TensorProduct Module

section Semilinear

variable {k₀ k : Type*} [CommRing k₀] [CommRing k] (φ : k₀ →+* k)
  {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

/-- The homomorphism `mapMatrixTensor φ` is semilinear over `φ`. -/
theorem mapMatrixTensor_smul (a : k₀) (x : Matrix ι ι k₀ ⊗[k₀] Matrix ι' ι' k₀) :
    mapMatrixTensor φ (a • x) = φ a • mapMatrixTensor φ x := by
  change (Matrix.kroneckerAlgEquiv ι ι' k).symm
      ((Matrix.kroneckerAlgEquiv ι ι' k₀ (a • x)).map φ) =
    φ a • (Matrix.kroneckerAlgEquiv ι ι' k).symm ((Matrix.kroneckerAlgEquiv ι ι' k₀ x).map φ)
  have h : (Matrix.kroneckerAlgEquiv ι ι' k₀ (a • x)).map φ =
      φ a • (Matrix.kroneckerAlgEquiv ι ι' k₀ x).map φ := by
    rw [map_smul]
    ext p q
    simp
  rw [h, map_smul]

/-- The matrix indexed by pairs of the image under `mapMatrixTensor φ` is the image under `φ`
of the matrix indexed by pairs. -/
theorem kroneckerAlgEquiv_mapMatrixTensor (x : Matrix ι ι k₀ ⊗[k₀] Matrix ι' ι' k₀) :
    Matrix.kroneckerAlgEquiv ι ι' k (mapMatrixTensor φ x) =
      (Matrix.kroneckerAlgEquiv ι ι' k₀ x).map φ :=
  (Matrix.kroneckerAlgEquiv ι ι' k).apply_symm_apply _

end Semilinear

section TensorMatrix

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)
  {B : Type*} [CommRing B] [Algebra ℚ B] {ζ : Bˣ}
  {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

/-- The tensor product of two matrix representations of the restricted quantum group, with
values in the tensor product of the two matrix algebras: `a ↦ (m ⊗ m') (Δ a)`. -/
noncomputable def tensorMatrix (m : RestrictedUq R B ζ →ₐ[B] Matrix ι ι B)
    (m' : RestrictedUq R B ζ →ₐ[B] Matrix ι' ι' B) :
    RestrictedUq R B ζ →ₐ[B] Matrix ι ι B ⊗[B] Matrix ι' ι' B :=
  (Algebra.TensorProduct.map m m').comp (Bialgebra.comulAlgHom B (RestrictedUq R B ζ))

variable (m : RestrictedUq R B ζ →ₐ[B] Matrix ι ι B)
  (m' : RestrictedUq R B ζ →ₐ[B] Matrix ι' ι' B)

/-- The tensor product of two matrix representations on a divided power `E_i^(n)`. -/
theorem tensorMatrix_E (i : I) (n : ℕ) :
    tensorMatrix R m m' (E R B ζ i n) =
      ∑ s ∈ Finset.range (n + 1), ((((ζ ^ C.d i)⁻¹ : Bˣ) : B) ^ (s * (n - s))) •
        (m (E R B ζ i s) ⊗ₜ[B] (m' (K R B ζ (R.root i)) ^ s * m' (E R B ζ i (n - s)))) := by
  change Algebra.TensorProduct.map m m' (Coalgebra.comul (R := B) (E R B ζ i n)) = _
  rw [comul_E, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, Algebra.TensorProduct.map_tmul, map_mul, map_pow]

/-- The tensor product of two matrix representations on a divided power `F_i^(n)`. -/
theorem tensorMatrix_F (i : I) (n : ℕ) :
    tensorMatrix R m m' (F R B ζ i n) =
      ∑ s ∈ Finset.range (n + 1), (((ζ ^ C.d i : Bˣ) : B) ^ (s * (n - s))) •
        ((m (F R B ζ i s) * m (K R B ζ (-R.root i)) ^ (n - s)) ⊗ₜ[B] m' (F R B ζ i (n - s))) := by
  change Algebra.TensorProduct.map m m' (Coalgebra.comul (R := B) (F R B ζ i n)) = _
  rw [comul_F, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, Algebra.TensorProduct.map_tmul, map_mul, map_pow]

/-- The tensor product of two matrix representations on `K_μ`. -/
theorem tensorMatrix_K (μ : Λ) :
    tensorMatrix R m m' (K R B ζ μ) = m (K R B ζ μ) ⊗ₜ[B] m' (K R B ζ μ) := by
  change Algebra.TensorProduct.map m m' (Coalgebra.comul (R := B) (K R B ζ μ)) = _
  rw [comul_K, Algebra.TensorProduct.map_tmul]

end TensorMatrix


section BaseChange

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)
  {B₀ B : Type*} [CommRing B₀] [Algebra ℚ B₀] [CommRing B] [Algebra ℚ B] (φ : B₀ →+* B)
  {ζ₀ : B₀ˣ} {ζ : Bˣ} (hζ : Units.map (φ : B₀ →* B) ζ₀ = ζ)
  {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {m₀ : RestrictedUq R B₀ ζ₀ →ₐ[B₀] Matrix ι ι B₀} {m : RestrictedUq R B ζ →ₐ[B] Matrix ι ι B}
  {m₀' : RestrictedUq R B₀ ζ₀ →ₐ[B₀] Matrix ι' ι' B₀}
  {m' : RestrictedUq R B ζ →ₐ[B] Matrix ι' ι' B}

omit [Algebra ℚ B₀] [Algebra ℚ B] in
/-- A ring homomorphism sends the value of a unit to the value of its image. -/
theorem map_val_units (u : B₀ˣ) : φ (u : B₀) = ((Units.map (φ : B₀ →* B) u : Bˣ) : B) := rfl

include hζ in
/-- The tensor product of base changes of two matrix representations is the base change of the
tensor product, on the divided powers `E_i^(n)`. -/
theorem tensorMatrix_E_of_generators
    (hE : ∀ i n, m (E R B ζ i n) = (m₀ (E R B₀ ζ₀ i n)).map φ)
    (hE' : ∀ i n, m' (E R B ζ i n) = (m₀' (E R B₀ ζ₀ i n)).map φ)
    (hK' : ∀ μ, m' (K R B ζ μ) = (m₀' (K R B₀ ζ₀ μ)).map φ) (i : I) (n : ℕ) :
    tensorMatrix R m m' (E R B ζ i n) =
      mapMatrixTensor φ (tensorMatrix R m₀ m₀' (E R B₀ ζ₀ i n)) := by
  rw [tensorMatrix_E, tensorMatrix_E, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mapMatrixTensor_smul, mapMatrixTensor_tmul, hE, hE', hK', ← hζ, map_pow, map_val_units φ,
    map_inv, map_pow, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply,
    ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, map_mul, map_pow]

include hζ in
/-- The tensor product of base changes of two matrix representations is the base change of the
tensor product, on the divided powers `F_i^(n)`. -/
theorem tensorMatrix_F_of_generators
    (hF : ∀ i n, m (F R B ζ i n) = (m₀ (F R B₀ ζ₀ i n)).map φ)
    (hK : ∀ μ, m (K R B ζ μ) = (m₀ (K R B₀ ζ₀ μ)).map φ)
    (hF' : ∀ i n, m' (F R B ζ i n) = (m₀' (F R B₀ ζ₀ i n)).map φ) (i : I) (n : ℕ) :
    tensorMatrix R m m' (F R B ζ i n) =
      mapMatrixTensor φ (tensorMatrix R m₀ m₀' (F R B₀ ζ₀ i n)) := by
  rw [tensorMatrix_F, tensorMatrix_F, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mapMatrixTensor_smul, mapMatrixTensor_tmul, hF, hF', hK, ← hζ, map_pow, map_val_units φ,
    map_pow, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply,
    ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, map_mul, map_pow]

/-- The tensor product of base changes of two matrix representations is the base change of the
tensor product, on the elements `K_μ`. -/
theorem tensorMatrix_K_of_generators
    (hK : ∀ μ, m (K R B ζ μ) = (m₀ (K R B₀ ζ₀ μ)).map φ)
    (hK' : ∀ μ, m' (K R B ζ μ) = (m₀' (K R B₀ ζ₀ μ)).map φ) (μ : Λ) :
    tensorMatrix R m m' (K R B ζ μ) =
      mapMatrixTensor φ (tensorMatrix R m₀ m₀' (K R B₀ ζ₀ μ)) := by
  rw [tensorMatrix_K, tensorMatrix_K, mapMatrixTensor_tmul, hK, hK']

end BaseChange

section Modules

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {R : LatticeDatum C Λ}
  {B : Type*} [CommRing B] [Algebra ℚ B] {ζ : Bˣ}
  {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {V W : Type*} [AddCommGroup V] [Module B V] [AddCommGroup W] [Module B W]

omit [Algebra ℚ B] in
/-- The matrix, in the tensor product of two bases, of the endomorphism of a tensor product
given by an element of the tensor product of the two algebras of endomorphisms is the matrix
indexed by pairs of the tensor of matrices. -/
theorem toMatrixAlgEquiv_endTensorEndAlgHom (b : Basis ι B V) (c : Basis ι' B W)
    (x : Module.End B V ⊗[B] Module.End B W) :
    LinearMap.toMatrixAlgEquiv (b.tensorProduct c)
        (Module.endTensorEndAlgHom (R := B) (S := B) (A := B) x) =
      Matrix.kroneckerAlgEquiv ι ι' B (Algebra.TensorProduct.map
        (LinearMap.toMatrixAlgEquiv b).toAlgHom (LinearMap.toMatrixAlgEquiv c).toAlgHom x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul f g =>
    rw [Module.endTensorEndAlgHom_apply, Algebra.TensorProduct.map_tmul,
      Matrix.kroneckerAlgEquiv_apply, kroneckerLinearEquiv_tmul]
    exact TensorProduct.toMatrix_map b c b c f g
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- The matrix of the action on a tensor product of two modules with finite bases, in the
tensor product of the bases, is the matrix indexed by pairs of the tensor product of the two
matrix representations. -/
theorem toMatrixAlgEquiv_tensorRep (ρ : RestrictedUq R B ζ →ₐ[B] Module.End B V)
    (σ : RestrictedUq R B ζ →ₐ[B] Module.End B W) (b : Basis ι B V) (c : Basis ι' B W)
    (a : RestrictedUq R B ζ) :
    LinearMap.toMatrixAlgEquiv (b.tensorProduct c) (Hopf.tensorRep ρ σ a) =
      Matrix.kroneckerAlgEquiv ι ι' B (tensorMatrix R
        ((LinearMap.toMatrixAlgEquiv b).toAlgHom.comp ρ)
        ((LinearMap.toMatrixAlgEquiv c).toAlgHom.comp σ) a) := by
  rw [Hopf.tensorRep_apply, toMatrixAlgEquiv_endTensorEndAlgHom]
  refine congrArg _ ?_
  change _ = Algebra.TensorProduct.map _ _ (Coalgebra.comul (R := B) a)
  rw [Algebra.TensorProduct.map_comp]
  rfl

end Modules


section ModulesBaseChange

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)
  {B₀ B : Type*} [CommRing B₀] [Algebra ℚ B₀] [CommRing B] [Algebra ℚ B] (φ : B₀ →+* B)
  {ζ₀ : B₀ˣ} {ζ : Bˣ} (hζ : Units.map (φ : B₀ →* B) ζ₀ = ζ)
  {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {V₀ V W₀ W : Type*} [AddCommGroup V₀] [Module B₀ V₀] [AddCommGroup V] [Module B V]
  [AddCommGroup W₀] [Module B₀ W₀] [AddCommGroup W] [Module B W]
  {ρ₀ : RestrictedUq R B₀ ζ₀ →ₐ[B₀] Module.End B₀ V₀}
  {ρ : RestrictedUq R B ζ →ₐ[B] Module.End B V}
  {σ₀ : RestrictedUq R B₀ ζ₀ →ₐ[B₀] Module.End B₀ W₀}
  {σ : RestrictedUq R B ζ →ₐ[B] Module.End B W}
  {b₀ : Basis ι B₀ V₀} {b : Basis ι B V} {c₀ : Basis ι' B₀ W₀} {c : Basis ι' B W}

include hζ in
/-- **The tensor product of base changes is a base change of the tensor product**, with the
base changes checked on generators.  If the matrices of the divided powers `E_i^(n)`,
`F_i^(n)` and of the `K_μ` on the modules `ρ` and `σ` over `B`, in bases `b` and `c`, are the
images under `φ` of their matrices on the modules `ρ₀` and `σ₀` over `B₀`, in bases `b₀` and
`c₀`, then the matrix of `1 ⊗ u` on `ρ ⊗ σ`, in the tensor product of `b` and `c`, is the image
under `φ` of its matrix on `ρ₀ ⊗ σ₀`, for all `u` in the integral form. -/
theorem toMatrixAlgEquiv_tensorRep_of_generators
    (hρE : ∀ i n, LinearMap.toMatrixAlgEquiv b (ρ (E R B ζ i n)) =
      (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (E R B₀ ζ₀ i n))).map φ)
    (hρF : ∀ i n, LinearMap.toMatrixAlgEquiv b (ρ (F R B ζ i n)) =
      (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (F R B₀ ζ₀ i n))).map φ)
    (hρK : ∀ μ, LinearMap.toMatrixAlgEquiv b (ρ (K R B ζ μ)) =
      (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (K R B₀ ζ₀ μ))).map φ)
    (hσE : ∀ i n, LinearMap.toMatrixAlgEquiv c (σ (E R B ζ i n)) =
      (LinearMap.toMatrixAlgEquiv c₀ (σ₀ (E R B₀ ζ₀ i n))).map φ)
    (hσF : ∀ i n, LinearMap.toMatrixAlgEquiv c (σ (F R B ζ i n)) =
      (LinearMap.toMatrixAlgEquiv c₀ (σ₀ (F R B₀ ζ₀ i n))).map φ)
    (hσK : ∀ μ, LinearMap.toMatrixAlgEquiv c (σ (K R B ζ μ)) =
      (LinearMap.toMatrixAlgEquiv c₀ (σ₀ (K R B₀ ζ₀ μ))).map φ)
    (u : Uq.lusztigForm ℤ ℚ R) :
    LinearMap.toMatrixAlgEquiv (b.tensorProduct c)
        (Hopf.tensorRep ρ σ (ofLusztigForm R B ζ u)) =
      (LinearMap.toMatrixAlgEquiv (b₀.tensorProduct c₀)
        (Hopf.tensorRep ρ₀ σ₀ (ofLusztigForm R B₀ ζ₀ u))).map φ := by
  refine toMatrixAlgEquiv_ofLusztigForm_of_generators R φ hζ (fun i n => ?_) (fun i n => ?_)
    (fun μ => ?_) u
  · rw [toMatrixAlgEquiv_tensorRep, toMatrixAlgEquiv_tensorRep,
      tensorMatrix_E_of_generators R φ hζ (m₀ := (LinearMap.toMatrixAlgEquiv b₀).toAlgHom.comp ρ₀)
        (m := (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp ρ)
        (m₀' := (LinearMap.toMatrixAlgEquiv c₀).toAlgHom.comp σ₀)
        (m' := (LinearMap.toMatrixAlgEquiv c).toAlgHom.comp σ) hρE hσE hσK,
      kroneckerAlgEquiv_mapMatrixTensor]
  · rw [toMatrixAlgEquiv_tensorRep, toMatrixAlgEquiv_tensorRep,
      tensorMatrix_F_of_generators R φ hζ (m₀ := (LinearMap.toMatrixAlgEquiv b₀).toAlgHom.comp ρ₀)
        (m := (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp ρ)
        (m₀' := (LinearMap.toMatrixAlgEquiv c₀).toAlgHom.comp σ₀)
        (m' := (LinearMap.toMatrixAlgEquiv c).toAlgHom.comp σ) hρF hρK hσF,
      kroneckerAlgEquiv_mapMatrixTensor]
  · rw [toMatrixAlgEquiv_tensorRep, toMatrixAlgEquiv_tensorRep,
      tensorMatrix_K_of_generators R φ (m₀ := (LinearMap.toMatrixAlgEquiv b₀).toAlgHom.comp ρ₀)
        (m := (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp ρ)
        (m₀' := (LinearMap.toMatrixAlgEquiv c₀).toAlgHom.comp σ₀)
        (m' := (LinearMap.toMatrixAlgEquiv c).toAlgHom.comp σ) hρK hσK,
      kroneckerAlgEquiv_mapMatrixTensor]

include hζ in
/-- **The tensor product of base changes is a base change of the tensor product.**  Let the
modules `ρ` and `σ` over `B`, with bases `b` and `c`, be base changes along `φ : B₀ →+* B` of
the modules `ρ₀` and `σ₀` over `B₀`, with bases `b₀` and `c₀`.  Then `ρ ⊗ σ`, with the tensor
product of `b` and `c`, is a base change of `ρ₀ ⊗ σ₀`, with the tensor product of `b₀` and
`c₀`: the matrix of `1 ⊗ u` is the image under `φ` of the matrix of `1 ⊗ u`, for all `u` in
the integral form. -/
theorem toMatrixAlgEquiv_tensorRep_of_baseChange
    (hρ : ∀ u : Uq.lusztigForm ℤ ℚ R,
      LinearMap.toMatrixAlgEquiv b (ρ (ofLusztigForm R B ζ u)) =
        (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (ofLusztigForm R B₀ ζ₀ u))).map φ)
    (hσ : ∀ u : Uq.lusztigForm ℤ ℚ R,
      LinearMap.toMatrixAlgEquiv c (σ (ofLusztigForm R B ζ u)) =
        (LinearMap.toMatrixAlgEquiv c₀ (σ₀ (ofLusztigForm R B₀ ζ₀ u))).map φ)
    (u : Uq.lusztigForm ℤ ℚ R) :
    LinearMap.toMatrixAlgEquiv (b.tensorProduct c)
        (Hopf.tensorRep ρ σ (ofLusztigForm R B ζ u)) =
      (LinearMap.toMatrixAlgEquiv (b₀.tensorProduct c₀)
        (Hopf.tensorRep ρ₀ σ₀ (ofLusztigForm R B₀ ζ₀ u))).map φ :=
  toMatrixAlgEquiv_tensorRep_of_generators R φ hζ
    (fun i n => hρ ⟨_, Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, n, rfl⟩))⟩)
    (fun i n => hρ ⟨_, Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, n, rfl⟩))⟩)
    (fun μ => hρ ⟨_, Algebra.subset_adjoin (Or.inr ⟨μ, rfl⟩)⟩)
    (fun i n => hσ ⟨_, Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, n, rfl⟩))⟩)
    (fun i n => hσ ⟨_, Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, n, rfl⟩))⟩)
    (fun μ => hσ ⟨_, Algebra.subset_adjoin (Or.inr ⟨μ, rfl⟩)⟩) u

end ModulesBaseChange

end RestrictedUq

end QuantumGroup
