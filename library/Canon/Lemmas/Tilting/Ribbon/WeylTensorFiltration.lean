/-
The tensor product of two Weyl modules has a Weyl filtration.
-/
import Canon.Lemmas.Tilting.Ribbon.SpecializationFiltration
import Canon.Lemmas.Tilting.Ribbon.RationalWeylFree
import Canon.Lemmas.Tilting.Ribbon.SpecializationWeyl
import Canon.Lemmas.Tilting.Ribbon.SpecializationTensor
import Canon.Lemmas.Tilting.Ribbon.SpecializationTensorHom
import Canon.Lemmas.Tilting.Ribbon.TensorLatticeFiltration
import Canon.Lemmas.Tilting.TensorFiltration
import Canon.Tilting.Basic

/-!
# Tensor products of Weyl modules have Weyl filtrations

Let `C` be a Cartan datum of finite type, `k` a field of characteristic zero and `ζ` a unit of
`k`.  The Weyl module `W(x)` of a dominant weight `x` of the restricted quantum group at `ζ` is
the specialisation at `q = ζ` of the lattice `V_A'(x) = U_A' v_x` of the integrable module `V(x)`
of the generic quantum group, `A' = ℚ[q, q⁻¹]`.  The lattice `V_A'(x) ⊗ V_A'(y)` of the tensor
product `V(x) ⊗ V(y)` has a filtration by submodules over Lusztig's form `U_A'` whose
subquotients are lattices `V_A'(z)` (`Tilting.hasFiltration_tensorModuleRationalForm`, from
Kashiwara's global bases of tensor products).  The subquotients are free over `A'`, so the
filtration survives the specialisation, and the specialisation of the lattice of the tensor
product is the tensor product of the two Weyl modules.

* `Tilting.hasWeylFiltration_tensorModule_weylModule_of_isFiniteType`: `W(x) ⊗ W(y)` has a Weyl
  filtration.
-/

universe u

namespace Tilting

open QuantumGroup
open scoped TensorProduct

variable {I : Type*} (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k] (ζ : kˣ)


/-- A filtration with subquotients in a family is a filtration with subquotients in any family
that contains isomorphic copies of them. -/
theorem HasFiltration.of_family {A : Type*} [Ring A] {ι ι' : Type*} {W : ι → Type*}
    {W' : ι' → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module A (W i)]
    [∀ i, AddCommGroup (W' i)] [∀ i, Module A (W' i)] {V : Type*} [AddCommGroup V] [Module A V]
    (f : ι → ι') (e : ∀ i, Nonempty (W i ≃ₗ[A] W' (f i))) (h : HasFiltration A W V) :
    HasFiltration A W' V := by
  obtain ⟨N, F, h0, hN, hmono, hq⟩ := h
  refine ⟨N, F, h0, hN, hmono, fun j => ?_⟩
  obtain ⟨i, ⟨e'⟩⟩ := hq j
  obtain ⟨e''⟩ := e i
  exact ⟨f i, ⟨e'.trans e''⟩⟩

/-- The tensor product module of two modules over a bialgebra depends only on the isomorphism
classes of the factors. -/
noncomputable def TensorModule.congr {A : Type*} [Ring A] [Bialgebra k A]
    {V V' X X' : Type*} [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
    [AddCommGroup V'] [Module k V'] [Module A V'] [IsScalarTower k A V']
    [AddCommGroup X] [Module k X] [Module A X] [IsScalarTower k A X]
    [AddCommGroup X'] [Module k X'] [Module A X'] [IsScalarTower k A X']
    (e : V ≃ₗ[A] V') (e' : X ≃ₗ[A] X') : TensorModule k A V X ≃ₗ[A] TensorModule k A V' X' :=
  { (lTensorHom k A (X := V') e'.toLinearMap).comp (rTensorHom k A (X := X) e.toLinearMap) with
    invFun := fun t => lTensorHom k A (X := V) e'.symm.toLinearMap
      (rTensorHom k A (X := X') e.symm.toLinearMap t)
    left_inv := by
      intro (t : V ⊗[k] X)
      change TensorProduct.map LinearMap.id (e'.symm.toLinearMap.restrictScalars k)
        (TensorProduct.map (e.symm.toLinearMap.restrictScalars k) LinearMap.id
          (TensorProduct.map LinearMap.id (e'.toLinearMap.restrictScalars k)
            (TensorProduct.map (e.toLinearMap.restrictScalars k) LinearMap.id t))) = t
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul v x => simp [TensorProduct.map_tmul]
      | add s t hs ht => simp only [map_add, hs, ht]
    right_inv := by
      intro (t : V' ⊗[k] X')
      change TensorProduct.map LinearMap.id (e'.toLinearMap.restrictScalars k)
        (TensorProduct.map (e.toLinearMap.restrictScalars k) LinearMap.id
          (TensorProduct.map LinearMap.id (e'.symm.toLinearMap.restrictScalars k)
            (TensorProduct.map (e.symm.toLinearMap.restrictScalars k) LinearMap.id t))) = t
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul v x => simp [TensorProduct.map_tmul]
      | add s t hs ht => simp only [map_add, hs, ht] }

/-- For a Cartan datum of finite type, at every unit `ζ` of a field of characteristic
zero, the tensor product of two Weyl modules of dominant highest weights has a Weyl
filtration. -/
theorem hasWeylFiltration_tensorModule_weylModule_of_isFiniteType [Fintype I]
    (hC : C.IsFiniteType) {x y : I → ℤ} (hx : C.IsDominant x) (hy : C.IsDominant y) :
    HasWeylFiltration C k ζ
      (TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ) (WeylModule C k ζ x)
        (WeylModule C k ζ y)) := by
  obtain ⟨n, rfl⟩ : ∃ n : I → ℕ, x = fun i => (n i : ℤ) :=
    ⟨fun i => (x i).toNat, funext fun i => (Int.toNat_of_nonneg (hx i)).symm⟩
  obtain ⟨m, rfl⟩ : ∃ m : I → ℕ, y = fun i => (m i : ℤ) :=
    ⟨fun i => (y i).toNat, funext fun i => (Int.toNat_of_nonneg (hy i)).symm⟩
  -- the filtration of the specialised lattice
  have h1 : HasFiltration (RestrictedUq (RootDatum.rootLattice C) k ζ)
      (fun z : I → ℕ => Specialization C k ζ (RationalWeyl C z))
      (Specialization C k ζ (tensorModuleRationalForm C n m)) :=
    HasFiltration.specialization C k ζ
      (fun z => letI := lusztigFormLaurentModule C (RationalWeyl C z)
        haveI := rationalWeyl_free C hC z
        inferInstance)
      (hasFiltration_tensorModuleRationalForm C hC n m)
  -- its subquotients are Weyl modules of dominant weights
  have h2 : HasFiltration (RestrictedUq (RootDatum.rootLattice C) k ζ)
      (fun z : {z : I → ℤ // C.IsDominant z} => WeylModule C k ζ z.1)
      (Specialization C k ζ (tensorModuleRationalForm C n m)) :=
    HasFiltration.of_family
      (fun z : I → ℕ => (⟨fun i => (z i : ℤ), fun i => Int.natCast_nonneg (z i)⟩ :
        {z : I → ℤ // C.IsDominant z}))
      (fun z => nonempty_specialization_rationalWeyl_equiv C k ζ hC z) h1
  -- the specialised lattice is the tensor product of the Weyl modules
  obtain ⟨j, hj⟩ := exists_linearEquiv_specialization_tensorModuleRationalForm C ζ hC n m
  let J : Specialization C k ζ (tensorModuleRationalForm C n m)
      ≃ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ]
      TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ)
        (Specialization C k ζ (RationalWeyl C n)) (Specialization C k ζ (RationalWeyl C m)) :=
    { toFun := fun t => TensorModule.mk k _ _ _ (j t)
      map_add' := fun s t => by rw [map_add, map_add]
      map_smul' := fun u t =>
        smul_linearEquiv_specialization_tensorModuleRationalForm C ζ n m j hj u t
      invFun := fun s => j.symm ((TensorModule.mk k _ _ _).symm s)
      left_inv := fun t => by
        change j.symm ((TensorModule.mk k _ _ _).symm (TensorModule.mk k _ _ _ (j t))) = t
        rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
      right_inv := fun s => by
        change TensorModule.mk k _ _ _ (j (j.symm ((TensorModule.mk k _ _ _).symm s))) = s
        rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] }
  obtain ⟨en⟩ := nonempty_specialization_rationalWeyl_equiv C k ζ hC n
  obtain ⟨em⟩ := nonempty_specialization_rationalWeyl_equiv C k ζ hC m
  exact h2.of_linearEquiv (J.trans (TensorModule.congr en em))

end Tilting
