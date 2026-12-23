/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.HyperQuasiIso
import Canon.OblomkovRozansky.FreeHilbertBundle
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Hypercohomology with bundle coefficients in the derived category

Tensoring with an equivariant bundle is functorial on periodic complexes.  In a basis of the fibre
its homology is a sum of copies of that of the complex, so it keeps the stable quasi-isomorphisms.
Hence the hypercohomology with coefficients in an exterior power of the dual of the tautological
bundle only depends on the class of a complex in the derived category.

## Main results

* `OblomkovRozansky.PeriodicComplex.stableQuasiIsos_tensorRepMap`: quasi-isomorphisms are kept.
* `OblomkovRozansky.nonempty_hypercohomology_of_iso`: isomorphic objects of the derived category.
-/

noncomputable section

open CategoryTheory MatrixFactorization
open scoped TensorProduct

namespace OblomkovRozansky

variable {n : ℕ}

namespace PeriodicComplex

variable {P Q R : PeriodicComplex n} {U : Type} [AddCommGroup U] [Module ℂ U]
  (ρ : Representation ℂ (EquivGroup Unit n 1) U) (hρ : IsRationalRep unitFunctions ρ)

/-- The tensor product of a map of complexes with a bundle. -/
def tensorRepMap (f : P ⟶ Q) : P.tensorRep ρ hρ ⟶ Q.tensorRep ρ hρ where
  linear := TensorProduct.AlgebraTensorModule.map f.linear LinearMap.id
  map_rep h := LinearMap.congr_fun
    (f := (TensorProduct.AlgebraTensorModule.map f.linear LinearMap.id).restrictScalars ℂ ∘ₗ
      P.rep.tprod ρ h)
    (g := Q.rep.tprod ρ h ∘ₗ
      (TensorProduct.AlgebraTensorModule.map f.linear LinearMap.id).restrictScalars ℂ)
    (TensorProduct.ext' fun m u => by simp [f.map_rep])
  map_sign := LinearMap.congr_fun
    (f := TensorProduct.AlgebraTensorModule.map f.linear LinearMap.id ∘ₗ
      TensorProduct.AlgebraTensorModule.map P.sign LinearMap.id)
    (g := TensorProduct.AlgebraTensorModule.map Q.sign LinearMap.id ∘ₗ
      TensorProduct.AlgebraTensorModule.map f.linear LinearMap.id)
    (TensorProduct.AlgebraTensorModule.ext fun m u => by simp [f.map_sign])
  map_differential := LinearMap.congr_fun
    (f := TensorProduct.AlgebraTensorModule.map f.linear LinearMap.id ∘ₗ
      TensorProduct.AlgebraTensorModule.map P.differential LinearMap.id)
    (g := TensorProduct.AlgebraTensorModule.map Q.differential LinearMap.id ∘ₗ
      TensorProduct.AlgebraTensorModule.map f.linear LinearMap.id)
    (TensorProduct.AlgebraTensorModule.ext fun m u => by simp [f.map_differential])

theorem tensorRepMap_id : tensorRepMap ρ hρ (𝟙 P) = 𝟙 (P.tensorRep ρ hρ) :=
  Hom.ext (TensorProduct.AlgebraTensorModule.ext fun _ _ => rfl)

theorem tensorRepMap_comp (f : P ⟶ Q) (g : Q ⟶ R) :
    tensorRepMap ρ hρ (f ≫ g) = tensorRepMap ρ hρ f ≫ tensorRepMap ρ hρ g :=
  Hom.ext (TensorProduct.AlgebraTensorModule.ext fun _ _ => rfl)

variable {ι : Type} [Fintype ι] (b : Module.Basis ι ℂ U)

/-- A coordinate of a tensor product with a bundle. -/
def tensorCoord (M : PeriodicComplex n) (i : ι) :
    M.carrier ⊗[ℂ] U →ₗ[FreeTriple.functions n] M.carrier :=
  (TensorProduct.AlgebraTensorModule.rid ℂ (FreeTriple.functions n) M.carrier).toLinearMap ∘ₗ
    TensorProduct.AlgebraTensorModule.map LinearMap.id (b.coord i)

/-- The inclusion of a coordinate. -/
def tensorInsert (M : PeriodicComplex n) (i : ι) :
    M.carrier →ₗ[FreeTriple.functions n] M.carrier ⊗[ℂ] U where
  toFun m := m ⊗ₜ[ℂ] b i
  map_add' m m' := TensorProduct.add_tmul m m' (b i)
  map_smul' a m := (TensorProduct.smul_tmul' a m (b i)).symm

omit [Fintype ι] in
theorem tensorCoord_tmul (M : PeriodicComplex n) (i : ι) (m : M.carrier) (u : U) :
    tensorCoord b M i (m ⊗ₜ[ℂ] u) = b.coord i u • m := by
  simp [tensorCoord]

/-- The map on homology of a coordinate. -/
def coordHomology (i : ι) :
    (P.tensorRep ρ hρ).Homology →ₗ[FreeTriple.functions n] P.Homology :=
  endomorphismHomologyMap (tensorCoord b P i) (LinearMap.congr_fun
    (f := tensorCoord b P i ∘ₗ TensorProduct.AlgebraTensorModule.map P.differential LinearMap.id)
    (g := P.differential ∘ₗ tensorCoord b P i)
    (TensorProduct.AlgebraTensorModule.ext fun m u => by
      simp [tensorCoord_tmul, LinearMap.map_smul_of_tower]))

/-- The map on homology of an inclusion of a coordinate. -/
def insertHomology (i : ι) :
    P.Homology →ₗ[FreeTriple.functions n] (P.tensorRep ρ hρ).Homology :=
  endomorphismHomologyMap (tensorInsert b P i) fun m => by
    show P.differential m ⊗ₜ[ℂ] b i =
      TensorProduct.AlgebraTensorModule.map P.differential LinearMap.id (m ⊗ₜ[ℂ] b i)
    simp

/-- The homology of the tensor product is made up of the coordinates. -/
theorem sum_insertHomology_coordHomology (a : (P.tensorRep ρ hρ).Homology) :
    ∑ i, insertHomology ρ hρ b i (coordHomology ρ hρ b i a) = a := by
  induction a using Submodule.Quotient.induction_on with
  | _ x =>
    simp only [insertHomology, coordHomology, endomorphismHomologyMap, Submodule.mapQ_apply]
    show ∑ i, Submodule.mkQ _ _ = Submodule.mkQ _ x
    rw [← map_sum]
    refine congrArg _ (Subtype.ext ?_)
    rw [AddSubmonoidClass.coe_finsetSum]
    suffices h : ∀ y : P.carrier ⊗[ℂ] U, ∑ i, tensorInsert b P i (tensorCoord b P i y) = y from
      h x.1
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul m u =>
      simp only [tensorCoord_tmul]
      show ∑ i, (b.coord i u • m) ⊗ₜ[ℂ] b i = m ⊗ₜ[ℂ] u
      simp only [TensorProduct.smul_tmul, ← TensorProduct.tmul_sum, Module.Basis.coord_apply,
        b.sum_repr]
    | add u v hu hv => simp only [map_add, Finset.sum_add_distrib, hu, hv]

omit [Fintype ι] in
theorem coordHomology_homologyMap (f : P ⟶ Q) (i : ι) (a : (P.tensorRep ρ hρ).Homology) :
    coordHomology ρ hρ b i (homologyMap (tensorRepMap ρ hρ f) a) =
      homologyMap f (coordHomology ρ hρ b i a) := by
  induction a using Submodule.Quotient.induction_on with
  | _ x =>
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    exact LinearMap.congr_fun
      (f := tensorCoord b Q i ∘ₗ TensorProduct.AlgebraTensorModule.map f.linear LinearMap.id)
      (g := f.linear ∘ₗ tensorCoord b P i)
      (TensorProduct.AlgebraTensorModule.ext fun m u => by
        simp [tensorCoord_tmul, LinearMap.map_smul_of_tower]) x.1

omit [Fintype ι] in
theorem insertHomology_homologyMap (f : P ⟶ Q) (i : ι) (a : P.Homology) :
    insertHomology ρ hρ b i (homologyMap f a) =
      homologyMap (tensorRepMap ρ hρ f) (insertHomology ρ hρ b i a) := by
  induction a using Submodule.Quotient.induction_on with
  | _ x => exact congrArg Submodule.Quotient.mk (Subtype.ext rfl)

/-- Fractions with one denominator add in the numerators. -/
theorem sum_mk {A X : Type*} [CommRing A] {S : Submonoid A} [AddCommGroup X] [Module A X] (s : S)
    (x : ι → X) : ∑ i, LocalizedModule.mk (x i) s = LocalizedModule.mk (∑ i, x i) s :=
  (map_sum ({ toFun := fun a => LocalizedModule.mk a s
              map_zero' := LocalizedModule.zero_mk s
              map_add' := fun a a' => by
                rw [LocalizedModule.mk_add_mk, LocalizedModule.mk_eq]
                exact ⟨1, by simp [smul_add, smul_smul]⟩ } :
    X →+ LocalizedModule S X) _ _).symm

/-- A map that is a finite sum of retracts of a map stays bijective on localized modules. -/
theorem bijective_map_of_retracts {A : Type*} [CommRing A] (S : Submonoid A) {M N M' N' : Type*}
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [AddCommGroup M'] [Module A M']
    [AddCommGroup N'] [Module A N'] {f : M →ₗ[A] N} {f' : M' →ₗ[A] N'} (c : ι → M' →ₗ[A] M)
    (c' : ι → N' →ₗ[A] N) (r : ι → M →ₗ[A] M') (r' : ι → N →ₗ[A] N')
    (hc : ∀ i a, c' i (f' a) = f (c i a)) (hr : ∀ i a, r' i (f a) = f' (r i a))
    (hM : ∀ a, ∑ i, r i (c i a) = a) (hN : ∀ a, ∑ i, r' i (c' i a) = a)
    (h : Function.Bijective (LocalizedModule.map S f)) :
    Function.Bijective (LocalizedModule.map S f') := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun z => ?_⟩
  · have h0 : ∀ i, LocalizedModule.map S (c i) z = 0 := fun i => by
      refine (injective_iff_map_eq_zero _).1 h.1 _ ?_
      have e : LocalizedModule.map S f (LocalizedModule.map S (c i) z) =
          LocalizedModule.map S (c' i) (LocalizedModule.map S f' z) := by
        induction z using LocalizedModule.induction_on with
        | h a s => simp only [LocalizedModule.map_mk, hc]
      rw [e, hz, map_zero]
    have e : ∑ i, LocalizedModule.map S (r i) (LocalizedModule.map S (c i) z) = z := by
      induction z using LocalizedModule.induction_on with
      | h a s => simp only [LocalizedModule.map_mk, sum_mk, hM]
    rw [← e]
    simp [h0]
  · choose w hw using fun i => h.2 (LocalizedModule.map S (c' i) z)
    refine ⟨∑ i, LocalizedModule.map S (r i) (w i), ?_⟩
    have e : ∀ i u, LocalizedModule.map S f' (LocalizedModule.map S (r i) u) =
        LocalizedModule.map S (r' i) (LocalizedModule.map S f u) := fun i u => by
      induction u using LocalizedModule.induction_on with
      | h a s => simp only [LocalizedModule.map_mk, hr]
    rw [map_sum]
    simp only [e, hw]
    induction z using LocalizedModule.induction_on with
    | h a s => simp only [LocalizedModule.map_mk, sum_mk, hN]

/-- **Tensoring with a bundle of finite rank keeps the stable quasi-isomorphisms.** -/
theorem stableQuasiIsos_tensorRepMap [FiniteDimensional ℂ U] {f : P ⟶ Q}
    (hf : stableQuasiIsos n f) : stableQuasiIsos n (tensorRepMap ρ hρ f) := fun p hp =>
  bijective_map_of_retracts (nonvanishing p)
    (coordHomology ρ hρ (Module.finBasis ℂ U)) (coordHomology ρ hρ (Module.finBasis ℂ U))
    (insertHomology ρ hρ (Module.finBasis ℂ U)) (insertHomology ρ hρ (Module.finBasis ℂ U))
    (coordHomology_homologyMap ρ hρ _ f) (insertHomology_homologyMap ρ hρ _ f)
    (sum_insertHomology_coordHomology ρ hρ _) (sum_insertHomology_coordHomology ρ hρ _) (hf p hp)

end PeriodicComplex

open PeriodicComplex

/-- The hypercohomology with coefficients in an exterior power, as a functor. -/
def hyperTensorFunctor (n k : ℕ) (q t : ℤ) (ε : ZMod 2) : PeriodicComplex n ⥤ ModuleCat.{0} ℂ where
  obj P := ModuleCat.of ℂ ((P.tensorExteriorDual k).Hypercohomology q t ε)
  map f := ModuleCat.ofHom (hypercohomologyMap
    (tensorRepMap (exteriorDualRep n k) (isRationalRep_exteriorDualRep k) f) q t ε)
  map_id P := by
    rw [tensorRepMap_id, hypercohomologyMap_id]
    rfl
  map_comp f g := by
    rw [tensorRepMap_comp, hypercohomologyMap_comp]
    rfl

theorem hyperTensorFunctor_isInvertedBy (n k : ℕ) (q t : ℤ) (ε : ZMod 2) :
    (stableQuasiIsos n).IsInvertedBy (hyperTensorFunctor n k q t ε) := fun _ _ _ hf =>
  (LinearEquiv.ofBijective _ (bijective_hypercohomologyMap
    (stableQuasiIsos_tensorRepMap (exteriorDualRep n k) (isRationalRep_exteriorDualRep k) hf)
    q t ε)).toModuleIso.isIso_hom

/-- **Isomorphic objects of the derived category** have the same hypercohomology with coefficients
in each exterior power. -/
theorem nonempty_hypercohomology_of_iso {P Q : PeriodicComplex n}
    (e : (stableQuasiIsos n).Q.obj P ≅ (stableQuasiIsos n).Q.obj Q) (k : ℕ) (q t : ℤ)
    (ε : ZMod 2) :
    Nonempty ((P.tensorExteriorDual k).Hypercohomology q t ε ≃ₗ[ℂ]
      (Q.tensorExteriorDual k).Hypercohomology q t ε) :=
  ⟨((Localization.Construction.lift (hyperTensorFunctor n k q t ε)
    (hyperTensorFunctor_isInvertedBy n k q t ε)).mapIso e).toLinearEquiv⟩

end OblomkovRozansky
