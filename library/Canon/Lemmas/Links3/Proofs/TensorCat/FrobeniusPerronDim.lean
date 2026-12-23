import Canon.Bridge.Proofs.TensorCat.Fusion
import Canon.Bridge.Proofs.TensorCat.Ribbon
import Canon.Lemmas.Grothendieck.Fusion
import Canon.Lemmas.Links3.Proofs.RingTheory.BasedRing
import Canon.Lemmas.Links3.Proofs.TensorCat.GrothendieckRing
import Canon.Lemmas.TensorCat.FPdimComparison
import Canon.Lemmas.TensorCat.GrothendieckEquivalence
import Canon.Other.Proofs.Category.Fusion.FPDim
import Canon.TensorCat.IntegralFusionCategory

/-!
# Frobenius–Perron dimensions in fusion categories: definitions that agree

`Canon.fpDim k X` extends the largest eigenvalues of the fusion matrices of the simple objects
additively to all objects, and `TensorCat.FPdim X` is the largest non-negative eigenvalue of left
multiplication by the class of `X` on the Grothendieck ring.  In a fusion category they are equal.

## Main results

* `fpDim_eq_FPdim`: the dimension of an object.
* `fpDimCategory_eq_FPdimCat`, `fpDimCategory_eq_frobeniusPerronDimCat`: the dimension of the
  category, against the two official versions.
* `isIntegralFusion_iff`: integral fusion categories.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe w v u

namespace Published3.Links.FPDim

/-- The Frobenius–Perron dimension of a ring with a `ℤ`-basis is carried along by an isomorphism of
rings. -/
theorem FPdim_map_ringEquiv {ι A B : Type*} [Ring A] [Ring B] (b : Basis ι ℤ A) (e : A ≃+* B)
    (x : A) : ZPlusRingB.FPdim (b.map e.toAddEquiv.toIntLinearEquiv) (e x) =
      ZPlusRingB.FPdim b x := by
  refine LinearMap.congr_fun (f := ((ZPlusRingB.FPdim
    (b.map e.toAddEquiv.toIntLinearEquiv)).comp e.toAddMonoidHom).toIntLinearMap)
    (g := (ZPlusRingB.FPdim b).toIntLinearMap) (b.ext fun i => ?_) x
  have h₁ := Basis.constr_basis (b.map e.toAddEquiv.toIntLinearEquiv) ℤ
    (fun j => ZPlusRingB.perronEigenvalue ((b.map e.toAddEquiv.toIntLinearEquiv) j)) i
  have h₂ := Basis.constr_basis b ℤ (fun j => ZPlusRingB.perronEigenvalue (b j)) i
  exact h₁.trans ((ZPlusRingB.perronEigenvalue_ringEquiv e (b i)).trans h₂.symm)

variable (k : Type w) [Field k]

section Object

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [Canon.IsFusionCategory k C]

/-- **The two Frobenius–Perron dimensions of an object of a fusion category are equal.** -/
theorem fpDim_eq_FPdim (X : C) : Canon.fpDim k X = TensorCat.FPdim X := by
  have := TensorCat.IsFusion.of_otherFusionCategory k C
  have := Canon.IsMultifusionCategory.finite_simpleClass (C := C) k
  let e := (GrothendieckRing.equiv k C).symm
  have he : Set.range ((Canon.GrothendieckRing.basis k C).map e.toAddEquiv.toIntLinearEquiv) =
      TensorCat.GrothendieckRing.simpleClasses C := by
    rw [Basis.coe_map, Set.range_comp, ← GrothendieckRing.equiv_image_simpleClasses]
    exact (GrothendieckRing.equiv k C).toEquiv.symm_image_image _
  rw [TensorCat.FPdim, TensorCat.GrothendieckRing.perronEigenvalue_mk_eq_FPdim k _ he,
    ← (GrothendieckRing.equiv k C).symm_apply_apply (TensorCat.GrothendieckRing.mk X),
    GrothendieckRing.equiv_mk]
  exact (BasedRing.fpDim_eq_FPdim _ _).trans (FPdim_map_ringEquiv _ e _).symm

end Object

section Category

variable (C : Type u) [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [Canon.IsFusionCategory k C]

/-- The two Frobenius–Perron dimensions of a fusion category, read off from the Grothendieck ring,
are equal. -/
theorem fpDimCategory_eq_FPdimCat [IsAlgClosed k] :
    Canon.fpDimCategory k C =
      haveI := TensorCat.IsFusion.of_otherFusionCategory k C
      TensorCat.FPdimCat k C := by
  rw [Canon.fpDimCategory_eq_finsum, TensorCat.FPdimCat,
    ← finsum_comp_equiv TensorCat.otherSimpleClassEquiv]
  exact finsum_congr fun s => congrArg (· ^ 2) (fpDim_eq_FPdim k s.rep)

/-- **The Frobenius–Perron dimension of a fusion category is the same in both definitions.** -/
theorem fpDimCategory_eq_frobeniusPerronDimCat [IsAlgClosed k] :
    Canon.fpDimCategory k C = MonoidalCategory.frobeniusPerronDimCat k C := by
  have := TensorCat.IsFusion.of_otherFusionCategory k C
  rw [TensorCat.frobeniusPerronDimCat_eq_FPdimCat, fpDimCategory_eq_FPdimCat]

/-- The integral fusion categories are the same in both definitions. -/
theorem isIntegralFusion_iff :
    Canon.IsIntegralFusion k C ↔
      haveI := TensorCat.IsFusion.of_otherFusionCategory k C
      TensorCat.IsIntegralFusionCategory k C :=
  forall_congr' fun X => by rw [fpDim_eq_FPdim]

end Category

end Published3.Links.FPDim
