/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.CategoryTheory.Monoidal.Fusion.FusionCat
import Canon.HigherFusion.GappedBoundary.Fus
import Canon.Lemmas.SharedLemmasB.Proofs.FusionCategory
import Canon.Lemmas.TensorCat.SplitSimple
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Fusion categories among the finite tensor categories

A bundled fusion category `CategoryTheory.FusionCat` has a simple unit object, and the property
`HigherFusion.IsFusionCat` of a finite tensor category allows any unit object that is not zero.  The
first are the finite tensor categories with this property whose unit object has only scalar
endomorphisms.

## Main results

* `SharedLemmasB.FusionObjects.toFinTensorCat`: a bundled fusion category as a finite tensor category.
* `SharedLemmasB.FusionObjects.exists_toFinTensorCat_eq_iff`: the finite tensor categories that arise.
* `SharedLemmasB.FusionObjects.exists_toFinTensorCat_eq_iff_simple`: over an algebraically closed
  field they are the fusion categories with a simple unit object.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace SharedLemmasB.FusionObjects

variable {k : Type w} [Field k]

/-- A bundled fusion category, with the same structures, as a finite tensor category. -/
def toFinTensorCat (A : FusionCat.{w, v, u} k) : TensorCat.FinTensorCat.{w, v, u} k where
  carrier := A.carrier
  isFiniteAbelian := by
    have := isFusionCategory_iff.2 A.isFusion
    have := TensorCat.IsFusion.of_otherFusionCategory k A.carrier
    infer_instance
  tensor_bilinear := TensorCat.isRightExactBilinear_curriedTensor_of_rigid k A.carrier ⟨A.rigid⟩
  rigid := ⟨A.rigid⟩

/-- A finite tensor category comes from a bundled fusion category if and only if it is a fusion
category in the sense of `HigherFusion.IsFusionCat` and the endomorphisms of its unit object are
the scalars. -/
theorem exists_toFinTensorCat_eq_iff (Φ : TensorCat.FinTensorCat.{w, w, u} k) :
    (∃ A : FusionCat.{w, w, u} k, toFinTensorCat A = Φ) ↔
      HigherFusion.IsFusionCat Φ ∧ Module.finrank k (𝟙_ Φ.carrier ⟶ 𝟙_ Φ.carrier) = 1 := by
  constructor
  · rintro ⟨A, rfl⟩
    have := isFusionCategory_iff.2 A.isFusion
    have hA := TensorCat.IsFusion.of_otherFusionCategory k A.carrier
    refine ⟨⟨hA.toIsMultifusion, fun h => ?_⟩, A.isFusion.finrank_end_tensorUnit⟩
    have h1 : Module.finrank k (𝟙_ A.carrier ⟶ 𝟙_ A.carrier) = 1 :=
      A.isFusion.finrank_end_tensorUnit
    have : Subsingleton (𝟙_ A.carrier ⟶ 𝟙_ A.carrier) := ⟨h.eq_of_src⟩
    rw [Module.finrank_zero_of_subsingleton] at h1
    exact zero_ne_one h1
  · obtain ⟨C, hfin, hten, hrig⟩ := Φ
    rintro ⟨⟨hmul, -⟩, h1⟩
    obtain ⟨a, rfl⟩ := hfin.abelian
    have := TensorCat.monoidalPreadditive_of_isRightExactBilinear k C hten
    have := TensorCat.monoidalLinear_of_isRightExactBilinear k C hten
    let r := hrig.some
    have hF : TensorCat.IsFusion k C :=
      { hmul with
        unit_end := by
          have h1' : Module.finrank k (End (𝟙_ C)) = 1 := h1
          have := Module.finite_of_finrank_eq_succ h1'
          have := Module.nontrivial_of_finrank_eq_succ h1'
          have hinj := (algebraMap k (End (𝟙_ C))).injective
          exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
            (f := Algebra.linearMap k (End (𝟙_ C)))
            ((Module.finrank_self k).trans h1'.symm)).1 hinj⟩ }
    have := TensorCat.IsFusion.toOtherFusionCategory k C
    exact ⟨{ carrier := C, isFusion := isFusionCategory_iff.1 this }, rfl⟩

/-- Over an algebraically closed field the condition on the endomorphisms says that the unit object
is simple. -/
theorem exists_toFinTensorCat_eq_iff_simple [IsAlgClosed k]
    (Φ : TensorCat.FinTensorCat.{w, w, u} k) :
    (∃ A : FusionCat.{w, w, u} k, toFinTensorCat A = Φ) ↔
      HigherFusion.IsFusionCat Φ ∧ Simple (𝟙_ Φ.carrier) := by
  constructor
  · rintro ⟨A, rfl⟩
    have := isFusionCategory_iff.2 A.isFusion
    have := TensorCat.IsFusion.of_otherFusionCategory k A.carrier
    exact ⟨((exists_toFinTensorCat_eq_iff _).1 ⟨A, rfl⟩).1,
      TensorCat.simple_unit_of_isSemisimple k (C := A.carrier)⟩
  · rintro ⟨h, _⟩
    obtain ⟨a, ha⟩ := Φ.isFiniteAbelian.abelian
    have : HasKernels Φ.carrier := by
      have hk := a.has_kernels
      rwa [ha] at hk
    have := Φ.isFiniteAbelian.finite_hom (𝟙_ Φ.carrier) (𝟙_ Φ.carrier)
    exact (exists_toFinTensorCat_eq_iff Φ).2 ⟨h, finrank_endomorphism_simple_eq_one k _⟩

end SharedLemmasB.FusionObjects
