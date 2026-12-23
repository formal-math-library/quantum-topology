import Canon.Lemmas.WebsterWilliamson.GaloisDescent.Models
import Mathlib.FieldTheory.Finite.Extension

/-!
# Models over larger fields

A model of a chart over the algebraic closure of a finite field has extensions of scalars to fields
of every degree, which are models of the chart.

## Main result

* `WebsterWilliamson.QuotientStack.Chart.Model.exists_finrank_eq`
-/

open CategoryTheory TensorProduct

noncomputable section

namespace WebsterWilliamson.QuotientStack.Chart.Model

open LisseEtale

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [Algebra.IsAlgebraic k F] [IsAlgClosed F] {P : Chart S F} (M : P.Model)

/-- A chart has models over fields of larger degree. -/
theorem exists_finrank_eq (d : ℕ) [NeZero d] :
    ∃ (M' : P.Model) (b : M'.scheme ⟶ M.scheme), LisseEtale.IsEtale b ∧
      M'.hom ≫ (LisseEtale.toAffine S k).map b = M.hom ∧
        Module.finrank k M'.field = Module.finrank k M.field * d := by
  have : Finite M.field := Module.finite_of_finite k
  obtain ⟨p, hp⟩ := CharP.exists M.field
  have : Fact p.Prime := ⟨CharP.char_is_prime M.field p⟩
  let K := FiniteField.Extension M.field p d
  let j : K →ₐ[M.field] F := IsAlgClosed.lift
  let : Algebra K F := j.toRingHom.toAlgebra
  let : Algebra k K := ((algebraMap M.field K).comp (algebraMap k M.field)).toAlgebra
  have : IsScalarTower k M.field K := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower M.field K F := .of_algebraMap_eq fun c ↦ (j.commutes c).symm
  have : IsScalarTower k K F := .of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k M.field K, ← IsScalarTower.algebraMap_apply M.field K F,
      ← IsScalarTower.algebraMap_apply]
  have : FiniteDimensional k K := .trans k M.field K
  let i : M.ring →ₐ[k] K ⊗[M.field] M.ring := Algebra.TensorProduct.includeRight.restrictScalars k
  let j := (M.equiv.toAlgHom.restrictScalars k).comp (tensorMap k M.field K F M.ring)
  have hj : j.comp i = M.functions := AlgHom.ext fun b ↦
    congrArg M.equiv ((Algebra.TensorProduct.map_tmul ..).trans (by rw [map_one]; rfl))
  let M' : P.Model := ofTensor M.equiv (x := mapPoint i M.point) (by
    rw [← mapPoint_comp]
    exact congr(mapPoint $hj _).trans M.mapPoint_point)
  have hM' : M'.functions = j := cancelBaseChange_comp_includeRight K M.equiv
  have : Algebra.Etale M.field K :=
    ⟨.of_isSeparable M.field K, Algebra.FinitePresentation.of_finiteType.1 inferInstance⟩
  refine ⟨M', .mk (p := M'.scheme) (q := M.scheme) i (Subsingleton.elim _ _) 1 (one_smul _ _),
    RingHom.Etale.includeRight (R := M.field) (A := K) (B := M.ring),
    AffineScheme.hom_ext ((congrArg (AlgHom.comp · i) hM').trans hj)
      ((mul_one _).trans (map_one _)), ?_⟩
  exact (Module.finrank_mul_finrank k M.field K).symm.trans
    congr(_ * $(FiniteField.finrank_extension M.field p d))

end WebsterWilliamson.QuotientStack.Chart.Model
