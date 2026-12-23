/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComplementaryLemmas.SemistableModuli.DescentSpecialLinear
import Canon.Lemmas.FurtherProofs.BundleQuotient.SectionCount

/-!
# Gluing bundles with trivial determinant

A vector bundle with trivial determinant on an affine curve is trivial.  So such a bundle on a curve
with two affine charts is glued by a matrix of determinant one over the overlap.

## Main results

* `StatementNotions.exists_isGluedBy`
-/

open HopfAlgebra TensorProduct
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

namespace StatementNotions

/-- **Bundles with trivial determinant** are glued by a point of the special linear group. -/
theorem exists_isGluedBy {n : ℕ} {C : TwoChartCurve ℂ}
    (T : TwoChartTorsor (SpecialLinearFunctions ℂ (n + 1)) C ℂ) : ∃ g, T.IsGluedBy g := by
  have : LieAlgebra.IsKilling ℂ (PointDerivation ℂ (SpecialLinearFunctions ℂ (n + 1))) :=
    ComplexAlgebraicGroup.SpecialLinearLie.isKilling
  have := MainEquivalence.isDomain_specialLinearFunctions ℂ n
  obtain ⟨ι, X, _, _, D, hD⟩ := ComplementaryLemmas.SemistableModuli.exists_cellDatum_specialLinear n
  have triv {A : Type} [CommRing A] [Algebra ℂ A] [IsDedekindDomain A] [Algebra.FiniteType ℂ A]
      (U : AffineTorsor ℂ (SpecialLinearFunctions ℂ (n + 1)) (ℂ ⊗[ℂ] A)) :
      Nonempty U.Trivialisation := by
    have := isDedekindDomain_self_tensor ℂ A
    have : Algebra.FiniteType ℂ (ℂ ⊗[ℂ] A) :=
      .equiv inferInstance (Algebra.TensorProduct.lid ℂ A).symm
    obtain ⟨s⟩ := CurveTorsor.exists_section U D hD
    obtain ⟨φ, -⟩ := U.exists_hom_unit_of_section s
    exact ⟨φ⟩
  have := C.finiteType₀
  have := C.finiteType₁
  obtain ⟨τ₀⟩ := triv T.P₀
  obtain ⟨τ₁⟩ := triv T.P₁
  obtain ⟨g, hg, -⟩ := T.existsUnique_isTransition τ₀ τ₁
  exact ⟨g, TwoChartTorsor.isGluedBy_iff.2 ⟨τ₀, τ₁, hg⟩⟩

end StatementNotions
