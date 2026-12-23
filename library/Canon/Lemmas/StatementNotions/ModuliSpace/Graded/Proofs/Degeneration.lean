/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.BunSemistable.Witnesses.AssociatedBundles
import Canon.Lemmas.StatementNotions.ModuliSpace.Graded.AffineLine
import Canon.Lemmas.StatementNotions.ModuliSpace.Graded.Degeneration
import Canon.Lemmas.StatementNotions.ModuliSpace.Graded.FunctionFields
import Canon.Lemmas.StatementNotions.ModuliSpace.Graded.Gluing
import Canon.Lemmas.StatementNotions.ModuliSpace.Graded.SemistableSum

/-!
# Semistable bundles degenerate to sums

A semistable vector bundle with trivial determinant degenerates to the sum of a subbundle of degree
zero and the quotient, in the stack of semistable bundles.

## Main results

* `StatementNotions.hasSemistableAdjoint_iff_isSemistableFamily`: semistable bundles of the special
  linear group.
* `StatementNotions.exists_isDegeneration`: the degeneration.
-/

noncomputable section

open AlgebraicGeometry BundleQuotient CategoryTheory CartesianMonoidalCategory ClassicalLanglands
open CurveField HopfAlgebra Module FurtherNotions.SemistableBundles TensorProduct
open ClassicalLanglands.BunG (TwoChartTorsor Model nonempty_model)
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)

namespace StatementNotions

variable {n : ℕ} [Algebra.FinitePresentation ℂ (SpecialLinearFunctions ℂ (n + 1))]
  {X : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve X.hom]
  {C : TwoChartCover X.hom} {F : Type} [Field F] [Algebra ℂ F]
  {ψ : ℂ ⊗[ℂ] C.toTwoChartCurve.A →ₐ[ℂ] F}
  {T : TwoChartTorsor (SpecialLinearFunctions ℂ (n + 1)) C.toTwoChartCurve ℂ}

/-- **Semistable bundles of the special linear group** through the subbundles of the vector
bundle. -/
theorem hasSemistableAdjoint_iff_isSemistableFamily (hψ : TwoChartCurve.IsFunctionField ψ)
    (M : Model T) : M.E.HasSemistableAdjoint (snd X ((Spec (.of ℂ)).asOver (Spec (.of ℂ)))).left ↔
      IsSemistableFamily (T.lattice ψ (dualEntry ℂ (n + 1))) := by
  have := C.isDedekindDomain₀ ℂ
  have := C.isDedekindDomain₁ ℂ
  have := hψ.isCurveField
  have hc := isComatrix_dualEntry ℂ (n + 1)
  obtain ⟨g, hg⟩ := exists_isGluedBy T
  obtain ⟨F', _, i, i', hF, ψ', hψ', h⟩ := exists_forall_degree_nonpos_iff M
  obtain rfl : i = i' := Algebra.algebra_ext _ _ fun r ↦
    (@IsScalarTower.algebraMap_apply ℂ ℂ F' _ _ _ _ i i' hF r).symm
  have h1 := (isSemistable_iff_standard M.E).trans (h (standard (n + 1)) (Pi.basisFun ℂ _))
  have h2 : (fun i l ↦ antipode ℂ (FDComod.coeff (standard (n + 1)) (Pi.basisFun ℂ _) l i)) =
      dualEntry ℂ (n + 1) := funext fun i ↦ funext fun l ↦ congrArg _ (coeff_standard l i)
  rw [h2] at h1
  refine h1.trans ⟨fun h ↦ ⟨T.isLatticeFamily_lattice hψ hc, ?_,
    chi_restrict_le_of_isFunctionField hψ' hψ hc hg h⟩, fun h ↦
      chi_restrict_le_of_isFunctionField hψ hψ' hc hg h.chi_restrict_le⟩
  rw [T.finrank_fibre ψ hc, T.chi_lattice hψ hc ((isComatrix_entry (n + 1)).det_transpose_antipode
    (SpecialLinearFunctions.det_generic ℂ (n + 1)))]

/-- **Semistable bundles degenerate** to the sum of a subbundle of degree zero and the quotient. -/
theorem exists_isDegeneration (hψ : TwoChartCurve.IsFunctionField ψ)
    (hT : IsSemistableFamily (T.lattice ψ (dualEntry ℂ (n + 1))))
    {W : Submodule F (T.Fibre ψ (dualEntry ℂ (n + 1)))}
    (hW : bundleDegree (restrict (T.lattice ψ (dualEntry ℂ (n + 1))) W) = 0) :
    ∃ T' : TwoChartTorsor (SpecialLinearFunctions ℂ (n + 1)) C.toTwoChartCurve ℂ,
      IsSemistableFamily (T'.lattice ψ (dualEntry ℂ (n + 1))) ∧
      (∃ Φ : T'.Fibre ψ (dualEntry ℂ (n + 1)) ≃ₗ[F] W × (T.Fibre ψ (dualEntry ℂ (n + 1)) ⧸ W),
        ∀ p v, v ∈ T'.lattice ψ (dualEntry ℂ (n + 1)) p ↔
          (Φ v).1 ∈ restrict (T.lattice ψ (dualEntry ℂ (n + 1))) W p ∧
          (Φ v).2 ∈ quotient (T.lattice ψ (dualEntry ℂ (n + 1))) W p) ∧
      ∀ {x y : CostructuredArrow (ObjectProperty.ι (Bun.HasSemistableAdjoint (C := X)
          (H := SpecialLinearFunctions ℂ (n + 1))) ⋙ Bun.toBase)
          (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ))))} [IsIso x.hom] [IsIso y.hom]
        (N : Model T) (N' : Model T') (u : N.obj ⟶ x.left.obj) (u' : N'.obj ⟶ y.left.obj),
        u.base ≫ x.hom = 𝟙 _ → u'.base ≫ y.hom = 𝟙 _ → IsDegeneration x y := by
  have := C.isDedekindDomain₀ ℂ
  have := C.isDedekindDomain₁ ℂ
  have := hψ.isCurveField
  have := isDomain_functions n
  have hc := isComatrix_dualEntry ℂ (n + 1)
  have := T.finiteDimensional_fibre ψ hc
  obtain ⟨g, hg⟩ := exists_isGluedBy T
  obtain ⟨D, U, T', ⟨p⟩, ⟨i⟩, ⟨j⟩, Φ, hΦ⟩ := exists_degeneration n.succ_ne_zero hψ hg W
  have := T'.finiteDimensional_fibre ψ hc
  obtain ⟨S, -, -, hS⟩ := exists_detectsSemistable C (isReductive n) (isIrreducible_blocks n) 0
  exact ⟨T', .of_prod (T'.isLatticeFamily_lattice hψ hc) (hT.restrict (sub_eq_zero.1 hW))
    (hT.quotient (sub_eq_zero.1 hW)) Φ hΦ, ⟨Φ, hΦ⟩, fun N N' u u' hu hu' ↦
      Setting.isDegeneration_of_hom hS i p j N N' u u' hu hu'⟩

end StatementNotions
