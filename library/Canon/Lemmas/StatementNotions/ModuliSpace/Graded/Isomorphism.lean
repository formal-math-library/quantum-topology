/-
S-equivalent polystable bundles.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.BlockLinear
import Canon.Lemmas.FurtherProofs.BundleQuotient.Glue
import Canon.Lemmas.FurtherProofs.BundleQuotient.Points
import Canon.Lemmas.FurtherProofs.BundleQuotient.SemistableFamilies
import Canon.Lemmas.FurtherProofs.BundleQuotient.ThetaAtlas
import Canon.Lemmas.StatementNotions.ModuliSpace.Graded.ClosedOrbit
import Canon.Lemmas.StatementNotions.ModuliSpace.SEquivalence

/-!
# S-equivalent polystable bundles are isomorphic

The orbits of polystable bundles among the bundles with a frame are closed, and closed orbits with
the same image in the moduli space are equal.

## Main results

* `BundleQuotient.Setting.nonempty_hom_of_isSEquivalent`
-/

noncomputable section

open AlgebraicGeometry CategoryTheory ClassicalLanglands CurveField RightComodule StatementNotions
open TensorProduct
open ClassicalLanglands.BunG (TwoChartTorsor Model)
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)

universe u

namespace BundleQuotient.Setting

variable {k H F : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {D : Setting C.toTwoChartCurve H}
  [Field F] [Algebra k F] {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F}
  {T T' : TwoChartTorsor H C.toTwoChartCurve k}

/-- **S-equivalent bundles** are isomorphic if their vector bundles are polystable. -/
theorem nonempty_hom_of_isSEquivalent (hD : D.DetectsSemistable) {μ : H →ₗ[k] k}
    (hμ : IsNormalizedIntegral μ)
    (ht : (FDComod.ofMatrix D.c D.isComatrix).traceForm.Nondegenerate)
    (hψ : TwoChartCurve.IsFunctionField ψ)
    {x y : CostructuredArrow (ObjectProperty.ι (Bun.HasSemistableAdjoint (C := X) (H := H)) ⋙
      Bun.toBase) (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))))}
    [IsIso x.hom] [IsIso y.hom] (h : IsSEquivalent x y) (N : Model T) (N' : Model T')
    (u : N.obj ⟶ x.left.obj) (u' : N'.obj ⟶ y.left.obj) (hu : u.base ≫ x.hom = 𝟙 _)
    (hu' : u'.base ≫ y.hom = 𝟙 _) (hT : IsPolystableFamily (T.lattice ψ D.c))
    (hT' : IsPolystableFamily (T'.lattice ψ D.c)) :
    Nonempty (TwoChartTorsor.Hom (AlgHom.id k k) T T') := by
  have := C.isDedekindDomain₀ k
  have := C.isDedekindDomain₁ k
  obtain ⟨l₀, w₀, h₀⟩ := (hD.pullback_iff N u).1 (x.left.property k _ u.base)
  obtain ⟨Λ, hΛ, hΛ'⟩ := D.exists_finset h₀
  obtain ⟨L, _, _, g, ν, hg, hν, hL, hL'⟩ := exists_isBlockLinear (k := k) D.frameBlock
  let l : Λ → Fin (D.r * D.e) → Fin D.r → k := Subtype.val
  obtain ⟨A, hfp, hA⟩ := exists_isThetaAtlas hD hμ hg l
  have hatlas : A.IsAtlas := hA.isAtlas hD hg fun K _ _ T l' w h ↦
    let ⟨l'', h₁, h₂⟩ := hΛ' K T l' w h
    ⟨⟨l'', h₁⟩, h₂⟩
  have := Bun.isFiberedInGroupoids_hasSemistableAdjoint H X
  obtain ⟨Q⟩ := hatlas.nonempty_quotient hν
  obtain ⟨e, e', i, f, f', a, a', he, he', ha, ha', haa'⟩ := Q.exists_liesOver_of_eq hatlas
    (eq_of_isSEquivalent (⟨Q.pt, Q.q⟩ : Limits.Cocone _) h)
  obtain ⟨U, v, M, φ, hφ, hU, hv, -⟩ := hA.exists_model i
  obtain ⟨ψ₁⟩ := nonempty_hom_of_liesOver M φ hφ N u ((Iso.comp_hom_eq_id e).1 (he ▸ hu)) ha
  obtain ⟨ψ₂⟩ := nonempty_hom_of_liesOver M φ hφ N' u' ((Iso.comp_hom_eq_id e').1 (he' ▸ hu')) ha'
  have := hfp i
  have : Algebra.FiniteType k (A.B i) := inferInstance
  obtain ⟨s, rfl⟩ := (A.isAlgebraCoaction i).exists_translate_eq hν
    (hU.isClosedOrbit_of_isPolystableFamily hg hv ht hψ ψ₁ hT)
    (hU.isClosedOrbit_of_isPolystableFamily hg hv ht hψ ψ₂ hT') haa'
  obtain ⟨ψ₃, -⟩ := hv k a s T ψ₁
  obtain ⟨E, -⟩ := (ψ₃.existsUnique_factor (χ := AlgHom.id k k) (fun _ ↦ rfl) ψ₂).exists
  exact ⟨E⟩

end BundleQuotient.Setting
