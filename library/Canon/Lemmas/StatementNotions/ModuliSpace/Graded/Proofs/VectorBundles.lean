/-
Bundles of the special linear group and their vector bundles.
-/
import Canon.ClassicalLanglands.BunSemistable.Witnesses.SpecialLinear
import Canon.Geometry.Manifold.FlatConnection.RepresentationVariety.SemistableModuli
import Canon.Lemmas.StatementNotions.ModuliSpace.Graded.AssociatedBundle
import Canon.Lemmas.StatementNotions.ModuliSpace.Graded.Gluing
import Canon.Lemmas.StatementNotions.ModuliSpace.Graded.LatticeTorsors

/-!
# Bundles of the special linear group

Bundles of the special linear group on a curve are isomorphic if their vector bundles are.

## Main result

* `StatementNotions.exists_hom_of_iso`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry AlgebraicSet
open ComplementaryLemmas BundleQuotient ClassicalLanglands ComplexAlgebraicGroup CurveField HopfAlgebra
open ClassicalLanglands.CurveBridge
open FurtherNotions.SemistableBundles
open ClassicalLanglands.BunG (Model exists_isRealisation_family)

namespace StatementNotions

variable {n : ℕ} {X : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve X.hom]
  {E E' : SchemeTorsor ((Spec (.of (SpecialLinearFunctions ℂ (n + 1)))).asOver (Spec (.of ℂ)))
    (X ⊗ (Spec (.of ℂ)).asOver (Spec (.of ℂ)))}

/-- **Bundles of the special linear group with isomorphic vector bundles** are isomorphic. -/
theorem exists_hom_of_iso (e : E.associatedBundle (specialLinearStandard (n + 1)) ≅
    E'.associatedBundle (specialLinearStandard (n + 1))) :
    ∃ u : (⟨_, E'⟩ : Bun X _) ⟶ ⟨_, E⟩, u.base = 𝟙 _ := by
  have : Algebra.FinitePresentation ℂ (SpecialLinearFunctions ℂ (n + 1)) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  have : AlgebraicGeometry.IsIntegral (X ⊗ (Spec (.of ℂ)).asOver (Spec (.of ℂ))).left :=
    (C.model ℂ).isIntegral
  let f : _ ⟶ Spec (.of ℂ) := (snd X ((Spec (.of ℂ)).asOver (Spec (.of ℂ)))).left
  have : IsSmoothProjectiveCurve f := C.isSmoothProjectiveCurve_snd ℂ
  let _ := functionFieldAlgebra f
  obtain ⟨ψ, hψ, H⟩ := exists_forall_fibreEquiv (H := SpecialLinearFunctions ℂ (n + 1)) C
  obtain ⟨T, q₀, q₁, h⟩ := exists_isRealisation_family C E
  obtain ⟨T', q₀', q₁', h'⟩ := exists_isRealisation_family C E'
  let M : Model T := ⟨E, q₀, q₁, h⟩
  let M' : Model T' := ⟨E', q₀', q₁', h'⟩
  let b : Module.Basis (Fin (n + 1)) ℂ (specialLinearStandard (n + 1)) := Pi.basisFun ℂ _
  have hc (i l) : antipode ℂ (FDComod.coeff _ b l i) = dualEntry ℂ (n + 1) i l :=
    congrArg _ (coeff_standard l i)
  obtain ⟨Φ, hΦ⟩ := H M b hc
  obtain ⟨Φ', hΦ'⟩ := H M' b hc
  obtain ⟨g, hg⟩ := exists_isGluedBy T
  obtain ⟨g', hg'⟩ := exists_isGluedBy T'
  refine (nonempty_hom_of_lattice_equiv n.succ_ne_zero hψ hg hg'
    (Φ.symm ≪≫ₗ fibreEquiv e ≪≫ₗ Φ') ?_).elim fun φ ↦ ⟨M.map M' φ, algHomEquivSpec_id⟩
  exact fun P v hv ↦ (hΦ' P _).2 ((mem_stalkSubgroup_fibreEquiv_iff e).2
    ((hΦ P _).1 ((Φ.apply_symm_apply v).symm ▸ hv)))

end StatementNotions
