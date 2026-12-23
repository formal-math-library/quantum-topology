import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenRestriction
import Canon.StatementNotions.WebsterWilliamson.Charts.LocallyConstant

/-!
# Restrictions of constant sheaves to open substacks

## Main results

* `WebsterWilliamson.nonempty_openRestriction_locallyConstantSheaf_iso`: the restriction of a sheaf
  of locally constant functions on a closed substack.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] (V : OpenPart S)

/-- The restriction of the sheaf of locally constant functions on a closed substack to an open
substack is the sheaf of locally constant functions on the open part of the closed substack. -/
theorem nonempty_openRestriction_locallyConstantSheaf_iso (M : ℕᵒᵖ ⥤ ModuleCat.{0} R) (θ : Aut M)
    (Z : Set (SemiInvariant S)) :
    Nonempty ((openRestriction F R V).obj (locallyConstantSheaf F M θ Z) ≅
      locallyConstantSheaf F M θ (SemiInvariant.restrict V '' Z)) := by
  let e (p : Chart (Weil.openSubstack V) F) :
      p.locus (SemiInvariant.restrict V '' Z) ≃ₜ ((openCharts F V).obj p).obj.locus Z :=
    .setCongr (Set.ext fun _ ↦ Set.forall_mem_image)
  exact ⟨(fullyFaithfulSheafToPresheaf _ _).preimageIso (NatIso.ofComponents
    (fun p ↦ (LocallyConstant.congrLeftₗ R (e p.unop).symm).toModuleIso) fun _ ↦ rfl)⟩

end WebsterWilliamson
