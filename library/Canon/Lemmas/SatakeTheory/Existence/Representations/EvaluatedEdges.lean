import Canon.Lemmas.LanglandsSpectral.HK.Family.OutputTriangles
import Canon.Lemmas.LanglandsSpectral.HK.Family.SpineExtends
import Canon.Lemmas.SatakeTheory.Existence.Representations.EvaluatedFamily

/-!
# Universal tensor products of sheaves pulled back from one space

Let the spaces over the operations depend only on the output.  A universal edge of tuples of sheaves
on one space, such as that to a tensor product, has a universal edge as its image in the family of
tuples of sheaves on the points over the operations.

## Main result

* `SatakeTheory.isCoCartesianEdge_evaluatedFamily`
-/

universe w

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  InfinityCat LanglandsSpectral LanglandsTheory.FamilyTransform

noncomputable section

namespace SatakeTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W Z : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
  {b : Z ⟶ B} {V : W.Subcomplex} (ev : (V : SSet.{w}) ⟶ Z)
  (r : middleObjects (coCartesianSectionsProj p (b ▷ NFin.{w})) ⟶
    (coCartesianSections p (b ▷ NFin.{w}) : SSet.{w}))
  [Quasicategory B] [Quasicategory (B ⊗ NFin.{w})] (hp : IsCoCartesianFibration p)
  (hev : ev ≫ b = V.ι ≫ β)
  (hr : r ≫ coCartesianSectionsProj p (b ▷ NFin.{w}) = pullback.fst _ _ ≫ leafNerve)
  (hrc : ∀ e, IsCoCartesianEdge (coCartesianSectionsProj p (b ▷ NFin.{w}))
    ((pullback.snd middleNerve.{w} (coCartesianSectionsProj p (b ▷ NFin.{w}))).app _ e) →
      IsCoCartesianEdge (coCartesianSectionsProj p (b ▷ NFin.{w})) (r.app _ e))
  (hW : leftFibrations (lift ω β)) (hO : LiftsAlongOutputs ω β) (hpart : HasPartitionExtensions p)

include hW hO hpart in
/-- **A universal edge of tuples of sheaves** gives a universal edge of the family. -/
theorem isCoCartesianEdge_evaluatedFamily
    (x : (chainObjects ω V (coCartesianSectionsProj p (b ▷ NFin.{w}))) _⦋1⦌)
    (hx : IsCoCartesianEdge (coCartesianSectionsProj p (b ▷ NFin.{w}))
      ((chainObjects.toObject _).app _ x)) :
    IsCoCartesianEdge (correspondenceFamily.proj ω β p)
      ((evaluatedFamily ev r hp hev hr hrc).app _ x) := by
  refine isCoCartesianEdge_of_extends hp (extendsFromSpines_of_leftFibration hW hp hpart)
    (extendsFromEdge_of_coCartesian hW hO hp hpart fun e => ?_)
  refine isCoCartesianEdge_evaluatedSection ev r hp hrc _ _ _ e ?_
  have key : ∀ t : (Δ[1] : SSet.{w}) _⦋1⦌, IsCoCartesianEdge (coCartesianSectionsProj p _)
      ((SSet.yonedaEquiv.symm ((chainObjects.toObject _).app _ x)).app _ t) := fun t => by
    obtain ⟨t, rfl⟩ | rfl := interval_edge_cases t
    · rw [σ_naturality_apply]
      exact isCoCartesianEdge_σ (innerFibration_familiesProj hp.1) _
    · exact (congrArg (IsCoCartesianEdge _) (SSet.yonedaEquiv.apply_symm_apply _)).mpr hx
  exact key _

end SatakeTheory
