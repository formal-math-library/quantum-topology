import Canon.Lemmas.LanglandsSpectral.HK.Family.OutputFibration
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Reading

/-!
# Sections given by points are coCartesian

Where the spaces over the operations depend only on the output, the sections of a family on
correspondences that are given by points send every map to a coCartesian edge.

## Main results

* `SatakeTheory.isCoCartesianEdge_reading`
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat LanglandsSpectral

noncomputable section

namespace SatakeTheory

variable {D O : Type w} [Category.{0} D] [Category.{0} O] {π : O ⥤ FinPtd.{w}} {g : D ⥤ O}
  {B E W K : SSet.{w}} [Quasicategory B] {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}
  {p : E ⟶ B ⊗ NFin.{w}} {a : K ⟶ B} (h : HasOnePosition (g ⋙ π)) {ζ : imagePoints g ω ⟶ K}
  (hζ : ζ ≫ a = pullback.snd _ _ ≫ β)

/-- **All edges of a section given by points are coCartesian** where the spaces depend only on the
output. -/
theorem isCoCartesianEdge_reading (hW : leftFibrations (lift ω β)) (hO : LiftsAlongOutputs ω β)
    (hp : IsCoCartesianFibration p) (hpart : HasPartitionExtensions p)
    (v : (sectionsAlong p a) _⦋0⦌) (e : (nerve D) _⦋1⦌) :
    IsCoCartesianEdge (correspondenceFamily.proj ω β p)
      ((reading ω β p a h ζ hζ).app _ ((sectionsAlong p a).σ 0 v, e)) := by
  have := quasicategory_tensor_NFin B
  refine isCoCartesianEdge_of_extends hp (extendsFromSpines_of_leftFibration hW hp hpart)
    (extendsFromEdge_of_coCartesian hW hO hp hpart fun z => ?_)
  have hv : SSet.yonedaEquiv.symm ((sectionsAlong p a).σ 0 v) = SSet.const v := by
    refine SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans ?_)
    exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => (sectionsAlong p a).map r.op v) (Subsingleton.elim _ _)
  exact Eq.mpr (congrArg (IsCoCartesianEdge p) (lift_whiskerLeft_app _ _ _ _
    (congrArg (fun f : (Δ[1] : SSet.{w}) ⟶ _ => f.app (op ⦋1⦌) _) hv)))
    (isCoCartesianEdge_sectionsEvaluation p a v _)

end SatakeTheory

end
