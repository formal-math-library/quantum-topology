import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.ConstantMonoidal
import Canon.Lemmas.SatakeTheory.PowerFamily.Basic

/-!
# Pullback of tuples of sections keeps coCartesian edges

Where the spaces over the operations depend only on the output, an edge of a family on
correspondences with a given start is coCartesian if its section sends every edge to a coCartesian
one.  Pullback along a map of spaces keeps this, in particular for tuples of sections over one
space.

## Main results

* `SatakeTheory.CoarseFunctor.isCoCartesianEdge_correspondencePullback`
* `SatakeTheory.CoarseFunctor.isCoCartesianEdge_constantPullback`
-/

universe w

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
  LanglandsSpectral

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Correspondences

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W W' : SSet.{w}} [Quasicategory B]
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {ω' : W' ⟶ nerve (Operation π)} {β' : W' ⟶ B}
  {p : E ⟶ B ⊗ NFin.{w}}

/-- **Pullback of families on correspondences keeps coCartesian edges** when the spaces depend only
on the output. -/
theorem isCoCartesianEdge_correspondencePullback (hW : leftFibrations (lift ω β))
    (hO : LiftsAlongOutputs ω β) (hW' : leftFibrations (lift ω' β'))
    (hO' : LiftsAlongOutputs ω' β') (hp : IsCoCartesianFibration p)
    (hpart : HasPartitionExtensions p) (g : W' ⟶ W) (hω : g ≫ ω = ω') (hβ : g ≫ β = β')
    {e : (correspondenceFamily ω β p) _⦋1⦌}
    (he : IsCoCartesianEdge (correspondenceFamily.proj ω β p) e) :
    IsCoCartesianEdge (correspondenceFamily.proj ω' β' p)
      ((correspondenceFamily.pullback p g hω hβ).app _ e) := by
  have := quasicategory_tensor_NFin B
  obtain ⟨τ, s, hs⟩ := e
  obtain ⟨F, hFp, hFM, hF₀⟩ := exists_coCartesian_section hW hO hp hpart τ
    (hs.restrict ω β p (SimplexCategory.δ (1 : Fin 2)).toOrderHom)
  let w : (correspondenceFamily ω β p) _⦋1⦌ := ⟨τ, F, hFp, fun x _ => hFM x⟩
  refine isCoCartesianEdge_app_of_same_source (b := 𝟙 _)
    (correspondenceFamily.pullback_proj p g hω hβ)
    (isCoCartesianFibration_proj_of_liftsAlongOutputs hW hO hp hpart)
    (isCoCartesianFibration_proj_of_liftsAlongOutputs hW' hO' hp hpart) he (w := w) ?_ ?_ rfl ?_
  · exact isCoCartesianEdge_of_extends hp (extendsFromSpines_of_leftFibration hW hp hpart)
      (extendsFromEdge_of_coCartesian hW hO hp hpart (e := w) hFM)
  · exact congrArg (Sigma.mk _) (Subtype.ext hF₀.symm)
  · exact isCoCartesianEdge_of_extends hp (extendsFromSpines_of_leftFibration hW' hp hpart)
      (extendsFromEdge_of_coCartesian hW' hO' hp hpart
        fun x => hFM ((partPoints.map g hω τ).app _ x))

end Correspondences

variable {B E Z Z' : SSet.{w}} {b : Z ⟶ B} {b' : Z' ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}

/-- **Pullback of tuples of sections keeps coCartesian edges.** -/
theorem isCoCartesianEdge_constantPullback [Quasicategory B] (hb : leftFibrations b)
    (hb' : leftFibrations b') (hp : IsCoCartesianFibration p) (hpart : HasPartitionExtensions p)
    (g : Z' ⟶ Z) (h : g ≫ b = b') {e : (constantFamily b p) _⦋1⦌}
    (he : IsCoCartesianEdge (constantFamily.proj b p) e) :
    IsCoCartesianEdge (constantFamily.proj b' p) ((constantFamily.pullback b p g h).app _ e) :=
  isCoCartesianEdge_correspondencePullback (leftFibrations_constantOperations hb)
    (fun _ θ _ => liftsBackwardsAlong_constantOperations (fun _ => True) θ fun _ => trivial)
    (leftFibrations_constantOperations hb')
    (fun _ θ _ => liftsBackwardsAlong_constantOperations (fun _ => True) θ fun _ => trivial) hp
      hpart _ _ _ he

end SatakeTheory.CoarseFunctor

end
