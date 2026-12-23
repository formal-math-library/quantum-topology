import Canon.Lemmas.InfinityCat.KanExtension.InitialCone
import Canon.Lemmas.PointedMorita.Proofs.CompositeExtension

/-!
# Algebras with coCartesian edges

If an algebra sends every edge to a coCartesian edge, then it is composite: the cellular objects
over a word have an initial one, the whole shape.

## Main results

* `InfinityCat.DeltaAlg.isComposite_of_isCoCartesianEdge`
-/

universe u

open CategoryTheory Simplicial Opposite Limits

noncomputable section

namespace InfinityCat

variable {n : ℕ} {C : SSet.{u}} {p : C ⟶ NDelta.{u} n} {I : Fin n → SimplexCategory}

/-- **An algebra all of whose edges are coCartesian is composite.** -/
theorem DeltaAlg.isComposite_of_isCoCartesianEdge (hp : IsDeltaMonoidal n p)
    (hg : ∀ (k : Fin n) (W : SSet.{u}) (r : W ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p k r → HasGoodRelativeTensorProducts r)
    {M : NDelta.over.{u} I ⟶ C} (hM : M ≫ p = NDelta.overProj I)
    (h : ∀ e, IsCoCartesianEdge p (M.app (op ⦋1⦌) e)) : DeltaAlg.IsComposite p I M := by
  have : SSet.InnerFibration p := hp.isCoCartesianFibration.1
  have : SSet.Quasicategory (NDelta.{u} n) := inferInstanceAs (SSet.Quasicategory (nerve _))
  refine (isComposite_iff_isColimitOver hp hg).2 ⟨⟨hM, fun e _ _ => h e⟩, fun b => ?_⟩
  let t : (DeltaN.cellular.{u} I).op.FullSubcategory :=
    ⟨op (Over.mk (𝟙 _)), fun _ i => le_refl (i.1 + 1)⟩
  have ht : IsInitial t.obj := initialOpOfTerminal Over.mkIdTerminal
  exact NerveCone.isColimitOver_of_isInitial (v := CostructuredArrow.mk (Y := t) (ht.to b))
    (.ofUniqueHom (fun k => CostructuredArrow.homMk (ObjectProperty.homMk (ht.to _))
      (ht.hom_ext _ _)) fun k g => CostructuredArrow.hom_ext _ _
        (ObjectProperty.hom_ext _ (ht.hom_ext _ _))) fun e => h _

end InfinityCat

end
