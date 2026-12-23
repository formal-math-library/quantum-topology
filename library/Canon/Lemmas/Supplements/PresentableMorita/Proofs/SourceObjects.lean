import Canon.Lemmas.HigherCat.DiagramCospan
import Canon.Lemmas.Supplements.CobordismAction.Proofs.ActionExists
import Canon.Lemmas.Supplements.CobordismAction.Proofs.LiftedNerve
import Canon.Lemmas.Supplements.CobordismAction.Proofs.RigidBraidedAction
import Canon.Lemmas.Supplements.HigherCat.DiscreteComponent
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.DualizablePresheaves
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.Existence
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.Pointing
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.Presentable
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.PresentableCompletion
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.PresheafEndomorphisms
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.SourceMonoidal
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.TargetMonoidal
import Canon.Lemmas.FurtherTheorems.TangleHypothesis.TargetInvariance

/-!
# Rigid braided categories as objects of an (∞,3)-category with adjoints

The algebras of presheaves on the rigid braided categories in which all idempotents split, with
their points, are fully dualizable objects of the (∞,3)-category of algebras in presentable
infinity-categories with points.  So the rotations act on these categories as the cobordism
hypothesis says.

Lurie's (∞,3)-category has all pointed (∞,3)-categories with adjoints as objects and correspondences
as morphisms.  It is not compared with the one used here.

## Main results

* `Supplements.exists_areObjectsOver`
* `Supplements.exists_areEquivalentOver_splitIdempotents`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherBord
  HigherCat InfinityCat InfinityFoundations HigherFusion CobordismLurie
  CobordismLurie.DualizablePart HomotopicalAlgebra SSet.modelCategoryQuillen
open CobordismProgram (AreWeaklyEquivalent)
open CobordismGeneral.FirstVertex (firstObject)

noncomputable section

namespace Supplements

/-- **The rigid braided categories in which all idempotents split are objects of an (∞,3)-category
with duals**, that of the fully dualizable algebras with points in presentable infinity-categories,
over the one of such algebras without points. -/
theorem exists_areObjectsOver : ∃ (S : PrLModel) (T : CatInfty.{1} ⟶ CatInfty.{1})
    (P : PresentableMorita S T)
    (θ : nerve splitIdempotents.FullSubcategory ⟶ (P.E.obj (1 : ℕ)).core),
    IsOpposite T ∧ AreObjectsOver P.π (nerveMap splitIdempotents.ι) θ := by
  obtain ⟨T, hT⟩ := exists_isOpposite.{1}
  obtain ⟨S⟩ := nonempty_prLModel
  have h : IsPointing S.proj (S.pointsProj T) := S.isPointing hT
  obtain ⟨P⟩ := nonempty_pointedMorita h (n := 2) (by decide)
  obtain ⟨X, hX, hX'⟩ := exists_presheafObjects_dualizable hT P
  have hE := isSymmetricMonoidalComplete_dualPartGamma (by decide)
    (P.isSymmetricMonoidalComplete_source h (by decide))
  have hD := isSymmetricMonoidalComplete_dualPartGamma (by decide)
    (P.isSymmetricMonoidalComplete_target h (by decide))
  have hi := isComponentInclusion_dualPartIncl P.source (1 : ℕ) (op (zeroIndex 3))
  obtain ⟨θ, hθ⟩ := hi.exists_lift (nerveMap splitIdempotents.ι ≫ X.r ≫
    (PresentableMorita.completion P).app _) fun t =>
      Eq.mp (congrArg (fun x => ((PresentableMorita.completion P).app _).app _ (X.r.app _ x) ∈
        Set.range _) (nerveEquiv.symm_apply_apply ((nerveMap splitIdempotents.ι).app _ t)))
          (hX' (nerveEquiv t).obj)
  have hi' : IsComponentwiseMono (((dualPartIncl P.source).app (1 : ℕ)).app (op (zeroIndex 3))) :=
    ⟨hi.injective, fun _ => hi.mem_range⟩
  have hθ' : IsComponentEquivalence θ := isComponentEquivalence_iff_toMetComponents.2 <|
    (isWeakEquivalence_toMetComponents_comp_iff hi'.isWeakEquivalence_toMetComponents).1 <|
      (congrArg (fun g => IsWeakEquivalence (toMetComponents g))
        (hθ.trans (Category.assoc _ _ _).symm)).mpr <|
          (isWeakEquivalence_toMetComponents_comp_iff
            (PresentableMorita.isWeakEquivalence_completion hT P _).toMetComponents).2
              (isComponentEquivalence_iff_toMetComponents.1 hX)
  obtain ⟨M, b, a, hb, ha⟩ := (X.areWeaklyEquivalent hT θ hθ).exists_cospan
  exact ⟨S, T, P, θ, hT, hE, hD, isPathComponentInclusion_nerveMap_ι splitIdempotents_iff, hθ',
    Functor.curry.obj M, (Functor.currying.unitIso.app _).hom ≫ Functor.curry.map a,
    (Functor.currying.unitIso.app _).hom ≫ Functor.curry.map b, fun x k => ha (x, k),
    fun x k => hb (x, k)⟩

/-- **The rotations act on rigid braided categories as the cobordism hypothesis says.**  The rigid
braided categories in which all idempotents split are objects of an (∞,3)-category `E` with duals,
made of algebras with points in presentable infinity-categories.  The cobordism hypothesis gives an
action `A` of `O(3)` on its objects.  Restricted to `SO(3)`, it is on these categories the action on
`Brd`. -/
theorem exists_areEquivalentOver_splitIdempotents :
    ∃ (S : PrLModel) (T : CatInfty.{1} ⟶ CatInfty.{1}) (P : PresentableMorita S T)
      (θ : nerve splitIdempotents.FullSubcategory ⟶ (P.E.obj (1 : ℕ)).core)
      (hθ : AreObjectsOver P.π (nerveMap splitIdempotents.ι) θ)
      (A : Mod SSet.{1} (liftSSet.{1}
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 3) ℝ))))
      (e : A.X ⟶ (fullyDualizableCore P.E hθ.source.1 : SSet.{1}))
      (f : nerve RigidBraided ⟶ Brd) (U B : Mod SSet.{1} rotations)
      (j : U ⟶ (Mod.comap rotationsToOrthogonal).obj A)
      (b : B ⟶ @CategoryTheory.Mod.mk _ _ _ _ _ _ rotations _ Brd Brd.rotationAction)
      (w : nerve splitIdempotents.FullSubcategory ⟶ B.X) (t : B.X ⟶ (P.E.obj (1 : ℕ)).core),
      IsOpposite T ∧ IsFullyDualizableAction P.E hθ.source.1 A e ∧ IsWeakEquivalence f ∧
      (∀ C, ∃ Γ : FramedPictureKanExtension C.diagram,
        Nonempty (Γ.G ≅ solidFramings.atVertex 0 1 ⋙ (f.app (op ⦋0⦌) (.mk₀ C)).1)) ∧
      IsPathComponentInclusion j.hom ∧ IsPathComponentInclusion b.hom ∧ IsWeakEquivalence w ∧
      w ≫ b.hom = nerveMap splitIdempotents.ι ≫ f ∧ Nonempty (SSet.Homotopy (w ≫ t) θ) ∧
      AreEquivalentOver ⟨U, j.hom ≫ e ≫ (fullyDualizableCore P.E hθ.source.1).ι⟩ ⟨B, t⟩ := by
  obtain ⟨S, T, P, θ, hT, hθ⟩ := exists_areObjectsOver
  obtain ⟨A, e, h⟩ := exists_isFullyDualizableAction (by decide) hθ.source.1
  obtain ⟨f, U, B, j, b, w, t, H⟩ := exists_areEquivalentOver_components hθ h
  exact ⟨S, T, P, θ, hθ, A, e, f, U, B, j, b, w, t, hT, h, H⟩

end Supplements

end
