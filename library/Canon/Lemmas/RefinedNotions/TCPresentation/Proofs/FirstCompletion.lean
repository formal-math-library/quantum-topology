import Canon.Lemmas.AdditionalLemmas.Completion.Witnesses.Existence
import Canon.Lemmas.HigherCat.OneFoldSlice
import Canon.Lemmas.RefinedNotions.TCPresentation.Proofs.UnderlyingCompletion

/-!
# Completions in the first direction

Every functor to (n+1)-uple simplicial spaces whose rows in the first direction are Segal spaces has
a completion in the first direction, which completes each of these rows for itself.

## Main definitions and results

* `RefinedNotions.IsFirstCompletion`: completions in the first direction.
* `RefinedNotions.exists_isFirstCompletion`: they exist.
-/

universe u v w

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace AdditionalLemmas.Completion

namespace RefinedNotions

/-- Segal spaces have functorial completions. -/
theorem exists_functor_isCompletion_ofSimplicial :
    ∃ (L : SimplicialObject SSet.{u} ⥤ SimplicialObject SSet.{u}) (η : 𝟭 _ ⟶ L),
      ∀ Z, IsSegalSpace Z → IsCompletion (ofSimplicial.map (η.app Z)) := by
  obtain ⟨L, η, hη⟩ := exists_functor_isCompletion.{u} 0
  let G : NUpleSimplicialSpace.{u} 1 ⥤ SimplicialObject SSet.{u} :=
    (Functor.whiskeringLeft _ _ _).obj (sliceFunctor 0 (zeroIndex 1)).op
  refine ⟨ofSimplicial ⋙ L ⋙ G,
    { app := fun Z => G.map (η.app (ofSimplicial.obj Z))
      naturality := fun Z Z' f => congrArg G.map (η.naturality (ofSimplicial.map f)) },
    fun Z hZ => ?_⟩
  have h := hη (ofSimplicial.obj Z) ((isNFoldSegal_ofSimplicial_iff Z).2 hZ)
  have e : ofSimplicial.map (G.map (η.app (ofSimplicial.obj Z))) ≫
      (ofSimplicialSliceIso (L.obj (ofSimplicial.obj Z)) (zeroIndex 1)).hom =
        η.app (ofSimplicial.obj Z) := by
    ext K : 2
    let r := (evalSliceIso (zeroIndex 1)).inv.app K.unop
    have h₁ : (ofSimplicial.obj Z).map r.op = 𝟙 _ := Z.map_id _
    have h₂ := (η.app (ofSimplicial.obj Z)).naturality r.op
    exact ((congrArg (_ ≫ ·) (Category.comp_id _)).trans h₂.symm).trans
      ((congrArg (· ≫ _) h₁).trans (Category.id_comp _))
  exact isCompletion_of_comp_iso (ofSimplicialSliceIso (L.obj (ofSimplicial.obj Z)) (zeroIndex 1))
    (e ▸ h)

/-- The map `δ` *completes the first direction*: at every object it is a completion of simplicial
spaces in every row of the first direction. -/
def IsFirstCompletion {C : Type v} [Category.{w} C] {n : ℕ}
    {Z D : C ⥤ NUpleSimplicialSpace.{u} (n + 1)} (δ : Z ⟶ D) : Prop :=
  ∀ a κ, IsCompletion
    (ofSimplicial.map (Functor.whiskerRight (curryMap (δ.app a)) ((evaluation _ _).obj κ)))

/-- **Completions in the first direction exist.** -/
theorem exists_isFirstCompletion {C : Type v} [Category.{w} C] {n : ℕ}
    {Z : C ⥤ NUpleSimplicialSpace.{u} (n + 1)} (hZ : ∀ a, IsNUpleSegal (Z.obj a)) :
    ∃ (D : C ⥤ NUpleSimplicialSpace.{u} (n + 1)) (δ : Z ⟶ D), IsFirstCompletion δ := by
  obtain ⟨L, η, hη⟩ := exists_functor_isCompletion_ofSimplicial.{u}
  obtain ⟨F, φ, hφ⟩ := exists_functor_curry (n := n) (rowsUnit η)
  refine ⟨Z ⋙ F, Functor.whiskerLeft Z φ, fun a κ => ?_⟩
  obtain ⟨e, he⟩ := hφ (Z.obj a)
  refine isCompletion_of_comp_iso
    (ofSimplicial.mapIso (Functor.isoWhiskerRight e ((evaluation _ _).obj κ))) ?_
  have h := hη _ ((hZ a).isSegalSpace_curry_comp_evaluation κ.unop)
  refine (congrArg IsCompletion ?_).mp h
  rw [Functor.mapIso_hom, ← Functor.map_comp]
  exact congrArg ofSimplicial.map ((Functor.whiskerRight_comp _ _ _).symm.trans
    (congrArg (fun t => Functor.whiskerRight t ((evaluation _ _).obj κ)) he)).symm

end RefinedNotions
