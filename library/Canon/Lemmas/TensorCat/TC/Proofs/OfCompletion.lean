import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Rows.Morita
import Canon.Lemmas.HigherCat.Proofs.RowCompletion
import Canon.Lemmas.TensorCat.TC.IsTCTarget

/-!
# Completions of the part on the finite tensor categories

The 3-category of finite tensor categories is the completion of a part of the Morita category of
finitely cocomplete linear categories, with a functor to the completion of the latter.  Every
completion of this part has such a functor, up to weak equivalence.

## Main result

* `ComparisonTheorems.TCPresentation.isTC_of_isCompletion`
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat TensorCat

namespace ComparisonTheorems.TCPresentation

/-- **What is equivalent to a completion of the part on the finite tensor categories is the
3-category of finite tensor categories**, if its spaces are Kan complexes. -/
theorem isTC_of_isCompletion {k : Type w} [Field k]
    {Y C : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3} {ι : Y ⟶ rowsAmbient (rows (RexOp.{w} k)) 1}
    {j : tensorPart ι ⋙ underlyingSegal (1 + 1 + 1) ⟶ C}
    {a : A ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w + 2, w} ⟶ C}
    (hι : IsAlgRowsEmbedding (rexProj k) ι) (hj : ∀ m, IsCompletion (j.app m))
    (kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K))
    (ha : ∀ m K, IsWeakEquivalence ((a.app m).app K)) : IsTC k A := by
  obtain ⟨L, η, hη⟩ := exists_functor_forall_isCompletion.{w + 2} (1 + 1)
  let g := Functor.whiskerRight (tensorPart.inclusion ι) (underlyingSegal (1 + 1 + 1))
  have hY m : IsNFoldSegal ((Y ⋙ underlyingSegal (1 + 1 + 1)).obj m) :=
    isNFoldSegal_underlyingSegal _ _
      (fun K => (isNUpleSegal_of_isAlgRowsEmbedding hι m).kanComplex_obj 0 K.unop)
      (isNUpleSegal_of_isAlgRowsEmbedding hι m)
  have hC m := hη _ (hj m).2.1.1
  let e := Functor.whiskerLeft (tensorPart ι ⋙ underlyingSegal (1 + 1 + 1)) η
  let e' := Functor.whiskerLeft (Y ⋙ underlyingSegal (1 + 1 + 1)) η
  obtain ⟨C', B', r, t, f', a', hrt, kC, kB, hr, ht, ha', -⟩ := exists_extension_of_levelwise
    (𝟙 _) (Functor.whiskerRight j L) (Functor.whiskerRight g L)
    (fun _ _ => isWeakEquivalence_id _) fun m K =>
      (hj m).isWeakEquivalence_app_map_completion η (hη _ (hj m).1) (hC m) K
  refine ⟨kA, Y, B', C', ι, e' ≫ t, e ≫ r, f', a ≫ Functor.whiskerLeft C η ≫ a',
    ⟨hι, fun m => isCompletion_comp (hη _ (hY m)) (kB m) (ht m)⟩,
    fun m => isCompletion_comp (hη _ (hj m).1) (kC m) (hr m), ?_, fun m K =>
      (ha m K).comp (((hC m).2.2.isWeakEquivalence_app_of_isCompleteNFoldSegal (hj m).2.1
        (hC m).2.1 K).comp (ha' m K))⟩
  have hg : g ≫ e' = e ≫ Functor.whiskerRight g L :=
    NatTrans.ext (funext fun m => η.naturality (g.app m))
  rw [Category.assoc, hrt, ← Category.assoc, ← hg, Category.assoc]

end ComparisonTheorems.TCPresentation
