import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.LevelwiseEquivalence
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.SegalEquivalentObj
import Canon.Lemmas.HigherCat.HomSpaceSegal
import Canon.Lemmas.HigherCat.ObjectwiseExtension
import Canon.Lemmas.HigherCat.PathArrow
import Canon.Lemmas.SSet.UliftWeakEquivalence
import Canon.TensorCat.TC.Presentation.MoritaTC

/-!
# What is equivalent to the 3-category of finite tensor categories

A functor from Segal's category `Γ` to 3-uple simplicial spaces is the symmetric monoidal 3-category
`TC` of finite tensor categories as soon as `TC` has a map to it, or it has a map to `TC`, that is a
weak homotopy equivalence at every level.

## Main results

* `ComparisonTheorems.TCPresentation.isCompletion_comp`: completions, followed by levelwise weak homotopy
  equivalences.
* `ComparisonTheorems.TCPresentation.IsTC.target`
* `ComparisonTheorems.TCPresentation.IsTC.source`
-/

universe u w

open CategoryTheory HigherCat

namespace ComparisonTheorems.TCPresentation

open FurtherTheory.FusionLoops.HigherCat

/-- Dwyer–Kan equivalences into n-fold Segal spaces compose. -/
theorem isDwyerKanEquivalence_comp : ∀ {n : ℕ} {X Y Z : NUpleSimplicialSpace.{u} n} {f : X ⟶ Y}
    {g : Y ⟶ Z}, HigherCat.IsDwyerKanEquivalence f → HigherCat.IsDwyerKanEquivalence g →
      IsNFoldSegal Z → HigherCat.IsDwyerKanEquivalence (f ≫ g)
  | 0, _, _, _, _, _, hf, hg, _ => HigherCat.IsWeakEquivalence.comp hf hg
  | n + 1, X, Y, Z, f, g, hf, hg, hZ => by
    refine ⟨fun z => ?_, fun x x' => ?_⟩
    · obtain ⟨y, hy⟩ := hg.1 z
      obtain ⟨x, hx⟩ := hf.1 y
      exact ⟨x, IsEquivalentObj.trans_of_isNFoldSegal hZ (IsEquivalentObj.map g hx) hy⟩
    · rw [NUpleSimplicialSpace.homSpaceMap_comp]
      exact isDwyerKanEquivalence_comp (hf.2 x x') (hg.2 _ _) (hZ.homSpace _ _)

/-- A completion, followed by a map to a diagram of Kan complexes that is a weak homotopy
equivalence at every level, is a completion. -/
theorem isCompletion_comp {n : ℕ} {X Y Z : NUpleSimplicialSpace.{u} n} {i : X ⟶ Y}
    (hi : IsCompletion i) {g : Y ⟶ Z} (kZ : ∀ K, SSet.KanComplex (Z.obj K))
    (hg : ∀ K, IsWeakEquivalence (g.app K)) : IsCompletion (i ≫ g) := by
  have kY K : SSet.KanComplex (Y.obj K) := hi.2.1.2.1 K.unop
  have hZ := (isCompleteNFoldSegal_iff_of_levelwise g kY kZ hg).1 hi.2.1
  exact ⟨hi.1, hZ, isDwyerKanEquivalence_comp hi.2.2
    (isDwyerKanEquivalence_of_forall_isWeakEquivalence g kY kZ hg) hZ.1⟩

/-- **What receives a levelwise weak homotopy equivalence from the symmetric monoidal 3-category of
finite tensor categories is that 3-category**, if its spaces are Kan complexes. -/
theorem IsTC.target {k : Type w} [Field k] {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
    (h : IsTC k A) (φ : A ⟶ A') (hφ : ∀ m K, IsWeakEquivalence ((φ.app m).app K))
    (hA' : ∀ m K, SSet.KanComplex ((A'.obj m).obj K)) : IsTC k A' := by
  obtain ⟨-, Y, B, C, ι, i, j, f, a, hi, hj, hf, ha⟩ := h
  obtain ⟨C', B', r, t, f', a', hrt, hC, hB, hr, ht, ha', -⟩ := exists_extension_of_levelwise a
    (Functor.whiskerRight φ ((Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w + 2, w})) f ha
    fun m K => (SSet.Ulift.isWeakEquivalence_iff_higherCat _).1
      ((SSet.Ulift.isWeakEquivalence_map_iff.{w + 2} _).2
        ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).2 (hφ m K)))
  refine ⟨hA', Y, B', C', ι, i ≫ t, j ≫ r, f', a',
    ⟨hi.1, fun m => isCompletion_comp (hi.2 m) (hB m) (ht m)⟩,
    fun m => isCompletion_comp (hj m) (hC m) (hr m), ?_, ha'⟩
  rw [Category.assoc, hrt, reassoc_of% hf]

/-- **What has a levelwise weak homotopy equivalence to the symmetric monoidal 3-category of finite
tensor categories is that 3-category**, if its spaces are Kan complexes. -/
theorem IsTC.source {k : Type w} [Field k] {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
    (h : IsTC k A') (φ : A ⟶ A') (hφ : ∀ m K, IsWeakEquivalence ((φ.app m).app K))
    (hA : ∀ m K, SSet.KanComplex ((A.obj m).obj K)) : IsTC k A := by
  obtain ⟨-, Y, B, C, ι, i, j, f, a, hi, hj, hf, ha⟩ := h
  exact ⟨hA, Y, B, C, ι, i, j, f, Functor.whiskerRight φ _ ≫ a, hi, hj, hf, fun m K =>
    ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).1
      ((SSet.Ulift.isWeakEquivalence_map_iff.{w + 2} _).2
        ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).2 (hφ m K)))).comp (ha m K)⟩

end ComparisonTheorems.TCPresentation
