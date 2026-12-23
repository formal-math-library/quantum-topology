import Canon.InfinityCat.EssentialImage
import Canon.Lemmas.InfinityCat.Monadicity.ComparisonCriterion
import Canon.Lemmas.InfinityCat.SplitFamilies
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.AtomicObjects

/-!
# Equivalences of free cocompletions

An equivalence between the free cocompletions of two small infinity-categories sends the objects of
the first one to atomic objects.  If all idempotents split in the second one, these are its objects,
and the equivalence comes from a functor between the two small infinity-categories.

## Main result

* `Supplements.IsFreeCocompletion.exists_lift`
-/

universe w u

open CategoryTheory SSet Simplicial Opposite InfinityCat

namespace Supplements

/-- Equivalences keep atomic objects. -/
theorem isAtomic_app_of_isEquivalence {X Y : SSet.{u}} {g : X ⟶ Y}
    (hg : InfinityCat.IsEquivalence g) {x : X _⦋0⦌} (hx : IsAtomic.{w} x) :
    IsAtomic.{w} (g.app _ x) := by
  obtain ⟨hX, hY, k, h₁, h₂⟩ := hg
  obtain ⟨i⟩ := vertexIso_app_of_areNaturallyEquivalent h₁.symm x
  exact isAtomic_of_iso_app (F := k) ⟨hY, hX, g, h₂.symm, h₁.symm⟩ i hx

/-- **Equivalences of free cocompletions.**  If all idempotents of `D` split, every equivalence from
the free cocompletion of `C` to that of `D` comes from a functor from `C` to `D`. -/
theorem IsFreeCocompletion.exists_lift {C D : CatObj.{w}} (hD : SplitsIdempotents D)
    {X Y : SSet.{w + 1}} [Quasicategory X] [Quasicategory Y]
    {j : SSet.uliftFunctor.{w + 1}.obj C.carrier ⟶ X} (hj : IsFreeCocompletion.{w} j)
    (hX : HasSmallColimits.{w} X) {k : SSet.uliftFunctor.{w + 1}.obj D.carrier ⟶ Y}
    (hk : IsFreeCocompletion.{w} k) (hY : HasSmallColimits.{w} Y) {g : X ⟶ Y}
    (hg : InfinityCat.IsEquivalence g) :
    ∃ h : SSet.uliftFunctor.{w + 1}.obj C.carrier ⟶ SSet.uliftFunctor.{w + 1}.obj D.carrier,
      AreNaturallyEquivalent (h ≫ k) (j ≫ g) := by
  have hq (E : CatObj.{w}) : Quasicategory (SSet.uliftFunctor.{w + 1}.obj E.carrier) :=
    (SSet.Ulift.quasicategory_iff _).2 inferInstance
  have hs (E : CatObj.{w}) (n) : Small.{w} ((SSet.uliftFunctor.{w + 1}.obj E.carrier).obj n) :=
    (SSet.Ulift.small_obj_iff _ n).2 inferInstance
  have := hq C
  have := hq D
  have := hs C
  have := hs D
  obtain ⟨k', hk', -, -, l, -, hl⟩ : ∃ k' : _ ⟶ (essentialImage k : SSet.{w + 1}),
      k' ≫ (essentialImage k).ι = k ∧ InfinityCat.IsEquivalence k' :=
    exists_isEquivalence_lift (hk.isFullyFaithful hY)
  obtain ⟨f, hf⟩ : ∃ f : _ ⟶ (essentialImage k : SSet.{w + 1}),
      f ≫ (essentialImage k).ι = j ≫ g :=
    ⟨Subcomplex.lift (j ≫ g) (range_le_fullSubcomplex _ fun c => by
      obtain ⟨d, ⟨i⟩⟩ := hk.exists_iso_of_isAtomic hD hY
        (isAtomic_app_of_isEquivalence hg (hj.isAtomic hX c))
      exact ⟨d, exists_isInvertibleEdge_of_iso i.symm⟩), Subcomplex.lift_ι _ _⟩
  have h := (hl.comp_left f).comp_right (essentialImage k).ι
  simp only [Category.assoc, Category.comp_id, hk', hf] at h
  exact ⟨f ≫ l, by rwa [Category.assoc]⟩

end Supplements
