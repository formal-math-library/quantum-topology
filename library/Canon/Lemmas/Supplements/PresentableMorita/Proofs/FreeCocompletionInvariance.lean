import Canon.Bridge.Proofs.InfinityCat.IndCompletion.DetectingCriterion
import Canon.Lemmas.FurtherTheory.Yoneda.Proofs.CocontinuousTransfer
import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.Stable.RightExactPrecomposition
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Lemmas.Supplements.PresentableMorita.FreeCocompletion

/-!
# Free cocompletions up to equivalence

A free cocompletion stays one when both infinity-categories are replaced by equivalent ones and the
functor by a naturally equivalent one.  A fully faithful one may be replaced by the inclusion of any
objects that are, up to equivalence, its values.

## Main results

* `Supplements.IsFreeCocompletion.of_areNaturallyEquivalent`
* `Supplements.IsFreeCocompletion.fullSubcomplex_ι`
-/

universe w u

open CategoryTheory Simplicial InfinityCat SSet

namespace Supplements.IsFreeCocompletion

variable {C C' X X' : SSet.{u}} {j : C ⟶ X}

/-- A functor naturally equivalent to a free cocompletion is one. -/
theorem congr (h : IsFreeCocompletion.{w} j) {j' : C ⟶ X} (e : AreNaturallyEquivalent j j') :
    IsFreeCocompletion.{w} j' :=
  fun Y _ hY => (h Y hY).of_areNaturallyEquivalent (e.pre.comp_left _)

/-- The infinity-category may be replaced by an equivalent one. -/
theorem comp_left_iff {e : C' ⟶ C} (he : InfinityCat.IsEquivalence e) :
    IsFreeCocompletion.{w} (e ≫ j) ↔ IsFreeCocompletion.{w} j := by
  refine forall_congr' fun Y => forall_congr' fun _ => forall_congr' fun hY => ?_
  rw [MonoidalClosed.pre_map, NatTrans.comp_app, ← Category.assoc]
  exact ⟨(CatTransfer.isEquivalence_pre he Y).of_comp_right,
    fun h => h.comp (CatTransfer.isEquivalence_pre he Y)⟩

/-- The free cocompletion may be replaced by an equivalent infinity-category. -/
theorem comp_right (h : IsFreeCocompletion.{w} j) {e : X ⟶ X'} (he : InfinityCat.IsEquivalence e) :
    IsFreeCocompletion.{w} (j ≫ e) := by
  intro Y _ hY
  obtain ⟨R, hR, hRe⟩ := FurtherTheory.exists_isEquivalence_pre_cocontinuousFunctors hY he
  rw [MonoidalClosed.pre_map, NatTrans.comp_app, ← Category.assoc, ← hR, Category.assoc]
  exact hRe.comp (h Y hY)

/-- **Free cocompletions are invariant under equivalence.** -/
theorem of_areNaturallyEquivalent (h : IsFreeCocompletion.{w} j) {e : C' ⟶ C}
    (he : InfinityCat.IsEquivalence e) {e' : X ⟶ X'} (he' : InfinityCat.IsEquivalence e')
    {j' : C' ⟶ X'} (hj' : AreNaturallyEquivalent (e ≫ j ≫ e') j') : IsFreeCocompletion.{w} j' :=
  ((comp_left_iff he).2 (h.comp_right he')).congr hj'

/-- **The objects of a free cocompletion.** If the functor is fully faithful, then the inclusion of
any set of objects that are, up to equivalence, its values is a free cocompletion. -/
theorem fullSubcomplex_ι [Quasicategory C] [Quasicategory X] (h : IsFreeCocompletion.{w} j)
    (hj : InfinityCat.IsFullyFaithful j) {O : Set (X _⦋0⦌)}
    (hO : ∀ x ∈ O, ∃ c : C _⦋0⦌, Nonempty (hoObj (j.app _ c) ≅ hoObj x))
    (hC : ∀ c : C _⦋0⦌, ∃ x ∈ O, Nonempty (hoObj (j.app _ c) ≅ hoObj x)) :
    IsFreeCocompletion.{w} (InfinityCat.fullSubcomplex X O).ι := by
  have := InfinityCat.quasicategory_fullSubcomplex O
  have key {B : SSet.{u}} (f : B ⟶ X) (x : X _⦋0⦌) :
      (∃ (b : B _⦋0⦌) (e : Edge (f.app _ b) x), InfinityCat.IsInvertibleEdge e) ↔
        ∃ b : B _⦋0⦌, Nonempty (hoObj (f.app _ b) ≅ hoObj x) := by
    refine exists_congr fun b => ⟨fun ⟨e, he⟩ => ?_, fun ⟨m⟩ => ?_⟩
    · exact ⟨@asIso _ _ _ _ _ ((isInvertibleEdge_iff_isIso_class e).1 he)⟩
    · obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (E := X) m.hom
      exact ⟨e, (isInvertibleEdge_iff_isIso_class e).2 (he ▸ m.isIso_hom)⟩
  obtain ⟨g, hg, hge⟩ := exists_isEquivalence_lift hj
  have hQ : {x | ∃ (c : C _⦋0⦌) (e : Edge (j.app _ c) x), InfinityCat.IsInvertibleEdge e} =
      {x | ∃ (b : (InfinityCat.fullSubcomplex X O : SSet.{u}) _⦋0⦌)
        (e : Edge ((InfinityCat.fullSubcomplex X O).ι.app _ b) x),
        InfinityCat.IsInvertibleEdge e} := by
    ext x
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, key, key]
    constructor
    · rintro ⟨c, ⟨m⟩⟩
      obtain ⟨y, hy, ⟨m'⟩⟩ := hC c
      exact ⟨⟨y, (vertex_mem_fullSubcomplex_iff _).2 hy⟩, ⟨m'.symm ≪≫ m⟩⟩
    · rintro ⟨b, ⟨m⟩⟩
      obtain ⟨c, ⟨m'⟩⟩ := hO b.1 ((vertex_mem_fullSubcomplex_iff _).1 b.2)
      exact ⟨c, ⟨m' ≪≫ m⟩⟩
  rw [← hg, comp_left_iff hge, hQ] at h
  obtain ⟨g', hg', hge'⟩ := exists_isEquivalence_lift (isFullyFaithful_fullSubcomplex_ι O)
  rwa [← hg', comp_left_iff hge']

end Supplements.IsFreeCocompletion
