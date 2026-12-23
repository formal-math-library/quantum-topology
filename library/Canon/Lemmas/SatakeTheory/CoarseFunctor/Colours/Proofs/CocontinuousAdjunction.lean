import Canon.Lemmas.InfinityCat.FinalOfHomotopyBijective
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.CocontinuousPush
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.SquareClasses
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.CocontinuousAdjoint

/-!
# Pushforwards that preserve coproducts, as functors of infinity-categories

If pullback of sheaves along a map of prestacks has a right adjoint on homotopy categories that
preserves coproducts, then it has a right adjoint of infinity-categories that preserves small
colimits.

See more: Lurie, *Higher algebra*, Proposition 1.4.4.1.

## Main results

* `SatakeTheory.CoarseFunctor.HasCocontinuousPush.exists_rightAdjoint`
* `SatakeTheory.CoarseFunctor.HasCocontinuousPush.exists_adjunction`
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial MonoidalCategory Opposite SSet InfinityCat
  InfinityCat.Operators InfinityFoundations DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.Tori
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Y Z : Prestack k} {f : Y ⟶ Z}

namespace HasCocontinuousPush

/-- The pushforward on homotopy categories of sheaves. -/
theorem exists_rightAdjoint (h : HasCocontinuousPush hm f) :
    ∃ S, Nonempty (sheafPullback f ⊣ S) ∧
      ∀ I : Type u, PreservesColimitsOfShape (Discrete I) S := by
  obtain ⟨S, ⟨adj⟩, hS⟩ := h
  let K := hoToColours hm Y
  let K' := hoToColours hm Z
  have : K.IsEquivalence := isEquivalence_underlyingToColours _
  have : K'.IsEquivalence := isEquivalence_underlyingToColours _
  let i : K' ⋙ pullbackColourMap hm f ⋙ K.inv ≅ sheafPullback f :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (hoToColoursSquare hm f).symm K.inv ≪≫ Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ K.asEquivalence.unitIso.symm ≪≫ Functor.rightUnitor _
  exact ⟨_, ⟨((K'.asEquivalence.toAdjunction.comp (adj.comp
    K.asEquivalence.symm.toAdjunction)).ofNatIsoLeft i)⟩, fun I =>
      inferInstanceAs (PreservesColimitsOfShape (Discrete I) ((K ⋙ S) ⋙ K'.inv))⟩

/-- **Pushforward of sheaves** as a functor of infinity-categories preserves small colimits. -/
theorem exists_adjunction (h : HasCocontinuousPush hm f) :
    ∃ G, Nonempty (InfinityCat.Adjunction (C := ⟨_, (isStableCategory_qcoh Z).quasicategory⟩)
        (D := ⟨_, (isStableCategory_qcoh Y).quasicategory⟩)
        (ObjectProperty.homMk (underlyingPullback f)) G) ∧
      SSet.PreservesSmallColimits.{u} G.hom := by
  obtain ⟨S, ⟨adj⟩, hS⟩ := h.exists_rightAdjoint
  have := (isStableCategory_qcoh Z).quasicategory
  have := (isStableCategory_qcoh Y).quasicategory
  let F : (⟨_, (isStableCategory_qcoh Z).quasicategory⟩ : QCat.{u + 1}) ⟶
    ⟨_, (isStableCategory_qcoh Y).quasicategory⟩ := ObjectProperty.homMk (underlyingPullback f)
  have : (Truncated.mapHomotopyCategory ((truncation 2).map F.hom)).IsLeftAdjoint := ⟨_, ⟨adj⟩⟩
  obtain ⟨G, ⟨a⟩⟩ := exists_adjunction_of_isLeftAdjoint F
    (fun n => hasColimitsOfShape_of_isCocomplete (isCocomplete_qcoh Z) fun _ => inferInstance)
    fun n => (preservesSmallColimits_iff _).1 (preservesSmallColimits_underlyingPullback_field f) _
      fun _ => inferInstance
  refine ⟨G, ⟨a⟩, preservesSmallColimits_of_hoFunctor a (isStableCategory_qcoh Z)
    (isStableCategory_qcoh Y) (isCocomplete_qcoh Z) (isCocomplete_qcoh Y) fun J => ?_⟩
  have := hS J
  let R : qcohHo.obj (op Y) ⥤ qcohHo.obj (op Z) := (hoFunctor.map G.hom).toFunctor
  let a' : sheafPullback f ⊣ R := a.homotopyCategoryAdjunction
  exact (preservesColimitsOfShape_of_natIso (adj.rightAdjointUniq a') :
    PreservesColimitsOfShape (Discrete J) R)

end HasCocontinuousPush

end SatakeTheory.CoarseFunctor
