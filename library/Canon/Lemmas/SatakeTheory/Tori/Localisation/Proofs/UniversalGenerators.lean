import Canon.Bridge.Proofs.InfinityCat.Equivalence.ColimitGenerated
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.FullyFaithfulExact
import Canon.Lemmas.FoundationalLemmas.FullyFaithful.MapSpaceComparison
import Canon.Lemmas.InfinityCat.FullyFaithfulHo
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.Proofs.GeneratedTransformations
import Canon.Lemmas.SatakeTheory.Tori.Localisation.UniversalCounits

/-!
# Universal counits from generators

Let `F` be left adjoint to `G` and `Q` be a functor to the target of `F`, all between stable
infinity-categories and preserving small colimits.  If the objects of a class that generates the
source of `Q` have universal counits in the homotopy categories, then `Q` followed by `G` is fully
faithful, so that every arrow `F V ⟶ Q M` through which the arrows out of values of `F` factor
uniquely is universal to `Q`.

See more: Lurie, *Higher topos theory*, Proposition 5.2.7.4; Lurie, *Higher algebra*, Section 1.4.

## Main results

* `SatakeTheory.isUniversalArrow_of_isUniversalArrowTo`: universality from the homotopy categories.
* `SatakeTheory.isFullyFaithful_of_bijective_map`: full faithfulness from generators.
* `SatakeTheory.isUniversalArrow_of_generates`: universal counits from generators.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open LanglandsSpectral
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace SatakeTheory

variable {C D : SSet.{u}} [Quasicategory C] [Quasicategory D]

/-- **Universal arrows to exact functors, from the homotopy categories.** -/
theorem isUniversalArrow_of_isUniversalArrowTo (hD : IsStableCategory D) (hC : IsStableCategory C)
    {G : D ⟶ C} (hG : SSet.PreservesSmallColimits.{w} G)
    (hsmall : ∀ n, Small.{w} ((Λ[2, 0] : SSet.{u}).obj n)) {c : C _⦋0⦌} {d : D _⦋0⦌}
    {η : Edge c (G.app _ d)}
    (hη : (mapHomotopyCategory ((truncation 2).map G)).IsUniversalArrowTo
      (M := HomotopyCategory.mk c) (N := HomotopyCategory.mk d)
      (HomotopyCategory.homMk η.toTruncated)) : IsUniversalArrow G η := by
  refine underObjects.isUniversalArrow_of_isStronglyInitial
    (isStronglyInitial_underObjects_of_homMk hD hC G
      (fun z hz => isZeroVertex_app_of_preservesSmallColimits hG hC.exists_zero hz)
      (fun w hw => isPushoutSquare_comp_of_preserves
        ((preservesSmallColimits_iff _).1 hG _ hsmall) hw)
      η (fun x δ => ?_) (fun f hf => ?_) (underObjects.base_ofEdge η) ?_)
  · obtain ⟨m, hm⟩ := (hη (HomotopyCategory.mk x)).2 (HomotopyCategory.homMk δ.toTruncated)
    obtain ⟨f, rfl⟩ := TwoCells.exists_homMk_eq m
    exact ⟨f, hm⟩
  · have h : (HomotopyCategory.homMk f.toTruncated :
        HomotopyCategory.mk (V := (truncation 2).obj D) d ⟶ HomotopyCategory.mk d) = 𝟙 _ :=
      (hη _).1 (hf.trans ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans
        (Category.comp_id _)).symm)
    exact h ▸ inferInstanceAs (IsIso (𝟙 _))
  · rw [SSet.yonedaEquiv_symm_zero, underObjects.homotopy_const_ofEdge, lift_snd_assoc,
      Category.id_comp]

/-- **Full faithfulness from generators**: a functor of stable infinity-categories that preserves
small colimits is fully faithful as soon as it is bijective on the homotopy classes of maps out of
the objects of a generating class. -/
theorem isFullyFaithful_of_bijective_map (hD : IsStableCategory D) (hC : IsStableCategory C)
    {G : D ⟶ C} (hG : SSet.PreservesSmallColimits.{w} G)
    (hsmall : ∀ n, Small.{w} ((Λ[2, 0] : SSet.{u}).obj n)) {S : Set (D _⦋0⦌)}
    (hS : GeneratesUnderColimits (fun K : SSet.{u} => ∀ n, Small.{w} (K.obj n)) S)
    (h : ∀ s ∈ S, ∀ y : D _⦋0⦌, Function.Bijective
      ((mapHomotopyCategory ((truncation 2).map G)).map :
        (HomotopyCategory.mk (V := (truncation 2).obj D) s ⟶ HomotopyCategory.mk y) → _)) :
    InfinityCat.IsFullyFaithful G := isFullyFaithful_iff.2 fun x y =>
  hS (fun x => InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap G x y))
    (fun s hs => isHomotopyEquivalence_mapSpaceMap_of_bijective_map hD hC hG hsmall (h s hs) y)
    (fun K c x hK hc hk => isHomotopyEquivalence_mapSpaceMap_of_isColimitCocone G hc
      ((preservesSmallColimits_iff G).1 hG K hK c x hc) y hk)
    (fun _ hf hx => isHomotopyEquivalence_mapSpaceMap_of_isInvertibleEdge G hf y hx) x

/-- **Universal counits from generators.**  An arrow `F V ⟶ Q M` through which the arrows out of
values of the left adjoint `F` factor uniquely is universal to `Q` as soon as generators have
universal counits in the homotopy categories. -/
theorem isUniversalArrow_of_generates {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}
    (adj : InfinityCat.Adjunction F G) (hG : SSet.PreservesSmallColimits.{w} G.hom)
    (hC : IsStableCategory C.obj) (hD : IsStableCategory D.obj) {A : SSet.{u}} [Quasicategory A]
    (hA : IsStableCategory A) {Q : A ⟶ D.obj} (hQ : SSet.PreservesSmallColimits.{w} Q)
    (hsmall : ∀ n, Small.{w} ((Λ[2, 0] : SSet.{u}).obj n)) {S : Set (A _⦋0⦌)}
    (hS : GeneratesUnderColimits (fun K : SSet.{u} => ∀ n, Small.{w} (K.obj n)) S)
    (h : ∀ M ∈ S, HasUniversalCounit (mapHomotopyCategory ((truncation 2).map F.hom))
      (mapHomotopyCategory ((truncation 2).map Q)) (HomotopyCategory.mk M))
    {V : C.obj _⦋0⦌} {M : A _⦋0⦌} {θ : Edge (F.hom.app _ V) (Q.app _ M)}
    (hθ : ∀ Z, Function.Bijective
      fun φ : Z ⟶ HomotopyCategory.mk (V := (truncation 2).obj C.obj) V =>
        (mapHomotopyCategory ((truncation 2).map F.hom)).map φ ≫
          (HomotopyCategory.homMk θ.toTruncated :
            _ ⟶ (mapHomotopyCategory ((truncation 2).map Q)).obj (HomotopyCategory.mk M))) :
    IsUniversalArrow Q θ := by
  have := C.property
  have := D.property
  let a : mapHomotopyCategory ((truncation 2).map F.hom) ⊣
    mapHomotopyCategory ((truncation 2).map G.hom) := adj.homotopyCategoryAdjunction
  let H := mapHomotopyCategory ((truncation 2).map Q)
  have hmap (M N : A _⦋0⦌) : ((H ⋙ mapHomotopyCategory ((truncation 2).map G.hom)).map :
      (HomotopyCategory.mk (V := (truncation 2).obj A) M ⟶ HomotopyCategory.mk N) → _) =
        (mapHomotopyCategory ((truncation 2).map (Q ≫ G.hom))).map := by
    funext m
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq m
    rfl
  have hff : InfinityCat.IsFullyFaithful (Q ≫ G.hom) := by
    refine isFullyFaithful_of_bijective_map hA hC
      (PresentableObj.preservesSmallColimits_comp hQ hG) hsmall hS fun M hM y => ?_
    exact (congrArg Function.Bijective (hmap M y)).mp ((hasUniversalCounit_iff a).1 (h M hM) _)
  have h' := (FoundationalLemmas.FullyFaithful.isFullyFaithful_iff_infinityCat _).2 hff
  have := full_mapHomotopyCategory_of_isFullyFaithful h'
  have := faithful_mapHomotopyCategory_of_isFullyFaithful h'
  refine isUniversalArrow_of_isUniversalArrowTo hA hD hQ hsmall
    ((isUniversalArrowTo_iff_bijective_map (Q := H) a hθ).2 fun N => ?_)
  obtain ⟨N, rfl⟩ := HomotopyCategory.mk_surjective N
  exact (congrArg Function.Bijective (hmap M N)).mpr
    ⟨(mapHomotopyCategory ((truncation 2).map (Q ≫ G.hom))).map_injective,
      (mapHomotopyCategory ((truncation 2).map (Q ≫ G.hom))).map_surjective⟩

end SatakeTheory
