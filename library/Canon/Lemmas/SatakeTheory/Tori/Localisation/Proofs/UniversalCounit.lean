import Canon.InfinityCat.PresentableTensor.Proofs.UniversalArrow
import Canon.Lemmas.InfinityCat.FullyFaithfulMapSpaces
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousEquivalence
import Canon.Lemmas.SatakeTheory.Tori.Localisation.SectionAdjuncts

/-!
# Fully faithful functors from universal arrows with invertible adjuncts

Let `L` be left adjoint to `R`.  If every value `G M` of a functor `G` to the target of `L` has an
arrow `L V ⟶ G M` that is universal to `G` and whose adjunct `V ⟶ R (G M)` is invertible, then `G`
followed by `R` is fully faithful: the adjunct is a universal arrow to this composite.

## Main results

* `SatakeTheory.isFullyFaithful_of_isUniversalArrow`: invertible universal arrows to all values.
* `SatakeTheory.isFullyFaithful_comp_of_isIso_homEquiv`: universal arrows with invertible adjuncts.
* `SatakeTheory.SectionFamily.isFullyFaithful_comp_map`: the same for families of sections, where the
  adjuncts are invertible if those of all values are.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace SatakeTheory

open SSet.Truncated (HomotopyCategory)

/-- A functor with a universal and invertible arrow to each of its values is fully faithful. -/
theorem isFullyFaithful_of_isUniversalArrow {A C : SSet.{u}} [Quasicategory A] [Quasicategory C]
    {H : A ⟶ C} (h : ∀ M : A _⦋0⦌, ∃ (V : C _⦋0⦌) (a : Edge V (H.app _ M)),
      IsUniversalArrow H a ∧ InfinityCat.IsInvertibleEdge a) : InfinityCat.IsFullyFaithful H := by
  refine isFullyFaithful_iff.2 fun M N => ?_
  obtain ⟨V, a, ha, hi⟩ := h M
  have h₁ : IsUniversalArrow (𝟙 C) (c := V) (d := H.app _ M) a :=
    IsUniversalArrow.of_compStruct (γ := a) (Edge.CompStruct.idComp a) hi (isUniversalArrow_id V)
  have h₂ : IsUniversalArrow H (Edge.id (H.app _ M)) :=
    IsUniversalArrow.of_comp (G := 𝟙 C) h₁ ha (Edge.CompStruct.compId a)
  exact h₂.isHomotopyEquivalence (isComparisonMap_id_mapSpaceMap H M N)

variable {A : SSet.{u}} [Quasicategory A] {C D : SSet.QCat.{u}} {L : C ⟶ D} {R : D ⟶ C}
  (adj : InfinityCat.Adjunction L R) {G : A ⟶ D.obj}

/-- **Universal arrows with invertible adjuncts.**  Let `L` be left adjoint to `R`, and let every
value `G M` have an arrow `L V ⟶ G M` that is universal to `G` and has an invertible adjunct
`V ⟶ R (G M)`.  Then `G` followed by `R` is fully faithful. -/
theorem isFullyFaithful_comp_of_isIso_homEquiv (h : ∀ M : A _⦋0⦌, ∃ (V : C.obj _⦋0⦌)
    (e : Edge (L.hom.app _ V) (G.app _ M)), IsUniversalArrow G e ∧
      IsIso (adj.homotopyCategoryAdjunction.homEquiv (HomotopyCategory.mk V)
        (HomotopyCategory.mk (G.app _ M)) (HomotopyCategory.homMk e.toTruncated))) :
    InfinityCat.IsFullyFaithful (G ≫ R.hom) := by
  have := C.property
  have := D.property
  refine isFullyFaithful_of_isUniversalArrow fun M => ?_
  obtain ⟨V, e, he, hi⟩ := h M
  obtain ⟨η, hη, hu⟩ := adj.isUnitTransformation.2.2 V
  obtain ⟨a, ha⟩ := TwoCells.exists_homMk_eq (E := C.obj) (x := V) (y := (G ≫ R.hom).app _ M)
    (adj.homotopyCategoryAdjunction.homEquiv (HomotopyCategory.mk V)
      (HomotopyCategory.mk (G.app _ M)) (HomotopyCategory.homMk e.toTruncated))
  refine ⟨V, a, hu.comp_of_compStruct he ((TwoCells.nonempty_compStruct_iff _ _ _).2 ?_).some,
    (isInvertibleEdge_iff_isIso_class a).2 (ha ▸ hi)⟩
  obtain rfl : η = TwoCells.componentEdge (f := 𝟙 C) (g := L ≫ R) adj.unit adj.ι₀_unit
      adj.ι₁_unit V := Edge.ext hη
  exact (adj.homotopyCategoryAdjunction.homEquiv_unit _ _ _).symm.trans ha.symm

/-- **Universal arrows of sections with invertible adjuncts of values.**  Let `F` be left adjoint to
`G` over `N(D)`, let `π : D ⥤ O` be fibred, and let every value `H M` of a functor to the sections
over an object of `O` have a universal arrow from a section composed with `F` whose values all have
invertible adjuncts.  Then `H` followed by composition with `G` is fully faithful. -/
theorem SectionFamily.isFullyFaithful_comp_map {O D : Type u} [Category.{0} O] [Category.{0} D]
    {π : D ⥤ O} [π.IsFibered] {M N : SSet.QCat.{u}} {m : M.obj ⟶ nerve D} {n : N.obj ⟶ nerve D}
    {F : M ⟶ N} {G : N ⟶ M} {adj : InfinityCat.Adjunction F G} (hadj : adj.IsOver m n)
    (hm : IsCoCartesianFibration m) (hn : InnerFibration n) {s : (nerve O) _⦋0⦌}
    {H : A ⟶ fibre (proj (nerveMap π) n) s}
    (h : ∀ a : A _⦋0⦌, ∃ (V : (fibre (proj (nerveMap π) m) s : SSet.{u}) _⦋0⦌)
      (e : Edge ((fibreMap (map F.hom hadj.1) (map_proj _ _) s).app _ V) (H.app _ a)),
        IsUniversalArrow H e ∧ ∀ x : (fibre (nerveMap π) s : SSet.{u}) _⦋0⦌,
          ∃ e' : Edge (F.hom.app _ ((fibreValue x).app _ V).1) ((fibreValue x).app _ (H.app _ a)).1,
            e'.edge = (e.map (fibreValue x)).edge.1 ∧
              IsIso (adj.homotopyCategoryAdjunction.homEquiv
                (HomotopyCategory.mk ((fibreValue x).app _ V).1)
                (HomotopyCategory.mk ((fibreValue x).app _ (H.app _ a)).1)
                (HomotopyCategory.homMk e'.toTruncated))) :
    InfinityCat.IsFullyFaithful (H ≫ fibreMap (map G.hom hadj.2.1) (map_proj _ _) s) := by
  have := innerFibration_proj (π := π) hm.1
  have := innerFibration_proj (π := π) hn
  obtain ⟨a, ha, -⟩ := exists_fibreAdjunction (t := nerveMap π) hadj s
  exact isFullyFaithful_comp_of_isIso_homEquiv a fun M =>
    have ⟨V, e, he, hv⟩ := h M
    ⟨V, e, he, isIso_homEquiv_of_fibreValue hadj hm a ha e hv⟩

end SatakeTheory
