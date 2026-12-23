import Canon.Lemmas.FurtherTheory.DerivedInfinityCategory.Suspensions
import Canon.Lemmas.InfinityCat.DerivedCategory.HomotopyCategory
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.LocalizationBridgeConverse
import Canon.Lemmas.InfinityCat.LocalizationDescent
import Canon.Lemmas.InfinityCat.RelativeLocalization.Comparison
import Canon.Models.FurtherTheory.DerivedInfinityCategory.ChainLocalization

/-!
# Localisations of complexes at quasi-isomorphisms

The derived infinity-category of a Grothendieck abelian category is a localisation of the nerve of
complexes at quasi-isomorphisms, by a map that keeps the classes in the derived category.  So in
every stable localisation, complexes that differ by a shift in the derived category go to objects
that differ by the same number of suspensions, and the homotopy category of the localisation is the
derived category.

See more: Lurie, *Higher algebra*, Section 1.3.5.

## Main results

* `FurtherTheory.DerivedInfinityCategory.exists_isLocalizationAt_derived_iso`
* `FurtherTheory.DerivedInfinityCategory.isShift_app_of_derived_iso`
* `FurtherTheory.DerivedInfinityCategory.exists_derived_equivalence_of_isLocalizationAt`
-/

universe w' w v u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet
  MonoidalCategory CartesianMonoidalCategory EnrichedDGCategory InfinityCat InfinityCat.DerivedHo
  CobordismGeneral.Localisation
open SSet.Truncated (mapHomotopyCategory)

noncomputable section

namespace FurtherTheory.DerivedInfinityCategory

/-- Naturally equivalent maps into a quasicategory have isomorphic values. -/
theorem nonempty_iso_app_of_natEquiv {X D : SSet.{u}} [Quasicategory X] [Quasicategory D]
    {f g : X ⟶ D} (h : NatEquiv f g) (v : X _⦋0⦌) :
    Nonempty (hoObj (f.app _ v) ≅ hoObj (g.app _ v)) := by
  obtain ⟨e⟩ := (areNaturallyEquivalent_of_natEquiv h).nonempty_iso_hoFunctor
  exact ⟨e.app (hoObj v)⟩

/-- **The derived infinity-category is a localisation of complexes** at quasi-isomorphisms by a map
that keeps the classes in the derived category. -/
theorem exists_isLocalizationAt_derived_iso (A : Type u) [Category.{v} A] [Abelian A]
    [HasDerivedCategory.{w'} A] [IsGrothendieckAbelian.{w} A] :
    ∃ q : nerve (CochainComplex A ℤ) ⟶ derivedInfinityCategory A,
      IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))) q ∧
        ∀ K : CochainComplex A ℤ,
          Nonempty (DerivedCategory.Q.obj (complexOf (q.app (op ⦋0⦌) (ComposableArrows.mk₀ K))) ≅
            DerivedCategory.Q.obj K) := by
  have := quasicategory_derivedInfinityCategory A
  obtain ⟨q, hq, hι⟩ :=
    exists_isLocalization_chainComplex.{w} A (isLocalizationAt_derivedOfFibrant A)
  have hq' := isLocalizationAt_mem_of_isLocalization hq
  let E := ChainComplex.cochainComplexEquivalence A
  refine ⟨nerveMap E.inverse ≫ q, isLocalizationAt_nerveMap_comp_of_deformation hq' E.inverse
    E.functor (fun X Y f (hf : QuasiIso f) => ?_)
    (fun X Y f hf => (quasiIso_cochainComplexEquivalence_functor_map_iff f).2 hf)
    E.counitIso.inv (fun a => ?_) E.unitIso.hom (fun b => ?_), fun K => ?_⟩
  · exact (quasiIso_cochainComplexEquivalence_functor_map_iff _).1
      ((quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (E.counitIso.app X) (E.counitIso.app Y)
        (E.counitIso.hom.naturality f).symm)).2 hf)
  · exact MorphismProperty.of_isIso (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) _
  · exact MorphismProperty.of_isIso (HomologicalComplex.quasiIso A (ComplexShape.down ℤ)) _
  let M := E.inverse.obj K
  obtain ⟨R, η, hη⟩ := exists_functorial_fibrant_replacement.{w} A
  let e : Edge (q.app (op ⦋0⦌) (ComposableArrows.mk₀ M))
      (q.app (op ⦋0⦌) (ComposableArrows.mk₀ ((R.obj M).obj : ChainComplex A ℤ))) :=
    (nerve.edgeMk (η.app M)).map q
  have : IsIso (Truncated.HomotopyCategory.homMk e.toTruncated) :=
    (isInvertibleEdge_iff_isIso_homMk e).1 (hq'.1 _ (hη M).2)
  obtain ⟨a⟩ := nonempty_iso_app_of_natEquiv hι (ComposableArrows.mk₀ (R.obj M))
  let v : (derivedInfinityCategory A) _⦋0⦌ :=
    (derivedOfFibrant A).app (op ⦋0⦌) (ComposableArrows.mk₀ (R.obj M))
  have hqR : (nerveMap (IsFibrantComplex A).ι ≫ q).app (op ⦋0⦌) (ComposableArrows.mk₀ (R.obj M)) =
      q.app (op ⦋0⦌) (ComposableArrows.mk₀ ((R.obj M).obj : ChainComplex A ℤ)) :=
    congrArg (q.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  have hK : (nerveMap E.inverse ≫ q).app (op ⦋0⦌) (ComposableArrows.mk₀ K) =
      q.app (op ⦋0⦌) (ComposableArrows.mk₀ M) :=
    congrArg (q.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  let b : hoObj (q.app (op ⦋0⦌) (ComposableArrows.mk₀ M)) ≅ hoObj v :=
    @asIso _ _ _ _ _ this ≪≫ eqToIso (congrArg hoObj hqR).symm ≪≫ a.symm
  have : QuasiIso (E.functor.map (η.app M)) :=
    (quasiIso_cochainComplexEquivalence_functor_map_iff _).2 (hη M).2
  rw [hK]
  exact ⟨(toDerivedObjIso _).symm ≪≫ (toDerived A).mapIso b ≪≫ toDerivedObjIso v ≪≫
    (asIso (DerivedCategory.Q.map (E.functor.map (η.app M)))).symm ≪≫
    DerivedCategory.Q.mapIso (E.counitIso.app K)⟩

/-- **Complexes that differ by a shift in the derived category go to objects that differ by the
same number of suspensions.** -/
theorem isShift_app_of_derived_iso {A : Type u} [Category.{v} A] [Abelian A]
    [HasDerivedCategory.{w'} A] [IsGrothendieckAbelian.{w} A] {C : SSet.{max u v}}
    (hC : IsStableCategory C) {L : nerve (CochainComplex A ℤ) ⟶ C}
    (hL : IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))) L)
    {K K' : CochainComplex A ℤ} {n : ℤ}
    (e : DerivedCategory.Q.obj K' ≅ (DerivedCategory.Q.obj K)⟦n⟧) :
    IsShift C n (L.app (op ⦋0⦌) (ComposableArrows.mk₀ K))
      (L.app (op ⦋0⦌) (ComposableArrows.mk₀ K')) := by
  have := hC.quasicategory
  have := quasicategory_derivedInfinityCategory A
  obtain ⟨q, hq, hQ⟩ := exists_isLocalizationAt_derived_iso.{w', w} A
  obtain ⟨T, hT, h⟩ := exists_isEquivalence_of_isLocalizationAt hq hL
  obtain ⟨a⟩ := hQ K
  obtain ⟨a'⟩ := hQ K'
  have hs := isShift_of_derived_iso (a' ≪≫ e ≪≫ (shiftFunctor _ n).mapIso a.symm)
  have hsT := hs.map (F := T) fun x y hxy =>
    isSuspension_map (fun d v hc =>
      (preservesSmallColimits_iff _).1 hT.preservesSmallColimits.{max u v}
        (Λ[2, 0] : SSet.{max u v}) (fun n => inferInstance) d v hc)
      (fun v hv => hT.isZeroVertex_app hv) hxy
  exact hsT.of_iso hC (nonempty_iso_app_of_natEquiv h _).some
    (nonempty_iso_app_of_natEquiv h _).some

/-- **The homotopy category of the localisation is the derived category**, additively. -/
theorem exists_derived_equivalence_of_isLocalizationAt {A : Type (u + 1)} [Category.{u} A]
    [Abelian A] [HasDerivedCategory.{w'} A] {C : SSet.{u + 1}} [Quasicategory C]
    {L : nerve (CochainComplex A ℤ) ⟶ C}
    (hL : IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))) L)
    [Preadditive (hoFunctor.obj C)] :
    ∃ E : DerivedCategory A ≌ hoFunctor.obj C,
      Nonempty (DerivedCategory.Q ⋙ E.functor ≅
        nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map L)) ∧
      E.functor.Additive := by
  let G : CochainComplex A ℤ ⥤ hoFunctor.obj C :=
    nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map L)
  let W := HomologicalComplex.quasiIso A (ComplexShape.up ℤ)
  have : G.IsLocalization W := isLocalization_nerveToHo_comp hL
  let E := Localization.uniq DerivedCategory.Q G W
  refine ⟨E, ⟨Localization.compUniqFunctor _ _ W⟩, ?_⟩
  have := preservesBinaryBiproducts_of_preservesBinaryProducts E.functor
  exact Functor.additive_of_preservesBinaryBiproducts _

end FurtherTheory.DerivedInfinityCategory

end
