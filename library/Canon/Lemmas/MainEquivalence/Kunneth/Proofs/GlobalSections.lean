import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.DualisingInputs
import Canon.Lemmas.MainEquivalence.Kunneth.ExteriorSections
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.CompactProducts
import Canon.Lemmas.SatakeTheory.Existence.Invariants.Proofs.ExteriorInvariants

/-!
# Global sections of exterior products of sheaves

The global sections of an exterior product of sheaves on perfect Artin stacks are the tensor product
of the global sections, naturally in both sheaves.  If the structure sheaf maps to the first sheaf
in degree zero only, then the sections of the exterior product are sums of exterior products of
sections.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*,
Proposition 3.10.

## Main results

* `MainEquivalence.nonempty_globalSections_iso`: the Künneth formula.
* `MainEquivalence.exists_bijective_sectionSum`: maps from a compact sheaf on one factor.
* `MainEquivalence.closure_range_exterior`: sums of exterior products of sections.
-/

universe u

open CategoryTheory Function MonoidalCategory SSet InfinityCat InfinityCat.Operators DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral.RankOne SatakeTheory SatakeTheory.CoarseFunctor
  CategoryTheory.Triangulated.CompactThick
open InfinityCat.SymmetricMonoidalInfinityCategory

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {W T : Prestack k}

/-- **The square of a product with a perfect stack** satisfies base change and the projection
formula. -/
theorem exists_productSquare_snd (hW : IsPerfectArtinStack W)
    {ΓW : ColoursQCoh hm W ⥤ ColoursQCoh hm (point k)}
    (adjW : pullbackColourMap hm (toPoint W) ⊣ ΓW)
    {R : ColoursQCoh hm (prod W T) ⥤ ColoursQCoh hm T}
    (adj : pullbackColourMap hm (prod.snd W T) ⊣ R) :
    ∃ e : pullbackColourMap hm (toPoint T) ⋙ pullbackColourMap hm (prod.snd W T) ≅
        pullbackColourMap hm (toPoint W) ⋙ pullbackColourMap hm (prod.fst W T),
      (∀ F, IsIso (adjW.exchangeMap adj e.hom F)) ∧ ∀ N F, IsIso (adj.projectionMap N F) := by
  have hq₁ : IsCoCartesianFibration (moduleOneProj k) :=
    hm.1.of_isPullback isPullback_moduleOneProj
  obtain ⟨S₀, a₀, -⟩ := exists_pushforward_toPoint hm W hW.2.1 hW.2.2
  obtain ⟨S, a, hS⟩ := Tori.exists_projectionFormula_prodSnd (hq := hm) hW T
  have hw : prod.fst W T ≫ toPoint W = prod.snd W T ≫ toPoint T := toPoint_ext _ _
  have hw' : pullback (toPoint T) ≫ pullback (prod.snd W T) =
      pullback (toPoint W) ≫ pullback (prod.fst W T) := by
    rw [← pullback_comp, ← pullback_comp, hw]
  have hQ : underlyingPullback (toPoint W) ≫ underlyingPullback (prod.fst W T) =
      underlyingPullback (toPoint T) ≫ underlyingPullback (prod.snd W T) := by
    rw [← underlyingPullback_comp, ← underlyingPullback_comp, hw]
  obtain ⟨e, _, he⟩ := exists_strictColourSquare (Y := qcohMonoidal hm (point k))
    (X₁ := qcohMonoidal hm W) (X₂ := qcohMonoidal hm T) (X := qcohMonoidal hm (prod W T))
    (isSymMonFunctor_pullback hm (toPoint W)) (isSymMonFunctor_pullback hm (toPoint T))
    (isSymMonFunctor_pullback hm (prod.fst W T)) (isSymMonFunctor_pullback hm (prod.snd W T)) hw'
  exact ⟨e, isIso_exchangeMap_of_isExchangeEquivalence (Y := qcohMonoidal hm (point k))
    (X₁ := qcohMonoidal hm W) (X₂ := qcohMonoidal hm T) (X := qcohMonoidal hm (prod W T))
    (isSymMonFunctor_pullback hm (toPoint W)) (isSymMonFunctor_pullback hm (toPoint T))
    (isSymMonFunctor_pullback hm (prod.fst W T)) (isSymMonFunctor_pullback hm (prod.snd W T)) hw'
    (Adjunction.isExchangeEquivalence_of_isStronglyFinal a₀ a
      (ObjectProperty.homMk (underlyingPullback (toPoint T)))
      (ObjectProperty.homMk (underlyingPullback (prod.fst W T))) hQ fun d =>
        isStronglyFinal_mapSquare_of_leftFibration hm.1 hq₁ (toPoint W) W.property
          (hasPointwisePushforward_toPoint hm W hW.2.1 hW.2.2) a₀ (toPoint T)
          (isPullback_dgPointsMap_of_points (t := prod.fst W T) (b := toPoint W) (s := toPoint T)
            (LanglandsTheory.isPullback_points_prodFst W T) hw) hQ d)
    adjW adj e he, fun N F => isIso_projectionMap (C := qcohMonoidal hm T)
      (D := qcohMonoidal hm (prod W T)) (isSymMonFunctor_pullback hm (prod.snd W T)) a hS adj N F⟩

/-- Global sections satisfy the projection formula. -/
theorem isIso_projectionMapRight_toPoint (hT : IsPerfectArtinStack T)
    {ΓT : ColoursQCoh hm T ⥤ ColoursQCoh hm (point k)}
    (adjT : pullbackColourMap hm (toPoint T) ⊣ ΓT) (N V) : IsIso (adjT.projectionMapRight N V) := by
  obtain ⟨G, adj, hpf, -⟩ :=
    exists_pushforward_perfect hm (toPoint T) hT (isPerfectArtinStack_pointPrestack k)
  exact isIso_projectionMapRight (C := qcohMonoidal hm (point k)) (D := qcohMonoidal hm T)
    (isSymMonFunctor_pullback hm (toPoint T)) adj hpf adjT N V

/-- **Künneth formula**: the global sections of exterior products are tensor products. -/
theorem nonempty_globalSections_iso (hW : IsPerfectArtinStack W) (hT : IsPerfectArtinStack T)
    {ΓW : ColoursQCoh hm W ⥤ ColoursQCoh hm (point k)}
    (adjW : pullbackColourMap hm (toPoint W) ⊣ ΓW)
    {ΓT : ColoursQCoh hm T ⥤ ColoursQCoh hm (point k)}
    (adjT : pullbackColourMap hm (toPoint T) ⊣ ΓT)
    {Γ : ColoursQCoh hm (prod W T) ⥤ ColoursQCoh hm (point k)}
    (adj : pullbackColourMap hm (toPoint (prod W T)) ⊣ Γ) :
    Nonempty (ΓT ⋙ curriedTensor _ ⋙ (Functor.whiskeringLeft _ _ _).obj ΓW ≅
      (pullbackColourMap hm (prod.snd W T) ⋙ curriedTensor _ ⋙
        (Functor.whiskeringLeft _ _ _).obj (pullbackColourMap hm (prod.fst W T))) ⋙
          (Functor.whiskeringRight _ _ _).obj Γ) := by
  have := isLeftAdjoint_pullback_prodSnd (hq := hm) hW T
  let adjR := CategoryTheory.Adjunction.ofIsLeftAdjoint (pullbackColourMap hm (prod.snd W T))
  obtain ⟨e, _, _⟩ := exists_productSquare_snd hW adjW adjR
  have := isIso_projectionMapRight_toPoint hT adjT
  let i : pullbackColourMap hm (toPoint T) ⋙ pullbackColourMap hm (prod.snd W T) ≅
      pullbackColourMap hm (toPoint (prod W T)) :=
    pullbackColourMapComp hm _ _ ≪≫ eqToIso (congrArg (pullbackColourMap hm) (toPoint_ext _ _))
  let j : CategoryTheory.Functor.rightAdjoint (pullbackColourMap hm (prod.snd W T)) ⋙ ΓT ≅ Γ :=
    ((adjT.comp adjR).ofNatIsoLeft i).rightAdjointUniq adj
  exact ⟨exteriorSectionsIso e adjW adjR adjT ≪≫
    Functor.isoWhiskerLeft _ ((Functor.whiskeringRight _ _ _).mapIso j)⟩

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  commShiftRightColours isTriangulatedLeftColours isTriangulatedRightColours commShiftPullback
  isTriangulated_pullbackColourMap isTriangulatedColours hasCoproductsColours
  Tori.preservesCoproducts_tensorLeft preservesCoproducts_tensorRight
  Tori.preservesCoproducts_pullbackColourMap

/-- **Künneth formula for maps**: if a compact sheaf `U` maps to `N` in degree zero only, the maps
from `U` to exterior products of `N` are sums of exterior products in one way. -/
theorem exists_bijective_sectionSum {U N : ColoursQCoh hm T} (hU : factorsFiniteSums.{u} _ U)
    (hUN : MapsInDegreeZero U N) :
    ∃ (I : Type (u + 1)) (f : I → (U ⟶ N)), ∀ {W : Prestack k}, IsPerfectArtinStack W →
      ∀ F : ColoursQCoh hm W, Bijective (imageSum (pullbackColourMap hm (prod.fst W T) ⋙
        tensorLeft ((pullbackColourMap hm (prod.snd W T)).obj N)) (fun i =>
          (pullbackColourMap hm (prod.snd W T)).map (f i) ▷
            (pullbackColourMap hm (prod.fst W T)).obj (𝟙_ _)) F) := by
  obtain ⟨⟨ρ, hρ⟩, hsh⟩ := exists_scalars_unit hm
  let S := pullbackColourMap hm (toPoint T)
  have hO : factorsFiniteSums.{u} _ (𝟙_ (ColoursQCoh hm (point k))) :=
    factorsFiniteSums_of_exactPairing (isPerfectArtinStack_pointPrestack k) (𝟙_ _) (𝟙_ _)
  have hN : MapsInDegreeZero U ((S ⋙ tensorLeft N).obj (𝟙_ _)) := fun n hn g => by
    let e : N ⊗ S.obj (𝟙_ _) ≅ N := whiskerLeftIso N (Functor.Monoidal.εIso S).symm ≪≫ ρ_ N
    exact (cancel_mono ((shiftFunctor _ n).map e.hom)).1
      ((hUN n hn _).trans Limits.zero_comp.symm)
  obtain ⟨I, f, hf⟩ := exists_bijective_imageSum (Θ := S ⋙ tensorLeft N) hρ hO hU hsh hN
    exists_isColimit_unitShifts
  refine ⟨I, fun i => f i ≫ N ◁ Functor.OplaxMonoidal.η S ≫ (ρ_ N).hom, fun {W} hW F => ?_⟩
  obtain ⟨S₀, a₀, -⟩ := exists_pushforward_toPoint hm W hW.2.1 hW.2.2
  have := isLeftAdjoint_colourFunctor (C := qcohMonoidal hm (point k)) (D := qcohMonoidal hm W)
    (isSymMonFunctor_pullback hm (toPoint W)) a₀
  let adjW := CategoryTheory.Adjunction.ofIsLeftAdjoint (pullbackColourMap hm (toPoint W))
  have := isLeftAdjoint_pullback_prodSnd (hq := hm) hW T
  let adjR := CategoryTheory.Adjunction.ofIsLeftAdjoint (pullbackColourMap hm (prod.snd W T))
  obtain ⟨e, _, _⟩ := exists_productSquare_snd hW adjW adjR
  refine bijective_exteriorSum e (hf _) ((congrArg Bijective (funext fun x => ?_)).mp
    ((ρ_ _).symm.homFromEquiv.bijective.comp (adjW.homEquiv (𝟙_ _) F).symm.bijective))
    (bijective_tensorArrow_toExterior e adjW adjR N F U)
  change (ρ_ _).hom ≫ (adjW.homEquiv _ _).symm x = _
  rw [adjW.homEquiv_counit, rightUnitor_naturality_assoc]

section Unit

variable (hW : IsPerfectArtinStack W) (hT : IsPerfectArtinStack T) {N : ColoursQCoh hm T}
  (hN : MapsInDegreeZero (𝟙_ (ColoursQCoh hm T)) N)

include hW hT hN

/-- **The sections of an exterior product** are sums of exterior products of sections. -/
theorem closure_range_exterior (F : ColoursQCoh hm W) :
    AddSubgroup.closure (Set.range fun x : (𝟙_ _ ⟶ N) × (𝟙_ _ ⟶ F) =>
      (pullbackColourMap hm (prod.snd W T)).map x.1 ▷ _ ≫
        _ ◁ (pullbackColourMap hm (prod.fst W T)).map x.2) = ⊤ := by
  obtain ⟨I, f, hf⟩ := exists_bijective_sectionSum
    (factorsFiniteSums_of_exactPairing hT (𝟙_ _) (𝟙_ _)) hN
  refine eq_top_iff.2 fun g _ => ?_
  obtain ⟨x, rfl⟩ := (hf hW F).2 g
  induction x using Finsupp.induction_linear with
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add a b ha hb =>
    rw [map_add]
    exact add_mem (ha trivial) (hb trivial)
  | single i x =>
    rw [imageSum_single]
    exact AddSubgroup.subset_closure ⟨(f i, x), rfl⟩

/-- The structure sheaf maps to exterior products in degree zero only if it does so to the
factors. -/
theorem mapsInDegreeZero_exterior {F : ColoursQCoh hm W}
    (hF : MapsInDegreeZero (𝟙_ (ColoursQCoh hm W)) F) :
    MapsInDegreeZero
      ((pullbackColourMap hm (prod.snd W T)).obj (𝟙_ _) ⊗
        (pullbackColourMap hm (prod.fst W T)).obj (𝟙_ _))
      ((pullbackColourMap hm (prod.snd W T)).obj N ⊗
        (pullbackColourMap hm (prod.fst W T)).obj F) := fun n hn g => by
  let Θ := pullbackColourMap hm (prod.fst W T) ⋙
    tensorLeft ((pullbackColourMap hm (prod.snd W T)).obj N)
  refine (cancel_mono ((Θ.commShiftIso n).inv.app F)).1 (Eq.trans ?_ Limits.zero_comp.symm)
  have h := closure_range_exterior hW hT hN (F⟦n⟧)
  refine AddSubgroup.mem_bot.1 ((AddSubgroup.closure_le ⊥).2 ?_ (h.ge (AddSubgroup.mem_top _)))
  rintro _ ⟨x, rfl⟩
  change _ ≫ _ ◁ (pullbackColourMap hm (prod.fst W T)).map x.2 = 0
  rw [hF n hn x.2, Functor.map_zero, MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero]

end Unit

end MainEquivalence
