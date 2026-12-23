import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.DiagramTStructure
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.FramedStructure
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Strata.TransportedTStructure
import Canon.Lemmas.SatakeTheory.MainEquivalence.Finiteness.Proofs.BoundedSheaves
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.BoundedCohomology
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.SquareClasses

/-!
# The t-structure on the monoidal homotopy category of sheaves

The connective sheaves of an Artin stack are the lower half of a t-structure on the monoidal
homotopy category of its sheaves.  Degrees are read off from values, direct images along affine maps
keep the lower half, and compact sheaves have no maps to sheaves in low degrees.

## Main results

* `SatakeTheory.exists_tStructure_colours`: the t-structure.
* `SatakeTheory.le_toColours_iff`: degrees of sheaves from their values.
* `SatakeTheory.reflectsIsomorphisms_affinePushforward`: direct images along affine maps.
* `SatakeTheory.exists_forall_hom_eq_zero`: maps from compact sheaves.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
  Simplicial Opposite SSet MonoidalCategory InfinityCat InfinityCat.Operators InfinityFoundations
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne
  CategoryTheory.Triangulated.CompactThick
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory

open CoarseFunctor

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftPullback isTriangulated_pullbackColourMap
  isTriangulatedColours hasCoproductsColours commShiftToColours isTriangulated_toColours

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {T Y : Prestack k}

/-- **Direct images along affine maps** detect isomorphisms and keep connective sheaves. -/
theorem reflectsIsomorphisms_affinePushforward {g : T ⟶ Y} (hg : IsAffineMorphism (Hom.points g))
    {S : ColoursQCoh hm T ⥤ ColoursQCoh hm Y} (adj : pullbackColourMap hm g ⊣ S) :
    S.ReflectsIsomorphisms ∧ ∀ F ∈ connectiveSheaves T, ∃ F' ∈ connectiveSheaves Y,
      Nonempty ((hoToColours hm Y).obj (hoObj F') ≅
        S.obj ((hoToColours hm T).obj (hoObj F))) := by
  have : (hoToColours hm T).IsEquivalence := isEquivalence_underlyingToColours _
  have : (hoToColours hm Y).IsEquivalence := isEquivalence_underlyingToColours _
  obtain ⟨R₀, a, hR, hc⟩ := exists_adjunction_of_isAffineMorphism hg
  let R : hoFunctor.obj (underlyingSSet (qcohMonoidal hm T)) ⥤
    hoFunctor.obj (underlyingSSet (qcohMonoidal hm Y)) := R₀
  have : R.ReflectsIsomorphisms := hR
  let E := hoToColours hm Y
  let E' := hoToColours hm T
  let a' : hoPullback g ⊣ R := a
  let b : pullbackColourMap hm g ⊣ E'.inv ⋙ R ⋙ E :=
    ((E.asEquivalence.symm.toAdjunction.comp a').comp E'.asEquivalence.toAdjunction).ofNatIsoLeft
      (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft E.inv (Tori.hoToColoursSquare hm g) ≪≫
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight E.asEquivalence.counitIso _ ≪≫ Functor.leftUnitor _)
  let i := adj.rightAdjointUniq b
  refine ⟨CategoryTheory.reflectsIsomorphisms_of_iso i.symm, fun F hF =>
    ⟨(R.obj (hoObj F)).as.as, ?_, ?_⟩⟩
  · have h := hc 0 F (mem_connectiveFrom_connectiveSheaves_iff.2 hF)
    exact mem_connectiveFrom_connectiveSheaves_iff.1 h
  · exact ⟨E.mapIso (R.mapIso (E'.asEquivalence.unitIso.app _)) ≪≫ (i.symm.app _)⟩

/-- **The t-structure on the monoidal homotopy category** of sheaves on an Artin stack. -/
theorem exists_tStructure_colours (hY : IsArtinStack Y) :
    ∃ t : TStructure (ColoursQCoh hm Y), ∀ F, t.le 0 ((toColours hm Y).obj (hoObj F)) ↔
      F ∈ connectiveSheaves Y := by
  obtain ⟨t₀, h₀, -⟩ := exists_tStructure_stableHomotopy (hC := isStableCategory_qcoh Y)
    (isTStructure_connectiveSheaves hY)
  obtain ⟨t, ht⟩ := exists_tStructure_of_equivalence t₀ (toColours hm Y) fun M n =>
    ⟨((toColours hm Y).commShiftIso n).app M⟩
  exact ⟨t, fun F => (ht _ 0).1.trans (h₀ F)⟩

/-- On a perfect Artin stack the compact sheaves are those with duals. -/
theorem factorsFiniteSums_iff_exactPairing (hY : IsPerfectArtinStack Y) (X : ColoursQCoh hm Y) :
    factorsFiniteSums.{u} _ X ↔ ∃ X', Nonempty (ExactPairing X X') := by
  refine ⟨fun hX => ?_, fun ⟨X', ⟨_⟩⟩ => factorsFiniteSums_of_exactPairing hY X X'⟩
  obtain ⟨x, ⟨e⟩⟩ := exists_iso_colourAt (C := qcohMonoidal hm Y) X
  obtain ⟨X', ⟨_⟩⟩ := (isDualisable_iff_exactPairing (C := qcohMonoidal hm Y)).1
    ((hY.2.2 x).1 (isCardinalCompact_of_factorsFiniteSums (hm := hm)
      ((factorsFiniteSums.{u} _).prop_of_iso e.symm hX)))
  exact ⟨X', ⟨exactPairingCongrLeft e.symm⟩⟩

section

variable {t : TStructure (ColoursQCoh hm Y)}
  (ht : ∀ F, t.le 0 ((toColours hm Y).obj (hoObj F)) ↔ F ∈ connectiveSheaves Y)

include ht

/-- The degrees of a sheaf are read off from its values. -/
theorem le_toColours_iff (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) (n : ℤ) :
    t.le n ((toColours hm Y).obj (hoObj F)) ↔
      ∀ y a, ∀ m < -n, ((valueTuple Y F y).obj a).toDGModule.HomologyVanishes m := by
  obtain ⟨F', hF'⟩ := DerivedFoundations.exists_isShift (isStableCategory_qcoh Y) n F
  have hs := (hF' F').2 ⟨Iso.refl _⟩
  obtain ⟨i⟩ := nonempty_shift_hoToColours_iso (hm := hm) hs
  have h : t.le n ((toColours hm Y).obj (hoObj F)) ↔ F' ∈ connectiveSheaves Y := by
    rw [← ht, ← (t.le 0).prop_iff_of_iso i, t.le_iff_isLE, t.le_iff_isLE]
    exact (t.isLE_shift_iff _ n n 0).symm
  rw [h]
  refine ⟨fun h y a m hm => ?_, fun h y a m hm => ?_⟩
  · have := (homologyVanishes_valueTuple_iff_of_isShift hs y (m + n)).1
      (fun a => h y a _ (by lia)) a
    rwa [add_sub_cancel_right] at this
  · exact (homologyVanishes_valueTuple_iff_of_isShift hs y m).2 (fun a => h y a _ (by lia)) a

/-- Compact sheaves have no maps to sheaves in low degrees. -/
theorem exists_forall_hom_eq_zero {X : ColoursQCoh hm Y} (hX : factorsFiniteSums.{u} _ X) :
    ∃ b, ∀ N, t.le b N → ∀ f : X ⟶ N, f = 0 := by
  let E := toColours hm Y
  let i := E.objObjPreimageIso X
  have hx : SSet.IsCardinalCompact.{u} Cardinal.aleph0 (E.objPreimage X).as.as :=
    isCardinalCompact_of_factorsFiniteSums (hm := hm)
      ((factorsFiniteSums.{u} _).prop_of_iso i.symm hX)
  obtain ⟨n, hn⟩ := exists_forall_subsingleton_hom_of_sparse hx
    (P := fun n => {F | ∀ y a, ∀ m < (n : ℤ),
      ((valueTuple Y F y).obj a).toDGModule.HomologyVanishes m})
    fun y m => ⟨(m + 1).toNat, fun n hn F hF a => hF y a m (by lia)⟩
  refine ⟨-n, fun N hN f => ?_⟩
  let j := E.objObjPreimageIso N
  have := hn _ ((neg_neg (n : ℤ)) ▸ (le_toColours_iff ht (E.objPreimage N).as.as (-n)).1
    ((t.le _).prop_of_iso j.symm hN))
  have h0 : E.preimage (i.hom ≫ f ≫ j.inv) = 0 := this.allEq _ _
  have h1 : i.hom ≫ f ≫ j.inv = 0 := by rw [← E.map_preimage (i.hom ≫ f ≫ j.inv), h0, E.map_zero]
  rwa [← Preadditive.IsIso.comp_left_eq_zero i.hom, ← Preadditive.IsIso.comp_right_eq_zero _ j.inv,
    Category.assoc]

end

end SatakeTheory

end
