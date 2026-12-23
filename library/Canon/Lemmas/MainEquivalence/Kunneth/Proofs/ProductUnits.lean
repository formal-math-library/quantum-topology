import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.FieldSections
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.UnitBijective
import Canon.Lemmas.MainEquivalence.Kunneth.ProductMaps
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.ExteriorProducts
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.GeneratedProducts
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.GlobalSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.SheafSections

/-!
# Functors that keep the sections of exterior products

Let the sheaves on `Z` be those on a product of two perfect Artin stacks, and let a functor `c` with
values in them preserve colimits, with a left adjoint `e` on homotopy categories.  If the sections
of `c (e M)` are those of `M` for exterior products `M`, naturally in both factors, then `e` is
bijective on the maps from the structure sheaf to all sheaves.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, 3.10 and 3.24.

## Main results

* `MainEquivalence.hasProductMaps_exteriorColours`: sections of exterior products.
* `MainEquivalence.homBijectiveFrom_unitObject`: the theorem.
-/

universe u

open CategoryTheory Function Simplicial MonoidalCategory SSet InfinityCat InfinityCat.Operators
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory
  SatakeTheory.CoarseFunctor
open InfinityCat.SymmetricMonoidalInfinityCategory
open SatakeTheory.MainEquivalence (fieldSheaves mapsInDegreeZero_of_fieldSheaves
  isLocalizing_unitBijective)

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {W T Z : Prestack k} {p : Z ⟶ W} {q : Z ⟶ T}

/-- The colour of a sheaf whose class is an exterior product. -/
theorem nonempty_toColours_iso_exteriorColours {A B} {M : StableHomotopy (isStableCategory_qcoh Z)}
    (hM : sheafClass M.as.as =
      pullbackClass p (sheafClass A.as.as) * pullbackClass q (sheafClass B.as.as)) :
    Nonempty ((toColours hm Z).obj M ≅
      ((exteriorColours hm p q).obj ((toColours hm T).obj B)).obj ((toColours hm W).obj A)) := by
  obtain ⟨i⟩ : Nonempty ((toColours hm Z).obj M ≅
      (toColours hm Z).obj ((hoPull q).obj B) ⊗ (toColours hm Z).obj ((hoPull p).obj A)) :=
    CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (by
      rw [Skeleton.toSkeleton_tensorObj, mul_comm]
      exact hM.trans (congrArg₂ _ (pullbackClass_sheafClass p A.as.as)
        (pullbackClass_sheafClass q B.as.as)))
  exact ⟨i ≪≫ ((toColoursPull hm q).app B ⊗ᵢ (toColoursPull hm p).app A)⟩

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  commShiftRightColours commShiftPullback isTriangulated_pullbackColourMap

/-- The unit maps to the colour of a sheaf in degree zero only if the structure sheaf does so. -/
theorem mapsInDegreeZero_toColours {B : StableHomotopy (isStableCategory_qcoh T)}
    (hB : MapsInDegreeZero (unitObject T) B) :
    MapsInDegreeZero (𝟙_ _) ((toColours hm T).obj B) := fun n hn f => by
  let E := toColours hm T
  let : E.CommShift ℤ := (chosenColours hm T).commShift
  obtain ⟨u⟩ := nonempty_toColours_unitObject_iso hm T
  obtain ⟨g, hg⟩ := E.map_surjective (u.hom ≫ f ≫ (E.commShiftIso n).inv.app B)
  rw [hB n hn g, E.map_zero] at hg
  exact (cancel_mono ((E.commShiftIso n).inv.app B)).1 ((cancel_epi u.hom).1
    (hg.symm.trans (by simp)))

variable (hW : IsPerfectArtinStack W) (hT : IsPerfectArtinStack T)
  (h : InfinityCat.IsEquivalence (underlyingPullback (prod.lift p q)))

include h hW hT

/-- The sections of the exterior products with a sheaf to which the structure sheaf maps in degree
zero only are sums of exterior products of sections. -/
theorem hasProductMaps_exteriorColours {B : ColoursQCoh hm T} (hB : MapsInDegreeZero (𝟙_ _) B)
    (A : ColoursQCoh hm W) : HasProductMaps (exteriorColours hm p q) (𝟙_ _) B (𝟙_ _) A := by
  let s := prod.lift p q
  have : (hoPull s).IsEquivalence := StableHomotopy.isEquivalence_map
    (hC := isStableCategory_qcoh _) (hD := isStableCategory_qcoh Z) h
  have : (toColours hm _ ⋙ pullbackColourMap hm s).IsEquivalence :=
    Functor.isEquivalence_of_iso (toColoursPull hm s)
  have := Functor.isEquivalence_of_comp_left (toColours hm _) (pullbackColourMap hm s)
  exact HasProductMaps.of_iso (exteriorCompIso
    (pullbackColourMapComp hm s _ ≪≫ eqToIso (congrArg _ (prod.lift_snd p q)))
    (pullbackColourMapComp hm s _ ≪≫ eqToIso (congrArg _ (prod.lift_fst p q))))
      (closure_range_exterior hW hT hB A)

variable {D : SSet.{u + 1}} {hD : IsStableCategory D} {c : D ⟶ QCoh Z}
  {e : StableHomotopy (isStableCategory_qcoh Z) ⥤ StableHomotopy hD}
  (adj : e ⊣ StableHomotopy.map hD (isStableCategory_qcoh Z) c)
  {Γ : ColoursQCoh hm Z ⥤ ColoursQCoh hm (point k)} (adj' : pullbackColourMap hm (toPoint Z) ⊣ Γ)
  (i : exteriorColours hm p q ⋙ (Functor.whiskeringRight _ _ _).obj ((toColours hm Z).inv ⋙ e ⋙
      StableHomotopy.map hD (isStableCategory_qcoh Z) c ⋙ toColours hm Z ⋙ Γ) ≅
    exteriorColours hm p q ⋙ (Functor.whiskeringRight _ _ _).obj Γ)

include adj adj' i

/-- A left adjoint that keeps the sections of exterior products is bijective on the sections of the
products with a sheaf to which the structure sheaf maps in degree zero only. -/
theorem bijective_map_unitObject [e.Additive] {B : ColoursQCoh hm T}
    (hB : MapsInDegreeZero (𝟙_ _) B) {A : ColoursQCoh hm W}
    {M : StableHomotopy (isStableCategory_qcoh Z)}
    (j : (toColours hm Z).obj M ≅ ((exteriorColours hm p q).obj B).obj A) :
    Bijective (e.map : (unitObject Z ⟶ M) → _) := by
  let E := toColours hm Z
  have : E.inv.Additive := Functor.additive_of_preserves_binary_products E.asEquivalence.inverse
  let P := exteriorColours hm p q
  obtain ⟨u⟩ := nonempty_toColours_unitObject_iso hm Z
  let t : (P.obj (𝟙_ _)).obj (𝟙_ _) ≅ 𝟙_ _ := ((Functor.Monoidal.εIso _).symm ⊗ᵢ
    (Functor.Monoidal.εIso _).symm) ≪≫ λ_ _
  let v : (P.obj (𝟙_ _)).obj (𝟙_ _) ≅ E.obj (unitObject Z) := t ≪≫ u.symm
  have h₀ : Bijective ((E.inv ⋙ e).map : ((P.obj (𝟙_ _)).obj (𝟙_ _) ⟶ (P.obj B).obj A) → _) := by
    refine bijective_map_of_iso (E.asEquivalence.symm.toAdjunction.comp adj) adj' i
      (v := 𝟙_ _) ((Functor.Monoidal.εIso _).symm ≪≫ t.symm) (fun a b => ?_)
        (hasProductMaps_exteriorColours hW hT h hB A)
    obtain ⟨a', ha⟩ := E.map_surjective (v.inv ≫ a ≫ v.hom)
    obtain ⟨b', hb⟩ := E.map_surjective (v.inv ≫ b ≫ v.hom)
    have hab := congrArg E.map (comp_comm_unitObject a' b')
    simpa [ha, hb] using hab
  have h' := (Bijective.of_comp_iff (e.map : (E.inv.obj (E.obj (unitObject Z)) ⟶
    E.inv.obj (E.obj M)) → _) ⟨E.inv.map_injective, E.inv.map_surjective⟩).1
      ((E.inv ⋙ e).map_bijective_of_iso v j.symm h₀)
  exact e.map_bijective_of_iso (E.asEquivalence.unitIso.symm.app _)
    (E.asEquivalence.unitIso.symm.app _) h'

/-- **Left adjoints that keep the sections of exterior products** are bijective on the maps from
the structure sheaf to all sheaves. -/
theorem homBijectiveFrom_unitObject (hZ : IsPerfectArtinStack Z)
    (hF : ∀ B, (fieldSheaves T).localizingClosure.{u} B) (hD' : SSet.IsCocomplete.{u} D)
    (hc : SSet.PreservesSmallColimits.{u} c) (M) : e.homBijectiveFrom (unitObject Z) M := by
  have h₀ := isLocalizing_unitBijective hZ hD' hc adj
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u} (hC := hD)
    (hD := isStableCategory_qcoh Z) hc
  have := adj.left_adjoint_additive
  refine localizingClosure_exteriorProducts (S := ⊤) (fun A _ _ h => h A trivial) hF hW hT h M _
    h₀ ?_
  rintro M ⟨A, B, -, hB, hM⟩ n
  let E := toColours hm Z
  let : E.CommShift ℤ := (chosenColours hm Z).commShift
  let Θ := pullbackColourMap hm p ⋙
    tensorLeft ((pullbackColourMap hm q).obj ((toColours hm T).obj B))
  obtain ⟨j⟩ := nonempty_toColours_iso_exteriorColours (hm := hm) hM
  exact bijective_map_unitObject hW hT h adj adj' i
    (mapsInDegreeZero_toColours (mapsInDegreeZero_of_fieldSheaves hB))
    ((E.commShiftIso n).app M ≪≫ (shiftFunctor _ n).mapIso j ≪≫ (Θ.commShiftIso n).symm.app _)

end MainEquivalence
