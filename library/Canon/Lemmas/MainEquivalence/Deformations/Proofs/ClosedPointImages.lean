import Canon.Lemmas.MainEquivalence.Deformations.UnitImages
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.HeartImages
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.GapCrystal
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.VectorSections

/-!
# Direct images from a point

Let a prestack be equivalent to a point and map to an affine derived scheme.  The structure sheaf of
the point has the scalars as its endomorphisms and no maps to its shifts.  Its direct image is the
residue field, and maps between the direct images of its shifts are direct images.

## Main results

* `SatakeTheory.MainEquivalence.eq_zero_of_hom_unit_shift`: maps to shifts.
* `SatakeTheory.MainEquivalence.exists_eq_smul_id_unit`: endomorphisms are scalars.
* `SatakeTheory.MainEquivalence.exists_map_eq_of_point`: maps between direct images.
* `SatakeTheory.MainEquivalence.nonempty_residue_iso`: the direct image of the structure sheaf.
-/

universe u

open CategoryTheory Limits MonoidalCategory SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
open Functor.LaxMonoidal (ε)
open Functor.OplaxMonoidal (η)

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftPullback
  isTriangulated_pullbackColourMap linearColours linear_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Z : Prestack k}
  (hZ : IsPointwiseEquivalence (toPoint Z))

include hZ

/-- The structure sheaf of a point has no maps to its shifts. -/
theorem eq_zero_of_hom_unit_shift {n : ℤ} (hn : n ≠ 0)
    (f : 𝟙_ (ColoursQCoh hm Z) ⟶ (𝟙_ (ColoursQCoh hm Z))⟦n⟧) : f = 0 := by
  let G := pullbackColourMap hm (toPoint Z)
  have : G.IsEquivalence := Tori.isEquivalence_colourPullback hZ
  have := subsingleton_hom_map_shift G (subsingleton_hom_unit_shift hm hn)
  exact (((Functor.Monoidal.εIso G).homCongr ((shiftFunctor _ n).mapIso
    (Functor.Monoidal.εIso G))).subsingleton).elim _ _

/-- The shifts of the structure sheaf of a point have no maps to it. -/
theorem eq_zero_of_hom_shift_unit {n : ℤ} (hn : n ≠ 0)
    (f : (𝟙_ (ColoursQCoh hm Z))⟦n⟧ ⟶ 𝟙_ (ColoursQCoh hm Z)) : f = 0 := by
  refine (shiftFunctor _ (-n)).map_injective ((cancel_epi
    ((shiftFunctorCompIsoId _ n (-n) (add_neg_cancel n)).inv.app _)).1 ?_)
  exact (eq_zero_of_hom_unit_shift hZ (neg_ne_zero.2 hn) _).trans (by simp)

/-- The endomorphisms of the structure sheaf of a point are the scalars. -/
theorem exists_eq_smul_id_unit (f : 𝟙_ (ColoursQCoh hm Z) ⟶ 𝟙_ (ColoursQCoh hm Z)) :
    ∃ c : k, f = c • 𝟙 _ := by
  let G := pullbackColourMap hm (toPoint Z)
  have : G.IsEquivalence := Tori.isEquivalence_colourPullback hZ
  obtain ⟨g, hg⟩ := G.map_surjective (η G ≫ f ≫ ε G)
  obtain ⟨c, rfl⟩ := exists_eq_smul_unit hm g
  refine ⟨c, ?_⟩
  rw [← cancel_epi (η G), ← cancel_mono (ε G), Category.assoc, ← hg, G.map_smul]
  simp

/-- The structure sheaf of a point is not zero. -/
theorem id_unit_ne_zero_of_point : 𝟙 (𝟙_ (ColoursQCoh hm Z)) ≠ 0 := fun h => by
  let G := pullbackColourMap hm (toPoint Z)
  have : G.IsEquivalence := Tori.isEquivalence_colourPullback hZ
  obtain ⟨e⟩ := nonempty_toColours_unitObject_iso hm (point k)
  exact id_unitObject_ne_zero ((IsZero.iff_id_eq_zero _).1 (IsZero.of_full_of_faithful_of_isZero
    (toColours hm (point k) ⋙ G) _ (((IsZero.iff_id_eq_zero _).2 h).of_iso
      (G.mapIso e ≪≫ (Functor.Monoidal.εIso G).symm))))

variable {O : Prestack k} {p : Z ⟶ O} {S : ColoursQCoh hm Z ⥤ ColoursQCoh hm O}
  (adj : pullbackColourMap hm p ⊣ S)

include adj in
/-- The direct image of the structure sheaf of a point is in degree zero. -/
theorem eq_zero_of_hom_shift_image {n : ℤ} (hn : n ≠ 0)
    (f : (𝟙_ (ColoursQCoh hm O))⟦n⟧ ⟶ S.obj (𝟙_ _)) : f = 0 := by
  let I := pullbackColourMap hm p
  let i : (𝟙_ (ColoursQCoh hm Z))⟦n⟧ ≅ I.obj ((𝟙_ (ColoursQCoh hm O))⟦n⟧) :=
    (shiftFunctor _ n).mapIso (Functor.Monoidal.εIso I) ≪≫ ((I.commShiftIso n).app _).symm
  exact (adj.homEquiv _ _).symm.injective ((cancel_epi i.hom).1
    ((eq_zero_of_hom_shift_unit hZ hn _).trans (eq_zero_of_hom_shift_unit hZ hn _).symm))

/-- Inverse image along a point is full on constant sheaves. -/
theorem full_pullback_toPoint (p : Z ⟶ O) :
    (pullbackColourMap hm (toPoint O) ⋙ pullbackColourMap hm p).Full := by
  have : (pullbackColourMap hm (toPoint Z)).IsEquivalence := Tori.isEquivalence_colourPullback hZ
  exact Functor.Full.of_iso (eqToIso (pullbackColourMap_comp hm (comp_toPoint p)).symm)

variable {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {E : StableHomotopy (isStableCategory_moduleCategory R) ⥤ ColoursQCoh hm O} [E.CommShift ℤ]
  [E.IsEquivalence] (e : E.obj (freeModule R) ≅ 𝟙_ _)

include adj e in
/-- **Maps between the direct images of shifts of the structure sheaf** of a point are direct
images. -/
theorem exists_map_eq_of_point {n : ℤ} {V W : ColoursQCoh hm Z} (v : V ≅ (𝟙_ _)⟦n⟧)
    (w : W ≅ (𝟙_ _)⟦n⟧) (f : S.obj V ⟶ S.obj W) : ∃ s, f = S.map s := by
  have h₀ (n : ℤ) (hn : n ≠ 0) (f : (𝟙_ (ColoursQCoh hm O))⟦n⟧ ⟶ S.obj (𝟙_ _)) : f = 0 :=
    eq_zero_of_hom_shift_image hZ adj hn f
  have h₁ (f g : S.obj (𝟙_ _) ⟶ S.obj (𝟙_ _)) (h : ∀ a : 𝟙_ _ ⟶ S.obj (𝟙_ _), a ≫ f = a ≫ g) :
      f = g := hom_ext_of_forall_hom e h₀ h₀ h
  let := adj.rightAdjointCommShift ℤ
  have := full_pullback_toPoint (hm := hm) hZ p
  exact exists_map_eq_of_hom_unit_shift adj (pullbackColourMap hm (toPoint O)) h₁ v w f

include adj e in
/-- **The direct image of the structure sheaf of a point** is the residue field. -/
theorem nonempty_residue_iso {I : Ideal (CommDGAlgCat.zeroHomology R.1)} (hI : I.IsMaximal)
    (hr : ∀ r ∈ I, (pullbackColourMap hm p).map
      (e.inv ≫ E.map (r • 𝟙 (freeModule R)) ≫ e.hom) = 0) : Nonempty
        (E.obj ((heart R).obj (.of _ (CommDGAlgCat.zeroHomology R.1 ⧸ I))) ≅ S.obj (𝟙_ _)) := by
  have := full_pullback_toPoint (hm := hm) hZ p
  refine nonempty_heart_quotient_iso e hI (fun n hn f => eq_zero_of_hom_shift_image hZ adj hn f)
    (u := adj.homEquiv _ _ (η (pullbackColourMap hm p))) (fun h => ?_)
    (exists_eq_comp_unit adj (pullbackColourMap hm (toPoint O))) fun r hr' => ?_
  · have h₁ : η (pullbackColourMap hm p) = 0 := (adj.homEquiv _ _).injective (h.trans (by simp))
    refine id_unit_ne_zero_of_point (hm := hm) hZ ?_
    rw [← Functor.Monoidal.ε_η (pullbackColourMap hm p), h₁, comp_zero]
  · refine (adj.homEquiv _ _).symm.injective ?_
    have h₁ : (pullbackColourMap hm p).map (E.map (r • 𝟙 (freeModule R)) ≫ e.hom) = 0 := by
      rw [← e.hom_inv_id_assoc (E.map _ ≫ e.hom), Functor.map_comp, hr r hr', comp_zero]
    rw [← Category.assoc, adj.homEquiv_naturality_left_symm, Equiv.symm_apply_apply, h₁]
    simp [adj.homEquiv_counit]

end SatakeTheory.MainEquivalence
