import Canon.Lemmas.MainEquivalence.Crystals.Proofs.PushedSupport
import Canon.Lemmas.MainEquivalence.UnitCones.ShiftedCones
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves
import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.ReachedUnits

/-!
# Cones of the unit that are shifts of the unit smooth locally

Let a morphism of prestacks in groupoids reach the points over reduced algebras smooth locally.  A
crystal whose pullback is the unit is invertible, so it has no arrows to a shift if the unit has
none.  Hence the cone of the unit of pullback is a shift of the unit if its pullback is.

## Main results

* `SatakeTheory.MainEquivalence.eq_zero_of_reached`
* `SatakeTheory.MainEquivalence.IsUnitCone.nonempty_iso_of_reached`
-/

universe u

open CategoryTheory Limits MonoidalCategory InfinityCat DerivedGeometry DerivedGeometry.Prestack
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open SatakeTheory.CoarseFunctor LanglandsSpectral.RankOne

namespace SatakeTheory.MainEquivalence

/-- An invertible object has no arrows to a shift if the unit has none. -/
theorem eq_zero_of_tensorInverse {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C]
    [MonoidalPreadditive C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] {K L : C}
    [(tensorRight L).CommShift ℤ] (e : K ⊗ L ≅ 𝟙_ C) (e' : L ⊗ K ≅ 𝟙_ C) {n : ℤ}
    (h : ∀ f : 𝟙_ C ⟶ (𝟙_ C)⟦n⟧, f = 0) (f : K ⟶ K⟦n⟧) : f = 0 := by
  have : (tensorRight L).Faithful :=
    Functor.Faithful.of_comp_iso (H := 𝟭 C) (tensorInverse e').symm
  refine (tensorRight L).map_injective ?_
  let c : K⟦n⟧ ⊗ L ≅ (𝟙_ C)⟦n⟧ :=
    ((tensorRight L).commShiftIso n).app K ≪≫ (shiftFunctor C n).mapIso e
  have h₁ := h (e.inv ≫ (tensorRight L).map f ≫ c.hom)
  rw [Functor.map_zero, ← cancel_epi e.inv, ← cancel_mono c.hom]
  simpa using h₁

variable {k : Type u} [Field k] [CharZero k] {X Z : ClassicalPrestack k}
  (G : Z.toBasedCategory ⥤ᵇ X.toBasedCategory)
  (hG : ∀ x : X.obj, IsReduced (X.p.obj x) → ∀ p : PrimeSpectrum (X.p.obj x),
    ∃ (y : X.obj) (m : x ⟶ y), (∃ z, Nonempty (G.obj z ⟶ y)) ∧
      (X.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))

attribute [local instance] preadditiveColours monoidalPreadditiveColours hasShiftColours
  hasZeroObjectColours additiveShiftColours pretriangulatedColours commShiftRightColours

include hG in
/-- **A crystal that is the unit on a prestack that reaches the points smooth locally** has no
arrows to a shift if the unit has none. -/
theorem eq_zero_of_reached {M : StableHomotopy (isStableCategory_qcoh X.deRham)}
    (e : (pullbackCrystals G).obj M ≅ unitObject Z.deRham) {n : ℤ}
    (h : ∀ f : unitObject X.deRham ⟶ (unitObject X.deRham)⟦n⟧, f = 0) (f : M ⟶ M⟦n⟧) : f = 0 := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  let F := toColours hm X.deRham
  let : F.CommShift ℤ := (chosenColours hm X.deRham).commShift
  have h₁ : pullbackClass (deRhamMap G) (sheafClass M.as.as) = 1 :=
    (pullbackClass_sheafClass _ _).trans ((sheafClass_eq_iff.2 ⟨e⟩).trans
      (CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 (nonempty_toColours_unitObject_iso hm _)))
  obtain ⟨B, ⟨e₁⟩, ⟨e₂⟩⟩ := (isUnit_toSkeleton_iff (F.obj M)).1
    (isUnit_of_reached G hG (h₁ ▸ isUnit_one))
  obtain ⟨i⟩ := nonempty_toColours_unitObject_iso hm X.deRham
  refine F.map_injective ?_
  rw [F.map_zero, ← cancel_mono ((F.commShiftIso n).hom.app M), zero_comp]
  refine eq_zero_of_tensorInverse e₁ e₂ (fun g => ?_) _
  obtain ⟨g', hg'⟩ := F.map_surjective (i.hom ≫ g ≫ i.inv⟦n⟧' ≫ (F.commShiftIso n).inv.app _)
  rw [h g', F.map_zero] at hg'
  simpa using hg'.symm

include hG in
/-- **Cones of the unit that are a shift of the unit smooth locally** are so, if the unit has no
arrows to this shift. -/
theorem IsUnitCone.nonempty_iso_of_reached {K : StableHomotopy (isStableCategory_qcoh X.deRham)}
    (h : IsUnitCone (pullbackCrystals G) (unitObject X.deRham) K) {n : ℤ}
    (e : (pullbackCrystals G).obj K ≅ (unitObject Z.deRham)⟦n⟧)
    (hn : ∀ f : unitObject X.deRham ⟶ (unitObject X.deRham)⟦n⟧, f = 0) :
    Nonempty (K ≅ (unitObject X.deRham)⟦n⟧) := by
  obtain ⟨_, _⟩ : ∃ _ : (pullbackCrystals G).CommShift ℤ, (pullbackCrystals G).IsTriangulated :=
    FurtherTheory.StableHomotopy.exists_isTriangulated_map.{u, u + 1}
      (preservesSmallColimits_underlyingPullback_field _)
  have : (pullbackCrystals G).ReflectsIsomorphisms := by
    have := (isStableCategory_qcoh X.deRham).quasicategory
    have := (isStableCategory_qcoh Z.deRham).quasicategory
    exact (ClassicalPrestack.isConservative_dmodPullback_of_reached G fun x hx p =>
      let ⟨y, m, ⟨z, hz⟩, h⟩ := hG x hx p
      ⟨z, y, m, hz, h⟩).reflectsIsomorphisms_hoFunctor
  let φ : (pullbackCrystals G).obj (K⟦-n⟧) ≅ unitObject Z.deRham :=
    ((pullbackCrystals G).commShiftIso (-n)).app K ≪≫ (shiftFunctor _ (-n)).mapIso e ≪≫
      (shiftFunctorCompIsoId _ n (-n) (by omega)).app _
  let i : K ≅ K⟦-n⟧⟦n⟧ := (shiftFunctorCompIsoId _ (-n) n (by omega)).symm.app K
  obtain ⟨j⟩ := h.nonempty_iso_of_value (φ ≪≫ eqToIso (hoPull_obj_unitObject (deRhamMap G)).symm)
    fun f => by
      have := eq_zero_of_reached G hG φ hn (f ≫ i.hom)
      rwa [← cancel_mono i.hom, zero_comp]
  exact ⟨i ≪≫ (shiftFunctor _ n).mapIso j⟩

end SatakeTheory.MainEquivalence
