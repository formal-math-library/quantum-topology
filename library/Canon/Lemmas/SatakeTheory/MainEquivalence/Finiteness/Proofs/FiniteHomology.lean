import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.FiniteShifts
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.UnitShifts
import Canon.Lemmas.SatakeTheory.MainEquivalence.Finiteness.NoetherianImages
import Canon.Lemmas.SatakeTheory.MainEquivalence.Finiteness.Proofs.BoundedSheaves

/-!
# Finitely generated homology on affine prestacks

On a prestack with a strongly initial dg point the maps from a shift of the unit to a sheaf are the
homology of its value, as a module over the endomorphisms of the unit.

## Main results

* `SatakeTheory.isNoetherianRing_end_unit_shift`
* `SatakeTheory.hasFiniteHomology_iff_finite_unit_shift_hom`
* `SatakeTheory.isNoetherian_unit_shift_hom`: maps between the shifts of the unit.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet MonoidalCategory InfinityCat
  InfinityCat.Operators InfinityFoundations DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral LanglandsSpectral.RankOne ProperPushforward
open InfinityCat.SymmetricMonoidalInfinityCategory
open SatakeTheory.DerivedFoundations (exists_isShift)

noncomputable section

namespace SatakeTheory

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {S : Prestack k}
  {y : (dgPoints S : SSet.{u + 1}) _⦋0⦌} (hy : IsStronglyInitial y)

include hy

/-- **The endomorphisms of the shifts of the unit** of an affine prestack are the homology of degree
zero of its algebra, and the maps to a sheaf are the homology of its value. -/
theorem exists_ringHom_end_unit_shift {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hR : (dgPoints.algebra S).app _ y = algebraVertex R) (n : ℤ) :
    ∃ σ : R.1.zeroHomology →+* (End ((𝟙_ (ColoursQCoh hm S))⟦n⟧))ᵐᵒᵖ, Function.Surjective σ ∧
      ∀ M : (QCoh S : SSet.{u + 1}) _⦋0⦌,
        ∃ f : (moduleOf R ((pointValue hR).app _ M)).toDGModule.homology n →ₛₗ[σ]
            ((𝟙_ (ColoursQCoh hm S))⟦n⟧ ⟶ (hoToColours hm S).obj (hoObj M)),
          Function.Bijective f := by
  obtain ⟨_, _⟩ := exists_monoidalPreadditive_homotopyMod R
  obtain ⟨ρ, -, -, -, -, h, -, hend, -⟩ := exists_unitShifts R
  let := unitLinear ρ
  let E : hoFunctor.obj (QCoh S : SSet.{u + 1}) ⥤ ColoursQCoh hm S := hoToColours hm S
  have : E.IsEquivalence := isEquivalence_underlyingToColours (qcohMonoidal hm S)
  have := quasicategory_moduleCategory R
  have := (isStableCategory_qcoh S).quasicategory
  have hp := isEquivalence_pointValue (isCoCartesianFamily_moduleFamilyProj k).1 hR hy
  let F := (hoFunctor.map (pointValue hR)).toFunctor
  have : F.IsEquivalence := isEquivalence_hoFunctor_map hp
  let L : hoFunctor.obj (moduleCategory R) ⥤ HomotopyMod R :=
    underlyingToColours (modTensorCategory R)
  have : L.IsEquivalence := isEquivalence_underlyingToColours _
  let G := F ⋙ L
  let Ψ := G.inv ⋙ E
  have : HasBinaryProducts (HomotopyMod R) := Adjunction.hasLimitsOfShape_of_equivalence Ψ
  have : Ψ.Additive := Functor.additive_of_preserves_binary_products Ψ
  let ε {M : (QCoh S : SSet.{u + 1}) _⦋0⦌} {P}
      (i : hoObj ((pointValue hR).app _ M) ≅ hoObj (moduleObject R P)) :
      Ψ.obj (moduleColour R P) ≅ E.obj (hoObj M) :=
    E.mapIso (G.inv.mapIso (L.mapIso i ≪≫ eqToIso (colour_moduleObject P)).symm ≪≫
      (G.asEquivalence.unitIso.app (hoObj M)).symm)
  obtain ⟨K, hK⟩ := exists_isShift (isStableCategory_qcoh S) n (structureSheaf S)
  have hs := (hK K).2 ⟨Iso.refl _⟩
  obtain ⟨e⟩ : Nonempty (E.obj (hoObj (structureSheaf S)) ≅ 𝟙_ _) := nonempty_objColour_iso_unit
    (C := qcohMonoidal hm S) ((isUnitVertex_structureSheaf S).isUnitObject
      (isSymmetricMonoidal_qcohProj hm S))
  obtain ⟨i⟩ := nonempty_shift_hoToColours_iso (hm := hm) hs
  obtain ⟨j⟩ := nonempty_iso_shift_unit hp (pointValue_structureSheaf hR) hs
  let θ : Ψ.obj (shiftColour R n) ≅ (𝟙_ (ColoursQCoh hm S))⟦n⟧ :=
    ε j ≪≫ i.symm ≪≫ (shiftFunctor _ n).mapIso e
  let σ := (mapEndIso Ψ θ).comp (algebraMap R.1.zeroHomology (End (shiftColour R n))ᵐᵒᵖ)
  refine ⟨σ, (RingHomSurjective.is_surjective (σ := mapEndIso Ψ θ)).comp fun g =>
    ((hend n).2 g.unop).imp fun r hr => MulOpposite.unop_injective hr, fun M => ?_⟩
  obtain ⟨P, hP⟩ := exists_eq_moduleObject ((pointValue hR).app _ M)
  rw [hP, moduleOf_moduleObject]
  let φ := ε (eqToIso (congrArg hoObj hP))
  have hφ : Function.Bijective (mapHomIso Ψ θ φ) := ⟨fun _ _ h =>
    Ψ.map_injective ((cancel_mono φ.hom).1 ((cancel_epi θ.inv).1 h)), surjective_mapHomIso Ψ θ φ⟩
  refine ⟨{ toFun x := mapHomIso Ψ θ φ ((h n P).symm x), map_add' := by simp, map_smul' r x := ?_ },
    hφ.comp (h n P).symm.bijective⟩
  have hr (z : shiftColour R n ⟶ moduleColour R P) :
      r • z = algebraMap _ (End (shiftColour R n))ᵐᵒᵖ r • z := by
    change r • z = (r • 𝟙 _) ≫ z
    simp
  rw [map_smul, hr]
  exact LinearMap.map_smulₛₗ _ _ _

/-- The endomorphisms of the shifts of the unit of an affine prestack are noetherian if the homology
of degree zero of its algebra is. -/
theorem isNoetherianRing_end_unit_shift
    [IsNoetherianRing (algebraOf ((dgPoints.algebra S).app _ y)).1.zeroHomology] (n : ℤ) :
    IsNoetherianRing (End ((𝟙_ (ColoursQCoh hm S))⟦n⟧))ᵐᵒᵖ := by
  obtain ⟨σ, hσ, -⟩ := exists_ringHom_end_unit_shift (hm := hm) hy
    (CoherentNerve.eq_ofNerve_zero ((dgPoints.algebra S).app _ y)) n
  exact isNoetherianRing_of_surjective (algebraOf ((dgPoints.algebra S).app _ y)).1.zeroHomology _
    σ hσ

/-- **Finitely generated homology** of a sheaf on an affine prestack is seen by the maps from the
shifts of the unit. -/
theorem hasFiniteHomology_iff_finite_unit_shift_hom {M : (QCoh S : SSet.{u + 1}) _⦋0⦌} {n : ℤ} :
    (∀ a, ((valueTuple S M y).obj a).toDGModule.HasFiniteHomology n) ↔
      Module.Finite (End ((𝟙_ (ColoursQCoh hm S))⟦n⟧))ᵐᵒᵖ
        ((𝟙_ (ColoursQCoh hm S))⟦n⟧ ⟶ (hoToColours hm S).obj (hoObj M)) := by
  obtain ⟨R, hR⟩ : ∃ R, (dgPoints.algebra S).app _ y = algebraVertex R :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  obtain ⟨σ, hσ, h⟩ := exists_ringHom_end_unit_shift (hm := hm) hy hR n
  obtain ⟨f, hf⟩ := h M
  have : RingHomSurjective σ := ⟨hσ⟩
  rw [valueTuple_eq_pointValue hR]
  exact (Iff.trans ⟨fun h => h (0 : Fin 1), fun h _ => h⟩
    (DGModule.hasFiniteHomology_iff_finite n)).trans (f.finite_iff_of_bijective hf)

/-- Finitely generated homology of the pullback of a sheaf to an affine prestack. -/
theorem hasFiniteHomology_iff_finite_unit_shift_hom_pullback {Y : Prestack k} (f : S ⟶ Y)
    {M : (QCoh Y : SSet.{u + 1}) _⦋0⦌} {n : ℤ} :
    (∀ a, ((valueTuple Y M ((dgPointsMap f).app _ y)).obj a).toDGModule.HasFiniteHomology n) ↔
      Module.Finite (End ((𝟙_ (ColoursQCoh hm S))⟦n⟧))ᵐᵒᵖ ((𝟙_ (ColoursQCoh hm S))⟦n⟧ ⟶
        (pullbackColourMap hm f).obj ((hoToColours hm Y).obj (hoObj M))) := by
  let e : hoToColours hm Y ⋙ pullbackColourMap hm f ≅ sheafPullback f ⋙ hoToColours hm S :=
    underlyingToColoursIso (C := qcohMonoidal hm Y) (D := qcohMonoidal hm S)
      (isSymMonFunctor_pullback hm f)
  rw [← valueTuple_pullback]
  exact (hasFiniteHomology_iff_finite_unit_shift_hom hy).trans (Module.Finite.equiv_iff
    ((preadditiveCoyonedaObj ((𝟙_ (ColoursQCoh hm S))⟦n⟧)).mapIso
      (e.app (hoObj M)).symm).toLinearEquiv)

/-- **The maps between the shifts of the unit** of an affine prestack are noetherian if the homology
of its algebra is finitely generated over a noetherian ring. -/
theorem isNoetherian_unit_shift_hom
    [IsNoetherianRing (algebraOf ((dgPoints.algebra S).app _ y)).1.zeroHomology]
    (h : ∀ n, (DGModule.self (algebraOf ((dgPoints.algebra S).app _ y)).1.obj).HasFiniteHomology n)
    (m n : ℤ) : IsNoetherian (End ((𝟙_ (ColoursQCoh hm S))⟦m⟧))ᵐᵒᵖ
      ((𝟙_ (ColoursQCoh hm S))⟦m⟧ ⟶ (𝟙_ (ColoursQCoh hm S))⟦n⟧) := by
  obtain ⟨R, hR, hA, h'⟩ : ∃ R : {R : CommDGAlgCat.{u} k // IsSemifree R},
      (dgPoints.algebra S).app _ y = algebraVertex R ∧ IsNoetherianRing R.1.zeroHomology ∧
        ∀ n, (DGModule.self R.1.obj).HasFiniteHomology n :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _, ‹_›, h⟩
  have := isNoetherianRing_end_unit_shift (hm := hm) hy m
  let _ : HasShift (hoFunctor.obj (QCoh S : SSet.{u + 1})) ℤ := hasShift_hoQCoh hm S
  let X : hoFunctor.obj (QCoh S : SSet.{u + 1}) := (hoObj (structureSheaf S))⟦n⟧
  let K : (QCoh S : SSet.{u + 1}) _⦋0⦌ := X.as.as
  obtain ⟨e⟩ : Nonempty ((hoToColours hm S).obj (hoObj (structureSheaf S)) ≅ 𝟙_ _) :=
    nonempty_objColour_iso_unit (C := qcohMonoidal hm S)
      ((isUnitVertex_structureSheaf S).isUnitObject (isSymmetricMonoidal_qcohProj hm S))
  obtain ⟨i⟩ := nonempty_shift_hoToColours_iso (hm := hm)
    ((isShift_iff (suspensionHoQCoh hm S) (isStableCategory_qcoh S) n (structureSheaf S) K).2
      ⟨Iso.refl _⟩)
  have hK : Module.Finite (End ((𝟙_ (ColoursQCoh hm S))⟦m⟧))ᵐᵒᵖ
      ((𝟙_ (ColoursQCoh hm S))⟦m⟧ ⟶ (hoToColours hm S).obj (hoObj K)) := by
    refine (hasFiniteHomology_iff_finite_unit_shift_hom hy).1 ?_
    rw [valueTuple_eq_pointValue hR]
    refine fun _ => (hasFiniteHomology_pointValue_shift_iff (suspensionHoQCoh hm S) hR n
      (hoObj (structureSheaf S)) m).2 ?_
    rw [show (hoObj (structureSheaf S) : hoFunctor.obj (QCoh S : SSet.{u + 1})).as.as =
      structureSheaf S from rfl, pointValue_structureSheaf hR, moduleOf_moduleObject]
    exact SemifreeModule.hasFiniteHomology_unit (h' _)
  let F := preadditiveCoyonedaObj ((𝟙_ (ColoursQCoh hm S))⟦m⟧)
  have : Module.Finite (End ((𝟙_ (ColoursQCoh hm S))⟦m⟧))ᵐᵒᵖ
    (F.obj ((hoToColours hm S).obj (hoObj K))) := hK
  exact isNoetherian_of_linearEquiv
    (F.mapIso (i.symm ≪≫ (shiftFunctor _ n).mapIso e)).toLinearEquiv

end SatakeTheory

end
