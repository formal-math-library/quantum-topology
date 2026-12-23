import Canon.Lemmas.CategoryTheory.UniversalArrowShift
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeStable
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Frame.Proofs.Restriction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.CompactDegrees
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.CompactObjects
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.EquivalenceOnto
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.UnitComparison

/-!
# Maps out of compact crystals

A compact crystal on a smooth scheme has no maps from its high suspensions to the crystals whose
homology at the charts has a given upper bound, and how high does not depend on these crystals.  The
same holds for the compact half-twisted crystals that come from charts of the gerbe of square roots.

## Main results

* `SatakeTheory.CoarseFunctor.exists_forall_chartsVanish_hom_eq_zero`: smooth schemes.
* `SatakeTheory.CoarseFunctor.exists_forall_chartsVanish_halfTwisted_hom_eq_zero`: half-twisted
  crystals.
-/

noncomputable section

universe w v u

open AlgebraicGeometry CategoryTheory Limits Simplicial SSet InfinityCat Triangulated
  LanglandsStatement DerivedGeometry DerivedGeometry.Prestack LanglandsTheory
  LanglandsTheory.CrystalPoint
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open DerivedCategory (TStructure.t)
open DerivedGeometry.ClassicalPrestack (pointSpec)
open SatakeTheory.CoarseFunctor.Frame (pointRestriction)

namespace SatakeTheory.CoarseFunctor

/-- **Compact objects of the derived category of a Grothendieck abelian category** have no maps to
complexes in high degrees. -/
theorem exists_forall_isGE_hom_eq_zero_derivedCategory {C : Type u} [Category.{v} C] [Abelian C]
    [IsGrothendieckAbelian.{v} C] [HasDerivedCategory.{w} C] {K : DerivedCategory C}
    (hK : factorsFiniteSums.{v} _ K) : ∃ a, ∀ N : DerivedCategory C, N.IsGE a →
      ∀ f : K ⟶ N, f = 0 := by
  have : ((TStructure.t : TStructure (DerivedCategory C)).ge 0).IsClosedUnderColimitsOfShape
      (Discrete (ULift.{v} ℕ)) := ⟨fun N ⟨h⟩ => by
    refine TStructure.IsGE.ge (self := (DerivedCategory.isGE_iff N 0).2 fun i hi => ?_)
    exact (isColimitOfPreserves (DerivedCategory.homologyFunctor C i) h.isColimit).isZero_pt
      (Functor.isZero _ fun j => (DerivedCategory.isGE_iff _ 0).1 ⟨h.prop_diag_obj j⟩ i hi)⟩
  exact exists_forall_isGE_hom_eq_zero.{v} TStructure.t
    (fun N hN => DerivedCategory.isZero_of_forall_isGE N fun n => ⟨hN n⟩) hK

/-- Maps out of a shift vanish when those to the inverse shift do, which may be seen through a full
functor. -/
theorem hom_shift_eq_zero_of_full {A B : Type*} [Category* A] [Category* B] [HasZeroMorphisms A]
    [Preadditive B] [HasShift B ℤ] [∀ n : ℤ, (shiftFunctor B n).Additive] (F : A ⥤ B) [F.Full]
    [F.PreservesZeroMorphisms] {K L : A} {M N : B} {i : ℤ} (e : F.obj K ≅ M)
    (j : N⟦-i⟧ ≅ F.obj L) (h : ∀ g : K ⟶ L, g = 0) (f : M⟦i⟧ ⟶ N) : f = 0 := by
  have h₀ (g : M ⟶ N⟦-i⟧) : g = 0 := by
    obtain ⟨g', hg⟩ := F.map_surjective (e.hom ≫ g ≫ j.hom)
    rw [h g', F.map_zero] at hg
    exact (cancel_mono j.hom).1 ((cancel_epi e.hom).1 (by rw [← hg, zero_comp, comp_zero]))
  refine (shiftFunctor _ (-i)).map_injective ((cancel_epi (shiftShiftNeg M i).inv).1 ?_)
  exact (h₀ _).trans (h₀ _).symm

variable {k : Type u} [Field k] [CharZero k]

/-- **High suspensions of a compact crystal** on a smooth scheme have no maps to crystals with
bounded homology at the charts. -/
theorem exists_forall_chartsVanish_hom_eq_zero {X : (smoothSeparatedFiniteType k).FullSubcategory}
    {M : StableHomotopy (isStableCategory_qcoh (schemePrestack X.obj).deRham)}
    (hM : factorsFiniteSums.{u} _ M) (c : ℤ) :
    ∃ b : ℤ, ∀ N : StableHomotopy (isStableCategory_qcoh (schemePrestack X.obj).deRham),
      (∀ n, c < n → ChartsVanish N.as.as n) → ∀ i, b < i → ∀ f : M⟦i⟧ ⟶ N, f = 0 := by
  have := X.property.1
  have := SmoothCrystals.isNoetherian_of_smoothSeparatedFiniteType X.property
  let hC := isStableCategory_qcoh (schemePrestack X.obj).deRham
  let := HasDerivedCategory.standard (DModule X.obj)
  obtain ⟨E, hE, -⟩ := exists_isCrystalComparison_unit X
  let F : DerivedCategory (DModule X.obj) ⥤ StableHomotopy hC := E
  have : F.IsEquivalence := hE.isEquivalence
  have : HasCoproducts.{u} (StableHomotopy hC) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (isCocomplete_qcoh _)
  have : F.Additive := Functor.additive_of_preserves_binary_products F
  let K := F.objPreimage M
  let e : F.obj K ≅ M := F.objObjPreimageIso M
  obtain ⟨a, ha⟩ := exists_forall_isGE_hom_eq_zero_derivedCategory (K := K)
    (factorsFiniteSums_of_fullyFaithful (F := F) ((factorsFiniteSums.{u} _).prop_of_iso e.symm hM))
  refine ⟨a + c, fun N hN i hi f => ?_⟩
  have hN' : (F.objPreimage N).IsGE (-c) := (DerivedCategory.isGE_iff _ _).2 fun j hj => by
    have h := (hE.chartsVanish_iff (F.objObjPreimageIso N) (-j)).1 (hN _ (by lia))
    rwa [neg_neg] at h
  have : ((F.objPreimage N)⟦-i⟧).IsGE a := by
    have := TStructure.t.isGE_shift (F.objPreimage N) (-c) (-i) (-c + i) (by lia)
    exact TStructure.t.isGE_of_ge _ a (-c + i) (by lia)
  obtain ⟨j⟩ : Nonempty (N⟦-i⟧ ≅ F.obj ((F.objPreimage N)⟦-i⟧)) :=
    letI := suspensionHasShift hC
    (isShift_iff (suspensionShiftIso hC) hC (-i) _ _).1
      (hE.isShift (Iso.refl _) (F.objObjPreimageIso N) (Iso.refl (E.obj _)))
  exact hom_shift_eq_zero_of_full F e j (ha _ this) f

/-- Maps out of the suspensions of the value of a left adjoint vanish when those out of its argument
do. -/
theorem hom_shift_eq_zero_of_isUniversalArrowTo {A B : Type*} [Category* A] [Category* B]
    [HasZeroMorphisms A] [HasZeroMorphisms B] [HasShift A ℤ] [HasShift B ℤ] {F : A ⥤ B}
    [F.CommShift ℤ] {M : B} {N : A} {η : M ⟶ F.obj N} (hη : F.IsUniversalArrowTo η) {i : ℤ} {L : A}
    (h : ∀ g : M⟦i⟧ ⟶ F.obj L, g = 0) (f : N⟦i⟧ ⟶ L) : f = 0 :=
  (hη.shift i L).1 ((h _).trans (h _).symm)

/-- Maps out of the suspensions of a summand vanish when those out of the object do. -/
theorem hom_shift_eq_zero_of_retract {A B : Type*} [Category* A] [Category* B]
    [HasZeroMorphisms A] [HasZeroMorphisms B] [HasShift A ℤ] [HasShift B ℤ] {F : A ⥤ B}
    [F.CommShift ℤ] [F.Faithful] {M : B} {N L : A} (r : Retract (F.obj N) M) {i : ℤ}
    (h : ∀ g : M⟦i⟧ ⟶ F.obj L, g = 0) (f : N⟦i⟧ ⟶ L) : f = 0 :=
  F.map_injective ((cancel_epi ((F.commShiftIso i).inv.app N)).1
    ((cancel_epi ((shiftFunctor B i).map r.r)).1 ((h _).trans (h _).symm)))

variable {V : ClassicalPrestack k} {L : StackLine V} {w : (squareRootGerbe L).obj}
  [Algebra.Smooth k ((squareRootGerbe L).p.obj w)]

/-- **High suspensions of the compact generators of half-twisted crystals** have no maps to crystals
with bounded homology at the charts of the points where the generators come from. -/
theorem exists_forall_chartsVanish_halfTwisted_hom_eq_zero
    {M : (QCoh (schemeDeRham (pointSpec w)) : SSet.{u + 1}) _⦋0⦌}
    (hM : SSet.IsCardinalCompact.{u} Cardinal.aleph0 M)
    {B : (QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌}
    {e : Edge M ((pointRestriction (squareRootGerbe L) w).app _ B)} (he : IsUniversalArrow _ e)
    {A : StableHomotopy (isStableCategory_halfTwisted L)} (r : Retract (hoObj A.as.as.1) (hoObj B))
    (c : ℤ) :
    ∃ b : ℤ, ∀ N : StableHomotopy (isStableCategory_halfTwisted L),
      (∀ n, c < n → ChartsVanish (X := pointSpec w)
        ((pointRestriction (squareRootGerbe L) w).app _ N.as.as.1) n) →
        ∀ i, b < i → ∀ f : A⟦i⟧ ⟶ N, f = 0 := by
  have h : Smooth (pointSpec w).hom := (HasRingHomProperty.Spec_iff (P := @Smooth)).2
    ((RingHom.smooth_algebraMap (R := k) (S := (squareRootGerbe L).p.obj w)).2 inferInstance)
  let X : (smoothSeparatedFiniteType k).FullSubcategory := ⟨pointSpec w, h,
    inferInstanceAs (IsSeparated (Spec.map _)), inferInstanceAs (QuasiCompact (Spec.map _))⟩
  let hX := isStableCategory_qcoh (schemePrestack X.obj).deRham
  let hQ := isStableCategory_qcoh (squareRootGerbe L).deRham
  have : Quasicategory (QCoh (schemeDeRham (pointSpec w)) : SSet.{u + 1}) := hX.quasicategory
  have := hQ.quasicategory
  let F : StableHomotopy hQ ⥤ StableHomotopy hX :=
    StableHomotopy.map hQ hX (pointRestriction (squareRootGerbe L) w)
  let J : StableHomotopy (isStableCategory_halfTwisted L) ⥤ StableHomotopy hQ :=
    StableHomotopy.map _ hQ (halfTwisted L).ι
  obtain ⟨_, -⟩ : ∃ _ : F.CommShift ℤ, F.IsTriangulated :=
    StableHomotopy.exists_isTriangulated_map.{u, u + 1}
      (preservesSmallColimits_underlyingPullback_field _)
  obtain ⟨_, -⟩ : ∃ _ : J.CommShift ℤ, J.IsTriangulated :=
    StableHomotopy.exists_isTriangulated_map.{u, u + 1} (preservesSmallColimits_halfTwisted_ι L)
  have : J.Faithful := (OneLabel.full_faithful_fullSubcomplex_ι _).2
  let M' : StableHomotopy hX := hoObj M
  let B' : StableHomotopy hQ := hoObj B
  let η : M' ⟶ F.obj B' := SSet.Truncated.HomotopyCategory.homMk e.toTruncated
  have hη : F.IsUniversalArrowTo η := fun N => he.bijective_homMk N.as.as
  obtain ⟨b, hb⟩ := exists_forall_chartsVanish_hom_eq_zero (X := X) (M := M')
    ((StableHomotopy.isCardinalCompact_iff (isCocomplete_qcoh _) M).1 hM) c
  exact ⟨b, fun N hN i hi f => hom_shift_eq_zero_of_retract (F := J) (M := B') r
    (hom_shift_eq_zero_of_isUniversalArrowTo hη (hb (F.obj (J.obj N)) hN i hi)) f⟩

end SatakeTheory.CoarseFunctor

end
