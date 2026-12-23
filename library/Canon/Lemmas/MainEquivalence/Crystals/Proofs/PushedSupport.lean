import Canon.Lemmas.MainEquivalence.Truncation.Proofs.OpenVanishing
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.ChartBaseChange

/-!
# Pointwise pushforward and crystals that vanish over a class of points

Let pushforward of crystals along a morphism of prestacks in groupoids be pointwise, and let a class
of points of the target be closed under maps.  Pushforward keeps the crystals that vanish over the
class.  So pullback keeps the crystals that have no maps to them.

## Main definitions

* `SatakeTheory.MainEquivalence.pullbackCrystals`: pullback of crystals, on homotopy categories.
* `SatakeTheory.MainEquivalence.restrictCrystals`: restriction of crystals to a class of points.

## Main results

* `SatakeTheory.MainEquivalence.isZero_restrictCrystals_of_couniversal`: pushforward.
* `SatakeTheory.MainEquivalence.leftOrthogonal_kernel_pullbackCrystals`: pullback.
-/

universe u

open CategoryTheory Limits SSet DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (underlyingPullback isStableCategory_qcoh)

namespace SatakeTheory.MainEquivalence

section Part

variable {k : Type u} [CommRing k] {X Y : ClassicalPrestack k}
  (π : Y.toBasedCategory ⥤ᵇ X.toBasedCategory) (O : ObjectProperty X.obj)
  (hO : ∀ {a b : X.obj}, (a ⟶ b) → O a → O b)

/-- The part of a prestack over a class of points. -/
abbrev partOver : ClassicalPrestack k :=
  restrictPoints Y (fun b => O (π.obj b)) fun f => hO (π.map f)

/-- The morphism between the parts of two prestacks over a class of points. -/
abbrev partOverMap : (partOver π O hO).toBasedCategory ⥤ᵇ (restrictPoints X O hO).toBasedCategory :=
  restrictPointsLift ((restrictPointsι Y (fun b => O (π.obj b)) fun f => hO (π.map f)).comp π)
    fun z => z.property

/-- The part of a prestack over a class of points is pulled back. -/
theorem isPullback_pointsMap_partOverMap : IsPullback
    (pointsMap (restrictPointsι Y (fun b => O (π.obj b)) fun f => hO (π.map f)))
    (pointsMap (partOverMap π O hO)) (pointsMap π) (pointsMap (restrictPointsι X O hO)) := by
  refine .of_forall_isPullback_app fun n => (Limits.Types.isPullback_iff _ _ _ _).2
    ⟨rfl, ?_, fun σ σ' e => ?_⟩
  · rintro σ σ' ⟨e, -⟩
    have := mono_pointsMap_restrictPointsι (X := Y) (P := fun b => O (π.obj b))
      (hP := fun f => hO (π.map f))
    exact (mono_iff_injective ((pointsMap (restrictPointsι Y _ _)).app n)).1 inferInstance e
  · let ρ : ComposableArrows Y.obj n.unop.len := σ
    let ρ' : ComposableArrows O.FullSubcategory n.unop.len := σ'
    have e' : ρ ⋙ π.toFunctor = ρ' ⋙ O.ι := e
    have hρ : ∀ i, O (π.obj (ρ.obj i)) := fun i => Functor.congr_obj e' i ▸ (ρ'.obj i).property
    refine ⟨ObjectProperty.lift (fun b => O (π.obj b)) ρ hρ, rfl, ?_⟩
    have := mono_pointsMap_restrictPointsι (X := X) (P := O) (hP := hO)
    exact (mono_iff_injective ((pointsMap (restrictPointsι X O hO)).app n)).1 inferInstance e

end Part

variable {k : Type u} [Field k] [CharZero k] {X Y : ClassicalPrestack k}

/-- Pullback of crystals along a morphism of prestacks in groupoids, on homotopy categories. -/
noncomputable abbrev pullbackCrystals (π : Y.toBasedCategory ⥤ᵇ X.toBasedCategory) :
    StableHomotopy (isStableCategory_qcoh X.deRham) ⥤
      StableHomotopy (isStableCategory_qcoh Y.deRham) :=
  StableHomotopy.map _ _ (underlyingPullback (deRhamMap π))

/-- Restriction of crystals to a class of points. -/
noncomputable abbrev restrictCrystals (O : ObjectProperty X.obj)
    (hO : ∀ {a b : X.obj}, (a ⟶ b) → O a → O b) :
    StableHomotopy (isStableCategory_qcoh X.deRham) ⥤
      StableHomotopy (isStableCategory_qcoh (restrictPoints X O hO).deRham) :=
  pullbackCrystals (restrictPointsι X O hO)

variable {π : Y.toBasedCategory ⥤ᵇ X.toBasedCategory} (hπ : SSet.leftFibrations (pointsMap π))
  (hP : Prestack.HasPointwisePushforward (deRhamMap π)) {O : ObjectProperty X.obj}
  (hO : ∀ {a b : X.obj}, (a ⟶ b) → O a → O b)

include hπ hP in
/-- Pushforward of crystals, if it is pointwise, keeps those that vanish over a class of points. -/
theorem exists_couniversal_crystals (W : StableHomotopy (isStableCategory_qcoh Y.deRham)) :
    ∃ (M : StableHomotopy (isStableCategory_qcoh X.deRham)) (ε : (pullbackCrystals π).obj M ⟶ W),
      (∀ N, Function.Bijective fun φ : N ⟶ M => (pullbackCrystals π).map φ ≫ ε) ∧
        (IsZero ((restrictCrystals (fun b => O (π.obj b)) fun f => hO (π.map f)).obj W) →
          IsZero ((restrictCrystals O hO).obj M)) := by
  have := quasicategory_dgAlgebra k
  have w : deRhamMap (restrictPointsι Y (fun b => O (π.obj b)) fun f => hO (π.map f)) ≫
      deRhamMap π = deRhamMap (partOverMap π O hO) ≫ deRhamMap (restrictPointsι X O hO) := rfl
  obtain ⟨M, ε, hε, h⟩ := CoarseFunctor.exists_couniversal_of_leftFibration
    (leftFibrations_points_deRhamMap _ hπ) hP (Prestack.isPullback_dgPointsMap_of_points
      (isPullback_points_deRhamMap (isPullback_pointsMap_partOverMap π O hO) w) w) w W
  exact ⟨M, ε, hε, fun hW => (IsZero.iff_id_eq_zero _).2 ((h _).1 (hW.eq_of_tgt _ _))⟩

include hπ hP in
/-- **Pushforward keeps the crystals that vanish over a class of points**, if it is pointwise. -/
theorem isZero_restrictCrystals_of_couniversal {W : StableHomotopy (isStableCategory_qcoh Y.deRham)}
    (hW : IsZero ((restrictCrystals (fun b => O (π.obj b)) fun f => hO (π.map f)).obj W))
    {M : StableHomotopy (isStableCategory_qcoh X.deRham)} {ε : (pullbackCrystals π).obj M ⟶ W}
    (hε : ∀ N, Function.Bijective fun φ : N ⟶ M => (pullbackCrystals π).map φ ≫ ε) :
    IsZero ((restrictCrystals O hO).obj M) := by
  obtain ⟨M', ε', hε', h⟩ := exists_couniversal_crystals hπ hP hO W
  obtain ⟨s, hs⟩ := (hε' M).2 ε
  obtain ⟨t, ht⟩ := (hε M').2 ε'
  dsimp only at hs ht
  exact (h hW).of_iso ((restrictCrystals O hO).mapIso ⟨s, t, (hε M).1 (by simp [ht, hs]),
    (hε' M').1 (by simp [ht, hs])⟩)

include hπ hP in
/-- **Pullback keeps the crystals without maps to those that vanish over a class of points**, if
pushforward is pointwise. -/
theorem leftOrthogonal_kernel_pullbackCrystals
    {A : StableHomotopy (isStableCategory_qcoh X.deRham)}
    (hA : (restrictCrystals O hO).kernel.leftOrthogonal A) :
    (restrictCrystals (fun b => O (π.obj b)) fun f => hO (π.map f)).kernel.leftOrthogonal
      ((pullbackCrystals π).obj A) := fun W φ hW => by
  obtain ⟨M, ε, hε, h⟩ := exists_couniversal_crystals hπ hP hO W
  obtain ⟨s, rfl⟩ := (hε A).2 φ
  obtain ⟨t, ht⟩ := (hε A).2 0
  exact (congrArg (fun φ => (pullbackCrystals π).map φ ≫ ε)
    ((hA s (h hW)).trans (hA t (h hW)).symm)).trans ht

end SatakeTheory.MainEquivalence
