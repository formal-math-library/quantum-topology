import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ChartModule
import Canon.Lemmas.MainEquivalence.Punctured.ExactUnits
import Canon.Lemmas.MainEquivalence.Punctured.LocalDevissage
import Canon.Lemmas.MainEquivalence.Punctured.LocalModules
import Canon.Lemmas.MainEquivalence.Punctured.OpenRestriction
import Canon.Lemmas.MainEquivalence.Punctured.Proofs.Homotopy
import Canon.Lemmas.MainEquivalence.Punctured.UnimodularCover
import Canon.Lemmas.MainEquivalence.Reducible.EtaleAdjunction

/-!
# Inverse image to the cover of a punctured space

Let `f₁, …, fₙ` be functions on a smooth affine scheme. Over the open set where `fᵢ` is invertible,
the spectrum of `UnimodularCover f` is a bundle of affine spaces, so inverse image of complexes of
modules over the operators is fully faithful on complexes that are extended from this open set. Up
to complexes that vanish where not all `fᵢ` do, all complexes are built from such ones.

## Main results

* `SatakeTheory.MainEquivalence.isIso_unit_extendAway`: complexes extended from an open set.
* `SatakeTheory.MainEquivalence.isZero_coverPullback`: complexes that vanish on the punctured space.
* `SatakeTheory.MainEquivalence.exists_trW_cover`: all complexes.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry Limits Triangulated
open DerivedGeometry.SmoothCrystals (inverseImage)
open SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

attribute [local instance] SmoothCrystals.functionsModule preservesFiniteLimits_inverseImage
  preservesFiniteColimits_inverseImage preservesFiniteLimits_etaleImage formallyEtale_away

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A] [Algebra.Smooth k A]

/-- Open sets are smooth over the field. -/
theorem smooth_away (r : A) : Algebra.Smooth k (Localization.Away r) :=
  have : Algebra.Smooth A (Localization.Away r) := Algebra.Smooth.of_isLocalization_Away r
  Algebra.Smooth.comp k A (Localization.Away r)

/-- The cover of a punctured space is smooth over the field. -/
theorem smooth_unimodularCover {n : ℕ} (f : Fin n → A) : Algebra.Smooth k (UnimodularCover f) :=
  Algebra.Smooth.comp k A (UnimodularCover f)

attribute [local instance] smooth_unimodularCover smooth_away

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

variable (k A) in
/-- Derived inverse image along a flat map is inverse image of all terms. -/
theorem nonempty_derivedPullback_iso (B : Type u) [CommRing B] [Algebra k B] [Algebra A B]
    [IsScalarTower k A B] [Module.Flat A B] [Algebra.Smooth k B] :
    Nonempty (derivedPullback (IsScalarTower.toAlgHom k A B) ≅
      (inverseImage k A B).mapDerivedCategory) := by
  obtain ⟨G, -, -, -, -, -, hG⟩ := exists_derivedInverseImage (k := k) A B
  obtain ⟨e⟩ := (isInverseImageAlong_derivedPullback (IsScalarTower.toAlgHom k A B)).nonempty_iso
    hG.isInverseImageAlong
  obtain ⟨e'⟩ := hG.nonempty_iso_mapDerivedCategory
  exact ⟨e ≪≫ e'⟩

variable {n : ℕ} (f : Fin n → A)

/-- Inverse image to the cover of the punctured space. -/
abbrev coverPullback : DerivedCategory (ModuleCat.{u} (differentialOperators k A)) ⥤
    DerivedCategory (ModuleCat.{u} (differentialOperators k (UnimodularCover f))) :=
  derivedPullback (IsScalarTower.toAlgHom k A (UnimodularCover f))

/-- Inverse images to the cover of complexes that are extended from an open set are extended from
its inverse image. -/
theorem isIso_awayAdjunction_unit_app (i : Fin n)
    (Y : DerivedCategory (ModuleCat.{u} (differentialOperators k (Localization.Away (f i))))) :
    IsIso ((awayAdjunction (algebraMap A (UnimodularCover f) (f i))).unit.app
      ((coverPullback f).obj ((extendAway (f i)).obj Y))) := by
  let F := inverseImage k A (UnimodularCover f)
  let G := etaleImage k A (Localization.Away (f i))
  obtain ⟨e⟩ := nonempty_derivedPullback_iso k A (UnimodularCover f)
  refine Adjunction.isIso_unit_mapDerived_app _ fun n => ?_
  refine (NatTrans.isIso_app_iff_of_iso _ ((DerivedCategory.homologyFunctor _ n).mapIso (e.app _) ≪≫
    (F.mapDerivedHomologyIso n).app _ ≪≫ F.mapIso ((G.mapDerivedHomologyIso n).app Y))).2 ?_
  refine isIso_inverseImageAdjunction_unit_app
    (Submonoid.powers (algebraMap A (UnimodularCover f) (f i))) ?_
  rintro _ ⟨m, rfl⟩
  change Function.Bijective fun x => algebraMap A (UnimodularCover f) (f i) ^ m • x
  rw [← map_pow]
  exact bijective_smul_inverseImage (bijective_smul_etaleImage (Submonoid.powers (f i)) ⟨m, rfl⟩ _)

variable [CharZero k]

/-- Where one of the functions is invertible, inverse image to the cover is fully faithful. -/
theorem exists_square_localization (i : Fin n) (A' B' : Type u) [CommRing A'] [Algebra k A']
    [Algebra A A'] [IsScalarTower k A A'] [CommRing B'] [Algebra k B']
    [Algebra (UnimodularCover f) B'] [IsScalarTower k (UnimodularCover f) B']
    [IsLocalization.Away (f i) A']
    [IsLocalization.Away (algebraMap A (UnimodularCover f) (f i)) B'] [Algebra.Smooth k A']
    [Algebra.Smooth k B'] :
    ∃ g : A' →ₐ[k] B', (derivedPullback g).Full ∧ (derivedPullback g).Faithful ∧
      Nonempty (derivedPullback (IsScalarTower.toAlgHom k A A') ⋙ derivedPullback g ≅
        coverPullback f ⋙ derivedPullback (IsScalarTower.toAlgHom k (UnimodularCover f) B')) := by
  obtain ⟨g, s, h, hg, hs, hh, h₁, h₀⟩ :=
    UnimodularCover.exists_contraction k f i (A' := A') (B' := B')
  obtain ⟨hF, hF'⟩ := full_and_faithful_derivedPullback_of_contraction hs hh h₁ h₀
  exact ⟨g, hF, hF', nonempty_derivedPullback_square hg⟩

/-- The same for restriction of complexes to open sets. -/
theorem exists_square_away (i : Fin n) :
    ∃ g : Localization.Away (f i) →ₐ[k]
        Localization.Away (algebraMap A (UnimodularCover f) (f i)),
      (derivedPullback g).Full ∧ (derivedPullback g).Faithful ∧
      Nonempty (restrictAway (f i) ⋙ derivedPullback g ≅
        coverPullback f ⋙ restrictAway (algebraMap A (UnimodularCover f) (f i))) := by
  have h := (exists_square_localization (k := k) f i (Localization.Away (f i))
    (Localization.Away (algebraMap A (UnimodularCover f) (f i)))).choose_spec
  have e₁ := (nonempty_derivedPullback_iso k A (Localization.Away (f i))).some
  have e₂ := (nonempty_derivedPullback_iso k (UnimodularCover f)
    (Localization.Away (algebraMap A (UnimodularCover f) (f i)))).some
  exact ⟨_, h.1, h.2.1, ⟨Functor.isoWhiskerRight e₁.symm _ ≪≫ h.2.2.some ≪≫
    Functor.isoWhiskerLeft _ e₂⟩⟩

/-- **Inverse image to the cover is fully faithful on complexes extended from an open set.** -/
theorem isIso_unit_extendAway (i : Fin n)
    (Y : DerivedCategory (ModuleCat.{u} (differentialOperators k (Localization.Away (f i))))) :
    IsIso ((directImageAdjunction (IsScalarTower.toAlgHom k A (UnimodularCover f))).unit.app
      ((extendAway (f i)).obj Y)) := by
  obtain ⟨g, _, _, ⟨e⟩⟩ := exists_square_away (k := k) f i
  have := isIso_awayAdjunction_unit_app f i Y
  have : IsIso ((awayAdjunction (f i)).unit.app ((extendAway (f i)).obj Y)) :=
    (awayAdjunction (f i)).isIso_unit_app_iff_mem_essImage.2 ((extendAway (f i)).obj_mem_essImage Y)
  exact (directImageAdjunction _).isIso_unit_app_of_square (awayAdjunction (f i))
    (awayAdjunction (algebraMap A (UnimodularCover f) (f i))) e _

variable {f} in
/-- **A complex that vanishes on the punctured space** does so on the cover. -/
theorem isZero_coverPullback {T : DerivedCategory (ModuleCat.{u} (differentialOperators k A))}
    (hT : ∀ i, IsZero ((restrictAway (f i)).obj T)) : IsZero ((coverPullback f).obj T) := by
  refine DerivedCategory.isZero_of_homology fun m => isZero_of_inverseImage
    (f := fun i => algebraMap A (UnimodularCover f) (f i)) ?_ fun i => ?_
  · rw [Ideal.eq_top_iff_one, ← UnimodularCover.sum_mul_coordinate]
    exact sum_mem fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · obtain ⟨g, _, _, ⟨e⟩⟩ := exists_square_away (k := k) f i
    exact (isZero_restrictAway_iff _ _).1
      (((derivedPullback g).map_isZero (hT i)).of_iso (e.app T).symm) m

/-- **Every complex maps to one on which inverse image to the cover is fully faithful**, with a
fibre that vanishes on the punctured space. -/
theorem exists_trW_cover (M : DerivedCategory (ModuleCat.{u} (differentialOperators k A))) :
    ∃ (T : DerivedCategory (ModuleCat.{u} (differentialOperators k A))) (φ : T ⟶ M),
      (invertibleAt (directImageAdjunction
        (IsScalarTower.toAlgHom k A (UnimodularCover f))).unit).trW φ ∧
      ∀ i, IsZero ((restrictAway (f i)).obj T) :=
  exists_trW_of_charts (fun i => awayAdjunction (f i))
    (fun i j _ h => isZero_restrictAway_extendAway (f i) (f j) h) _
    (fun i Y => isIso_unit_extendAway f i Y) M

end SatakeTheory.MainEquivalence

end
