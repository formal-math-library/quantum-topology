import Canon.Lemmas.ClassicalLanglands.Picard.Bridge.PullbackClass
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.StackSplit.ClassOfBundle

/-!
# Local equality of classes over an affine base

Two line bundles on `X × Spec R` are isomorphic locally on `Spec R` exactly when their classes on
the two charts become equal over the localisations at elements generating the unit ideal.

## Main results

* `ClassicalLanglands.Picard.opensRange_specOverMap_away`.
* `ClassicalLanglands.Picard.TwoChartCover.baseChange_self`.
* `ClassicalLanglands.Picard.TwoChartCover.isLocallyIsoOverBase_iff`.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace SatakeTheory.RankOne.ClassicalLanglands.Picard

open _root_.ClassicalLanglands.Picard

variable {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R]

instance isOpenImmersion_specOverMap_away (r : R) :
    IsOpenImmersion (specOverMap (IsScalarTower.toAlgHom k R (Localization.Away r))).left :=
  IsOpenImmersion.of_isLocalization (S := Localization.Away r) r

/-- The localisation at `r` is the open subscheme where `r` does not vanish. -/
theorem opensRange_specOverMap_away (r : R) :
    (specOverMap (IsScalarTower.toAlgHom k R (Localization.Away r))).left.opensRange =
      PrimeSpectrum.basicOpen r :=
  Opens.ext (PrimeSpectrum.localization_away_comap_range (Localization.Away r) r)

/-- A morphism from an affine open subscheme containing a point factors, near the point, through a
localisation. -/
theorem exists_away_factor {U : Over (Spec (.of k))} (j : U ⟶ specOver k R)
    [IsOpenImmersion j.left] {q : PrimeSpectrum R} (hq : q ∈ j.left.opensRange) :
    ∃ r, r ∉ q.asIdeal ∧ ∃ a : specOver k (Localization.Away r) ⟶ U,
      a ≫ j = specOverMap (IsScalarTower.toAlgHom k R (Localization.Away r)) := by
  obtain ⟨_, ⟨r, rfl⟩, hqr, hle⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hq
      j.left.opensRange.2
  let m := specOverMap (IsScalarTower.toAlgHom k R (Localization.Away r))
  have hrange : Set.range m.left ⊆ Set.range j.left := fun y hy ↦
    hle ((congrArg (fun V : Opens (PrimeSpectrum R) ↦ (V : Set (PrimeSpectrum R)))
      (opensRange_specOverMap_away r)).le hy)
  refine ⟨r, hqr, Over.homMk (IsOpenImmersion.lift j.left m.left hrange) ?_,
    Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ hrange)⟩
  rw [← Over.w j, IsOpenImmersion.lift_fac_assoc]
  exact Over.w m

namespace TwoChartCover

open _root_.ClassicalLanglands.Picard.TwoChartCover

variable {X : Over (Spec (CommRingCat.of k))} [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
  (C : TwoChartCover X.hom)

include C in
/-- Pullback of classes along the identity. -/
theorem baseChange_self (a : C.toTwoChartCurve.BundleClass R) :
    TwoChartCurve.BundleClass.baseChange R a = a := by
  obtain ⟨L, rfl⟩ := C.bundleClass_surjective a
  rw [← C.bundleClass_pullback R L]
  refine (C.bundleClass_eq_iff _ L).2 ⟨(Scheme.Modules.pullbackCongr ?_).app L.1 ≪≫
    (Scheme.Modules.pullbackId _).app L.1⟩
  rw [show IsScalarTower.toAlgHom k R R = AlgHom.id k R from rfl, specOverMap_id, whiskerLeft_id,
    Over.id_left]

/-- Line bundles are isomorphic locally on the base exactly when their classes are equal locally
on the base. -/
theorem isLocallyIsoOverBase_iff (L L' : (X ⊗ specOver k R).left.LineBundle) :
    IsLocallyIsoOverBase L.1 L'.1 ↔ ∀ p : PrimeSpectrum R, ∃ r, r ∉ p.asIdeal ∧
      TwoChartCurve.BundleClass.baseChange (Localization.Away r) (C.bundleClass L) =
        TwoChartCurve.BundleClass.baseChange (Localization.Away r) (C.bundleClass L') := by
  refine ⟨fun h p ↦ ?_, fun h q ↦ ?_⟩
  · obtain ⟨U, j, hj, hq, ⟨e⟩⟩ := h p
    obtain ⟨r, hr, a, ha⟩ := exists_away_factor j hq
    refine ⟨r, hr, ?_⟩
    rw [← C.bundleClass_pullback, ← C.bundleClass_pullback, bundleClass_eq_iff]
    exact ⟨(Scheme.Modules.pullbackCongr (by rw [ha])).app L.1 ≪≫
      (pullbackWhiskerIso a j L.1).symm ≪≫
      (Scheme.Modules.pullback _).mapIso e ≪≫ pullbackWhiskerIso a j L'.1 ≪≫
      (Scheme.Modules.pullbackCongr (by rw [ha])).app L'.1⟩
  · obtain ⟨r, hr, heq⟩ := h q
    rw [← C.bundleClass_pullback, ← C.bundleClass_pullback, bundleClass_eq_iff] at heq
    refine ⟨_, specOverMap (IsScalarTower.toAlgHom k R (Localization.Away r)), inferInstance,
      ?_, heq⟩
    exact (opensRange_specOverMap_away (k := k) r).ge hr

end TwoChartCover

end SatakeTheory.RankOne.ClassicalLanglands.Picard
