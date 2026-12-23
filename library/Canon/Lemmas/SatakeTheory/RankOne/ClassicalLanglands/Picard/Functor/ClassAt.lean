import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.Descent.ZariskiSite
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.Functor.LocalClass

/-!
# Points of the rigidified Picard functor over an algebra

Over a `k`-algebra `R` the points of the rigidified Picard functor of a pointed curve are the
classes of bundles on two charts, identified when equal locally on `Spec R`.

## Main definitions

* `ClassicalLanglands.Picard.TwoChartCover.classAt`.

## Main results

* `TwoChartCover.classAt_eq_iff`, `classAt_surjective`, `map_classAt`, `classAt_injective`.
-/

universe u

open CategoryTheory AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry Opposite
open MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace SatakeTheory.RankOne.ClassicalLanglands.Picard.TwoChartCover

open SatakeTheory.RankOne _root_.ClassicalLanglands.Picard

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom)
  (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) {R : Type u} [CommRing R] [Algebra k R]

/-- The point of the rigidified Picard functor given by a class on the charts. -/
def classAt (a : C.toTwoChartCurve.BundleClass R) :
    (rigidifiedPicard x).obj (op (specOver k R)) :=
  classOf x (surjective_app_snd_left x) (C.bundleClass_surjective a).choose

theorem classAt_bundleClass (L : (X ⊗ specOver k R).left.LineBundle) :
    C.classAt x (C.bundleClass L) = classOf x (surjective_app_snd_left x) L :=
  (classOf_eq_classOf_iff x (surjective_app_snd_left x) _ _).2 (.of_iso
    ((C.bundleClass_eq_iff _ L).1 (C.bundleClass_surjective (C.bundleClass L)).choose_spec).some)

/-- Classes give one point exactly when they are equal locally on the base. -/
theorem classAt_eq_iff (a a' : C.toTwoChartCurve.BundleClass R) :
    C.classAt x a = C.classAt x a' ↔ ∀ p : PrimeSpectrum R, ∃ r, r ∉ p.asIdeal ∧
      TwoChartCurve.BundleClass.baseChange (Localization.Away r) a =
        TwoChartCurve.BundleClass.baseChange (Localization.Away r) a' := by
  obtain ⟨L, rfl⟩ := C.bundleClass_surjective a
  obtain ⟨L', rfl⟩ := C.bundleClass_surjective a'
  rw [classAt_bundleClass, classAt_bundleClass, classOf_eq_classOf_iff,
    C.isLocallyIsoOverBase_iff]

/-- Every point of the functor is given by a class. -/
theorem classAt_surjective :
    Function.Surjective (C.classAt x : C.toTwoChartCurve.BundleClass R → _) := fun q ↦ by
  obtain ⟨M, rfl⟩ := Quotient.exists_rep q
  exact ⟨C.bundleClass M.bundle, (C.classAt_bundleClass x _).trans
    (classOf_eq x (surjective_app_snd_left x) (L := M.bundle) M (.of_iso (Iso.refl _)))⟩

/-- The point of a class is natural. -/
theorem map_classAt (R' : Type u) [CommRing R'] [Algebra k R'] [Algebra R R']
    [IsScalarTower k R R'] (a : C.toTwoChartCurve.BundleClass R) :
    (rigidifiedPicard x).map (specOverMap (IsScalarTower.toAlgHom k R R')).op (C.classAt x a) =
      C.classAt x (TwoChartCurve.BundleClass.baseChange R' a) := by
  obtain ⟨L, rfl⟩ := C.bundleClass_surjective a
  rw [← C.bundleClass_pullback, classAt_bundleClass, classAt_bundleClass, classOf_pullback]

/-- Over a field a point determines the class. -/
theorem classAt_injective {K : Type u} [Field K] [Algebra k K] :
    Function.Injective (C.classAt x : C.toTwoChartCurve.BundleClass K → _) := fun a a' h ↦ by
  obtain ⟨r, hr, heq⟩ := (C.classAt_eq_iff x a a').1 h ⟨⊥, Ideal.isPrime_bot⟩
  have hr' : IsUnit (algebraMap K K r) := isUnit_iff_ne_zero.2 fun h0 ↦ hr (Ideal.mem_bot.2 h0)
  let : Algebra (Localization.Away r) K :=
    (IsLocalization.Away.lift r hr' : Localization.Away r →+* K).toAlgebra
  have : IsScalarTower K (Localization.Away r) K :=
    .of_algebraMap_eq fun z ↦ (IsLocalization.Away.lift_eq r _ z).symm
  have : IsScalarTower k (Localization.Away r) K := .of_algebraMap_eq fun z ↦ by
    rw [IsScalarTower.algebraMap_apply k K (Localization.Away r),
      ← IsScalarTower.algebraMap_apply K (Localization.Away r) K]
    rfl
  have h2 := congrArg (TwoChartCurve.BundleClass.baseChange K) heq
  rwa [TwoChartCurve.BundleClass.baseChange_baseChange,
    TwoChartCurve.BundleClass.baseChange_baseChange, C.baseChange_self, C.baseChange_self] at h2

end SatakeTheory.RankOne.ClassicalLanglands.Picard.TwoChartCover
