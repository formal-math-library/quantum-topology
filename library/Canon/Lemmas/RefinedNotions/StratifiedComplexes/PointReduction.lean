import Canon.AlgebraicGeometry.Perverse.Adic.Derived
import Canon.Lemmas.Algebra.Homology.SemifreeResolutionFunctor
import Canon.Lemmas.ComplementaryLemmas.FilteredImage.ExtendScalars
import Canon.Lemmas.RefinedNotions.KProjectiveResolution
import Canon.Lemmas.RefinedNotions.StratifiedComplexes.ConstantReduction
import Canon.Lemmas.RefinedNotions.StratifiedComplexes.PointEquivalence

/-!
# Derived reductions over a separably closed field

On the spectrum of a separably closed field the étale sheaves of modules are the modules, so they
have functorial K-projective resolutions. These give the derived reductions modulo the powers of an
ideal.

## Main definitions

* `RefinedNotions.StratifiedComplexes.pointReduction`
* `RefinedNotions.StratifiedComplexes.constantComplex`: the constant `I`-adic sheaf.
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry Scheme DerivedCategory
open ComplementaryLemmas.AdicSheaves

noncomputable section

namespace RefinedNotions.StratifiedComplexes

variable (Ω : Type u) [Field Ω] [IsSepClosed Ω]

/-- Étale sheaves of modules over a separably closed field have functorial K-projective
resolutions. -/
theorem exists_resolution_point (R : Type u) [CommRing R] :
    ∃ (P : CochainComplex (Sheaf (Spec (.of Ω)).smallEtaleTopology (ModuleCat.{u} R)) ℤ ⥤
      CochainComplex (Sheaf (Spec (.of Ω)).smallEtaleTopology (ModuleCat.{u} R)) ℤ)
      (ε : P ⟶ 𝟭 _), (∀ K, QuasiIso (ε.app K)) ∧ ∀ K, (P.obj K).IsKProjective :=
  have : (const Ω R).asEquivalence.functor.Additive := inferInstanceAs (const Ω R).Additive
  KProjective.exists_resolution (const Ω R).asEquivalence
    (CochainComplex.SemifreeResolution.augmentation R)
    (CochainComplex.SemifreeResolution.quasiIso_augmentation_app R)
    CochainComplex.SemifreeResolution.isKProjective_complex

instance isRightAdjoint_Qh_point (R : Type u) [CommRing R]
    [HasDerivedCategory.{w} (Sheaf (Spec (.of Ω)).smallEtaleTopology (ModuleCat.{u} R))] :
    (Qh (C := Sheaf (Spec (.of Ω)).smallEtaleTopology (ModuleCat.{u} R))).IsRightAdjoint :=
  let ⟨P, ε, hε, hP⟩ := exists_resolution_point Ω R
  isRightAdjoint_Qh fun K => ⟨P.obj K, ε.app K, hP K, hε K⟩

variable {R : Type u} [CommRing R] (I : Ideal R)

instance additive_extendScalars (n : ℕ) :
    (Sheaf.composeAndSheafify (Spec (.of Ω)).smallEtaleTopology
      (ModuleCat.extendScalars.{u, u, u} (adicTransition I n))).Additive :=
  ComplementaryLemmas.FilteredImage.additive_extendScalars _ _

variable [∀ n, HasDerivedCategory.{w}
  (Sheaf (Spec (.of Ω)).smallEtaleTopology (ModuleCat.{u} (adicCoeff I n)))]

/-- The derived reductions modulo the powers of an ideal over a separably closed field. -/
def pointReduction : AdicDerivedReduction (Spec (.of Ω)) I where
  functor n := kProjectiveDerived (Sheaf.composeAndSheafify (Spec (.of Ω)).smallEtaleTopology
    (ModuleCat.extendScalars.{u, u, u} (adicTransition I n)))
  counit _ := KProjective.counit _
  isLeftDerivedFunctor n :=
    let ⟨_, ε, hε, hP⟩ := exists_resolution_point Ω (adicCoeff I (n + 1))
    KProjective.isLeftDerivedFunctor _ ε hε hP
  additive _ := inferInstance

instance projective_const (R : Type u) [CommRing R] : Projective ((const Ω R).obj (.of R R)) :=
  (const Ω R).asEquivalence.toAdjunction.map_projective _ inferInstance

/-- The constant `I`-adic sheaf over a separably closed field. -/
def constantSystem : (pointReduction Ω I).Limit where
  obj n := (singleFunctor _ 0).obj ((const Ω (adicCoeff I n)).obj (.of _ (adicCoeff I n)))
  iso n := kProjectiveDerivedSingleIso _ _ ≪≫ (singleFunctor _ 0).mapIso
    (nonempty_extendScalars_constantSheaf_iso (adicTransition I n) _).some

/-- A locally constant sheaf in degree zero is a bounded constructible complex. -/
theorem etaleBoundedConstructible_singleFunctor {X : Scheme.{u}} {R : Type u} [CommRing R]
    [HasDerivedCategory.{w} (Sheaf X.smallEtaleTopology (ModuleCat.{u} R))]
    {F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)}
    (hF : F.IsLocallyConstantFinite) :
    etaleBoundedConstructible ((singleFunctor _ 0).obj F) := by
  refine ⟨⟨⟨0, inferInstanceAs (((singleFunctor _ 0).obj F).IsGE 0)⟩,
    ⟨0, inferInstanceAs (((singleFunctor _ 0).obj F).IsLE 0)⟩⟩, fun i =>
      isEtaleConstructible_of_isLocallyConstantFinite ?_⟩
  rcases lt_trichotomy i 0 with hi | rfl | hi
  · exact isLocallyConstantFinite_of_isZero (isZero_of_isGE _ 0 i hi)
  · exact isLocallyConstantFinite_of_iso ((singleFunctorCompHomologyFunctorIso _ 0).app F) hF
  · exact isLocallyConstantFinite_of_isZero (isZero_of_isLE _ 0 i hi)

/-- The constant `I`-adic sheaf as a bounded constructible complex. -/
def constantComplex : (pointReduction Ω I).BoundedConstructibleDerivedCategory where
  obj := constantSystem Ω I
  property := ⟨fun n => ⟨0, inferInstanceAs (((singleFunctor _ 0).obj
    ((const Ω (adicCoeff I n)).obj (.of _ (adicCoeff I n)))).IsLE 0)⟩,
      etaleBoundedConstructible_singleFunctor (isLocallyConstantFinite_constantSheaf _ _)⟩

end RefinedNotions.StratifiedComplexes
