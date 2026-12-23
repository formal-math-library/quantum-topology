import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.ChartCohomology
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.SectionValues

/-!
# Maps of derived inverse images are determined along maps of algebras

Let `m, n : R ⟶ S` be smooth maps of smooth algebras, with maps `e : S ⟶ T`. A map from the derived
inverse image of a projective module along `n` to that of a module `M` along `m` is zero if it is
zero along the maps `e`, under the conditions of `SmoothCrystals.eq_zero_of_forall_value`.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct DerivedGeometry DerivedGeometry.SmoothCrystals PointModels
open CochainComplex

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {R S : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R] [CommRing S] [Algebra k S]

/-- Along a flat map the derived inverse image of a module is its inverse image. -/
theorem nonempty_single_iso [Algebra R S] [IsScalarTower k R S] [Module.Flat R S]
    {G : DerivedCategory (ModuleCat.{u} (differentialOperators k R)) ⥤
      DerivedCategory (ModuleCat.{u} (differentialOperators k S))}
    (hG : IsDerivedInverseImage k R S G) (M : ModuleCat.{u} (differentialOperators k R)) :
    Nonempty (G.obj ((DerivedCategory.singleFunctor _ 0).obj M) ≅
      (DerivedCategory.singleFunctor _ 0).obj ((inverseImage k R S).obj M)) := by
  obtain ⟨_, _⟩ := SmoothCrystals.preservesFiniteLimits_colimits_inverseImage (k := k)
    (R := R) (S := S)
  obtain ⟨d⟩ := IsDerivedInverseImage.nonempty_iso_mapDerivedCategory hG
  exact ⟨d.app _ ≪≫ ((inverseImage k R S).mapDerivedCategorySingleFunctor 0).app M⟩

variable [Algebra.Smooth k S]

/-- Along a smooth map the derived inverse image of a projective module is a module without higher
derived inverse images. -/
theorem exists_single_iso {n : R →ₐ[k] S} (hn : n.toRingHom.Smooth)
    (P : ModuleCat.{u} (differentialOperators k R)) [Projective P] :
    ∃ A : ModuleCat.{u} (differentialOperators k S),
      Nonempty ((derivedPullback n).obj ((DerivedCategory.singleFunctor _ 0).obj P) ≅
        (DerivedCategory.singleFunctor _ 0).obj A) ∧
      ∀ (T : Type u) [CommRing T] [Algebra k T] [Algebra.Smooth k T] [Algebra S T]
        [IsScalarTower k S T], QuasiIso ((inverseImageComplexes k S T).map
          ((SemifreeResolution.augmentation (differentialOperators k S)).app
            ((CochainComplex.singleFunctor _ 0).obj A))) := by
  let := n.toRingHom.toAlgebra
  have : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq fun c => (n.commutes c).symm
  have : Algebra.Smooth R S := hn
  have : Module.Flat R S := inferInstance
  exact ⟨(inverseImage k R S).obj P, nonempty_single_iso (isInverseImageAlong_derivedPullback n) P,
    fun T => quasiIso_map_augmentation_single P⟩

attribute [local instance] functionsModule

/-- **A map to an inverse image that is zero along maps of algebras is zero.** -/
theorem eq_zero_of_map_derivedPullback [Algebra R S] [IsScalarTower k R S] [Algebra.Smooth R S]
    {n : R →ₐ[k] S} (hn : n.toRingHom.Smooth) {J : Type*} {T : J → Type u} [∀ j, CommRing (T j)]
    [∀ j, Algebra k (T j)] [∀ j, Algebra.Smooth k (T j)] (e : ∀ j, S →ₐ[k] T j)
    (he : ∀ j, ((e j).toRingHom.comp (algebraMap R S)).Flat) {I : Ideal R}
    (hI : (I.map (algebraMap R S)).IsRadical)
    (hE : ∀ q ∈ (I.map (algebraMap R S)).minimalPrimes, ∃ j, q.map (e j) ≠ ⊤)
    {M : ModuleCat.{u} (differentialOperators k R)}
    (hM : ∀ c : M, ∃ n : ℕ, ∀ a ∈ I ^ n, a • c = 0) {ι : Type*}
    (ψ : Submodule.torsionBySet R M I →ₗ[R] ι →₀ R ⧸ I) (hψ : Function.Injective ψ)
    {P : ModuleCat.{u} (differentialOperators k R)} [Projective P]
    {G : DerivedCategory (ModuleCat.{u} (differentialOperators k R)) ⥤
      DerivedCategory (ModuleCat.{u} (differentialOperators k S))}
    (hG : IsDerivedInverseImage k R S G)
    (α : (derivedPullback n).obj ((DerivedCategory.singleFunctor _ 0).obj P) ⟶
      G.obj ((DerivedCategory.singleFunctor _ 0).obj M))
    (hα : ∀ j, (derivedPullback (e j)).map α = 0) : α = 0 := by
  obtain ⟨A, ⟨i⟩, hA⟩ := exists_single_iso hn P
  obtain ⟨j⟩ := nonempty_single_iso hG M
  obtain ⟨a, ha⟩ := (DerivedCategory.singleFunctor _ 0).map_surjective (i.inv ≫ α ≫ j.hom)
  have h0 : a = 0 := by
    have := Algebra.FiniteType.isNoetherianRing k R
    let (j : J) : Algebra R (T j) := ((e j).toRingHom.comp (algebraMap R S)).toAlgebra
    have (j : J) : Module.Flat R (T j) := he j
    have (j : J) : IsNoetherianRing (T j ⊗[R] S) :=
      have := Algebra.FiniteType.isNoetherianRing k (T j)
      Algebra.FiniteType.isNoetherianRing (T j) (T j ⊗[R] S)
    refine eq_zero_of_forall_value (fun j => { e j with commutes' := fun _ => rfl }) hI hE hM ψ hψ
      a fun l z => ?_
    let := (e l).toRingHom.toAlgebra
    have : IsScalarTower R S (T l) := IsScalarTower.of_algebraMap_eq fun r => rfl
    have : IsScalarTower k S (T l) := IsScalarTower.of_algebraMap_eq fun r =>
      ((e l).commutes r).symm
    refine jet_one_eq_zero_of_map_eq_zero (inverseImage_map_eq_zero a (hA (T l))
      (isInverseImageAlong_derivedPullback (e l)) ?_) z
    rw [ha, Functor.map_comp, Functor.map_comp, hα l, Limits.zero_comp, Limits.comp_zero]
  rw [h0, Functor.map_zero] at ha
  exact (cancel_epi i.inv).1 ((cancel_mono j.hom).1 (by
    rw [Category.assoc, ← ha, Limits.comp_zero, Limits.zero_comp]))

end SatakeTheory.CoarseFunctor.Joint
