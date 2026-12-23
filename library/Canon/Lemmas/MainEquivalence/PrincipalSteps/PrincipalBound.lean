import Canon.Lemmas.MainEquivalence.AffineImages.LowerBound
import Canon.Lemmas.MainEquivalence.AffineImages.PrincipalOpen
import Canon.Lemmas.MainEquivalence.PrincipalSteps.Localizations
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.SmallFamily

/-!
# Lower bounds from finitely many principal open sets

Let `Q` be a complex of modules over the differential operators of a smooth algebra without maps to
the complexes that are zero on `N` principal open sets.  If `Q` lies in degrees at least `a` on
these sets, it lies in degrees at least `a - (N - 1)`.

## Main results

* `SatakeTheory.MainEquivalence.isGE_of_away`
-/

universe w u

noncomputable section

open CategoryTheory Limits DerivedCategory DerivedGeometry DerivedGeometry.SmoothCrystals
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Spencer
open scoped TensorProduct

namespace SatakeTheory.MainEquivalence

attribute [local instance] functionsModule

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]

/-- Modules that are zero on an open set remain so when they are extended from another one. -/
theorem isZero_inverseImage_etaleImage [∀ n, Module.Finite R (PrincipalParts k R n)]
    [∀ n, Module.Projective R (PrincipalParts k R n)] {A B : Type u} [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra R A] [Algebra R B] [IsScalarTower k R A]
    [IsScalarTower k R B] [Algebra.FormallyEtale R A]
    {M : ModuleCat.{u} (differentialOperators k R)} (hM : IsZero ((inverseImage k R B).obj M)) :
    IsZero ((inverseImage k R B).obj ((etaleImage k R A).obj ((inverseImage k R A).obj M))) := by
  have : Subsingleton (B ⊗[R] M) := by
    have := ModuleCat.subsingleton_of_isZero hM
    exact (inverseImageFunctions M).symm.subsingleton
  let e := LinearEquiv.lTensor B (etaleImageInverseImage A M) ≪≫ₗ TensorProduct.leftComm R B A M
  have : Subsingleton ((inverseImage k R B).obj
      ((etaleImage k R A).obj ((inverseImage k R A).obj M))) :=
    (inverseImageFunctions _).toEquiv.subsingleton_congr.2 e.toEquiv.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

variable [Algebra ℚ k] [Algebra.Smooth k R] [IsNoetherianRing (differentialOperators k R)]
  [HasDerivedCategory.{w} (ModuleCat.{u} (differentialOperators k R))] {ι : Type*} [Finite ι]
  {S : ι → Type u} [∀ i, CommRing (S i)] [∀ i, Algebra k (S i)] [∀ i, Algebra R (S i)]
  [∀ i, IsScalarTower k R (S i)] (f : ι → R) [∀ i, IsLocalization.Away (f i) (S i)]

include f in
/-- **Lower bounds from finitely many principal open sets.** -/
theorem isGE_of_away {Q : DerivedCategory (ModuleCat.{u} (differentialOperators k R))} {a : ℤ}
    (hQ : ∀ i, ∀ n < a, IsZero ((inverseImage k R (S i)).obj ((homologyFunctor _ n).obj Q)))
    (hQ' : ∀ K, (∀ i n, IsZero ((inverseImage k R (S i)).obj ((homologyFunctor _ n).obj K))) →
      ∀ φ : Q ⟶ K, φ = 0) : Q.IsGE (a + 1 - Nat.card ι) := by
  have (i : ι) : Algebra.Etale R (S i) := .of_isLocalizationAway (f i)
  have (i : ι) : Module.Flat R (S i) := IsLocalization.flat (S i) (.powers (f i))
  let L (i : ι) := inverseImage k R (S i)
  let E (i : ι) := etaleImage k R (S i)
  let adj (i : ι) : L i ⊣ E i := inverseImageAdjunction k R (S i)
  have hL (i : ι) := preservesFiniteLimits_colimits_inverseImage (k := k) (R := R) (S := S i)
  have (i : ι) : PreservesFiniteLimits (L i) := (hL i).1
  have (i : ι) : PreservesFiniteColimits (L i) := (hL i).2
  have (i : ι) : PreservesLimitsOfSize.{0, 0} (E i) := (adj i).rightAdjoint_preservesLimits
  have (i : ι) := PreservesLimitsOfSize.preservesFiniteLimits (E i)
  have (i : ι) : (E i).Full := full_etaleImage (.powers (f i))
  have (i : ι) : (E i).Faithful := inferInstance
  have (i : ι) : (E i).Additive := inferInstance
  have (i : ι) : PreservesFiniteColimits (E i) := inferInstance
  let _ (i : ι) := HasDerivedCategory.standard (ModuleCat.{u} (differentialOperators k (S i)))
  have (i : ι) : IsIso (adj i).mapDerived.counit := isIso_mapDerived_counit (adj i)
  have (i : ι) := (adj i).mapDerived.fullyFaithfulROfIsIsoCounit.full
  have (i : ι) := (adj i).mapDerived.fullyFaithfulROfIsIsoCounit.faithful
  let T (i : ι) := (L i).mapDerivedCategory ⋙ (E i).mapDerivedCategory
  let e (i : ι) (n : ℤ) (K) : (homologyFunctor _ n).obj ((T i).obj K) ≅
      (E i).obj ((L i).obj ((homologyFunctor _ n).obj K)) :=
    ((E i).mapDerivedHomologyIso n).app _ ≪≫ (E i).mapIso (((L i).mapDerivedHomologyIso n).app K)
  have hT {i : ι} {K} (h : IsZero ((T i).obj K)) (n : ℤ) :
      IsZero ((L i).obj ((homologyFunctor _ n).obj K)) :=
    (IsZero.iff_id_eq_zero _).2 <| (E i).map_injective <|
      (((homologyFunctor _ n).map_isZero h).of_iso (e i n K).symm).eq_of_src _ _
  obtain ⟨I, φ, hI, hI', hφ⟩ := exists_hom_mono_homology_lt Q (a + 1 - Nat.card ι)
  have : Fintype ι := Fintype.ofFinite ι
  have hφ₀ : φ = 0 := by
    let P (K : DerivedCategory (ModuleCat.{u} (differentialOperators k R))) : Prop :=
      (∀ j, Injective ((homologyFunctor _ j).obj K)) ∧ K.IsLE (a - Nat.card ι)
    refine Triangulated.eq_zero_of_localizations TStructure.t (fun i => (adj i).mapDerived.unit)
      (fun i K => ?_) (fun i j K h => ?_) (fun i => ?_) (fun K hK => hQ' K fun i => hT (hK i))
      Finset.univ (S := P) (fun i K hK => ⟨fun n => ?_, ?_⟩) (fun K hK X hX ψ => ?_) ?_ ⟨hI, ?_⟩
      (fun i hi => (hi (Finset.mem_univ i)).elim) φ (T := T) (a := a) (m := a - Nat.card ι)
    · exact Functor.map_isIso (E i).mapDerivedCategory
        ((L i).mapDerivedCategory.map ((adj i).mapDerived.unit.app K))
    · exact isZero_of_homology fun n => ((E j).map_isZero (isZero_inverseImage_etaleImage
        (hT h n))).of_iso (e j n ((T i).obj K) ≪≫ (E j).mapIso ((L j).mapIso (e i n K)))
    · exact ((isGE_iff ((T i).obj Q) a).2 fun n hn =>
        ((E i).map_isZero (hQ i n hn)).of_iso (e i n Q)).ge
    · have := hK.1 n
      have : Injective ((L i).obj ((homologyFunctor _ n).obj K)) :=
        injective_inverseImage_away (f i) _
      exact Injective.of_iso (e i n K).symm (Injective.injective_of_adjoint (adj i) _)
    · exact (isLE_iff _ _).2 fun n hn => ((E i).map_isZero ((L i).map_isZero
        ((isLE_iff K _).1 hK.2 n hn))).of_iso (e i n K)
    · have : X.IsGE (a - Nat.card ι + 1) := ⟨hX⟩
      have := hK.2
      have := subsingleton_hom_of_hasInjectiveDimensionLT 1 (a := a - Nat.card ι + 1) le_rfl X K
        fun j => (have := hK.1 j; inferInstance)
      exact Subsingleton.elim _ _
    · simp
    · exact (isLE_iff _ _).2 fun j hj => hI' j (by omega)
  refine (isGE_iff _ _).2 fun j hj => ?_
  have := hφ j hj
  rw [hφ₀] at this
  exact IsZero.of_mono_eq_zero ((homologyFunctor _ j).map (0 : Q ⟶ I)) (Functor.map_zero ..)

end SatakeTheory.MainEquivalence
