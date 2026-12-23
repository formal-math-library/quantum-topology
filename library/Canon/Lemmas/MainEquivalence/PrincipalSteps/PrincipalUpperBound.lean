import Canon.Lemmas.MainEquivalence.PrincipalSteps.LocalizedDegrees
import Canon.Lemmas.MainEquivalence.PrincipalSteps.PrincipalBound

/-!
# Upper bounds from finitely many principal open sets

Let `Q` be a complex of modules over the differential operators of a smooth algebra without maps
from the complexes that are zero on `N` principal open sets.  If `Q` lies in degrees at most `a` on
these sets, it lies in degrees at most `a + N`.

## Main results

* `SatakeTheory.MainEquivalence.isLE_of_away`
-/

universe w u

noncomputable section

open CategoryTheory Limits DerivedCategory DerivedGeometry DerivedGeometry.SmoothCrystals
open SatakeTheory.CoarseFunctor.Spencer

namespace SatakeTheory.MainEquivalence

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] [Algebra.Smooth k R]
  [HasDerivedCategory.{w} (ModuleCat.{u} (differentialOperators k R))] {ι : Type*} [Finite ι]
  {S : ι → Type u} [∀ i, CommRing (S i)] [∀ i, Algebra k (S i)] [∀ i, Algebra R (S i)]
  [∀ i, IsScalarTower k R (S i)] (f : ι → R) [∀ i, IsLocalization.Away (f i) (S i)]

include f in
/-- **Upper bounds from finitely many principal open sets.** -/
theorem isLE_of_away {Q : DerivedCategory (ModuleCat.{u} (differentialOperators k R))} {a : ℤ}
    (hQ : ∀ i, ∀ n > a, IsZero ((inverseImage k R (S i)).obj ((homologyFunctor _ n).obj Q)))
    (hQ' : ∀ K, (∀ i n, IsZero ((inverseImage k R (S i)).obj ((homologyFunctor _ n).obj K))) →
      ∀ φ : K ⟶ Q, φ = 0) : Q.IsLE (a + Nat.card ι) := by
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
  have hT {i : ι} {K n} (h : IsZero ((homologyFunctor _ n).obj ((T i).obj K))) :
      IsZero ((L i).obj ((homologyFunctor _ n).obj K)) :=
    (IsZero.iff_id_eq_zero _).2 <| (E i).map_injective <|
      (h.of_iso (e i n K).symm).eq_of_src _ _
  have hT' {i j : ι} {K n} (h : IsZero ((homologyFunctor _ n).obj ((T j).obj K))) :
      IsZero ((homologyFunctor _ n).obj ((T j).obj ((T i).obj K))) :=
    ((E j).map_isZero (isZero_inverseImage_etaleImage (hT h))).of_iso
      (e j n ((T i).obj K) ≪≫ (E j).mapIso ((L j).mapIso (e i n K)))
  have : Fintype ι := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card]
  refine ⟨Triangulated.le_of_localizations TStructure.t (T := T)
    (fun i => (adj i).mapDerived.unit) (fun i K => ?_) (fun i j K h => ?_) (fun i j b K h => ?_)
    (fun i => ?_) fun K hK => hQ' K fun i n => hT ((homologyFunctor _ n).map_isZero (hK i))⟩
  · exact Functor.map_isIso (E i).mapDerivedCategory
      ((L i).mapDerivedCategory.map ((adj i).mapDerived.unit.app K))
  · exact isZero_of_homology fun n => hT' ((homologyFunctor _ n).map_isZero h)
  · have : ((T j).obj K).IsLE b := ⟨h⟩
    exact ((isLE_iff _ b).2 fun n hn => hT' ((isLE_iff _ b).1 this n hn)).le
  · exact ((isLE_iff ((T i).obj Q) a).2 fun n hn =>
      ((E i).map_isZero (hQ i n hn)).of_iso (e i n Q)).le

end SatakeTheory.MainEquivalence
