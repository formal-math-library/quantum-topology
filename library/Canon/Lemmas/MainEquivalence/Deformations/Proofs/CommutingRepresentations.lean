import Canon.Lemmas.MainEquivalence.Deformations.DerivationCommutators
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.CommutingCoefficients
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.ProductClasses

/-!
# Coefficients that commute on representations

A natural derivation of representations that reaches the Lie algebra gives operators on the values
of the representations at one point of the curve.  Two maps of coefficients commute on all of them
if there are no maps to their tensor product, as for coefficients of degree two over a curve.

## Main results

* `SatakeTheory.MainEquivalence.NaturalDerivation.ReachesLieAlgebra.coefficientsCommute`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry LanglandsStatement LanglandsSpectral
  AlgebraicGeometry DerivedGeometry.Prestack SatakeTheory.Tori InfinityCat LanglandsSpectral.RankOne

namespace SatakeTheory.MainEquivalence

attribute [local instance] additiveColours monoidalPreadditive_colours additive_colourPullback

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} [IsAlgClosed k] {Hd : Type u} [CommRing Hd]
  [HopfAlgebra k Hd] [Algebra.FiniteType k Hd] [TensorCat.IsSemisimple (FDComod.{u, u} k Hd)]
  {Q : FDComod.{u, u} k Hd} {w : NaturalDerivation (𝟭 (FDComod.{u, u} k Hd)) Q}

/-- Coefficients commute on representations if there are no maps to their tensor product. -/
theorem NaturalDerivation.ReachesLieAlgebra.coefficientsCommute_prod (hw : w.ReachesLieAlgebra)
    {S Z Y : Prestack k} {F : FDComod.{u, u} k Hd ⥤ ColoursQCoh hm (prod Z Y)} [F.Braided]
    [F.Additive] {T : ColoursQCoh hm Z} (γ : F.obj Q ⟶ (pullbackColourMap hm (prod.fst Z Y)).obj T)
    {σ : S ⟶ Z} {L L' : ColoursQCoh hm S}
    (hL : ∀ a : (pullbackColourMap hm (prod.map σ (𝟙 Y))).obj (F.obj Q) ⟶
      (pullbackColourMap hm (prod.fst S Y)).obj (L' ⊗ L), a = 0)
    (κ : (pullbackColourMap hm σ).obj T ⟶ L) (κ' : (pullbackColourMap hm σ).obj T ⟶ L')
    (U : FDComod.{u, u} k Hd) :
    CoefficientsCommute (pullbackColourMap hm (prod.map σ (𝟙 Y))) (withCoefficients F (w.app U) γ)
      (productCoefficients σ κ Y) (productCoefficients σ κ' Y) := by
  obtain ⟨V₀, V₀', _, j, hj⟩ := hw.exists_eq_comp_contract
  have (M N : FDComod.{u, u} k Hd) : Module.Finite k (M ⟶ N) :=
    inferInstanceAs (Module.Finite k (FDComod.homSubmodule M N))
  have h := coefficientsCommute_of_forall_eq_zero k
    (W := F ⋙ pullbackColourMap hm (prod.map σ (𝟙 Y)))
    (fun M => (exists_exactPairing_dual (k := k) (H := Hd) M).imp fun _ h => ⟨h.choose⟩) hj
    (fun a => by
      rw [← cancel_mono (Functor.LaxMonoidal.μ (pullbackColourMap hm (prod.fst S Y)) L' L),
        Limits.zero_comp]
      exact hL _)
    ((pullbackColourMap hm (prod.map σ (𝟙 Y))).map γ ≫ productCoefficients σ κ Y)
    ((pullbackColourMap hm (prod.map σ (𝟙 Y))).map γ ≫ productCoefficients σ κ' Y) U
  rwa [CoefficientsCommute, withCoefficients_comp, withCoefficients_comp]

variable {X : Over (Spec (CommRingCat.of k))} {W S : Prestack k}
  {V : FDComod.{u, u} k Hd ⥤ sheafColours W} [V.Braided] [V.Additive]
  {T : sheafColours (localSystems X W)}
  {γ : (ColourProduct.pointValues X V).obj Q ⟶ (colourPullback (forgetTuple X W PUnit)).obj T}
  {σ : S ⟶ localSystems X W} {L L' : ColoursQCoh hm S}

/-- **Coefficients commute on representations** at one point if there are no maps to their tensor
product. -/
theorem NaturalDerivation.ReachesLieAlgebra.coefficientsCommute (hw : w.ReachesLieAlgebra)
    (hL : ∀ a : (pullbackColourMap hm (prod.map σ (𝟙 (tuplesDeRham X PUnit)))).obj
      ((ColourProduct.pointValues X V).obj Q) ⟶
        (pullbackColourMap hm (prod.fst S (tuplesDeRham X PUnit))).obj (L' ⊗ L), a = 0)
    (κ : (pullbackColourMap hm σ).obj T ⟶ L) (κ' : (pullbackColourMap hm σ).obj T ⟶ L')
    (U : FDComod.{u, u} k Hd) :
    CoefficientsCommute (pullbackColourMap hm (prod.map σ (𝟙 (tuplesDeRham X PUnit))))
      (withCoefficients (ColourProduct.pointValues X V) (w.app U) γ) (productCoefficients σ κ _)
        (productCoefficients σ κ' _) :=
  have : (V ⋙ pullbackColourMap hm (restrictToTuple X W PUnit ≫
      entryValue X W PUnit.unit)).Additive := inferInstance
  hw.coefficientsCommute_prod (Z := localSystems X W) (Y := tuplesDeRham X PUnit)
    (F := V ⋙ pullbackColourMap hm (restrictToTuple X W PUnit ≫ entryValue X W PUnit.unit))
    (T := T) γ hL κ κ' U

end SatakeTheory.MainEquivalence
