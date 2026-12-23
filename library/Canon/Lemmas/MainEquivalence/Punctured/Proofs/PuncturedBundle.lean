import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ChartModule
import Canon.Lemmas.MainEquivalence.Punctured.FreeVariables
import Canon.Lemmas.MainEquivalence.Punctured.Proofs.PuncturedSpace

/-!
# Restriction of crystals to a punctured vector bundle

Let `A` be a polynomial algebra over `R` in `n` variables. Maps to the inverse image of a complex
over `R` in degrees `≥ 0` can be read where not all variables vanish, in low degrees: the variables
are a regular sequence on inverse images.

## Main results

* `MainEquivalence.bijective_map_unimodularCover_of_isFreeExtension`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry SatakeTheory.CoarseFunctor.Joint SatakeTheory.MainEquivalence
open DerivedGeometry.SmoothCrystals (inverseImage inverseImageFunctions)

namespace MainEquivalence

attribute [local instance] SmoothCrystals.functionsModule

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **Restriction to the punctured vector bundle**: maps to an inverse image from the base can be
read where not all variables vanish, in low degrees. -/
theorem bijective_map_unimodularCover_of_isFreeExtension {R A : CommAlgCat.{u} k}
    [Algebra.Smooth k R] [Algebra.Smooth k A] {p : R ⟶ A} {n : ℕ} {x : Fin n → A}
    (h : BunUnipotent.IsFreeExtension p x)
    {N : DerivedCategory (ModuleCat.{u} (differentialOperators k R))} (hN : N.IsGE 0)
    {K : DerivedCategory (ModuleCat.{u} (differentialOperators k A))} {b j : ℤ} (hK : K.IsLE b)
    (hbj : b + j < n - 1) :
    Function.Bijective fun φ : K ⟶ ((derivedPullback p.hom).obj N)⟦j⟧ =>
      (derivedPullback (IsScalarTower.toAlgHom k A (UnimodularCover x))).map φ := by
  let := p.hom.toRingHom.toAlgebra
  have : IsScalarTower k R A := .of_algebraMap_eq fun r => (p.hom.commutes r).symm
  have : Module.Flat R A := RingHom.flat_algebraMap_iff.1 h.flat
  obtain ⟨_, _⟩ := SmoothCrystals.preservesFiniteLimits_colimits_inverseImage (k := k) (R := R)
    (S := A)
  obtain ⟨d⟩ := IsDerivedInverseImage.nonempty_iso_mapDerivedCategory
    (isInverseImageAlong_derivedPullback p.hom)
  have e (i : ℤ) : (DerivedCategory.homologyFunctor _ i).obj ((derivedPullback p.hom).obj N) ≅
      (inverseImage k R A).obj ((DerivedCategory.homologyFunctor _ i).obj N) :=
    (DerivedCategory.homologyFunctor _ i).mapIso (d.app N) ≪≫
      ((inverseImage k R A).mapDerivedHomologyIso i).app N
  refine bijective_map_unimodularCover x ((DerivedCategory.isGE_iff _ _).2 fun i hi => ?_)
    (fun i => isPowerRegular_of_iso (e i).symm fun gs hgs => ?_) hK hbj
  · exact ((inverseImage k R A).map_isZero ((DerivedCategory.isGE_iff _ _).1 hN i hi)).of_iso (e i)
  · let H := (DerivedCategory.homologyFunctor _ i).obj N
    let := Module.compHom H (algebraMap k R)
    have : IsScalarTower k R H := .of_algebraMap_smul fun _ _ => rfl
    exact ((inverseImageFunctions H).isWeaklyRegular_congr gs).2 (h.isPowerRegular H gs hgs)

end MainEquivalence

end
