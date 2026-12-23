import Canon.Lemmas.MainEquivalence.AffineImages.Proofs.DirectImageDegrees
import Canon.Lemmas.MainEquivalence.TStructure.ExactUpToKernel
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.BundleDegrees
import Canon.Lemmas.MainEquivalence.Whittaker.Proofs.DeepFamilies

/-!
# Coefficients on orbits are exact

Let the bundles that the universal point of a Whittaker orbit makes of a family of bundles form a
smooth chart of the stack of bundles. The coefficients of half-twisted crystals on the orbit are
exact, if the direct images along the orbit are direct images with compact support.

## Main results

* `SatakeTheory.MainEquivalence.isTExact_orbitCoefficient`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement
  HopfAlgebra SatakeTheory.CoarseFunctor

/-- Twists by exponentials keep the degrees of complexes. -/
theorem SatakeTheory.CoarseFunctor.Joint.isLE_isGE_exponentialTwist {k A : Type u} [Field k]
    [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] [CommRing A] [Algebra k A]
    (ψ : A) (M : DerivedCategory (ModuleCat.{u} (differentialOperators k A))) (n : ℤ) :
    (M.IsLE n → ((exponentialTwist ψ).obj M).IsLE n) ∧
      (M.IsGE n → ((exponentialTwist ψ).obj M).IsGE n) := by
  let F : ModuleCat.{u} (differentialOperators k A) ⥤ ModuleCat.{u} (differentialOperators k A) :=
    ModuleCat.restrictScalars (expTwist (k := k) ψ).toRingEquiv.toRingHom
  have e (m : ℤ) (h : IsZero ((DerivedCategory.homologyFunctor _ m).obj M)) :
      IsZero ((DerivedCategory.homologyFunctor _ m).obj ((exponentialTwist ψ).obj M)) :=
    (F.map_isZero h).of_iso ((F.mapDerivedHomologyIso m).app M)
  exact ⟨fun h => (DerivedCategory.isLE_iff _ _).2 fun m hm =>
      e m ((DerivedCategory.isLE_iff _ _).1 h m hm),
    fun h => (DerivedCategory.isGE_iff _ _).2 fun m hm =>
      e m ((DerivedCategory.isGE_iff _ _).1 h m hm)⟩

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  (hG : HopfAlgebra.IsReductive k H)

/-- The complexes of a half-twisted crystal on smooth charts lie in its degrees. -/
theorem isLE_isGE_chartComplex {w : (squareRootGerbe L).obj}
    [hw : Algebra.Smooth k ((squareRootGerbe L).p.obj w)]
    (h : (squareRootGerbe L).HasInfinitesimalLifting w)
    (T : StableHomotopy (isStableCategory_halfTwisted L)) (n : ℤ) :
    ((halfTwistedTStructure hG L).IsLE T n →
      ((Joint.chartComplex w).obj ((ofHalfTwisted L).obj T)).IsLE n) ∧
    ((halfTwistedTStructure hG L).IsGE T n →
      ((Joint.chartComplex w).obj ((ofHalfTwisted L).obj T)).IsGE n) := by
  have r := isReadOn_halfTwistedTStructure hG L
  have e (m : ℤ) (h₀ : IsZero ((chartHomology ⟨w, hw, h⟩).obj ((ofHalfTwisted L).obj (T⟦m⟧)))) :
      IsZero ((DerivedCategory.homologyFunctor _ m).obj
        ((Joint.chartComplex w).obj ((ofHalfTwisted L).obj T))) := by
    obtain ⟨i⟩ := Joint.nonempty_chartModule_shift_iso w ((ofHalfTwisted L).obj T) m
    exact (((isZero_chartHomology_iff w h _).1 h₀).of_iso
      ((Joint.chartModule w).mapIso (((ofHalfTwisted L).commShiftIso m).app T)).symm).of_iso i.symm
  exact ⟨fun hT => (DerivedCategory.isLE_iff _ _).2 fun m hm => e m ((r.le_iff n T).1 hT.le _ m hm),
    fun hT => (DerivedCategory.isGE_iff _ _).2 fun m hm => e m ((r.ge_iff n T).1 hT.ge _ m hm)⟩

variable {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} {ht : IsUniformizerAt x t}
  {Λ ι : Type u} [AddCommGroup Λ] [Finite ι] {D : CellDatum k H ι Λ (Λ →+ ℤ)} {b : D.P.Base}
  {P : OffPoint (hopfGroup k H) (pointCover ht)} [Algebra.Smooth k P.algebra] {ν : Λ →+ ℤ}
  (c : OrbitRoot L ht D b P ν) [Algebra.Smooth k ((squareRootGerbe L).p.obj c.point)]

/-- **Coefficients on an orbit are exact** on smooth charts, if the direct images along the orbit
are direct images with compact support. -/
theorem isTExact_orbitCoefficient (hc : (squareRootGerbe L).HasInfinitesimalLifting c.point)
    (h : ∀ T, ∃ η : (Joint.exponentialTwist (k := k) (c.hom.map.hom
        (D.orbitCharacter b b.height ν P.algebra))).obj
          ((Joint.chartComplex c.point).obj ((ofHalfTwisted L).obj T)) ⟶
        (Joint.derivedPullback (toOrbit D b b.height ν P.algebra ≫ c.hom.map).hom).obj
          (((c.coefficient (D.orbitCharacter b b.height ν P.algebra)).obj T)⟦(2 *
            Nat.card (D.OrbitIndex b b.height ν) : ℤ)⟧),
      (Joint.derivedPullback (toOrbit D b b.height ν P.algebra ≫
        c.hom.map).hom).IsUniversalArrowTo η) :
    IsTExact (halfTwistedTStructure hG L) DerivedCategory.TStructure.t
      (orbitCoefficient L ht D b c) := by
  have := c.isIso
  let e := CommAlgCat.algEquivOfIso (asIso c.hom.map)
  let f := (toOrbit D b b.height ν P.algebra ≫ c.hom.map).hom
  have he (r : P.algebra) : e (MvPolynomial.C r) = f r := rfl
  let d : ℤ := Nat.card (D.OrbitIndex b b.height ν)
  let s := DerivedCategory.TStructure.t
    (C := ModuleCat.{u} (differentialOperators k P.algebra))
  let C := (c.coefficient (D.orbitCharacter b b.height ν P.algebra)).obj
  refine ⟨fun T hT => ?_, fun T hT => ?_⟩
  · have h' : s.IsLE (C T) (0 + d) := Joint.isLE_directImage e he
      ((Joint.isLE_isGE_exponentialTwist _ _ 0).1 ((isLE_isGE_chartComplex hG hc T 0).1 hT))
    exact (s.isLE_shift_iff (C T) (0 + d) d 0 (by ring)).2 h'
  · obtain ⟨η, hη⟩ := h T
    have h' : s.IsGE (C T) (0 + d) := Joint.isGE_directImage e he hη
      ((Joint.isLE_isGE_exponentialTwist _ _ 0).2 ((isLE_isGE_chartComplex hG hc T 0).2 hT))
    exact (s.isGE_shift_iff (C T) (0 + d) d 0 (by ring)).2 h'

end SatakeTheory.MainEquivalence

end
