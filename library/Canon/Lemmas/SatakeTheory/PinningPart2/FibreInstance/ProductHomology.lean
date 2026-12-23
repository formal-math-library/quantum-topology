/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.LocalHomology
import Canon.Lemmas.LanglandsSatake.Exact.TwistedSatake
import Canon.Lemmas.LanglandsSatake.FibreDescentDirectImage

/-!
# The lowest cohomology along a connected affine factor

For a connected smooth affine variety `J` of dimension `d` with a rational point and the projection
`p` from its product with `X`, the lowest cohomology module `H^{-2d} p_* p^! N` is `N`: its
horizontal sections along `J` are constant.

## Main results

* `SatakeTheory.nonempty_productHomology_lowest_iso`
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison DerivedCategory LanglandsSatake

namespace SatakeTheory

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} {K : Type u} [CommRing K] [Algebra k K] [Algebra.Smooth k K]
  [IsDomain K] (ε : K →ₐ[k] k) {X : SmoothVariety k}

include ε in
/-- The lowest cohomology `H^{-2d} p_* p^! N` along a base change `p` of a connected affine variety
of dimension `d` is `N`. -/
theorem nonempty_pushHomology_lowest_iso {S : SmoothVariety k} (p : S ⟶ X) (d : ℕ)
    [SmoothOfRelativeDimension d (toSchemeHom p)] (q : S.obj.left ⟶ Spec (CommRingCat.of K))
    (hq : IsPullback (toSchemeHom p) q X.obj.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    {N : SheafOfModules.{u} (differentialOperatorSheaf X.obj)} (hN : IsHolonomicDModule N)
    (h : holonomicComplexes.{w} X.obj ((singleFunctor _ 0).obj N)) :
    Nonempty ((pushHomology (P := P) p ((P.holPull p).obj ⟨_, h⟩) (-(d : ℤ) + -(d : ℤ))).obj ≅
      (singleFunctor _ 0).obj N) := by
  have := X.property.1
  have := S.property.1
  have := S.property.2.2
  have : SmoothOfRelativeDimension d p.hom.left := ‹SmoothOfRelativeDimension d (toSchemeHom p)›
  obtain ⟨s⟩ := nonempty_shriekPullback_single_shift_iso p d N
  obtain ⟨r⟩ := nonempty_lowest_directImage_transferPullback_iso p.hom d ε q hq
  exact ⟨(singleFunctor _ 0).mapIso
    ((homologyFunctor _ (-(d : ℤ) + -(d : ℤ))).mapIso ((directImage p.hom).mapIso s ≪≫
        ((directImage p.hom).commShiftIso (d : ℤ)).app _) ≪≫
      ((homologyFunctor _ 0).shiftIso (d : ℤ) (-(d : ℤ) + -(d : ℤ)) (-(d : ℤ)) (by omega)).app _ ≪≫
      r.app ⟨N, hN.1.1⟩)⟩

include ε in
/-- **`H^{-2d} p_* p^! N = N`** for the projection `p` along a connected affine factor of dimension
`d`. -/
theorem nonempty_productHomology_lowest_iso (d : ℕ)
    (hd : SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    {N : SheafOfModules.{u} (differentialOperatorSheaf X.obj)} (hN : IsHolonomicDModule N) :
    Nonempty ((productHomology (P := P) (⟨_, smoothSeparated_baseOver (k := k) K⟩ : SmoothVariety k)
        (⟨_, haveI := X.property.1; holonomicComplexes_single X.obj hN⟩ : Hol.{w} X)
        (-(d : ℤ) + -(d : ℤ))).obj ≅ (singleFunctor _ 0).obj N) := by
  let J : SmoothVariety k := ⟨_, smoothSeparated_baseOver (k := k) K⟩
  have hsq := isPullback_pullbackVariety (toPoint J) (toPoint X)
  have : SmoothOfRelativeDimension d (toSchemeHom (pullbackSnd (toPoint J) (toPoint X))) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := d)).of_isPullback hsq hd
  exact nonempty_pushHomology_lowest_iso ε _ d _ hsq.flip hN _

end SatakeTheory

end
