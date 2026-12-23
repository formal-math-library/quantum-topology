import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.CoefficientMaps

/-!
# The cohomology of coefficients of crystals

The cohomology of a coefficient of a crystal consists of maps from one object to the translates of
the crystal.  So it vanishes in the same degrees as the values of a homological functor.

## Main results

* `DerivedCategory.isZero_homology_iff_subsingleton`: homology as maps from the free module.
* `SatakeTheory.CoarseFunctor.Joint.exists_isHomological_coefficient`: the homological functor.
-/

noncomputable section

universe u

open CategoryTheory Limits DerivedGeometry DerivedGeometry.ClassicalPrestack Opposite
open DerivedGeometry.Prestack (isStableCategory_qcoh
  preservesSmallColimits_underlyingPullback_field)
open SatakeTheory.CoarseFunctor.Frame

/-- Homology in degree zero vanishes if there are no maps from the free module of rank one. -/
theorem DerivedCategory.isZero_homology_iff_subsingleton {R : Type u} [Ring R]
    [HasDerivedCategory.{u} (ModuleCat.{u} R)] {Y : DerivedCategory (ModuleCat.{u} R)} :
    IsZero ((homologyFunctor (ModuleCat.{u} R) 0).obj Y) ↔
      Subsingleton ((singleFunctor _ 0).obj (ModuleCat.of R R) ⟶ Y) := by
  refine ⟨fun h => ⟨fun f g => ?_⟩, fun h => ModuleCat.isZero_iff_subsingleton.2 ⟨fun a b => ?_⟩⟩
  · exact (existsUnique_map_homologyFunctor (P := ModuleCat.of R R) (Y := Y) 0).unique
      (h.eq_of_tgt _ _) (h.eq_of_tgt _ _)
  · obtain ⟨f, hf, -⟩ := existsUnique_map_homologyFunctor (P := ModuleCat.of R R) (Y := Y)
      (ModuleCat.ofHom (LinearMap.toSpanSingleton R _ a))
    obtain ⟨g, hg, -⟩ := existsUnique_map_homologyFunctor (P := ModuleCat.of R R) (Y := Y)
      (ModuleCat.ofHom (LinearMap.toSpanSingleton R _ b))
    obtain rfl : f = g := Subsingleton.elim _ _
    have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hf.symm.trans hg)) (1 : R)
    exact (one_smul R a).symm.trans (h1.trans (one_smul R b))

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {S : Type u} [CommRing S] [Algebra k S] [Algebra.Smooth k S] {X : ClassicalPrestack k}
  (w : X.obj) [Algebra.Smooth k (X.p.obj w)] (f : S →ₐ[k] X.p.obj w) (ψ : X.p.obj w)

/-- **The cohomology of a coefficient** is zero in the degrees in which a homological functor is. -/
theorem exists_isHomological_coefficient :
    ∃ H : StableHomotopy (isStableCategory_qcoh X.deRham) ⥤ AddCommGrpCat.{u + 1},
      H.IsHomological ∧ ∀ F (n : ℤ), IsZero (H.obj (F⟦n⟧)) ↔
        IsZero ((DerivedCategory.homologyFunctor _ n).obj ((coefficient w f ψ).obj F)) := by
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_qcoh X.deRham) (hD := isStableCategory_qcoh
      (LanglandsStatement.schemeDeRham (pointSpec w))) (F := pointRestriction X w)
    (preservesSmallColimits_underlyingPullback_field _)
  let adj : derivedPullback f ⋙ (exponentialTwist (k := k) ψ).inv ⊣
      exponentialTwist ψ ⋙ directImage f :=
    (directImageAdjunction f).comp (exponentialTwist ψ).asEquivalence.symm.toAdjunction
  let G := (derivedPullback f ⋙ (exponentialTwist ψ).inv).obj
    ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of (differentialOperators k S)
      (differentialOperators k S)))
  refine ⟨chartRestriction w ⋙ preadditiveCoyoneda.obj (op ((toComplex w).inv.obj G)),
    inferInstance, fun F n => ?_⟩
  obtain ⟨i⟩ := nonempty_chartComplex_shift_iso w F n
  let j := ((exponentialTwist ψ ⋙ directImage f).commShiftIso n).app ((chartComplex w).obj F)
  have e : (DerivedCategory.homologyFunctor _ n).obj ((coefficient w f ψ).obj F) ≅
      (DerivedCategory.homologyFunctor _ 0).obj (((coefficient w f ψ).obj F)⟦n⟧) :=
    (((DerivedCategory.homologyFunctor _ 0).shiftIso n 0 n (add_zero n)).app _).symm
  refine AddCommGrpCat.isZero_iff_subsingleton.trans ?_
  refine ((toComplex w).asEquivalence.symm.toAdjunction.homEquiv G
    ((chartRestriction w).obj (F⟦n⟧))).subsingleton_congr.trans ?_
  refine ((Iso.refl G).homCongr i).subsingleton_congr.trans ?_
  refine (adj.homEquiv _ _).subsingleton_congr.trans ?_
  refine ((Iso.refl _).homCongr j).subsingleton_congr.trans ?_
  exact DerivedCategory.isZero_homology_iff_subsingleton.symm.trans e.isZero_iff.symm

end SatakeTheory.CoarseFunctor.Joint

end
