import Canon.Lemmas.LanglandsStatement.Whittaker.InfinitesimalLifting
import Canon.Lemmas.MainEquivalence.Crystals.InverseImageLocal
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.LinearChart
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.LocalBasis

/-!
# The modules over the operators at all smooth points are linear in the crystal

A smooth algebra has coordinates on an open cover by principal open sets. There the modules of a
crystal are linear in the crystal, and maps of modules over the operators are determined on the
cover.

## Main results

* `DerivedGeometry.ClassicalPrestack.exists_isLocalization_away`: principal open parts of points.
* `SatakeTheory.CoarseFunctor.Joint.linear_chartModule`: linearity at points with smooth algebras.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry
open DerivedGeometry.SmoothCrystals (inverseImage eq_of_inverseImage_map_eq)

variable {k : Type u} [Field k] {X : ClassicalPrestack k}

/-- **A point has principal open parts**: pushforwards to the localisations of its algebra. -/
theorem DerivedGeometry.ClassicalPrestack.exists_isLocalization_away (w : X.obj)
    (g : X.p.obj w) : ∃ (b : X.obj) (m : w ⟶ b),
      letI := (X.p.map m).hom.toRingHom.toAlgebra
      IsLocalization.Away g (X.p.obj b) := by
  obtain ⟨b, m, e, h⟩ := X.exists_lift_iso w
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k (X.p.obj w) (Localization.Away g)))
  let := (X.p.map m).hom.toRingHom.toAlgebra
  let e' : Localization.Away g ≃ₐ[X.p.obj w] X.p.obj b :=
    AlgEquiv.ofRingEquiv (f := (CommAlgCat.algEquivOfIso e).toRingEquiv) fun r =>
      (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom h) r).symm
  exact ⟨b, m, IsLocalization.isLocalization_of_algEquiv _ e'⟩

namespace SatakeTheory.CoarseFunctor.Joint

variable [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **The modules of a crystal are linear in the crystal**, at every point with a smooth algebra. -/
instance linear_chartModule (w : X.obj) [Algebra.Smooth k (X.p.obj w)] :
    (chartModule w).Linear k where
  map_smul {F G} φ c := by
    obtain ⟨s, hs, h⟩ := Presentation.exists_finset_coordinates (k := k) (A := X.p.obj w)
      (X.p.obj w)
    choose b m hb using fun g : (s : Set (X.p.obj w)) => X.exists_isLocalization_away w g.1
    let (g : (s : Set (X.p.obj w))) : Algebra (X.p.obj w) (X.p.obj (b g)) :=
      (X.p.map (m g)).hom.toRingHom.toAlgebra
    have (g : (s : Set (X.p.obj w))) : IsScalarTower k (X.p.obj w) (X.p.obj (b g)) :=
      IsScalarTower.of_algebraMap_eq fun c => ((X.p.map (m g)).hom.commutes c).symm
    refine eq_of_inverseImage_map_eq hs (fun g => X.p.obj (b g)) fun g => ?_
    have : Algebra.Smooth (X.p.obj w) (X.p.obj (b g)) :=
      have := Algebra.FormallyEtale.of_isLocalization (Rₘ := X.p.obj (b g)) (.powers g.1)
      ⟨inferInstance, IsLocalization.Away.finitePresentation g.1⟩
    have : Algebra.Smooth k (X.p.obj (b g)) := Algebra.Smooth.comp k (X.p.obj w) _
    obtain ⟨⟨n, ⟨x⟩⟩, -⟩ := h g.1 g.2 (X.p.obj (b g))
    have := linear_chartModule_of_coordinates (b g) x
    obtain ⟨e⟩ := nonempty_chartModule_iso (m g) ‹_›
    have := Functor.linear_of_iso k e.symm
    exact ((chartModule w ⋙ inverseImage k _ _).map_smul c φ).trans
      ((inverseImage k _ _).map_smul c ((chartModule w).map φ)).symm

end SatakeTheory.CoarseFunctor.Joint

end
