import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.PointDegrees
import Canon.Lemmas.MainEquivalence.PrincipalSteps.Proofs.StratumBound
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.CrystalTStructure
import Canon.MainEquivalence.SmoothCharts

/-!
# The degree of the structure sheaf

The structure sheaf of the de Rham prestack of a prestack in groupoids is, on each chart, the module
of functions in degree zero.  So it has no negative self-extensions if there are smooth charts.

## Main results

* `SatakeTheory.MainEquivalence.isZero_chartModule_unitObject`
* `SatakeTheory.MainEquivalence.eq_zero_of_hasSmoothCharts`
-/

noncomputable section

universe u

open CategoryTheory Limits Triangulated Opposite DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.SmoothCrystals
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

attribute [local instance] functionsModule

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : ClassicalPrestack k}

/-- In coordinates the structure sheaf is the crystal of the module of functions. -/
theorem nonempty_chartComplex_unitObject_iso (w : X.obj) [Algebra.Smooth k (X.p.obj w)] {n : ℕ}
    (c : CoordinateSystem k (X.p.obj w) (Fin n)) :
    Nonempty ((chartComplex w).obj (unitObject X.deRham) ≅
      (DerivedCategory.singleFunctor _ 0).obj
        (ModuleCat.of (differentialOperators k (X.p.obj w)) (X.p.obj w))) := by
  have := locallyOfFiniteType_algSpec (CommAlgCat.of k (X.p.obj w))
  have := isSeparated_algSpec (CommAlgCat.of k (X.p.obj w))
  obtain ⟨b, -, hb, ⟨ψ⟩⟩ := isCrystalFunctor_moduleCrystal k (X.p.obj w) c
  obtain ⟨i⟩ := nonempty_iso_structureSheaf_crystals (𝟙 _) hb
  let E := moduleCrystal k (X.p.obj w)
  let L := ModuleCat.of (differentialOperators k (X.p.obj w)) (X.p.obj w)
  let j : (chartRestriction w).obj (unitObject X.deRham) ≅
      E.obj ((DerivedCategory.singleFunctor _ 0).obj L) :=
    eqToIso (hoPull_obj_unitObject _) ≪≫ i ≪≫ (ψ.app _).symm ≪≫
      E.mapIso ((DerivedCategory.singleFunctorIsoCompQ _ 0).app L).symm
  exact ⟨E.inv.mapIso j ≪≫ (E.asEquivalence.unitIso.app _).symm⟩

/-- **The structure sheaf is in degree zero** on all charts. -/
theorem isZero_chartModule_unitObject (w : X.obj) [Algebra.Smooth k (X.p.obj w)] {m : ℤ}
    (hm : m ≠ 0) : IsZero ((chartModule w).obj ((unitObject X.deRham)⟦m⟧)) := by
  refine isZero_chartModule_of_smooth fun p => ?_
  obtain ⟨f, hf, hc⟩ := exists_coordinateSystem_away (k := k) p.asIdeal
  obtain ⟨y, g, e, hg⟩ := X.exists_lift_iso w (CommAlgCat.ofHom
    (IsScalarTower.toAlgHom k (X.p.obj w) (Localization.Away f)))
  let _ := (X.p.map g).hom.toRingHom.toAlgebra
  have : IsScalarTower k (X.p.obj w) (X.p.obj y) :=
    .of_algebraMap_eq fun r => ((X.p.map g).hom.commutes r).symm
  have : IsLocalization.Away f (X.p.obj y) :=
    IsLocalization.isLocalization_of_algEquiv (.powers f) (AlgEquiv.ofRingEquiv
      (f := (CommAlgCat.algEquivOfIso e).toRingEquiv) fun r =>
        (congrArg (fun g => g.hom r) hg).symm : Localization.Away f ≃ₐ[_] X.p.obj y)
  have hs : Algebra.Smooth (X.p.obj w) (X.p.obj y) := .of_isLocalization_Away f
  have hy : Algebra.Smooth k (X.p.obj y) := .comp k (X.p.obj w) _
  obtain ⟨n, ⟨c⟩⟩ := hc (X.p.obj y)
  obtain ⟨i⟩ := nonempty_chartComplex_unitObject_iso y c
  exact ⟨y, hy, g, hs, (PrimeSpectrum.localization_away_comap_range (X.p.obj y) f).symm.subset hf,
    (isZero_chartModule_iff y i m).2 (.inl hm)⟩

omit [∀ (R : Type u) [CommRing R] [Algebra k R],
  HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] in
/-- **The structure sheaf has no negative self-extensions** on the de Rham prestack of a prestack
with smooth charts. -/
theorem eq_zero_of_hasSmoothCharts (hX : X.HasSmoothCharts) {n : ℤ} (hn : n < 0)
    (f : unitObject X.deRham ⟶ (unitObject X.deRham)⟦n⟧) : f = 0 := by
  have : ∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R)) :=
    fun R _ _ => (DerivedCategory.nonempty_hasDerivedCategory _).some
  obtain ⟨Λ, a, ha, hp, hc⟩ := hX
  obtain ⟨t, ht⟩ := exists_tStructure_chartModule a hp fun i b hb => by
    obtain ⟨c, m, n, hm, hc⟩ := hc i b hb
    let _ := (X.p.map m).hom.toRingHom.toAlgebra
    have : IsScalarTower k (X.p.obj b) (X.p.obj c) :=
      .of_algebraMap_eq fun r => ((X.p.map m).hom.commutes r).symm
    have : Algebra.Smooth (X.p.obj b) (X.p.obj c) := hm
    exact ⟨c, n, m, .comp k (X.p.obj b) _, hm, fun f g => by simpa [and_comm] using hc g f⟩
  have h (i : Λ) (m : ℤ) (hm : m ≠ 0) := isZero_chartModule_unitObject (a i) hm
  have : t.IsLE (unitObject X.deRham) 0 := ⟨(ht 0 _).1.2 fun i m hm => h i m hm.ne'⟩
  have : t.IsGE (unitObject X.deRham) 0 := ⟨(ht 0 _).2.2 fun i m hm => h i m hm.ne⟩
  have := t.isGE_shift (unitObject X.deRham) 0 n (-n) (by lia)
  exact t.zero f 0 (-n) (by lia)

end SatakeTheory.MainEquivalence

end
