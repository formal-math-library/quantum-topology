import Canon.Lemmas.DerivedGeometry.SingularSupport.CoherentObjects
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.Spectrum.Prime.Module

/-!
# Closed points of the singular support

The ring of operators of a quasi-smooth affine derived scheme of finite type is a Jacobson ring.  So
the singular support of a coherent module is determined by its closed points, which lie over closed
points of the scheme.

## Main results

* `SatakeTheory.MainEquivalence.mapSupport_subset_of_isMaximal`: a closed set that contains the
  closed points of the singular support contains the singular support.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.DGModule DerivedGeometry.DG CommDGAlgCat

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  [Algebra.FiniteType k (zeroHomology R.1)]

/-- **The singular support is determined by its closed points.** -/
theorem mapSupport_subset_of_isMaximal
    (hR : (differentials R.1).IsPerfectOfTorAmplitude 0 1) {F : SemifreeModule R.1.obj}
    (hF : F.toDGModule.IsCoherent) {Z : Set (PrimeSpectrum (SingularityRing R.1))}
    (hZ : IsClosed Z)
    (h : ∀ P ∈ mapSupport F, P.asIdeal.IsMaximal →
      (P.asIdeal.comap (algebraMap (zeroHomology R.1) _)).IsMaximal → P ∈ Z) :
    mapSupport F ⊆ Z := by
  classical
  have : IsNoetherianRing (zeroHomology R.1) := Algebra.FiniteType.isNoetherianRing k _
  have := finite_totalHom_of_isCoherent R.2 hR hF hF
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree R.2
  have := finite_degreeTwoClass G hR
  have : Algebra.FiniteType (zeroHomology R.1) (SingularityRing R.1) := by
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := zeroHomology R.1) (M := DegreeTwoClass R.1)
    exact ⟨⟨s.image (SymmetricAlgebra.ι _ _), by
      rw [Finset.coe_image]
      exact SymmetricAlgebra.adjoin_image_eq_top hs⟩⟩
  have : IsJacobsonRing (zeroHomology R.1) := isJacobsonRing_of_finiteType (A := k)
  have : IsJacobsonRing (SingularityRing R.1) :=
    isJacobsonRing_of_finiteType (A := zeroHomology R.1)
  rw [mapSupport_eq_support hF] at h ⊢
  rw [← JacobsonSpace.closure_inter_closedPoints
    (Module.isClosed_support (R := SingularityRing R.1) (M := TotalHom F F))]
  refine closure_minimal (fun P hP => ?_) hZ
  have hP' : P.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal P).1 hP.2
  let := Ideal.Quotient.field P.asIdeal
  have := finite_of_finite_type_of_isJacobsonRing (zeroHomology R.1)
    (SingularityRing R.1 ⧸ P.asIdeal)
  refine h P hP.1 hP' ?_
  have := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := zeroHomology R.1)
    (⊥ : Ideal (SingularityRing R.1 ⧸ P.asIdeal))
  rwa [IsScalarTower.algebraMap_eq _ (SingularityRing R.1), ← Ideal.comap_comap,
    ← RingHom.ker_eq_comap_bot, Ideal.Quotient.algebraMap_eq, Ideal.mk_ker] at this

end SatakeTheory.MainEquivalence
