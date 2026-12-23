/-
Maps between points of the stack of local systems over ordinary algebras.
-/
import Canon.Lemmas.LanglandsTheory.Family.LeftFibrationNerve
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.ClassicalPointsClasses
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.DiscreteDeformations
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.SystemMap

/-!
# Maps between points of the stack of local systems

Over ordinary algebras the maps between points of the stack of local systems are the maps of
torsors with connection.

## Main definitions and results

* `SatakeTheory.MainEquivalence.systemPoints`: torsors with connection, as a prestack in groupoids.
* `SatakeTheory.MainEquivalence.IsSystemMap.isFullyFaithful`
* `SatakeTheory.MainEquivalence.IsSystemMap.full_nerveClasses`
* `SatakeTheory.MainEquivalence.IsSystemMap.faithful_nerveClasses`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement DerivedGeometry
  InfinityCat SSet

namespace SatakeTheory.MainEquivalence

/-- The torsors with connection on `X`, as a prestack in groupoids. -/
def systemPoints {k : Type u} [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H]
    (X : Over (Spec (CommRingCat.of k))) [IsSeparated X.hom]
    [SmoothOfRelativeDimension 1 X.hom] : ClassicalPrestack k where
  toBasedCategory := BasedCategory.ofFunctor (propertyAlgebras
    (⊤ : ObjectProperty (LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))))))
  exists_lift := LanglandsTheory.exists_isHomLift_of_leftFibrations
    (leftFibrations_propertyAlgebras fun _ => trivial)
  isStronglyCocartesian φ := ClassicalPrestack.isStronglyCocartesian_of_unique _ φ fun g φ' h =>
    LanglandsTheory.existsUnique_factor_of_leftFibrations
      (leftFibrations_propertyAlgebras fun _ => trivial) φ φ' g h.symm

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
  {φ : SystemMap H X BG} (hφ : IsSystemMap η φ)

namespace IsSystemMap

include hφ

/-- A map which classifies torsors with connection is fully faithful. -/
theorem isFullyFaithful : InfinityCat.IsFullyFaithful φ.left := by
  obtain ⟨ψ, ρ, hρ, -, hρc, hψ, hφ⟩ := hφ
  refine LanglandsSpectral.isFullyFaithful_of_isWeakEquivalence_fibres (P := systemPoints H X)
    (localSystems X BG).property φ fun R => ?_
  exact isWeakEquivalence_fibrePushforward_of_familyAt φ (fun R =>
    hφ.isWeakEquivalence_familyAt (hΦ := propertyTorsors_forget ⊤) (R := R)
      (x := Functor.Fiber.fiberInclusion) (hx := Functor.Fiber.fiberInclusion_comp_eq_const)
      (isEquivalence_toAnimated k) (fun _ => inferInstance) (schemeDeRham X).property hρc
      (fun _ => isLocalAlong_classicalPointsMap X
        (mappingFibration.leftFibrations_hom BG.property)) hψ
      (isEquivalence_curried_connectionTorsors ⊤ R fun _ _ => trivial)) (nerveEquiv.symm R)

/-- **Every map between points over ordinary algebras** is a map of torsors with connection. -/
theorem full_nerveClasses : (nerveClasses φ.left).Full where
  map_surjective g := by
    have := animatedAlgebras.quasicategory k
    have := quasicategory_of_leftFibrations (localSystems X BG).property
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq g
    exact LanglandsSpectral.exists_homotopyHom_imageEdge_eq (P := systemPoints H X) (η := φ)
      hφ.isFullyFaithful e

/-- Different maps of torsors with connection are different maps of points. -/
theorem faithful_nerveClasses : (nerveClasses φ.left).Faithful where
  map_injective {_ _ m m'} h := by
    have := animatedAlgebras.quasicategory k
    have := quasicategory_of_leftFibrations (localSystems X BG).property
    exact LanglandsSpectral.imageEdge_injective (P := systemPoints H X) (η := φ)
      hφ.isFullyFaithful m m' h

end IsSystemMap

end SatakeTheory.MainEquivalence
