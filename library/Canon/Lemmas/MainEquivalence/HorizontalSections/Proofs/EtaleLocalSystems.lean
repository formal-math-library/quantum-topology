import Canon.Lemmas.MainEquivalence.EtaleSections.Proofs.EtalePoints
import Canon.Lemmas.MainEquivalence.EtaleSections.Proofs.LocalSystemsTransport
import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.FiniteTypeSections

/-!
# Local systems with values in an étale family

An étale affine family of stacks gives an étale affine family of stacks of local systems on a curve,
at points over noetherian algebras.

## Main results

* `MainEquivalence.isAffineMorphismWith_localSystemsMap_of_finiteType`: if local systems with values
  in the family are of finite type.
* `MainEquivalence.isAffineMorphismWith_localSystemsMap_of_isEtale`: the theorem.
-/

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry DerivedGeometry.Prestack LanglandsStatement

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
  {Z W : Prestack k} {f : Z ⟶ W}

/-- Local systems with values in an étale family are étale over local systems with values in the
base, at points over algebras with noetherian `π₀`, if they are of finite type. -/
theorem isAffineMorphismWith_localSystemsMap_of_finiteType
    (hf : SSet.leftFibrations (Hom.points f))
    (ha : IsAffineMorphismWith W.proj {e | animatedAlgebras.IsEtale e} (Hom.points f))
    (h : IsAffineMorphismWith (localSystems X W).proj
      {e | (animatedAlgebras.piZeroMap e).FiniteType} (Hom.points (localSystemsMap X f))) :
    IsAffineMorphismWith (localSystems X W).proj
      {e | IsNoetherianRing ((animatedAlgebras.piZeroChain e).obj (0 : Fin 2)) →
        animatedAlgebras.IsEtale e} (Hom.points (localSystemsMap X f)) := by
  have := animatedAlgebras.quasicategory k
  have hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  refine ⟨inferInstance, h.leftFibrations_target, h.leftFibrations_source, fun y => ?_⟩
  obtain ⟨c, hc, hft⟩ := h.exists_initial y
  exact ⟨c, hc, fun hn => isEtale_edge_of_isTransportInjective hT
    (InfinityCat.mappingFibration.leftFibrations_postcomp hf)
    (fun _ he => isTransportInjective_localSystemsMap hT hf ha he) hc
    (RingHom.FinitePresentation.of_finiteType.1 hft)⟩

/-- **Local systems with values in an étale family** on a smooth proper connected curve are étale
over local systems with values in the base, at points over algebras with noetherian `π₀`. -/
theorem isAffineMorphismWith_localSystemsMap_of_isEtale [IsAlgClosed k]
    [GeometricallyConnected X.hom] [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom]
    [Nonempty X.left] (hf : SSet.leftFibrations (Hom.points f))
    (ha : IsAffineMorphismWith W.proj {e | animatedAlgebras.IsEtale e} (Hom.points f)) :
    IsAffineMorphismWith (localSystems X W).proj
      {e | IsNoetherianRing ((animatedAlgebras.piZeroChain e).obj (0 : Fin 2)) →
        animatedAlgebras.IsEtale e} (Hom.points (localSystemsMap X f)) :=
  isAffineMorphismWith_localSystemsMap_of_finiteType hf ha
    (isAffineMorphismWith_localSystemsMap hf { ha with
      exists_initial := fun y => (ha.exists_initial y).imp fun _ h =>
        ⟨h.1, .of_finitePresentation h.2.2.finitePresentation⟩ })

end MainEquivalence
