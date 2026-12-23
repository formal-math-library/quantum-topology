import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LeviUnits
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.MaximalEdges
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ReduciblePoints

/-!
# Langlands functors at reducible local systems

Let the left adjoints of the Langlands functors be fully faithful for all groups with less simple
roots.  Then the left adjoint `e` for the group itself is fully faithful at the reducible local
systems: the direct images from the local systems of a parabolic subgroup come from twists whose
values vanish and from the local systems of its Levi subgroup.

## Main results

* `SatakeTheory.MainEquivalence.hasUnitAt_of_not_isIrreducible`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsTheory LanglandsSpectral ClassicalLanglands
  HopfAlgebra

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)]
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {θ : X.left.Modules} {P : HopfAlgebra.Pinning k H Λ}
  {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  {coeff : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
  {c : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG)}
  {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
    StableHomotopy (isStableCategory_halfTwisted L)}
  {f : Over.mk (nerveMap (localSystemAlgebras X Hd) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    (localSystems X BG).obj}

/-- **The left adjoint of a Langlands functor is fully faithful at the reducible local systems**, if
this is known for the groups with less simple roots. -/
theorem hasUnitAt_of_not_isIrreducible (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
    (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
    (hG : HopfAlgebra.IsReductive k H) (hGd : HopfAlgebra.IsReductive k Hd) (hdual : P.IsDual Pd)
    (hη : IsClassifyingStack k Hd η) (hL : IsDetLine L)
    (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
    (hcoeff : CoarseFunctor.IsVacuumCoefficient P θ coeff) (hc : SSet.PreservesSmallColimits.{u} c)
    (hc' : HasLanglandsLaws η S coeff c)
    (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh (localSystems X BG)) c)
    (hf : IsLocalSystemDictionary η f)
    (hM : HasSmallerInvertibleUnits X P.toBorelTorus.simpleRoots.ncard)
    {A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))}
    (hA : IsField A.toBunPoint.algebra) (hA' : ¬ A.IsIrreducible) : HasUnitAt e f A := by
  obtain ⟨_, _, _⟩ := exists_isLocalizing_unitBijective hGd hη hc adj
  exact pointImages_le_of_not_isIrreducible hGd hη (T := Pd.toBorelTorus)
    (fun x _ _ _ _ _ _ _ _ _ _ _ _ _ D hD hηM _ hα h₀ h => hasEdges_of_isDominant hθ hθω hG hGd
      hdual hη hL hS hcoeff hc hc' adj hD hηM D x hα h₀ h)
    (fun x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D D' hD hD' hι hηM hE hE' hlr _ hα h₀ h E _ _
      a => unitBijective_of_levi hG hGd hdual hη ⟨θ, S, coeff, c, hθ, hθω, hL, hS, hcoeff, hc,
        hc', ⟨adj⟩⟩ hD hηM D x hM hlr hα h₀ h hE hD' hι D' hE' a E) hf hA hA'

end SatakeTheory.MainEquivalence
