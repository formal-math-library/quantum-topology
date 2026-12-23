import Canon.Lemmas.FiniteGauge.AmplitudeThree
import Canon.Lemmas.FiniteGauge.ClosedPartitionFunction
import Canon.Lemmas.FiniteGauge.InvariantDegree
import Canon.Lemmas.FiniteGauge.StateSum
import Canon.Lemmas.FiniteGauge.SymbolStateSum
import Canon.Lemmas.LatticeConjectures.CraneYetter.TopFaces

/-!
# The Dijkgraaf–Witten invariant of a closed three-manifold is its state sum

The Dijkgraaf–Witten invariant for a finite group and a circle-valued cocycle of degree three is
defined by the homomorphisms from the fundamental group (`FiniteGauge.IsDijkgraafWittenInvariant`)
and as a sum over the colourings of the edges of a triangulation
(`TriangulationB.dijkgraafWittenInvariant`). On a closed oriented three-manifold, connected or
not, with a triangulation whose signs agree with the orientation, the two numbers are the same.

## Main results

* `SharedLemmasB.isDijkgraafWittenInvariant_stateSum`: the state sum is the invariant.
* `SharedLemmasB.isDijkgraafWittenInvariant_iff_eq_stateSum`: no other number is.
-/

universe v

open AlgebraicTopology BordismB FiniteGauge

namespace SharedLemmasB

variable {Γ : Type v} [Group Γ] [Finite Γ] {α : (Fin 3 → Γ) → Circle}
  (hα : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) α)
  (W : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2))
  {T : TriangulationB W.carrier} (o : T.Orientation 3)

/-- **The state sum of a triangulation is the Dijkgraaf–Witten invariant** of the closed oriented
three-manifold: the sum over the colourings of the edges by elements of the group is the product
over the components of the sums over the homomorphisms from the fundamental group. -/
theorem isDijkgraafWittenInvariant_stateSum (ho : o.IsFundamental W.orientation) :
    IsDijkgraafWittenInvariant α hα W.orientation
      (T.dijkgraafWittenInvariant o fun a b c => α ![a, b, c]) := by
  have hloc : LocallyPathConnectedSpace W.carrier :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners
      (modelWithCornersEuclideanHalfSpace (2 + 1)) W.carrier
  have hX : SemilocallySimplyConnected W.carrier :=
    ChartedSpace.semilocallySimplyConnected_of_modelWithCorners
      (modelWithCornersEuclideanHalfSpace (2 + 1)) W.carrier
  have hcyc : singularChainBoundary W.carrier 3 o.singularChain = 0 :=
    o.singularChainBoundary_singularChain
  have hT : ∀ t : T.Simplex 2, ∃ s : T.Simplex 3, t.1 ⊆ s.1 :=
    LatticeConjectures.exists_top_superset (I := modelWithCornersEuclideanHalfSpace (2 + 1)) T ho.1
  have haction : ∀ (P : PrincipalBundleB Γ W.carrier) (S : ∀ x, P.proj ⁻¹' {x}),
      (P.action α hα o : ℂ) = chainPhase ((P.toPathTransport S).cochain α) o.singularChain := by
    intro P S
    have h := P.action_eq_chainPhase hα.isMulCocycle₃B o S
    rw [← PathTransport.cochain_three] at h
    rw [← h]
    congr 2
    exact (tuple_three_eta α).symm
  rw [TriangulationB.dijkgraafWittenInvariant.eq_dijkgraafWitten hT,
    dijkgraafWitten_eq_twistedPartitionFunction_orientation T o hα,
    twistedPartitionFunction_eq_finsum_out,
    finsum_isoClass_eq_bundleIntegral hX
      (fun ρ => (chainPhase (ρ.cochain α) o.singularChain : ℂ))
      (fun ρ k => by rw [chainPhase_cochain_gauge_of_boundary_eq_zero hα ρ k hcyc]) _ haction]
  exact isDijkgraafWittenInvariant_bundleIntegral_cochain W
    (o.isFundamentalCycle_singularChain_of_forall_isLocalCycleAt ho.1 ho.2) hcyc

/-- The Dijkgraaf–Witten invariant of a closed oriented three-manifold is the state sum of any of
its triangulations, and no other number. -/
theorem isDijkgraafWittenInvariant_iff_eq_stateSum (ho : o.IsFundamental W.orientation) (z : ℂ) :
    IsDijkgraafWittenInvariant α hα W.orientation z ↔
      z = T.dijkgraafWittenInvariant o fun a b c => α ![a, b, c] :=
  ⟨fun h => h.unique (isDijkgraafWittenInvariant_stateSum hα W o ho),
    fun h => h ▸ isDijkgraafWittenInvariant_stateSum hα W o ho⟩

end SharedLemmasB
