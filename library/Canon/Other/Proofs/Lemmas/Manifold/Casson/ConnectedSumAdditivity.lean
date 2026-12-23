import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.SumSurgery
import Canon.Other.Proofs.Lemmas.Knot.SplitUnion.Diagram
import Canon.Other.Proofs.Lemmas.Manifold.Casson.FirstCoefficient
import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.SplitUnion
import Canon.Other.Proofs.Lemmas.QuantumInvariant.UnifiedSmallOrders

/-!
# The Casson invariant is additive under connected sums

The split union of presentations presents the connected sum and has the product of their values of
`τ_ζ`. So the unified invariant multiplies, and its coefficient of `q - 1`, six times the Casson
invariant, adds.

## Main results

* `Canon.OrientedHomologySphere.isUnifiedWRTInvariant_connectedSum`
* `Canon.IsCassonInvariant.apply_connectedSum`
-/

noncomputable section

open scoped Manifold LaurentPolynomial

namespace Canon

open ClosedOrientedManifold (isOfFinOrder_pow_four)

/-- A split union has the product of the values `τ_ζ` of its parts. -/
theorem SpatialFramedLink.IsSplitUnion.isWRTValue {A B L : SpatialFramedLink} {r : ℕ} {z : ℂˣ}
    {x y : ℂ} (h : A.IsSplitUnion B L) (hr : r ≠ 1) (hA : A.IsWRTValue r z x)
    (hB : B.IsWRTValue r z y) : L.IsWRTValue r z (x * y) := by
  obtain ⟨D, hD, rfl⟩ := hA
  obtain ⟨D', hD', rfl⟩ := hB
  have hU := h.representsFramed_disjointUnion hD hD'
  refine ⟨_, hU, ?_⟩
  obtain ⟨KU, hKU, -⟩ := id hU
  obtain ⟨K, hK, -⟩ := id hD
  obtain ⟨K', hK', -⟩ := id hD'
  rw [hKU.wrtValue_eq_thetaValue hr, hK.wrtValue_eq_thetaValue hr, hK'.wrtValue_eq_thetaValue hr,
    (LinkDiagram.Split.disjointUnion D D').thetaValue_eq]

/-- Homology spheres of one class are orientation-preservingly homeomorphic. -/
theorem OrientedHomologySphere.areOrientedHomeomorphic_of_toClass_eq
    {M N : OrientedHomologySphere} (h : M.toClass = N.toClass) :
    AreOrientedHomeomorphic M.orientation N.orientation := by
  have h' := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel _ _ h => exact h
  | refl x => exact .refl _
  | symm x y _ h => exact h.symm
  | trans x y z _ _ h h' => exact h.trans h'

/-- The unified invariant of a connected sum is the product of those of the summands. -/
theorem OrientedHomologySphere.isUnifiedWRTInvariant_connectedSum
    {M N S : OrientedHomologySphere}
    (hS : IsOrientedConnectedSum M.orientation N.orientation S.orientation) {J K : HabiroRing ℤ}
    (hJ : M.toClosedOrientedManifold.IsUnifiedWRTInvariant M.isIntegralHomologySphere J)
    (hK : N.toClosedOrientedManifold.IsUnifiedWRTInvariant N.isIntegralHomologySphere K) :
    S.toClosedOrientedManifold.IsUnifiedWRTInvariant S.isIntegralHomologySphere (J * K) := by
  have := M.isIntegralHomologySphere.connectedSpace
  have := N.isIntegralHomologySphere.connectedSpace
  intro r hr z hz x
  suffices hx : S.toClosedOrientedManifold.IsWRTInvariant r z (HabiroRing.eval ((z : ℂ) ^ 4)
      (isOfFinOrder_pow_four hr hz) J * HabiroRing.eval ((z : ℂ) ^ 4)
      (isOfFinOrder_pow_four hr hz) K) by
    rw [map_mul]
    exact ⟨fun h => h.unique hx, fun h => h ▸ hx⟩
  obtain ⟨hrz, A, ⟨M', hA, hM'⟩, hx⟩ := (hJ r hr z hz _).2 rfl
  obtain ⟨-, B, ⟨N', hB, hN'⟩, hy⟩ := (hK r hr z hz _).2 rfl
  obtain ⟨M₀, rfl, hM₀⟩ := M.exists_of_areOrientedHomeomorphic hM'.symm
  obtain ⟨N₀, rfl, hN₀⟩ := N.exists_of_areOrientedHomeomorphic hN'.symm
  obtain ⟨L, hL⟩ := A.exists_isSplitUnion B
  obtain ⟨P, Q, hP, hQ, hQP⟩ := hL.exists_isOrientedConnectedSum hA hB
  refine ⟨hrz, L, ⟨Q.toClosedOrientedManifold, hQ,
    (OrientedHomologySphere.areOrientedHomeomorphic_of_toClass_eq hQP).trans
      (hP.areOrientedHomeomorphic hS hM' hN')⟩, ?_⟩
  split_ifs at hx hy ⊢ with h1
  · rw [hx, hy, one_mul]
  · exact hL.isWRTValue h1 hx hy

/-- A function with Casson's axioms is additive under oriented connected sums. -/
theorem IsCassonInvariant.apply_connectedSum {lam : OrientedHomologySphere → ℤ}
    (hlam : IsCassonInvariant lam) {M N S : OrientedHomologySphere}
    (hS : IsOrientedConnectedSum M.orientation N.orientation S.orientation) :
    lam S = lam M + lam N := by
  obtain ⟨J, -, hJ⟩ := ClosedOrientedManifold.exists_unifiedWRTInvariant_of_singleValued
    (fun M hM => have := hM.connectedSpace; M.exists_isPresentedBy)
    fun _ _ _ _ _ _ hx hy => hx.unique hy
  have hM : M.toClosedOrientedManifold.IsUnifiedWRTInvariant M.isIntegralHomologySphere
      (J M.toClosedOrientedManifold) := hJ _ M.isIntegralHomologySphere
  have hN : N.toClosedOrientedManifold.IsUnifiedWRTInvariant N.isIntegralHomologySphere
      (J N.toClosedOrientedManifold) := hJ _ N.isIntegralHomologySphere
  have e := hlam.coeff_one_taylorOne
    (OrientedHomologySphere.isUnifiedWRTInvariant_connectedSum hS hM hN)
  rw [map_mul, PowerSeries.coeff_mul] at e
  simp [Finset.Nat.antidiagonal_succ, hM.coeff_zero_taylorOne, hN.coeff_zero_taylorOne,
    hlam.coeff_one_taylorOne hM, hlam.coeff_one_taylorOne hN] at e
  omega

end Canon

end
