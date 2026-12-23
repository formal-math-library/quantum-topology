import Canon.Bordism.Lagrangian
import Canon.Lemmas.Bordism.IntersectionFormEnds
import Canon.Lemmas.Duality.OrientationOfManifold
import Canon.Lemmas.FurtherProofs.RationalSurgery.Duality.Oriented.SelfPairing

/-!
# The intersection form on chains and the cup product pairing

A compact manifold of dimension `k + k` with an orientation on chains carries a form on its rational
cohomology of degree `k`. For a closed oriented manifold, oriented on chains by the chains that
represent its orientation, this form is the official cup product pairing, and no other form is.

## Main results

* `Published3.Links.RationalSurgery.isCupPairing_iff`
-/

open Set AlgebraicTopology FurtherProofs.RationalSurgery.AlgebraicTopology
open BordismB (ClosedOrientedManifold)
open scoped Manifold ContDiff

namespace Published3.Links.RationalSurgery

variable {k : ℕ}

/-- A closed oriented manifold of positive dimension is oriented on chains by the chains that
represent its orientation. -/
theorem isOrientation_closedOrientedManifold (hk : k ≠ 0) (M : ClosedOrientedManifold (k + k)) :
    IsOrientation fun (z : singularChain M.carrier (k + k)) x =>
      Manifold.IsLocalCycleAt M.orientation z x :=
  have : IsManifold (𝓡 (k + k)) 1 M.carrier := IsManifold.of_le (n := ∞) (by simp)
  Manifold.isOrientation_isLocalCycleAt M.orientation finrank_euclideanSpace_fin (by omega)
    fun _ => BoundarylessManifold.isInteriorPoint

/-- The form on the cohomology of the middle degree is the cup product pairing. -/
theorem isCupPairing_selfPairing (hk : k ≠ 0) (M : ClosedOrientedManifold (k + k)) :
    M.IsCupPairing ℚ (Oriented.selfPairing (isOrientation_closedOrientedManifold hk M) rfl) := by
  obtain ⟨z, hz⟩ := M.exists_isFundamentalCycle
  refine ⟨z, hz, fun φ ψ => ?_⟩
  have hd : singularChainBoundary M.carrier (k + k) z = 0 :=
    eq_zero_of_mem_singularChainsIn_of_disjoint (by
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty]
      exact disjoint_bot_left) hz.2.1 hz.2.1
  have hzO : IsOrientedFundamentalChain
      (fun (z : singularChain M.carrier (k + k)) x => Manifold.IsLocalCycleAt M.orientation z x)
      (univ : Set M.carrier) z :=
    ⟨by rw [hd]; exact Submodule.zero_mem _,
      fun x _ => hz.2.2 x BoundarylessManifold.isInteriorPoint⟩
  refine (Oriented.selfPairing_mk_eq _ rfl φ.2 ψ.2 isCompact_univ ?_ hzO).trans ?_
  · rw [compl_univ]
    exact fun σ hσ => (hσ (stdSimplex.vertex 0)).elim
  · rw [cochainCup_eq_cochainCupAux]

/-- **The intersection form.** A form on the rational cohomology of the middle degree of a closed
oriented manifold is its cup product pairing exactly when it is the form that is computed from
cochains. -/
theorem isCupPairing_iff (hk : k ≠ 0) (M : ClosedOrientedManifold (k + k))
    (β : LinearMap.BilinForm ℚ (singularCohomologyB ℚ M.carrier ℚ k)) :
    M.IsCupPairing ℚ β ↔
      β = Oriented.selfPairing (isOrientation_closedOrientedManifold hk M) rfl := by
  refine ⟨fun h => h.eq (isCupPairing_selfPairing hk M), ?_⟩
  rintro rfl
  exact isCupPairing_selfPairing hk M

end Published3.Links.RationalSurgery
