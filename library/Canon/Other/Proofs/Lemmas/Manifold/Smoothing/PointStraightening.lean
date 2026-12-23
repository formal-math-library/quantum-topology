import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Diffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.EndCap
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.PointHandle

/-!
# Straightening zero-handles

An open embedding of Euclidean space in itself can be changed on a compact set to be a local
diffeomorphism at the origin. The embedding pulls back a smooth structure to the torus, which is
diffeomorphic to the standard one as homeomorphic closed three-manifolds are; lifted to the
universal cover and squeezed into a ball, this diffeomorphism gives the change.

## Main results

* `Canon.Smoothing.handleStraightens_zero`
-/

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Canon.Smoothing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Zero-handles straighten. -/
theorem handleStraightens_zero : HandleStraightens 0 := by
  intro h hh _
  obtain ⟨ε, hε, F, hper, hF⟩ := exists_periodic_localDiffeomorph_space
  have h0 : (0 : E3) ∈ planesNhd 3 ε := by simp [planesNhd, hε, Fin.prod_univ_three]
  obtain ⟨_, _, o, χ, hχ, hreg⟩ := exists_torusStructure hh hε hper hF
  let e : FlatTorus.Space 3 ≃ₜ (⊤ : Opens (FlatTorus.Space 3)) :=
    (Homeomorph.Set.univ _).symm
  have : CompactSpace (⊤ : Opens (FlatTorus.Space 3)) := e.compactSpace
  have : ConnectedSpace (FlatTorus.Space 3) :=
    inferInstanceAs (ConnectedSpace (Fin 3 → UnitAddCircle))
  have : ConnectedSpace (⊤ : Opens (FlatTorus.Space 3)) :=
    e.surjective.connectedSpace e.continuous
  obtain ⟨Φ⟩ := Canon.nonempty_diffeomorph_of_homeomorph o (FlatTorus.orientation 3) e.symm
  obtain ⟨h', hh', hr, hK, hd⟩ := exists_regular_origin_of_diffeomorph hh (hF 0 h0) e
    (χ := fun y => χ y) (.of_forall hχ) hreg Φ
  refine ⟨h', hh', hr, hK, fun x hx => ?_⟩
  rwa [show x = 0 from by ext i; simpa using hx i (Nat.zero_le _)]

end Canon.Smoothing
