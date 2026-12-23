/-
The checks before crushing as statements about coverings.
-/
import Canon.Lemmas.NormalSurface.Gluing.NoReversedEdge
import Canon.Lemmas.NormalSurfaces.Cocycle.Exact
import Canon.Lemmas.NormalSurfaces.Cocycle.Section
import Canon.Lemmas.NormalSurfaces.Crushing.Basic
import Canon.Lemmas.NormalSurfaces.Crushing.CoveringBasic

/-!
# The cocycle checks and coverings

For a gluing without reversed edge the edge cocycles with values in a finite group are exact
exactly when the glued space has potentials for the group.  So a gluing whose components are
3-spheres passes the checks.
-/

open Metric Topology

namespace NormalSurfaces

variable {τ : Type} [Finite τ] {g : TetrahedralGluing τ} {A : Type} [AddCommGroup A]

omit [Finite τ] in
/-- Exact edge cocycles give potentials on the glued space. -/
theorem hasPotentials_of_forall_isExactCocycle
    (h : ∀ c : τ → Fin 4 → Fin 4 → A, IsEdgeCocycle g c → IsExactCocycle g c) :
    HasPotentials (Multiplicative A) g.space :=
  hasPotentials_of_forall_exists_section fun _ _ _ _ hp =>
    exists_section_of_forall_isExactCocycle hp h

/-- Potentials on the glued space make the edge cocycles exact. -/
theorem HasPotentials.isExactCocycle [Finite A] (h : HasPotentials (Multiplicative A) g.space)
    (hrev : g.HasNoReversedEdge) {c : τ → Fin 4 → Fin 4 → A} (hc : IsEdgeCocycle g c) :
    IsExactCocycle g c := by
  let _ := hc.deckAction
  obtain ⟨s, hs⟩ := h.exists_section (hc.isQuotientCoveringMap_proj hrev)
  exact hc.isExactCocycle_of_section hrev s hs

/-- A union of 3-spheres has potentials for every group. -/
theorem IsSphereUnion.hasPotentials {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    (h : IsSphereUnion X) {G : Type*} [Group G] : HasPotentials G X := by
  refine hasPotentials_of_forall_component fun x => ?_
  obtain ⟨e⟩ := h x
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : SimplyConnectedSpace (connectedComponent x) := e.toHomotopyEquiv.simplyConnectedSpace
  have := (isOpen_connectedComponent (x := x)).locallyPathConnectedSpace
  exact hasPotentials_of_simplyConnectedSpace

variable {n : ℕ} {g : TetrahedralGluing (Fin n)}

/-- **A gluing of 3-spheres passes the checks.** -/
theorem IsSphereUnion.hasExactSmallCocycles (h : IsSphereUnion g.space)
    (hrev : g.HasNoReversedEdge) : HasExactSmallCocycles g := by
  have : LocallyPathConnectedSpace (stdSimplex ℝ (Fin 4)) :=
    (convex_stdSimplex ℝ (Fin 4)).locallyPathConnectedSpace
  exact ⟨fun _ hc => (h.hasPotentials (G := Multiplicative (ZMod 2))).isExactCocycle hrev hc,
    fun _ hc => (h.hasPotentials (G := Multiplicative (ZMod 3))).isExactCocycle hrev hc⟩

/-- The checks give potentials for the groups of orders two and three. -/
theorem HasExactSmallCocycles.hasPotentials (h : HasExactSmallCocycles g) :
    HasPotentials (Multiplicative (ZMod 2)) g.space ∧
      HasPotentials (Multiplicative (ZMod 3)) g.space :=
  ⟨hasPotentials_of_forall_isExactCocycle h.1, hasPotentials_of_forall_isExactCocycle h.2⟩

end NormalSurfaces
