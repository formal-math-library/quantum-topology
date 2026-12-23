/-
A vertex with a certified lattice is standard.
-/
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.LatticeMembers
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.StandardGraph
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Splitting.ModelLatticeRigid

/-!
# Lattice vertices are standard

A marked vertex whose even part is certified as a lattice, with its ends marking the stabilisers
of the cusps and no fibre, meets the conditions of a standard vertex: two ends share no even
element but the identity and the even part is rigid.

## Main results

* `LowDimensionalTopology.Refuter.isStandardVertex_lattice`.
-/

open Hyperbolic LowDimensionalTopology.GraphSystems LowDimensionalTopology.Splitting

noncomputable section

namespace LowDimensionalTopology.Refuter

/-- **A lattice vertex is standard**, also when only some of its marked ends are counted. -/
theorem isStandardVertex_lattice {G J : Type} [Group G] [Finite J] {X : MarkedVertex G}
    {D : LatticeData G J} {ρ : G →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)}
    {small : Prop} (hsmall : ¬small) (h : D.IsCertificate ρ X.parity.ker) {ends : List ℕ}
    (hm : D.Marks ends X.mark) (hends : ∀ e ∈ X.ends, e ∈ ends) (hfib : X.fibre = 1)
    (hev : ∀ e ∈ X.ends, IsEvenEnd X.parity (X.mark e))
    (htf : ∀ a, X.parity a = 1 → IsOfFinOrder a → a = 1) : IsStandardVertex X small where
  fibre_conj g := Or.inl (by rw [hfib]; group)
  torsionFree := htf
  injective e he := hm.injective e (hends e he)
  evenEnd := hev
  star _ e he e' he' g hne a ha hga hpar := by
    refine ⟨1, one_pos, 0, ?_⟩
    rw [pow_one, zpow_zero]
    exact LatticeData.IsCertificate.eq_one_of_mem_two_ends (X := { X with ends := ends }) h
      (fun a ha => htf a ha) hm (hends e he) (hends e' he') hne ha hga hpar
  rigid _ := isRigid_of_map_lattice le_rfl h.injective X.parity.ker
    (h.isTorsionFreeLattice fun a ha => htf a ha)
  small_end hs := absurd hs hsmall
  small_squares hs := absurd hs hsmall

end LowDimensionalTopology.Refuter
