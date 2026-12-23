/-
Standard models of the lattice vertices of a rigid splitting.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Hyperbolic.VertexStandard
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.LatticeVertexModel

/-!
# Standard models of lattice vertices

Let the stabiliser of a vertex without fibre of a rigid splitting be listed and act as a lattice
with the edges at the vertex as its cusps, one marked end for each orbit of edges.  Then these
data give a model of the vertex with all ends glued, which is standard and has a certificate of a
lattice with its marks.

## Main definitions

* `LowDimensionalTopology.Refuter.IsLatticeModel`: the data for the completeness of the lattice test.

## Main results

* `LowDimensionalTopology.Refuter.exists_vertexModel_lattice`
-/

open MulAction Hyperbolic Hyperbolic.HalfSpaceModel NormalSurfaces.Conjugacy
open LowDimensionalTopology.GraphSystems LowDimensionalTopology.Splitting

noncomputable section

namespace LowDimensionalTopology.Refuter

/-- A marked vertex is a lattice vertex: its even part is a lattice, with a certificate of the
lattice and of the marks of its ends. -/
def IsLatticeModel {G : Type} [Group G] (X : MarkedVertex G) : Prop :=
  X.parity.ker.FiniteIndex ∧ ∃ (k : ℕ) (D : LatticeData G (Fin k))
    (σ : G →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)),
    D.IsCertificate σ X.parity.ker ∧
    (∀ a, ∀ g ∈ cuspStab (X.parity.ker.map σ) a, (∀ x, (a (g x)).height = (a x).height) →
      ∃ u, ∀ x, a (g x) = similarity 1 one_pos (.refl ℝ _) u (a x)) ∧
    D.Marks X.ends X.mark

variable {O : Type} [Group O] {V : Type} [MulAction O V] {T : SimpleGraph V}
  {χ : O →* Multiplicative (ZMod 2)} {small : Set V} {fibre : V → O}

/-- **A lattice vertex has a model.** -/
theorem exists_vertexModel_lattice (h : IsRigidSplitting χ.ker T small fibre) {v : V}
    (hv : v ∉ small) (hfib : fibre v = 1) [(χ.ker.subgroupOf (stabilizer O v)).FiniteIndex]
    (ρ : stabilizer O v →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)) (hρ : Function.Injective ρ)
    (hΓ : IsTorsionFreeLattice ((χ.ker.subgroupOf (stabilizer O v)).map ρ))
    (htrans : ∀ a, ∀ g ∈ cuspStab ((χ.ker.subgroupOf (stabilizer O v)).map ρ) a,
      (∀ x, (a (g x)).height = (a x).height) →
        ∃ u, ∀ x, a (g x) = similarity 1 one_pos (.refl ℝ _) u (a x))
    (c : V → (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2))
    (hc : ∀ w, T.Adj v w → ∃ k : χ.ker.subgroupOf (stabilizer O v), k ≠ 1 ∧
      fixedBoundary (ρ k) = {cuspPoint (c w)})
    (hequiv : ∀ w, T.Adj v w → ∀ g : stabilizer O v,
      boundaryMap (ρ g) (cuspPoint (c w)) = cuspPoint (c ((g : O) • w)))
    (hinj : ∀ w w', T.Adj v w → T.Adj v w' → cuspPoint (c w) = cuspPoint (c w') → w = w')
    (hcusp : ∀ H : Subgroup (χ.ker.subgroupOf (stabilizer O v)),
      Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
        ∃ w, T.Adj v w ∧ ∀ g ∈ H, ((g : stabilizer O v) : O) • w = w)
    {Q : Presentation} (φ : listedGroup Q ≃* stabilizer O v)
    {n : ℕ} (m : Fin n → MarkedEnd (stabilizer O v)) (edge : Fin n → V)
    (hm : ∀ i, (m i).Injective) (hadj : ∀ i, T.Adj v (edge i))
    (hrange : ∀ i g, g ∈ (m i).range ↔ (g : O) • edge i = edge i)
    (horb : ∀ i j (g : stabilizer O v), (g : O) • edge i = edge j → i = j)
    (honto : ∀ w, T.Adj v w → ∃ i, ∃ g : stabilizer O v, (g : O) • edge i = w)
    (hev : ∀ i, IsEvenEnd (χ.comp (stabilizer O v).subtype) (m i))
    (refl : List (stabilizer O v)) :
    ∃ M : VertexModel T χ v, M.presentation = Q ∧ M.vertex.ends = List.range n ∧
      M.glued = List.range n ∧ M.vertex.fibre = 1 ∧
      M.vertex.mirrors = List.range refl.length ∧
      (∀ j < refl.length, M.equiv (M.vertex.mirror j) = refl.getD j 1) ∧
      (∀ i : Fin n, M.edge i = edge i ∧ (M.vertex.mark i).map M.equiv.toMonoidHom = m i) ∧
      IsLatticeModel M.vertex ∧
      ∀ sm : Prop, ¬ sm → IsStandardVertex { M.vertex with ends := M.glued } sm := by
  obtain ⟨M, rfl, hglued, hends, hfibM, hmir, hmk, hrefl⟩ :=
    exists_vertexModel_of_edgeMarks (χ := χ) φ edge m hadj hm hrange horb honto refl
  have hlt : ∀ {e}, e ∈ M.glued → e < n := fun he => List.mem_range.1 (hglued ▸ he)
  have hev' : ∀ e ∈ M.vertex.ends, IsEvenEnd M.vertex.parity (M.vertex.mark e) := fun e he => by
    have h1 := hev ⟨e, List.mem_range.1 (hends ▸ he)⟩
    rw [← (hmk ⟨e, _⟩).2] at h1
    rcases hm' : M.vertex.mark e with y | y <;>
      simpa [IsEvenEnd, MarkedEnd.map, hm', M.parity_eq] using h1
  have hfin : M.vertex.parity.ker.FiniteIndex := ⟨by
    rw [show M.vertex.parity.ker = (χ.ker.subgroupOf (stabilizer O v)).comap M.equiv.toMonoidHom
      from Subgroup.ext fun g => by simp [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, M.parity_eq],
      Subgroup.index_comap_of_surjective _ M.equiv.surjective]
    exact Subgroup.FiniteIndex.index_ne_zero⟩
  have hpar : ∀ g, M.vertex.parity g = 1 ↔ (M.equiv g : O) ∈ χ.ker := fun g => by
    rw [M.parity_eq, MonoidHom.mem_ker]
  have hge : M.glued = M.vertex.ends := hglued.trans hends.symm
  obtain ⟨k, D, hD, hmarks, hstd⟩ := h.exists_marks_standard hv hfib ρ hρ hΓ htrans c hc hequiv hinj
    hcusp M.equiv (X := M.vertex) (sm := False) not_false hpar hfibM (ends := M.glued)
    (fun _ he => hge ▸ he) hev' (fun e he => M.injective e (M.glued_subset e he)) M.edge
    (fun e he => ⟨M.adj e he, M.range_iff e he⟩) M.orbit_inj M.orbit_cover
  refine ⟨M, rfl, hends, hglued, hfibM, hmir, hrefl, hmk,
    ⟨hfin, k, D, _, hD, ?_, hge ▸ hmarks⟩, fun sm hsm => ?_⟩
  · rw [show M.vertex.parity.ker = (χ.ker.subgroupOf (stabilizer O v)).comap M.equiv.toMonoidHom
      from Subgroup.ext fun g => hpar g, ← Subgroup.map_map,
      Subgroup.map_comap_eq_self_of_surjective M.equiv.surjective]
    exact htrans
  · rw [show sm = False from eq_false hsm, hge]
    exact hstd

end LowDimensionalTopology.Refuter

end
