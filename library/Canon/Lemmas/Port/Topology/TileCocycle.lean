import Canon.Lemmas.Port.Topology.GaugeMonodromy
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Values on tiles from values around points

Let closed sets `A t` cover a simply connected space so that each point has a neighbourhood whose
points lie in no other tiles than the point itself. If around each point group elements are given
for the tiles there, compatible up to a constant left factor, then there are elements for all the
tiles that agree with them around every point, and they are unique up to a constant left factor.
-/

noncomputable section

open Filter Set Topology

namespace Port

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G]

/-- On a simply connected space local gauges come from one function. -/
theorem LocalGauges.exists_global [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {ι : Type*} (L : LocalGauges X G ι) :
    ∃ s : X → G, ∀ i, ∀ x ∈ L.baseSet i,
      ∀ᶠ y in 𝓝 x, s y * (L.gauge i y)⁻¹ = s x * (L.gauge i x)⁻¹ := by
  obtain ⟨x₀⟩ : Nonempty X := PathConnectedSpace.nonempty
  refine ⟨fun x => L.holonomy (.mk (PathConnectedSpace.somePath x₀ x)), fun i x hx => ?_⟩
  obtain ⟨W, ⟨hW, hxW, hWc⟩, hWi⟩ := (isOpen_isPathConnected_basis x).mem_iff.1
    ((L.isOpen_baseSet i).mem_nhds hx)
  filter_upwards [hW.mem_nhds hxW] with y hy
  have hJ := hWc.joinedIn x hxW y hy
  have hpar : L.IsParallel hJ.somePath fun t => L.gauge i (hJ.somePath t) := fun s =>
    ⟨i, hWi (hJ.somePath_mem s), Eventually.of_forall fun t => by simp⟩
  have hhol := L.eq_mul_holonomy hpar
  simp only [Path.source, Path.target] at hhol
  have hsum : L.holonomy (.mk (PathConnectedSpace.somePath x₀ y)) =
      L.holonomy (.mk (PathConnectedSpace.somePath x₀ x)) * L.holonomy (.mk hJ.somePath) := by
    rw [← L.holonomy_trans, ← Path.Homotopic.Quotient.mk_trans]
    exact congrArg L.holonomy
      (Path.Homotopic.Quotient.eq.2 (SimplyConnectedSpace.paths_homotopic _ _))
  simp only [hsum, hhol, mul_inv_rev, mul_assoc, mul_inv_cancel_left]

end Port

end
