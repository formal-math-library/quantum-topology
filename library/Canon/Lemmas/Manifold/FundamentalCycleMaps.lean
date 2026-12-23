/-
Fundamental cycles under diffeomorphisms, and changes by chains in the boundary.
-/
import Canon.Lemmas.AlgebraicTopology.ChainSupport
import Canon.Lemmas.Manifold.LocalCyclePush
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Fundamental cycles under diffeomorphisms

An orientation-preserving diffeomorphism carries fundamental cycles to fundamental cycles, and
a fundamental cycle stays one when a chain carried by the boundary is added.
-/

open CategoryTheory Simplicial Opposite Module AlgebraicTopology
open scoped Manifold Topology ContDiff

noncomputable section

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {M' : Type} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I 1 M']

/-- A fundamental cycle plus a chain carried by the boundary is a fundamental cycle. -/
theorem IsFundamentalCycle.add_of_mem_boundary {o : Orientation I M} {n : ℕ}
    {z v : singularChain M n} (hz : IsFundamentalCycle o z)
    (hv : v ∈ singularChainsIn M (I.boundary M) n) : IsFundamentalCycle o (z + v) := by
  obtain ⟨hn, hb, hloc⟩ := isFundamentalCycle_iff.1 hz
  refine isFundamentalCycle_iff.2 ⟨hn, ?_, fun x hx => ?_⟩
  · rw [map_add]
    exact Submodule.add_mem _ hb (singularChainBoundary_mem_singularChainsIn hv)
  · have hsub : I.boundary M ⊆ ({x}ᶜ : Set M) := fun y hy hyx =>
      (I.isInteriorPoint_iff_not_isBoundaryPoint x).1 hx (Set.mem_singleton_iff.1 hyx ▸ hy)
    exact (hloc x hx).of_homologousRel
      ⟨0, v, singularChainsIn_mono hsub n hv, by rw [map_zero, add_sub_cancel_left, sub_self]⟩

/-- **Orientation-preserving diffeomorphisms carry fundamental cycles to fundamental cycles**,
for two manifolds with the same model. -/
theorem IsFundamentalCycle.push_diffeomorph {o : Orientation I M} {o' : Orientation I M'}
    {n : ℕ} {z : singularChain M n} (hz : IsFundamentalCycle o z) (ψ : M ≃ₘ^∞⟮I, I⟯ M')
    (hψ : o.Preserves o' ψ) :
    IsFundamentalCycle o' (singularChainPush n ⟨ψ, ψ.continuous⟩ z) := by
  obtain ⟨hn, hb, hloc⟩ := isFundamentalCycle_iff.1 hz
  have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  refine isFundamentalCycle_iff.2 ⟨hn, ?_, fun x' hx' => ?_⟩
  · rw [singularChainBoundary_singularChainPush]
    refine singularChainPush_mem_singularChainsIn _ _ (fun x hx => ?_) hb
    exact ((ψ.isLocalDiffeomorph x).isBoundaryPoint_iff h0).1 hx
  · obtain ⟨x, rfl⟩ := ψ.surjective x'
    have hx : I.IsInteriorPoint x := ((ψ.isLocalDiffeomorph x).isInteriorPoint_iff h0).2 hx'
    exact IsLocalCycleAt.push hn (⟨ψ, ψ.continuous⟩ : C(M, M')) hx hx'
      (ψ.mdifferentiable h0 x) (hψ x) (fun y hy => ψ.injective hy) (hloc x hx)

end Manifold
