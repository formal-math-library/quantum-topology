/-
Local classes of relative fundamental cycles of topological manifolds.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Interface
import Canon.Lemmas.TopologicalTheories.Rho.Bounding.Generation
import Canon.Lemmas.TopManifold.Boundary

/-!
# Local classes of relative fundamental cycles

At an interior point a relative fundamental cycle generates the local homology, so it has infinite
order there; a unit multiple is again one, and a piece carries the property into the manifold
around it.

## Main results

* `FarTopology.Rank.generatesAt_of_isRelativeFundamentalCycle`: generation at interior points.
* `FarTopology.Rank.eq_zero_of_zsmul_homologousRel`: infinite order.
* `FarTopology.Rank.generatesAt_push`: generation on the open part of a piece.
-/

open AlgebraicTopology TopManifold TopManifold.IsRhoInvariant Set Topology
open FarTopology.Rho

noncomputable section

namespace FarTopology.Rank

variable {P W : Type} [TopologicalSpace P] [TopologicalSpace W]

/-- An interior point of a manifold has a chart into Euclidean space. -/
theorem exists_chart_of_notMem_boundary (hW : IsTopologicalManifold 4 W) {x : W}
    (hx : x ∉ boundary 4 W) :
    ∃ Φ : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin 4)), x ∈ Φ.source :=
  (hW.2.2 x).resolve_right fun ⟨_, Φ, h, h0⟩ => hx ⟨Φ, h, h0⟩

/-- A relative fundamental cycle generates the local homology at the interior points. -/
theorem generatesAt_of_isRelativeFundamentalCycle {z : singularChain W 4}
    (hz : IsRelativeFundamentalCycle z) {x : W} (hx : x ∉ boundary 4 W) : GeneratesAt z x := by
  refine ⟨singularChainsIn_mono (T := {x}ᶜ) (fun y hy h => hx (h ▸ hy)) _ hz.1, fun c hc => ?_⟩
  obtain ⟨m, w, u, hu, hw⟩ := hz.2 x hx c hc
  exact ⟨m, HomologousRel.symm ⟨w, u, hu, hw⟩⟩

/-- A relative fundamental cycle times a unit is one. -/
theorem isRelativeFundamentalCycle_zsmul {z : singularChain W 4}
    (hz : IsRelativeFundamentalCycle z) {s : ℤ} (hs : IsUnit s) :
    IsRelativeFundamentalCycle (s • z) := by
  refine ⟨by rw [map_smul]; exact Submodule.smul_mem _ _ hz.1, fun x hx c hc => ?_⟩
  obtain ⟨m, w, u, hu, hw⟩ := hz.2 x hx c hc
  exact ⟨m * s, w, u, hu, by rw [smul_smul, mul_assoc, Int.isUnit_mul_self hs, mul_one, hw]⟩

/-- **A relative fundamental cycle has infinite order** in the local homology of an interior
point. -/
theorem eq_zero_of_zsmul_homologousRel (hW : IsTopologicalManifold 4 W)
    {z : singularChain W 4} (hz : IsRelativeFundamentalCycle z) {x : W}
    (hx : x ∉ boundary 4 W) {m : ℤ} (h : HomologousRel {x}ᶜ (m • z) 0) : m = 0 :=
  have := hW.2.1
  (generatesAt_of_isRelativeFundamentalCycle hz hx).eq_zero_of_homologousRel
    (exists_chart_of_notMem_boundary hW hx) h

/-- The push of a relative fundamental cycle generates at the points of the open piece. -/
theorem generatesAt_push [T2Space W] (hP : IsTopologicalManifold 4 P) {e : C(P, W)}
    (he : IsPiece e) {z : singularChain P 4} (hz : IsRelativeFundamentalCycle z) {x : W}
    (hx : x ∈ e '' (boundary 4 P)ᶜ) : GeneratesAt (singularChainPush 4 e z) x := by
  have := hP.2.1
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨Φ, hpΦ⟩ := exists_chart_of_notMem_boundary hP hp
  have hsub : Φ.source ⊆ (boundary 4 P)ᶜ := fun q hq => notMem_boundary_of_mem_source Φ hq
  exact GeneratesAt.push hpΦ (he.2.2.comp (IsOpenEmbedding.inclusion hsub
    (Φ.open_source.preimage continuous_subtype_val))) (fun q hq => he.1.injective hq)
    (generatesAt_of_isRelativeFundamentalCycle hz hp)

end FarTopology.Rank

end
