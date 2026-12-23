/-
The real fundamental class of a closed oriented manifold.
-/
import Canon.Lemmas.Manifold.OrientationAtlas
import Canon.Lemmas.Manifold.TorusCubeCycle

/-!
# Multiples of a fundamental cycle are not boundaries

* `Manifold.IsLocalCycleAt.zsmul_not_homologousRel_zero`: a non-zero multiple of a chain of an
  oriented manifold of positive dimension which represents the orientation at an interior point `x`
  is not homologous to zero relative to the complement of `x`.
* `Manifold.IsFundamentalCycle.zsmul_ne_boundary`: a non-zero multiple of a fundamental cycle of a
  closed oriented manifold of positive dimension is not a boundary.
-/

universe u

open CategoryTheory Simplicial Opposite Module

noncomputable section

namespace Manifold

open AlgebraicTopology
open scoped Manifold Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- A non-zero multiple of a chain of an oriented manifold of positive dimension which
represents the orientation at an interior point `x` is not homologous to zero relative to the
complement of `x`. -/
theorem IsLocalCycleAt.zsmul_not_homologousRel_zero [T2Space M] [FiniteDimensional ℝ E]
    {o : Orientation I M} {d : ℕ} (hE : finrank ℝ E = d + 1) {z : singularChain M (d + 1)}
    {x : M} (hx : I.IsInteriorPoint x) (hz : IsLocalCycleAt o z x) {N : ℤ} (hN : N ≠ 0) :
    ¬ HomologousRel {x}ᶜ (N • z) 0 := by
  intro h0
  have hq : extChartAt I x x ∈ interior (extChartAt I x).target :=
    extChartAt_mem_interior_target (mem_extChartAt_source x) hx
  obtain ⟨a, ha, t₀, w, ht₀, haff, hw, hωw, hgen, -⟩ :=
    exists_affineSimplexOn_isLocalGenerator hE isOpen_interior
      (continuousOn_extChartAt_symm_interior (I := I) x) (injOn_extChartAt_symm_interior x)
      (fun U hU hUo => isOpen_extChartAt_symm_image x hU hUo) hq
      (finBasisOfFinrankEq ℝ E hE).orientation
  obtain ⟨c, hc, hrep⟩ := exists_chartRep o (Nat.succ_ne_zero d) hE hE isOpen_interior
    (continuousOn_extChartAt_symm_interior (I := I) x) (injOn_extChartAt_symm_interior x)
    (fun U hU hUo => isOpen_extChartAt_symm_image x hU hUo) hq
    (finBasisOfFinrankEq ℝ E hE).orientation
  have hloc := hrep.isLocalCycleAt (isOpen_interior.mem_nhds hq)
    (injOn_extChartAt_symm_interior x) a ha t₀ ht₀ haff w hw hωw
  rw [(extChartAt I x).left_inv (mem_extChartAt_source x)] at hloc hgen
  have h1 := ((IsLocalCycleAt.homologousRel hE hx hloc hz).zsmul N).trans h0
  rw [Finsupp.smul_single, smul_eq_mul] at h1
  have hc0 := hgen.1 (N * c) h1
  rcases hc with rfl | rfl
  · exact hN (by simpa using hc0)
  · exact hN (by simpa using hc0)

/-- **A non-zero multiple of a fundamental cycle of a closed oriented manifold of positive
dimension is not a boundary.** -/
theorem IsFundamentalCycle.zsmul_ne_boundary [T2Space M] [FiniteDimensional ℝ E]
    [BoundarylessManifold I M] [Nonempty M] {o : Orientation I M} {d : ℕ}
    {z : singularChain M (d + 1)} (hz : IsFundamentalCycle o z) {N : ℤ} (hN : N ≠ 0)
    (w : singularChain M (d + 1 + 1)) : singularChainBoundary M (d + 1 + 1) w ≠ N • z := by
  intro hw
  obtain ⟨x⟩ := ‹Nonempty M›
  have hx : I.IsInteriorPoint x := BoundarylessManifold.isInteriorPoint
  refine IsLocalCycleAt.zsmul_not_homologousRel_zero hz.1 hx (hz.2.2 x hx) hN
    ⟨-w, 0, Submodule.zero_mem _, ?_⟩
  rw [map_neg, hw]
  abel

end Manifold
