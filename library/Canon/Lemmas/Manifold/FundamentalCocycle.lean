/-
An integral cocycle with value one on the fundamental class of a closed connected manifold.
-/
import Canon.Lemmas.Manifold.FundamentalClassGenerator
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Canon.Lemmas.Manifold.RealFundamentalClass.Basic
import Canon.Lemmas.SingularCohomology.IntegralExtension

/-!
# A cocycle dual to the fundamental class

## Main results

* `Manifold.exists_fundamentalCocycle`: on a closed connected oriented manifold some integral
  cocycle has the value one on the fundamental cycles.
-/

open AlgebraicTopology Module
open scoped Manifold

noncomputable section

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M] [BoundarylessManifold I M]

/-- On a closed connected oriented manifold some integral cocycle has the value one on the
fundamental cycles. -/
theorem exists_fundamentalCocycle (o : Orientation I M) {d : ℕ} (hd : finrank ℝ E = d + 1) :
    ∃ φ : singularCocyclesB ℤ M ℤ (d + 1), ∀ z, IsFundamentalCycle o z →
      Finsupp.linearCombination ℤ (φ : singularCochain M ℤ (d + 1)) z = 1 := by
  obtain ⟨z, hz⟩ := exists_isFundamentalCycle_of_compactSpace o hd
  have h1 (y : relativeCycles M (∅ : Set M) (d + 1)) := hz.exists_boundary_eq_sub_zsmul
    (eq_zero_of_mem_singularChainsIn_of_disjoint (disjoint_bot_left (a := (∅ : Set M))) y.2 y.2)
  choose m w hw using h1
  have huniq (y : relativeCycles M (∅ : Set M) (d + 1)) (n : ℤ) (v : singularChain M (d + 1 + 1))
      (hv : (singularChainBoundary M (d + 1 + 1) v : singularChain M (d + 1)) = y.1 - n • z) :
      m y = n := by
    by_contra hne
    refine hz.zsmul_ne_boundary (sub_ne_zero.2 hne) (v - w y) ?_
    rw [map_sub, hv, hw]
    module
  obtain ⟨φ, hφ, h⟩ := exists_mem_relativeCocycles_eq_int (AddMonoidHom.mk' m fun a b =>
      huniq _ _ (w a + w b) (by rw [map_add, hw, hw, Submodule.coe_add]; module)).toIntLinearMap
    (fun y hy => huniq y 0 0 (by
      rw [eq_zero_of_mem_singularChainsIn_of_disjoint (disjoint_bot_left (a := (∅ : Set M))) hy hy]
      simp))
    fun v y hv => huniq y 0 v (by rw [hv, zero_smul, sub_zero])
  refine ⟨⟨φ, hφ.2⟩, fun y hy => ?_⟩
  obtain ⟨c, hc⟩ := hz.exists_boundary_eq_sub hy
  exact (h ⟨y, mem_relativeCycles.2 (hy.boundary_eq_zero.symm ▸ Submodule.zero_mem _)⟩).trans
    (huniq _ 1 c (by rw [hc, one_smul]))

end Manifold
