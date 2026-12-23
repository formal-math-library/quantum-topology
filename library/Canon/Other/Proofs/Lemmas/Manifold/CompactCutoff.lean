import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Cut-off functions of compact sets

In a Hausdorff manifold a compact set has, inside each open set around it, a smooth cut-off
function which is one near the set; no σ-compactness is needed.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- A compact set has a smooth cut-off function supported in a given open set around it. -/
theorem exists_cutoff_of_isCompact {S G : Set M} (hS : IsCompact S) (hG : IsOpen G)
    (hSG : S ⊆ G) :
    ∃ (χ : M → ℝ) (N : Set M), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ χ ∧ IsOpen N ∧ S ⊆ N ∧
      (∀ x ∈ N, χ x = 1) ∧ tsupport χ ⊆ G ∧ ∀ x, χ x ∈ Icc (0 : ℝ) 1 := by
  classical
  have hb : ∀ x ∈ S, ∃ f : SmoothBumpFunction 𝓘(ℝ, E) x, tsupport f ⊆ G := fun x hx ↦
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) x).mem_iff.1 (hG.mem_nhds (hSG hx))
      |>.imp fun f hf ↦ hf.2
  choose f hf using hb
  obtain ⟨s, hs⟩ := hS.elim_nhds_subcover' (fun x hx ↦ {y | (1 : ℝ) / 2 < f x hx y}) fun x hx ↦
    (isOpen_lt continuous_const (f x hx).continuous).mem_nhds (by
      show (1 : ℝ) / 2 < f x hx x
      rw [SmoothBumpFunction.eq_one]; norm_num)
  set F : M → ℝ := fun y ↦ ∑ x ∈ s, f x.1 x.2 y
  have hFc : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ F := contMDiff_finsetSum fun x _ ↦ (f x.1 x.2).contMDiff
  refine ⟨fun y ↦ Real.smoothTransition (2 * F y), {y | (1 : ℝ) / 2 < F y},
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).contMDiff.comp hFc,
    isOpen_lt continuous_const hFc.continuous, fun y hy ↦ ?_,
    fun y hy ↦ Real.smoothTransition.one_of_one_le (by linarith [show (1 : ℝ) / 2 < F y from hy]),
    ?_, fun y ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩⟩
  · obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (hs hy)
    exact lt_of_lt_of_le hxy
      (Finset.single_le_sum (f := fun x : S ↦ f x.1 x.2 y) (fun x _ ↦ (f x.1 x.2).nonneg) hx)
  · refine (closure_minimal (t := ⋃ x ∈ s, tsupport (f x.1 x.2)) (fun y hy ↦ ?_)
      (isClosed_biUnion_finset fun x _ ↦ isClosed_tsupport _)).trans
      (iUnion₂_subset fun x _ ↦ hf x.1 x.2)
    by_contra hyU
    refine hy ?_
    have : F y = 0 := Finset.sum_eq_zero fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hyU (mem_biUnion hx h)
    simp [this]

end Canon
