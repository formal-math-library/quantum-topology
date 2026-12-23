/-
A chain of three curves lies in a two-holed torus.
-/
import Canon.Surface.Wajnryb.Proofs.ChainsNeighbourhood

/-!
# The two-holed torus around a chain of three curves

Around each curve of a chain runs a thin strip, and the strips of neighbouring curves cross in one
square.  The strips of three curves together are a regular neighbourhood of the chain, a torus with
two boundary circles.

## Main results

* `Surface.IsCurveChain.exists_isChainNeighbourhood_three`: every chain of three curves on a closed
  oriented surface has such a neighbourhood.
-/

open Set Function
open scoped Manifold ContDiff

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S]

/-- **The two-holed torus.**  A chain of three curves on a closed oriented surface has a regular
neighbourhood that is a torus with two boundary circles. -/
theorem IsCurveChain.exists_isChainNeighbourhood_three (o : Manifold.Orientation (𝓡 2) S)
    {a b c : Set S} (h : IsCurveChain ![a, b, c]) : ∃ d e N, IsChainNeighbourhood a b c d e N := by
  let C : ℕ → Set S := fun i => if i = 1 then a else if i = 2 then b else c
  have hC : (fun i : Fin 3 => C (i + 1)) = ![a, b, c] := by
    funext i
    fin_cases i <;> rfl
  have hc : IsCurveChain fun i : Fin 3 => C (i + 1) := hC ▸ h
  obtain ⟨P⟩ := hc.exists_chainPlumbing o (by norm_num)
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / P.width)
  have hm3 : 3 ≤ max m 3 := le_max_right m 3
  have hδ : 1 / (4 * (((max m 3 : ℕ) : ℝ) + 1)) < P.width := by
    have h1 : (m : ℝ) ≤ (max m 3 : ℕ) := by exact_mod_cast le_max_left m 3
    have h2 : 1 < m * P.width := (div_lt_iff₀ P.width_pos).1 hm
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [P.width_pos]
  set δ : ℝ := 1 / (4 * (((max m 3 : ℕ) : ℝ) + 1)) with hδm
  have hδ0 : 0 < δ := by positivity
  have hw := P.width_le
  obtain ⟨hcomp, hfr, hcl⟩ := ChainPlumbing.frontier_bandSet (P := P) le_rfl hm3 hδm hδ
  obtain ⟨hs0, hsd, hdisj⟩ := ChainPlumbing.isSimpleClosedCurve_circles (P := P) le_rfl hm3 hδm hδ
  have hK : a ∪ b ∪ c ⊆ interior (P.bandSet δ) := by
    rw [show a = C 1 from rfl, show b = C 2 from rfl, show c = C 3 from rfl,
      ← P.range_core 1 le_rfl (by norm_num), ← P.range_core 2 (by norm_num) (by norm_num),
      ← P.range_core 3 (by norm_num) le_rfl]
    rintro _ ((⟨s, rfl⟩ | ⟨s, rfl⟩) | ⟨s, rfl⟩) <;>
      exact P.strip_mem_interior_bandSet (by linarith) (by simp) (by simpa using hδ0)
  refine ⟨P.nearCircle δ, P.farCircle δ, P.bandSet δ, h, ⟨hcomp, hK, hcl,
    ⟨2, ![P.nearCircle δ, P.farCircle δ], ?_, ?_, ?_⟩,
      P.isDeformationRetract_bandSet le_rfl hδ0.le hδ,
      fun x _ => ⟨chartAt _ x, mem_chart_source _ x⟩⟩,
    ChainPlumbing.isOfType_bandSet (P := P) le_rfl hm3 hδm hδ, hs0, hsd, hdisj, hfr⟩
  · intro i
    fin_cases i
    exacts [hs0, hsd]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact hdisj
      | exact hdisj.symm
  · rw [hfr]
    ext x
    simp [Fin.exists_fin_two]

end Surface
