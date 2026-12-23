/-
Smooth functions which are one on a smaller solid torus of a tube and supported in a larger one.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Pieces.TubeCutoff

/-!
# Bump functions of solid tori

For radii `0 < a < b` a smooth function equal to one on the closed solid torus of radius `a`,
with support in that of radius `b`.

## Main results

* `Knot.Tube.exists_bump`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Metric Function
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Knot.Tube

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}

omit [IsManifold (𝓡 3) ∞ M] in
open Classical in
/-- **A bump function of a solid torus.** -/
theorem exists_bump (T : Tube L) (i : Fin n) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ χ : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ χ ∧ tsupport χ ⊆ T i '' (univ ×ˢ closedBall 0 b) ∧
      ∀ t w, ‖w‖ ≤ a → χ (T i (t, w)) = 1 := by
  let β : ContDiffBump (0 : ℂ) := ⟨a, b, ha, hab⟩
  let χ : M → ℝ := fun y => if hy : ∃ p, T i p = y then β hy.choose.2 else 0
  have hχ : ∀ p, χ (T i p) = β p.2 := fun p => by
    have hy : ∃ p', T i p' = T i p := ⟨p, rfl⟩
    simp only [χ, dif_pos hy]
    exact congrArg β (T.injective hy.choose_spec).2.1
  set C := T i '' (univ ×ˢ closedBall (0 : ℂ) b) with hC
  have hzero : ∀ y ∉ C, χ y = 0 := fun y hy => by
    by_cases h' : ∃ p, T i p = y
    · obtain ⟨p, rfl⟩ := h'
      rw [hχ]
      refine β.zero_of_le_dist (le_of_not_gt fun hlt => hy ⟨p, ⟨mem_univ _, ?_⟩, rfl⟩)
      exact mem_closedBall.2 hlt.le
    · exact dif_neg h'
  refine ⟨χ, fun y => ?_, closure_minimal (fun y hy => by_contra fun h' => hy (hzero y h'))
    (T.isClosed_image_closedBall i b), fun t w hw => ?_⟩
  · by_cases hy : y ∈ C
    · obtain ⟨p, -, rfl⟩ := hy
      refine Manifold.contMDiffAt_of_comp_eventuallyEq (by simp) (T.contMDiff_self i p)
        (T.mfderiv_self_bijective i p) (f' := fun q : ℝ × ℂ => β q.2)
        (contMDiffAt_iff_contDiffAt.2 (β.contDiff.comp contDiff_snd).contDiffAt)
        (Eventually.of_forall hχ)
    · exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (eventually_of_mem ((T.isClosed_image_closedBall i b).isOpen_compl.mem_nhds hy) hzero)
  · exact (hχ (t, w)).trans (β.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hw))

end Knot.Tube

end
