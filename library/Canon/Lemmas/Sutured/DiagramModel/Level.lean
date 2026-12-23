/-
The level on the product of a surface and the line with handles.
-/
import Canon.Lemmas.Sutured.DiagramModel.Space

/-!
# The level

On the product of a surface and the line with handles the coordinate of the line extends to a
smooth level, with a saddle in each handle.

## Main definitions

* `Sutured.DiagramModel.IsModelSpace a ε j k`: the product with the handles.

## Main results

* `Sutured.DiagramModel.exists_level`
-/

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.DiagramModel

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : Type}
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The manifold `N` is the product `S × ℝ` with handles in place of the half lines. -/
abbrev IsModelSpace (a : ι → Circle × ℝ → S) (ε : ι → ℝ) (j : S × ℝ → N)
    (k : ι → ℂ × ℝ → N) : Prop :=
  IsInPlace lineModel lineModel (𝓡 3) (slits a ε) axis (handleMap a ε) j k

variable {a : ι → Circle × ℝ → S} {ε : ι → ℝ} {j : S × ℝ → N} {k : ι → ℂ × ℝ → N}

/-- **The level**: the coordinate of the line extends over the handles. -/
theorem exists_level (P : IsModelSpace a ε j k) :
    ∃ s : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s ∧ (∀ x ∉ slits a ε, s (j x) = x.2) ∧
      ∀ i p, s (k i p) = ε i * Real.exp (p.2 ^ 2 - ‖p.1‖ ^ 2) := by
  obtain ⟨s, hs, hs'⟩ := P.exists_desc (f := Prod.snd)
    (g := fun i p => ε i * Real.exp (p.2 ^ 2 - ‖p.1‖ ^ 2)) fun i p _ => rfl
  refine ⟨s, fun m => ?_, hs, hs'⟩
  rcases P.cover m with ⟨x, hx, rfl⟩ | ⟨i, p, -, rfl⟩
  · exact P.contMDiffAt_old hs hx contMDiffAt_snd
  · refine P.contMDiffAt_copy ?_
    simp only [hs']
    have h : ContDiff ℝ ∞ fun p : ℂ × ℝ => ε i * Real.exp (p.2 ^ 2 - ‖p.1‖ ^ 2) :=
      contDiff_const.mul ((contDiff_snd.pow 2).sub (contDiff_fst.norm_sq ℝ)).exp
    exact h.contMDiff.contMDiffAt.comp p (contMDiffAt_fst.prodMk_space contMDiffAt_snd)

end Sutured.DiagramModel

end
