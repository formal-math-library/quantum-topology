/-
Continuous maps that are smooth off a closed set.
-/
import Canon.Lemmas.Manifold.SmoothRetraction
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Smoothing a map near a closed set

A continuous map to the product of the line with a closed manifold, smooth off a closed set, is
changed near this set to a smooth one.

## Main results

* `Manifold.exists_contMDiff_eqOn_compl`: the smooth map.
-/

open Set Function Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [SigmaCompactSpace X]
  [T2Space X] {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [CompactSpace M] [T2Space M]

/-- **Smoothing near a closed set**: a continuous map to the product of the line with a closed
manifold which is smooth off a closed set `S` agrees off any neighbourhood of `S` with a smooth
map. -/
theorem exists_contMDiff_eqOn_compl {F : X → ℝ × M} (hF : Continuous F) {S U : Set X}
    (hS : IsClosed S) (hU : IsOpen U) (hSU : S ⊆ U)
    (hsm : ∀ x ∉ S, ContMDiffAt I (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞ F x) :
    ∃ F' : X → ℝ × M, ContMDiff I (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞ F' ∧ ∀ x ∉ U, F' x = F x := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨F, fun x => isEmptyElim x, fun _ _ => rfl⟩
  have : Nonempty M := ⟨(F x₀).2⟩
  obtain ⟨m, ι, Ω, r, hι, hΩ, hr, hmem, hinv⟩ := exists_smooth_retraction (n := n) (M := M)
  obtain ⟨δ, hδ, hδΩ⟩ := (isCompact_range hι.continuous).exists_thickening_subset_open hΩ
    (range_subset_iff.2 hmem)
  have hFι : Continuous fun x => ((F x).1, ι (F x).2) :=
    (continuous_fst.comp hF).prodMk (hι.continuous.comp (continuous_snd.comp hF))
  obtain ⟨g, hg, hgU, -⟩ := hFι.exists_contMDiff_approx_and_eqOn I ⊤ continuous_const
    (fun _ => hδ) hU.isClosed_compl
    (hS.isOpen_compl.mem_nhdsSet.2 (compl_subset_compl.2 hSU)) fun x hx =>
      ((contMDiff_fst.contMDiffAt.comp x (hsm x hx)).prodMk_space
        (hι.contMDiffAt.comp x (contMDiff_snd.contMDiffAt.comp x (hsm x hx)))).contMDiffWithinAt
  have hgs : ContMDiff I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) ∞ g := g.contMDiff
  refine ⟨fun x => ((g x).1, r (g x).2), ?_, fun x hx => ?_⟩
  · refine (contDiff_fst.contMDiff.comp hgs).prodMk
      (hr.comp_contMDiff (contDiff_snd.contMDiff.comp hgs) fun x => hδΩ ?_)
    exact mem_thickening_iff.2 ⟨_, mem_range_self (F x).2,
      (le_max_right _ _).trans_lt (hg x)⟩
  · change ((g x).1, r (g x).2) = F x
    rw [hgU hx]
    exact Prod.ext rfl (hinv _)

end Manifold
