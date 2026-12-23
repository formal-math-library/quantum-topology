/-
Bounds for the isomorphisms of sections over a compact family of data.
-/
import Canon.Lemmas.MonopoleFloer.Levels.SliceIsometries

/-!
# Sections over a compact family of data

The square integrable sections over the slices of a family of data are isomorphic.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_forall_norm_sliceChange_le`: for data in a compact
  set **the isomorphisms have a common bound.**
-/

open Set Topology
open scoped ContDiff Manifold

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.DataPath

/-- Bounds near each point of a compact set give a common bound. -/
private theorem exists_forall_mem {V : Type*} [TopologicalSpace V] {S : Set V} (hS : IsCompact S)
    {p : V → ℝ → Prop} (hp : ∀ s, Monotone (p s)) (h : ∀ t, ∃ C, ∀ᶠ s in 𝓝 t, p s C) :
    ∃ C, ∀ s ∈ S, p s C :=
  hS.induction_on ⟨0, fun _ h => h.elim⟩ (fun _ _ hST ⟨C, h⟩ => ⟨C, fun s hs => h s (hST hs)⟩)
    (fun _ _ ⟨C, h⟩ ⟨D, h'⟩ => ⟨max C D, fun s hs => hs.elim
      (fun hs => hp s (le_max_left C D) (h s hs)) fun hs => hp s (le_max_right C D) (h' s hs)⟩)
    fun t _ => (h t).elim fun C hC => ⟨_, mem_nhdsWithin_of_mem_nhds hC, C, fun _ hs => hs⟩

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] (P : DataPath Y V)

/-- **The isomorphisms of sections** have a common bound for data in a compact set. -/
theorem exists_forall_norm_sliceChange_le {S : Set V} (hS : IsCompact S) :
    ∃ C : ℝ, ∀ s ∈ S, ∀ t ∈ S, ‖(P.sliceChange s t).toContinuousLinearMap‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_forall_mem hS (fun s C D hCD h =>
    ⟨fun x => (h.1 x).trans (mul_le_mul_of_nonneg_right hCD (norm_nonneg x)),
      fun x => (h.2 x).trans (mul_le_mul_of_nonneg_right hCD (norm_nonneg x))⟩)
    (P.exists_eventually_norm_sliceChange_le 0)
  refine ⟨|C| * |C|, fun s hs t ht => ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    fun x => ?_⟩
  have h1 : P.sliceChange s t x = P.sliceChange 0 t (P.sliceChange s 0 x) :=
    (P.sliceChange_sliceChange s 0 t x).symm
  have h2 {a b : ℝ} (hb : 0 ≤ b) (h : a ≤ C * b) : a ≤ |C| * b :=
    h.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hb)
  refine (congrArg norm h1).trans_le ((h2 (norm_nonneg _) ((hC t ht).1 _)).trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h2 (norm_nonneg _) ((hC s hs).2 x)) (abs_nonneg C)

end FurtherProofs.MonopoleKnot.DataPath
