/-
Short paths between points of a closed manifold.
-/
import Canon.Lemmas.Manifold.SmoothRetraction

/-!
# Short paths

On a closed manifold two points near each other are joined by a path that depends continuously on
them and is constant if they are equal.

## Main results

* `Manifold.exists_shortPath`: the paths.
-/

open Set Topology
open scoped ContDiff Manifold

namespace Manifold

/-- **Points of a closed manifold near each other are joined by short paths.** -/
theorem exists_shortPath {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [CompactSpace M]
    [T2Space M] : ∃ (W : Set (M × M)) (F : ℝ → M × M → M), IsOpen W ∧ diagonal M ⊆ W ∧
      ContinuousOn (fun q : ℝ × M × M => F q.1 q.2) (univ ×ˢ W) ∧ (∀ x, F 0 x = x.1) ∧
      (∀ x, F 1 x = x.2) ∧ ∀ t x, F t (x, x) = x := by
  rcases isEmpty_or_nonempty M with h | h
  · exact ⟨∅, fun _ x => x.1, isOpen_empty, fun x => h.elim x.1, by simp, fun _ => rfl,
      fun x => h.elim x.1, fun _ _ => rfl⟩
  obtain ⟨N, ι, U, r, hι, hU, hr, hmem, hinv⟩ := exists_smooth_retraction (n := n) (M := M)
  let θ (t : ℝ) : ℝ := projIcc (0 : ℝ) 1 zero_le_one t
  have hθ : Continuous θ := continuous_subtype_val.comp continuous_projIcc
  let f (q : ℝ × M × M) : EuclideanSpace ℝ (Fin N) := (1 - θ q.1) • ι q.2.1 + θ q.1 • ι q.2.2
  have hιc := hι.continuous
  have hf : Continuous f := by fun_prop
  have hd (t : ℝ) (x : M) : f (t, x, x) = ι x := by
    simp only [f, ← add_smul, sub_add_cancel, one_smul]
  let W : Set (M × M) := {x | ∀ t ∈ Icc (0 : ℝ) 1, f (t, x) ∈ U}
  have hW : W ∈ 𝓝ˢ (diagonal M) := by
    refine mem_nhdsSet_iff_forall.2 ?_
    rintro ⟨x, y⟩ (rfl : x = y)
    exact isCompact_Icc.eventually_forall_of_forall_eventually (P := fun x t => f (t, x) ∈ U)
      fun t _ => (hf.comp continuous_swap).continuousAt.preimage_mem_nhds
        (hU.mem_nhds (by simpa [hd] using hmem x))
  have hθI (t : ℝ) : θ (θ t) = θ t := by simp [θ]
  refine ⟨interior W, fun t x => r (f (t, x)), isOpen_interior,
    subset_interior_iff_mem_nhdsSet.2 hW, hr.continuousOn.comp hf.continuousOn fun q hq => ?_,
    fun x => ?_, fun x => ?_, fun t x => ?_⟩
  · have h1 := interior_subset hq.2 (θ q.1) (projIcc (0 : ℝ) 1 zero_le_one q.1).2
    simpa only [f, hθI] using h1
  · simp [f, θ, hinv]
  · simp [f, θ, hinv]
  · simp only [hd, hinv]

end Manifold
