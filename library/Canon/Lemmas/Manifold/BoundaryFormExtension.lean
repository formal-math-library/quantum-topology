/-
Smooth extensions of forms on the boundary.
-/
import Canon.Lemmas.Manifold.BoundaryKernel.Basic
import Canon.Lemmas.Manifold.DeRhamHomotopy
import Canon.Lemmas.Manifold.EmbeddedCollar

/-!
# Extensions of forms on the boundary

A smooth form on a compact manifold without boundary that is embedded in the boundary of a compact
manifold of one more dimension is the pull-back of a smooth form: it is carried along a collar and
cut off.

## Main results

* `Manifold.exists_isSmoothForm_boundary_pullback_eq`: the extension.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {m q : ℕ} {N : Type*} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) N] [IsManifold (𝓡 m) ∞ N]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  {j : N → M}

omit [T2Space N] in
/-- **A smooth form on the boundary extends** to a smooth form on the manifold. -/
theorem exists_isSmoothForm_boundary_pullback_eq (hj : ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ j)
    (hji : Injective j) (hjb : ∀ x, (𝓡∂ (m + 1)).IsBoundaryPoint (j x))
    (hjd : ∀ x, Injective (mfderiv (𝓡 m) (𝓡∂ (m + 1)) j x))
    {κ : (y : N) → TangentSpace (𝓡 m) y [⋀^Fin q]→L[ℝ] ℝ} (hκ : IsSmoothForm (𝓡 m) κ) :
    ∃ β : (x : M) → TangentSpace (𝓡∂ (m + 1)) x [⋀^Fin q]→L[ℝ] ℝ,
      IsSmoothForm (𝓡∂ (m + 1)) β ∧ pullback (𝓡 m) (𝓡∂ (m + 1)) j β = κ := by
  rcases isEmpty_or_nonempty N with hN | hN
  · exact ⟨0, isSmoothForm_zero, funext fun x => isEmptyElim x⟩
  obtain ⟨c, hc, hci, hc0⟩ := exists_collar_of_embedding hj hji hjb hjd
  have : Nonempty (EuclideanHalfSpace 1 × N) := ⟨(halfLineMk 0, Classical.arbitrary N)⟩
  set r : M → N := fun x => (invFun c x).2 with hr
  have hU : IsOpen (range c) := hc.isOpenMap.isOpen_range
  have hjU : range j ⊆ range c := by
    rintro _ ⟨y, rfl⟩
    exact ⟨_, hc0 y⟩
  have hrU : ∀ x ∈ range c, ContMDiffAt (𝓡∂ (m + 1)) (𝓡 m) ∞ r x := by
    rintro _ ⟨z, rfl⟩
    refine ((contMDiffAt_snd (I := 𝓡∂ 1) (J := 𝓡 m)).comp (c z)
      (hc z).localInverse_contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [(hc z).localInverse.open_source.mem_nhds (hc z).localInverse_mem_source]
      with w hw
    show (invFun c w).2 = ((hc z).localInverse w).2
    conv_lhs => rw [← (hc z).localInverse_right_inv hw, leftInverse_invFun hci]
  have hrj : r ∘ j = id := funext fun y => by
    show (invFun c (j y)).2 = y
    rw [← hc0 y, leftInverse_invFun hci]
  obtain ⟨β, hβ, heq, -⟩ := BoundaryKernel.exists_isSmoothForm_eq_outside
    (η := pullback (𝓡∂ (m + 1)) (𝓡 m) r κ) hU.isClosed_compl
    (isCompact_range hj.continuous).isClosed.isOpen_compl (compl_subset_compl.2 hjU)
    fun x hx => contDiffWithinAt_formInChart_pullback
      (eventually_of_mem (hU.mem_nhds (notMem_compl_iff.1 hx)) hrU) (hκ.contDiffWithinAt (r x))
  refine ⟨β, hβ, funext fun y => ?_⟩
  have h1 : pullback (𝓡 m) (𝓡∂ (m + 1)) j β y =
      pullback (𝓡 m) (𝓡∂ (m + 1)) j (pullback (𝓡∂ (m + 1)) (𝓡 m) r κ) y := by
    ext v
    rw [pullback_apply, pullback_apply, (heq (j y) fun h => h (mem_range_self y)).1]
  rw [h1, ← BoundaryKernel.pullback_comp_apply
    ((hrU _ (hjU (mem_range_self y))).mdifferentiableAt (by simp))
    (hj.mdifferentiableAt (by simp)), hrj, pullback_id]

end Manifold
