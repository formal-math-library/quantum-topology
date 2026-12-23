import Canon.Lemmas.RibbonGraph.SmoothStep
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClosedPages

/-!
# Functions of the time in the pages

A smooth function of the time whose support lies strictly between `1` and `2` is a function on the
pages of a Heegaard plug. Cut off near the short orbit, it is a smooth function on the
three-manifold.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.exists_function_of_time`
-/

open Complex Manifold RibbonGraphB Set Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}

/-- **A function of the time in the pages** is a function on the three-manifold. It is cut off near
the short orbit. -/
theorem PlugField.exists_function_of_time [T2Space M] [CompactSpace M]
    (F : PlugField o ι a b c thin T L) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {t₁ t₂ : ℝ} (ht₁ : 1 < t₁)
    (ht₂ : t₂ < 2) (h0 : ∀ t ∉ Icc t₁ t₂, φ t = 0) :
    ∃ f : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f ∧ (∀ q ∈ F.page.source, f (F.page q) =
      smoothStep (1 / 4) 1 (‖F.winding (F.page q)‖ ^ 2) * φ q.2) ∧
        ∀ x, (∀ q ∈ F.page.source, q.2 ∈ Icc t₁ t₂ → F.page q ≠ x) → f =ᶠ[𝓝 x] 0 := by
  classical
  have hW := F.contMDiff_winding.continuous
  let K : Set M := {x ∈ F.page.target | (F.page.symm x).2 ∈ Icc t₁ t₂ ∧ 1 / 4 ≤ ‖F.winding x‖ ^ 2}
  have hK : IsClosed K := by
    refine isClosed_of_closure_subset fun x hx => ?_
    have h1 : x ∈ F.slab t₁ t₂ := closure_minimal (fun y hy => F.mem_slab hy.2.1
      ((congrArg F.winding (F.page.right_inv hy.1)).symm.trans (F.winding_page _
        (F.page.map_target hy.1)))) (F.isCompact_slab t₁ t₂).isClosed hx
    have h2 : 1 / 4 ≤ ‖F.winding x‖ ^ 2 :=
      closure_minimal (fun y hy => hy.2.2) (isClosed_le continuous_const (hW.norm.pow 2)) hx
    obtain ⟨h, t, ht, he⟩ := F.exists_winding_eq (F.long_period ▸ F.long.period_pos) h1 fun h3 => by
      norm_num [h3] at h2
    have h3 : x ∈ F.page.target := F.mem_page x (h + t * I)
      (by simpa using ⟨ht₁.trans_le ht.1, ht.2.trans_lt ht₂⟩) he
    exact ⟨h3, isClosed_Icc.mem_of_frequently_of_tendsto ((mem_closure_iff_frequently.1 hx).mono
      fun y hy => hy.2.1) (continuous_snd.continuousAt.comp (F.page.continuousAt_symm h3)), h2⟩
  let f : M → ℝ := F.page.target.indicator fun x =>
    smoothStep (1 / 4) 1 (‖F.winding x‖ ^ 2) * φ (F.page.symm x).2
  have hf : Function.support f ⊆ K := fun x hx => by
    obtain ⟨h1, h2⟩ := indicator_apply_ne_zero.1 hx
    exact ⟨h1, by_contra fun h3 => right_ne_zero_of_mul h2 (h0 _ h3), (not_le.1 fun h3 =>
      left_ne_zero_of_mul h2 (smoothStep_of_le (by norm_num) h3)).le⟩
  refine ⟨f, contMDiff_of_tsupport fun x hx => ?_, fun q hq => ?_, fun x hx => ?_⟩
  · have h1 := F.page.open_target.mem_nhds (closure_minimal hf hK hx).1
    refine ContMDiffAt.congr_of_eventuallyEq ?_ ((Filter.eventually_of_mem h1
      fun y hy => indicator_of_mem hy _ : f =ᶠ[𝓝 x] _))
    exact (((contDiff_smoothStep _ _).comp (contDiff_norm_sq ℝ)).contMDiff.comp
      F.contMDiff_winding x).mul (hφ.contMDiff.contMDiffAt.comp x (contMDiffAt_snd.comp x
        (F.isSmoothChart_page.contMDiffOn_symm.contMDiffAt h1)))
  · refine (indicator_of_mem (F.page.map_source hq) _).trans ?_
    rw [F.page.left_inv hq]
  · filter_upwards [hK.isOpen_compl.mem_nhds fun h => hx _ (F.page.map_target h.1) h.2.1
      (F.page.right_inv h.1)] with y hy
    exact Function.notMem_support.1 fun h => hy (hf h)

end SeibergWitten.HeegaardPlug
