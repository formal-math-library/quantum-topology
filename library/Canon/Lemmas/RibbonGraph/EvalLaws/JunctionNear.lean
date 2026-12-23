/-
The spliced curves of the two corners of an arc junction stay near the corners.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.CornerFamily
import Canon.Lemmas.RibbonGraph.EvalLaws.JunctionFamily

/-!
# The corners of an arc junction

In the junction of an arc that crosses the square of a chart along a chord, the arc is spliced
near the two bases of the square with the curves of the chart over the paths from the chord to
the standard path. All these paths start at the point of the bottom base and end at the point
of the top base where the arc crosses, so near the two bases the spliced curves stay near the
points where the arc meets the square, for all paths and all widths of the splice at once.

* `RibbonGraphB.ArcJunction.exists_forall_dist_bot_lt`: near the bottom base.
* `RibbonGraphB.ArcJunction.exists_forall_dist_top_lt`: near the top base.
-/

open Set
open scoped Topology

namespace RibbonGraphB

namespace ArcJunction

variable (J : ArcJunction)

/-- **The spliced curves of the bottom corner stay near the corner.** For every `ε > 0` there is
a window of times of the leg below the square in which, for every path `u ∈ [0, 1]` and every
width `δ` of the splice, the arc spliced with the curve of the chart over the path number `u` is
at a distance less than `ε` from the point where the arc enters the square. -/
theorem exists_forall_dist_bot_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ η₂ > (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, ∀ δ t : ℝ, |t| ≤ η₂ →
      dist (spliced δ J.botArc (fun t => J.K (J.path u (J.lo + t * J.botLen))) t)
        (J.γ J.lo) < ε := by
  have hg : Continuous J.botArc :=
    J.contDiff_γ.continuous.comp (continuous_const.add (continuous_id.mul continuous_const))
  have hc : Continuous fun z : ℝ × ℝ => J.K (J.path z.1 (J.lo + z.2 * J.botLen)) :=
    J.contDiff_K.continuous.comp (J.contDiff_path.continuous.comp
      (continuous_fst.prodMk (continuous_const.add (continuous_snd.mul continuous_const))))
  have h0 : J.γ J.lo = J.K (J.x₀, 0) := by
    rw [J.arc J.lo ⟨le_rfl, J.lo_lt_hi.le⟩, J.Q_lo]
    simp [chord]
  have key : ∀ u₀ ∈ Icc (0 : ℝ) 1, ∃ η > 0, ∀ᶠ u in 𝓝 u₀, ∀ δ t : ℝ, |t| ≤ η →
      dist (spliced δ J.botArc (fun t => J.K (J.path u (J.lo + t * J.botLen))) t)
        (J.γ J.lo) < ε := by
    intro u₀ _
    exact eventually_dist_spliced_lt (X := ℝ) (x₀ := u₀) (g := fun _ => J.botArc)
      (c := fun u t => J.K (J.path u (J.lo + t * J.botLen))) (p := J.γ J.lo)
      (hg.comp continuous_snd).continuousAt hc.continuousAt
      (by simp [botArc])
      (by simp only [zero_mul, add_zero]; rw [J.path_lo, h0]) hε
  exact exists_pos_forall_mem_Icc_of_eventually
    (P := fun η u => ∀ δ t : ℝ, |t| ≤ η →
      dist (spliced δ J.botArc (fun t => J.K (J.path u (J.lo + t * J.botLen))) t)
        (J.γ J.lo) < ε)
    (fun u η η' _ hle hP δ t ht => hP δ t (ht.trans hle)) key

/-- **The spliced curves of the top corner stay near the corner.** For every `ε > 0` there is a
window of times of the leg above the square in which, for every path `u ∈ [0, 1]` and every
width `δ` of the splice, the arc spliced with the curve of the chart over the path number `u` is
at a distance less than `ε` from the point where the arc leaves the square. -/
theorem exists_forall_dist_top_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ η₂ > (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, ∀ δ t : ℝ, |t| ≤ η₂ →
      dist (spliced δ J.topArc (fun t => J.K (J.path u (J.hi - t * J.topLen))) t)
        (J.γ J.hi) < ε := by
  have hg : Continuous J.topArc :=
    J.contDiff_γ.continuous.comp (continuous_const.sub (continuous_id.mul continuous_const))
  have hc : Continuous fun z : ℝ × ℝ => J.K (J.path z.1 (J.hi - z.2 * J.topLen)) :=
    J.contDiff_K.continuous.comp (J.contDiff_path.continuous.comp
      (continuous_fst.prodMk (continuous_const.sub (continuous_snd.mul continuous_const))))
  have h0 : J.γ J.hi = J.K (J.x₁, 1) := by
    rw [J.arc J.hi ⟨J.lo_lt_hi.le, le_rfl⟩, J.Q_hi]
    simp [chord]
  have key : ∀ u₀ ∈ Icc (0 : ℝ) 1, ∃ η > 0, ∀ᶠ u in 𝓝 u₀, ∀ δ t : ℝ, |t| ≤ η →
      dist (spliced δ J.topArc (fun t => J.K (J.path u (J.hi - t * J.topLen))) t)
        (J.γ J.hi) < ε := by
    intro u₀ _
    exact eventually_dist_spliced_lt (X := ℝ) (x₀ := u₀) (g := fun _ => J.topArc)
      (c := fun u t => J.K (J.path u (J.hi - t * J.topLen))) (p := J.γ J.hi)
      (hg.comp continuous_snd).continuousAt hc.continuousAt
      (by simp [topArc])
      (by simp only [zero_mul, sub_zero]; rw [J.path_hi, h0]) hε
  exact exists_pos_forall_mem_Icc_of_eventually
    (P := fun η u => ∀ δ t : ℝ, |t| ≤ η →
      dist (spliced δ J.topArc (fun t => J.K (J.path u (J.hi - t * J.topLen))) t)
        (J.γ J.hi) < ε)
    (fun u η η' _ hle hP δ t ht => hP δ t (ht.trans hle)) key

end ArcJunction

end RibbonGraphB
