/-
Maps of the strip that break have no limit.
-/
import Canon.Lemmas.Published5.BrokenRectangles

/-!
# Breaking maps have no limit

When maps of the strip converge and are moved further and further, the limit is constant.  So maps
that break off a map that is not constant do not converge.
-/

open Set Metric Filter
open FloerAnalysis FloerAnalysis.StripPath
open scoped unitInterval Topology

namespace Published5

variable {X : Type*} [TopologicalSpace X] [T2Space X] {u : ℕ → C(closedBall (0 : ℂ) 1, X)}
  {r : ℕ → ℝ} {f g w : C(closedBall (0 : ℂ) 1, X)}

/-- A map that is constant on the open strip is constant. -/
theorem eq_of_stripArc_eq {c : X} (h : ∀ t s, stripArc f t s = c) (z : closedBall (0 : ℂ) 1) :
    f z = c := by
  have hc : IsClosed {c} := isClosed_singleton
  rcases eq_or_mem_range z with rfl | rfl | ⟨p, rfl⟩
  · exact (ends_mem_of_isClosed hc).1 (Eventually.of_forall fun t => h t 0)
  · exact (ends_mem_of_isClosed hc).2 (Eventually.of_forall fun t => h t 0)
  · exact h p.1 p.2

/-- When maps that break converge, the part above is constant; when they converge from there, the
part below is. -/
theorem IsBroken.eq_of_tendsto (h : IsBroken u r f g) :
    (Tendsto u atTop (𝓝 w) → ∀ z, g z = w topPoint) ∧
      (Tendsto (fun n => translate (r n) (u n)) atTop (𝓝 w) → ∀ z, f z = w bottomPoint) := by
  have hev := fun z => (ContinuousEval.continuous_eval
    (F := C(closedBall (0 : ℂ) 1, X))).tendsto (w, z)
  have hend := fun s : I => (continuous_eval_const (F := C(I, closedBall (0 : ℂ) 1)) s).tendsto
  constructor
  · refine fun hw => eq_of_stripArc_eq fun t s => tendsto_nhds_unique
      (h.tendsto_above (t := fun _ => t) tendsto_const_nhds s) ?_
    exact (hev topPoint).comp (hw.prodMk_nhds (((hend s _).comp
      (tendsto_stripArc_atTop (ContinuousMap.id _))).comp (tendsto_atTop_add_const_left _ t h.1)))
  · refine fun hw => eq_of_stripArc_eq fun t s => tendsto_nhds_unique
      (h.tendsto_below (t := fun _ => t) tendsto_const_nhds s) ?_
    refine ((hev bottomPoint).comp (hw.prodMk_nhds (((hend s _).comp
      (tendsto_stripArc_atBot (ContinuousMap.id _))).comp (tendsto_atBot_add_const_left _ t
        (tendsto_neg_atTop_atBot.comp h.1))))).congr fun n => ?_
    have := DFunLike.congr_fun (stripArc_translate (-r n) t (translate (r n) (u n))) s
    rw [translate_neg_translate] at this
    exact this.symm

end Published5
