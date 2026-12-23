/-
Steps between the rest points of lines in a pseudometric space.
-/
import Canon.Lemmas.Topology.BrokenLines.Basic
import Mathlib.Topology.Order.Compact

/-!
# Steps between rest points

Lines between rest points are bounded. Steps may be changed at their ends by points at distance
zero, and they may be composed with lines that rest.

* `BrokenLines.RunsBetween.exists_dist_le`: lines are bounded.
* `BrokenLines.IsStep.transGen`, `BrokenLines.transGen_of_runsBetween`: composites.
* `BrokenLines.IsDescending.lt_of_transGen`: the height falls along steps.
-/

open Filter Topology Relation Set

namespace BrokenLines

variable {X : Type*} [PseudoMetricSpace X] {P : Set X} {W : Set (ℝ → X)}

/-- Limits may be replaced by points at distance zero. -/
theorem tendsto_of_dist_eq_zero {α : Type*} {f : Filter α} {v : α → X} {p q : X}
    (hv : Tendsto v f (𝓝 p)) (h : dist p q = 0) : Tendsto v f (𝓝 q) :=
  (Metric.inseparable_iff.2 h).nhds_eq ▸ hv

variable {p q p' q' : X}

/-- A continuous line between two points is bounded. -/
theorem RunsBetween.exists_dist_le {w : ℝ → X} (hw : RunsBetween w p p')
    (hw' : Continuous w) (q : X) : ∃ C, ∀ t, dist (w t) q ≤ C := by
  obtain ⟨a, ha⟩ := eventually_atBot.1 (Metric.tendsto_nhds.1 hw.1 1 one_pos)
  obtain ⟨b, hb⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hw.2 1 one_pos)
  have h := (Metric.isBounded_ball (x := p) (r := 1)).union
    ((isCompact_Icc (a := a) (b := b)).image hw').isBounded |>.union
      (Metric.isBounded_ball (x := p') (r := 1))
  obtain ⟨C, hC⟩ := h.subset_closedBall q
  refine ⟨C, fun t => hC ?_⟩
  rcases le_total t a with h₁ | h₁
  · exact .inl (.inl (ha t h₁))
  rcases le_total t b with h₂ | h₂
  · exact .inl (.inr ⟨t, ⟨h₁, h₂⟩, rfl⟩)
  · exact .inr (hb t h₂)

/-- A step from a point at distance zero. -/
theorem IsStep.congr_left (h : IsStep P W p q) (hp' : p' ∈ P) (hpp' : dist p p' = 0) :
    IsStep P W p' q := by
  obtain ⟨-, hq, w, hw, h, t, ht⟩ := h
  exact ⟨hp', hq, w, hw, ⟨tendsto_of_dist_eq_zero h.1 hpp', h.2⟩, t, fun h' => ht
    (le_antisymm ((dist_triangle_right _ _ p').trans (by rw [h', hpp', add_zero])) dist_nonneg)⟩

/-- A step to a point at distance zero. -/
theorem IsStep.congr_right (h : IsStep P W p q) (hq' : q' ∈ P) (hqq' : dist q q' = 0) :
    IsStep P W p q' := by
  obtain ⟨hp, -, w, hw, h, ht⟩ := h
  exact ⟨hp, hq', w, hw, ⟨h.1, tendsto_of_dist_eq_zero h.2 hqq'⟩, ht⟩

/-- A step, and then nothing or further steps. -/
theorem IsStep.transGen (h : IsStep P W p q) (hq' : q' ∈ P)
    (h' : dist q q' = 0 ∨ TransGen (IsStep P W) q q') : TransGen (IsStep P W) p q' :=
  h'.elim (fun h' => .single (h.congr_right hq' h')) (.head h)

/-- Nothing or steps, and then further steps. -/
theorem transGen_trans (hp : p ∈ P) (h : dist p q = 0 ∨ TransGen (IsStep P W) p q)
    (h' : TransGen (IsStep P W) q q') : TransGen (IsStep P W) p q' := by
  refine h.elim (fun h => ?_) fun h => h.trans h'
  rw [dist_comm] at h
  obtain ⟨r, h₁, h₂⟩ := TransGen.head'_iff.1 h'
  exact .head' (h₁.congr_left hp h) h₂

/-- Nothing or steps, then a line, and then nothing or steps: this is nothing, or steps. -/
theorem transGen_of_runsBetween {w : ℝ → X} (hw : w ∈ W) (h : RunsBetween w p p') (hp : p ∈ P)
    (hp' : p' ∈ P) (hq : q ∈ P) (hq' : q' ∈ P) (h₁ : dist q p = 0 ∨ TransGen (IsStep P W) q p)
    (h₂ : dist p' q' = 0 ∨ TransGen (IsStep P W) p' q') :
    (∀ t, dist (w t) q = 0) ∨ TransGen (IsStep P W) q q' := by
  by_cases H : ∃ t, dist (w t) p ≠ 0
  · exact .inr (transGen_trans hq h₁ (IsStep.transGen ⟨hp, hp', w, hw, h, H⟩ hq' h₂))
  push Not at H
  have hpp' : dist p p' = 0 := by
    rw [dist_comm]
    exact tendsto_nhds_unique (h.2.dist tendsto_const_nhds) (by simp [H])
  rcases h₁ with h₁ | h₁
  · exact .inl fun t => le_antisymm ((dist_triangle_right _ _ p).trans (by rw [H, h₁, add_zero]))
      dist_nonneg
  refine .inr (h₂.elim (fun h₂ => ?_) fun h₂ => h₁.trans (transGen_trans hp (.inl hpp') h₂))
  obtain ⟨r, h₃, h₄⟩ := TransGen.tail'_iff.1 h₁
  exact .tail' h₃ ((h₄.congr_right hp' hpp').congr_right hq' h₂)

/-- The height also falls along fewer lines. -/
theorem IsDescending.mono {V : Set (ℝ → X)} {h : X → ℕ} (hW : IsDescending P W h) (hV : V ⊆ W) :
    IsDescending P V h where
  exists_le_dist := hW.exists_le_dist
  continuous w hw := hW.continuous w (hV hw)
  exists_runsBetween w hw := hW.exists_runsBetween w (hV hw)
  lt p p' hp := hW.lt p p' ⟨hp.1, hp.2.1, hp.2.2.imp fun _ => And.imp_left (@hV _)⟩

/-- The height falls along steps. -/
theorem IsDescending.lt_of_transGen {h : X → ℕ} (hW : IsDescending P W h)
    (hpq : TransGen (IsStep P W) p q) : h q < h p := by
  induction hpq with
  | single hpq => exact hW.lt _ _ hpq
  | tail _ hqr ih => exact (hW.lt _ _ hqr).trans ih

end BrokenLines
