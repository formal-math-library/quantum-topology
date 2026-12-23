/-
The tubes of the arcs of a tangle, closed up through the handles of the handlebody.
-/
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.Placement
import Canon.Lemmas.StatementNotions.FrontSurgery.HalfTurns
import Canon.Lemmas.StatementNotions.FrontSurgery.SolidHandles

/-!
# Closed tubes

A tube round an arc of a tangle with standard ends is closed up by the handle of `M_{s,t}` on which
the arc ends.  The upper half of a circle runs along the arc and the lower half back over the
handle.

## Main definitions and results

* `StatementNotions.FrontSurgery.closedTube`: the closed tube.
* `StatementNotions.FrontSurgery.closedTube_inj`: it is embedded.
* `StatementNotions.FrontSurgery.continuousOn_closedTube`: it is continuous.
-/

open Set FiniteTypeFoundations
open scoped Real

noncomputable section

namespace StatementNotions.FrontSurgery

variable {s t k : ℕ} {S : FramedTangleB (t + s) k} {K : ArcIndex t s → ℝ × ℂ → Space}
  {J : Fin k → ℝ × ℂ → Space}

/-- The tube of the arc `a` closed up through its handle, with a point of the plane for the
parameter along the circle and a disc coordinate. -/
def closedTube (K : ArcIndex t s → ℝ × ℂ → Space) (a : ArcIndex t s) (z w : ℂ) : Space :=
  if 0 ≤ z.im then K a (halfTurns z, w) else overArc a (halfTurns z) w

/-- The parameters of a closed tube: along the arc it is twice as wide as along the handle. -/
def closedTubeDomain : Set (ℂ × ℂ) :=
  {p | 1 ≤ ‖p.1‖ ∧ ‖p.2‖ ≤ 2 ∧ (0 ≤ p.1.im ∨ ‖p.2‖ ≤ 1)}

theorem ne_zero_of_one_le {z : ℂ} (hz : 1 ≤ ‖z‖) : z ≠ 0 :=
  norm_pos_iff.1 (one_pos.trans_le hz)

/-- A tube ends as its handle begins. -/
theorem tube_end_eq (hT : AreTubesOf S K J) (a : ArcIndex t s) {x : ℝ} (hx : x = 0 ∨ x = 1) {w : ℂ}
    (hw : ‖w‖ ≤ 2) : K a (x, w) = overArc a x w := by
  obtain ⟨h0, h1⟩ := hT.2.2.1 a w hw
  rcases hx with rfl | rfl
  · exact h0.trans (overArc_end a false hw).symm
  · exact h1.trans (overArc_end a true hw).symm

theorem closedTube_of_im_nonneg (a : ArcIndex t s) {z : ℂ} (hz : 0 ≤ z.im) (w : ℂ) :
    closedTube K a z w = K a (halfTurns z, w) :=
  if_pos hz

theorem closedTube_of_im_nonpos (hT : AreTubesOf S K J) (a : ArcIndex t s) {z w : ℂ}
    (hz : 1 ≤ ‖z‖) (h0 : z.im ≤ 0) (hw : ‖w‖ ≤ 2) :
    closedTube K a z w = overArc a (halfTurns z) w := by
  rcases h0.eq_or_lt with h | h
  · rw [closedTube_of_im_nonneg a h.ge]
    exact tube_end_eq hT a ((halfTurns_end_iff (ne_zero_of_one_le hz)).2 h) hw
  · exact if_neg h.not_ge

theorem arc_mem_standardCube (hT : AreTubesOf S K J) (a : ArcIndex t s) {x : ℝ} {w : ℂ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hw : ‖w‖ ≤ 2) : K a (x, w) ∈ standardCube := by
  obtain ⟨h0, h1, h2, -⟩ := hT.tubeSet_stretched (hT.mem_tubeSet_arc a hx hw)
  exact ⟨h0.le, h1.le, h2⟩

/-- A closed tube lies in the handlebody. -/
theorem closedTube_mem (hT : AreTubesOf S K J) (a : ArcIndex t s) {z w : ℂ}
    (h : (z, w) ∈ closedTubeDomain) : closedTube K a z w ∈ baseHandlebody s t := by
  obtain ⟨-, h2, h⟩ := h
  rw [closedTube]
  split_ifs with hz
  · exact mem_baseHandlebody_iff.2 (Or.inl (arc_mem_standardCube hT a (halfTurns_mem z) h2))
  · exact mem_baseHandlebody_iff.2
      (Or.inr ⟨a, _, halfTurns_mem z, w, h.resolve_left hz, rfl⟩)

/-- The closed tubes are disjoint and embedded. -/
theorem closedTube_inj (hT : AreTubesOf S K J) {a b : ArcIndex t s} {z y w v : ℂ}
    (hz : (z, w) ∈ closedTubeDomain) (hy : (y, v) ∈ closedTubeDomain)
    (h : closedTube K a z w = closedTube K b y v) : a = b ∧ w = v ∧ (‖z‖ = ‖y‖ → z = y) := by
  have hoff : ∀ {a b : ArcIndex t s} {z y w v : ℂ}, (z, w) ∈ closedTubeDomain →
      (y, v) ∈ closedTubeDomain → 0 ≤ z.im → ¬0 ≤ y.im →
      K a (halfTurns z, w) ≠ overArc b (halfTurns y) v := fun hz hy hz0 hy0 e =>
    hy0 ((halfTurns_end_iff (ne_zero_of_one_le hy.1)).1 (eq_end_of_overArc_mem (halfTurns_mem _)
      (hy.2.2.resolve_left hy0) (e ▸ arc_mem_standardCube hT _ (halfTurns_mem _) hz.2.1))).ge
  unfold closedTube at h
  split_ifs at h with hz0 hy0 hy0
  · have e := hT.2.2.2.2.2.1 (x₁ := (a, halfTurns z, w)) ⟨halfTurns_mem z, hz.2.1⟩
      (x₂ := (b, halfTurns y, v)) ⟨halfTurns_mem y, hy.2.1⟩ h
    simp only [Prod.mk.injEq] at e
    refine ⟨e.1, e.2.2, fun hn => ?_⟩
    rw [← norm_mul_exp_halfTurns hz0, ← norm_mul_exp_halfTurns hy0, hn, e.2.1]
  · exact absurd h (hoff hz hy hz0 hy0)
  · exact absurd h.symm (hoff hy hz hy0 hz0)
  · obtain ⟨e, ht, e'⟩ := overArc_inj (halfTurns_mem z) (halfTurns_mem y)
      (hz.2.2.resolve_left hz0) (hy.2.2.resolve_left hy0) h
    refine ⟨e, e', fun hn => ?_⟩
    rw [← norm_mul_exp_neg_halfTurns (not_le.1 hz0).le,
      ← norm_mul_exp_neg_halfTurns (not_le.1 hy0).le, hn, ht]

/-- A closed tube is disjoint from the tubes of the circles. -/
theorem closedTube_ne (hT : AreTubesOf S K J) {a : ArcIndex t s} {j : Fin k} {z w v : ℂ} {x : ℝ}
    (hz : (z, w) ∈ closedTubeDomain) (hv : ‖v‖ ≤ 2) : closedTube K a z w ≠ J j (x, v) := by
  rw [closedTube]
  split_ifs with h
  · exact hT.2.2.2.2.2.2.2 a j _ w x v (halfTurns_mem z) hz.2.1 hv
  · intro e
    have hJ := (hT.2.2.2.2.1 j x v hv).1
    have hend := eq_end_of_overArc_mem (halfTurns_mem z) (hz.2.2.resolve_left h)
      (e ▸ openCube_subset_standardCube hJ)
    exact h ((halfTurns_end_iff (ne_zero_of_one_le hz.1)).1 hend).ge

/-- A closed tube is continuous. -/
theorem continuousOn_closedTube (hT : AreTubesOf S K J) (a : ArcIndex t s) :
    ContinuousOn (fun p : ℂ × ℂ => closedTube K a p.1 p.2) closedTubeDomain := by
  have hc : ContinuousOn (fun p : ℂ × ℂ => (halfTurns p.1, p.2)) {p | 1 ≤ ‖p.1‖} := fun p hp =>
    (((continuousAt_halfTurns (ne_zero_of_one_le hp)).comp continuousAt_fst).prodMk
      continuousAt_snd).continuousWithinAt
  have h1 : IsClosed {p : ℂ × ℂ | 1 ≤ ‖p.1‖} := isClosed_le continuous_const (by fun_prop)
  have hi : Continuous fun p : ℂ × ℂ => p.1.im := Complex.continuous_im.comp continuous_fst
  have hup : ContinuousOn (fun p : ℂ × ℂ => closedTube K a p.1 p.2)
      ({p | 1 ≤ ‖p.1‖} ∩ {p | 0 ≤ p.1.im}) :=
    ((hT.1 a).1.continuous.comp_continuousOn (hc.mono inter_subset_left)).congr fun p hp =>
      closedTube_of_im_nonneg a hp.2 p.2
  have hdown : ContinuousOn (fun p : ℂ × ℂ => closedTube K a p.1 p.2)
      ({p | 1 ≤ ‖p.1‖} ∩ {p | p.1.im ≤ 0 ∧ ‖p.2‖ ≤ 2}) :=
    ((continuous_overArc a).comp_continuousOn (hc.mono inter_subset_left)).congr fun p hp =>
      closedTube_of_im_nonpos hT a hp.1 hp.2.1 hp.2.2
  refine (hup.union_of_isClosed hdown (h1.inter (isClosed_le continuous_const hi))
    (h1.inter ((isClosed_le hi continuous_const).inter
      (isClosed_le (continuous_norm.comp continuous_snd) continuous_const)))).mono fun p hp => ?_
  rcases le_total 0 p.1.im with h | h
  · exact Or.inl ⟨hp.1, h⟩
  · exact Or.inr ⟨hp.1, h, hp.2.1⟩

end StatementNotions.FrontSurgery

end
