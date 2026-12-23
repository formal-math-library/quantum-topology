/-
Framed tangles whose framing is the blackboard framing near the end points of their arcs.
Together with `TangleB.HasVerticalEnds` this is the normal form at the faces of the box in which
framed tangles are stacked: where two such framed tangles meet, the curves are vertical and the
framing vectors are `(0, -1, 0)`.
-/
import Canon.Lemmas.Tangle.FramedXShear

open Set Filter Topology
open scoped ContDiff

namespace FramedTangleB

variable {a c : ℕ}

/-- The framing of a framed tangle is the blackboard framing near the end points of its arcs:
the framing vector of each arc is `(0, -1, 0)` for the parameters near `0` and near `1`. -/
def HasBlackboardEnds (T : FramedTangleB a c) : Prop :=
  ∀ i, ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc 0 ε ∪ Icc (1 - ε) 1, T.arcFrame i t = (0, -1, 0)

/-- A framed tangle with the blackboard framing has the blackboard framing near the end points
of its arcs. -/
theorem IsBlackboard.hasBlackboardEnds {T : FramedTangleB a c} (h : T.IsBlackboard) :
    T.HasBlackboardEnds := fun i => by
  refine ⟨1 / 2, by norm_num, fun t ht => h.1 i t ?_⟩
  rcases ht with ht | ht
  · exact ⟨ht.1, ht.2.trans (by norm_num)⟩
  · exact ⟨le_trans (by norm_num) ht.1, ht.2⟩

/-- One length of the pieces with the blackboard framing serves for all arcs. -/
theorem HasBlackboardEnds.exists_forall {T : FramedTangleB a c} (h : T.HasBlackboardEnds) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, ∀ t ∈ Icc 0 ε ∪ Icc (1 - ε) 1, T.arcFrame i t = (0, -1, 0) := by
  have key : ∀ i, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc 0 ε ∪ Icc (1 - ε) 1,
      T.arcFrame i t = (0, -1, 0) := by
    intro i
    obtain ⟨ε, hε, hc⟩ := h i
    filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ t ht
    refine hc t ?_
    rcases ht with ht | ht
    · exact Or.inl ⟨ht.1, ht.2.trans hδ.2.le⟩
    · exact Or.inr ⟨(sub_le_sub (by norm_num) hδ.2.le).trans ht.1, ht.2⟩
  obtain ⟨ε, hε, hpos⟩ := ((eventually_all.2 key).and self_mem_nhdsWithin).exists
  exact ⟨ε, hpos, hε⟩

/-- A horizontal shear keeps the blackboard framing near the end points of the arcs. -/
theorem HasBlackboardEnds.xShear {T : FramedTangleB a c} (h : T.HasBlackboardEnds)
    {χ : ℝ × ℝ → ℝ} (hχ : TangleB.IsXShear χ T.width) : (T.xShear χ hχ).HasBlackboardEnds := by
  intro i
  obtain ⟨ε, hε, hc⟩ := h i
  refine ⟨ε, hε, fun t ht => ?_⟩
  rw [xShear_arcFrame, hc t ht]
  exact TangleB.xShearVec_zero_neg_one_zero _ _

/-- A rescaling of the box keeps the blackboard framing near the end points of the arcs. -/
theorem HasBlackboardEnds.rescale {T : FramedTangleB a c} (h : T.HasBlackboardEnds)
    {f g : ℝ → ℝ} (hf : TangleB.IsIncrDiffeo f) (hg : TangleB.IsIncrDiffeo g) (hf0 : f 0 = 0)
    (hg0 : g 0 = 0) : (T.rescale f g hf hg hf0 hg0).HasBlackboardEnds := by
  intro i
  obtain ⟨ε, hε, hc⟩ := h i
  refine ⟨ε, hε, fun t ht => ?_⟩
  show (deriv f (T.arc i t).1 * (T.arcFrame i t).1, (T.arcFrame i t).2.1,
    deriv g (T.arc i t).2.2 * (T.arcFrame i t).2.2) = (0, -1, 0)
  rw [hc t ht]
  simp

end FramedTangleB
