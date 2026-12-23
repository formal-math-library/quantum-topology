/-
Example tangles with the positions of the darts of their codes: the elementary crossing with the
code of one crossing, parallel strands with the code of vertical strands, and a round circle.
The facts on these tangles that are needed to check that the codes are read off their diagrams.
-/
import Canon.Lemmas.Tangle.ExampleCodes
import Canon.Lemmas.Tangle.DiagramExamples
import Canon.Lemmas.Tangle.GraphDiagram
import Canon.Lemmas.Tangle.Examples

open Set

namespace TangleB

/-! ### The elementary crossing, with any directions -/

/-- A point of a curve run forwards or backwards, with its velocity, is a point of the curve
with a nonzero multiple of the velocity there. -/
theorem Curve.directed_jet (fwd : Bool) (γ : ℝ → ℝ × ℝ × ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ k : ℝ, k ≠ 0 ∧
      (Curve.directed fwd γ t, deriv (Curve.directed fwd γ) t) = (γ s, k • deriv γ s) := by
  cases fwd
  · refine ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, -1, by norm_num, ?_⟩
    have e1 : Curve.directed false γ = fun x => γ (1 - x) := rfl
    rw [e1, deriv_comp_const_sub]
    simp
  · exact ⟨t, ht, 1, one_ne_zero, by rw [one_smul]; rfl⟩

/-- The elementary crossings, with any directions of their strands, are in generic position. -/
theorem hasGenericProjection_crossing_directed (pos up₀ up₁ : Bool) :
    (crossing pos up₀ up₁).HasGenericProjection := by
  have h0 : (crossing pos true true).HasGenericProjection := by
    refine (crossing_isGraphOf pos).hasGenericProjection ?_ ?_
    · intro i j hij t _ hx
      rw [(crossingX_eq_iff hij).1 hx]
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · show deriv (crossingX 0) (1 / 2) ≠ deriv (crossingX 1) (1 / 2)
        rw [deriv_crossingX_zero_half, deriv_crossingX_one_half]
        norm_num
      · show deriv (crossingX 1) (1 / 2) ≠ deriv (crossingX 0) (1 / 2)
        rw [deriv_crossingX_zero_half, deriv_crossingX_one_half]
        norm_num
      · exact absurd rfl hij
    · intro i j k _ _ _ _
      have h3 : ∀ i j k : Fin 2, i = j ∨ j = k ∨ i = k := by decide
      exact h3 i j k
  refine h0.of_jets ?_
  rintro j' (⟨i, t, ht, rfl⟩ | ⟨k, -⟩)
  swap
  · exact k.elim0
  fin_cases i
  · obtain ⟨s, hs, k, hk, e⟩ :=
      Curve.directed_jet up₀ (Curve.crossArc (1 / 2) 1 (crossSign pos)) ht
    exact ⟨_, Or.inl ⟨0, s, hs, rfl⟩, k, hk, e⟩
  · obtain ⟨s, hs, k, hk, e⟩ :=
      Curve.directed_jet up₁ (Curve.crossArc (3 / 2) (-1) (-crossSign pos)) ht
    exact ⟨_, Or.inl ⟨1, s, hs, rfl⟩, k, hk, e⟩

/-! ### Parallel strands -/

/-- Parallel vertical strands lie in the plane `y = 0`. -/
theorem strands_planar (w : List Bool) : ∀ p ∈ (strands w).carrier, p.2.1 = 0 := by
  rintro p (hp | hp)
  · obtain ⟨i, t, -, rfl⟩ := mem_iUnion.1 hp
    rfl
  · obtain ⟨j, -⟩ := mem_iUnion.1 hp
    exact j.elim0

/-- Parallel vertical strands are in generic position. -/
theorem hasGenericProjection_strands (w : List Bool) : (strands w).HasGenericProjection := by
  refine hasGenericProjection_of_planar (strands_planar w) ?_
  rintro j (⟨i, t, -, rfl⟩ | ⟨k, -⟩)
  · have h : deriv ((strands w).arc i) t = (0, 0, if w.get i then -1 else 1) :=
      Curve.deriv_strand _ _ _ t
    rw [h]
    refine ⟨rfl, fun h0 => ?_⟩
    have h1 : (if w.get i then (-1 : ℝ) else 1) = 0 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h0
    split_ifs at h1 <;> norm_num at h1
  · exact k.elim0

/-- The end point of a strand on the bottom face: the final point of a strand directed downwards
and the initial point of a strand directed upwards. -/
theorem strands_arc_bottom (w : List Bool) (i : Fin w.length) :
    (strands w).arc i (if w.get i then 1 else 0) = (1 / 2 + ((i : ℕ) : ℝ), 0, 0) := by
  show Curve.strand (1 / 2 + ((i : ℕ) : ℝ)) 1 (w.get i) (if w.get i then 1 else 0) = _
  cases w.get i <;> simp [Curve.strand]

/-- The end point of a strand on the top face. -/
theorem strands_arc_top (w : List Bool) (i : Fin w.length) :
    (strands w).arc i (if w.get i then 0 else 1) = (1 / 2 + ((i : ℕ) : ℝ), 0, 1) := by
  show Curve.strand (1 / 2 + ((i : ℕ) : ℝ)) 1 (w.get i) (if w.get i then 0 else 1) = _
  cases w.get i <;> simp [Curve.strand]

/-! ### A round circle -/

/-- A round circle in the plane `y = 0` is in generic position. -/
theorem hasGenericProjection_roundCircle (w h x z r : ℝ) (hr : 0 < r) (hx : r < x)
    (hxw : x + r < w) (hz : r < z) (hzh : z + r < h) :
    (roundCircle w h x z r hr hx hxw hz hzh).HasGenericProjection := by
  refine hasGenericProjection_of_planar ?_ ?_
  · rintro p (hp | hp)
    · obtain ⟨i, -⟩ := mem_iUnion.1 hp
      exact i.elim0
    · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
      rfl
  · rintro j (⟨i, -⟩ | ⟨k, t, rfl⟩)
    · exact i.elim0
    · refine ⟨?_, Curve.deriv_circle_ne_zero x z hr.ne' t⟩
      show (deriv (Curve.circle x z r) t).2.1 = 0
      rw [Curve.deriv_circle]

/-- The diagram of a round circle in the plane `y = 0` has no crossings. -/
theorem crossings_roundCircle (w h x z r : ℝ) (hr : 0 < r) (hx : r < x)
    (hxw : x + r < w) (hz : r < z) (hzh : z + r < h) :
    (roundCircle w h x z r hr hx hxw hz hzh).crossings = ∅ := by
  refine crossings_eq_empty_of_planar ?_
  rintro p (hp | hp)
  · obtain ⟨i, -⟩ := mem_iUnion.1 hp
    exact i.elim0
  · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
    rfl

/-! ### The elementary crossing with its first strand directed upwards -/

/-- The height of a point of arc `0` of a crossing directed upwards is its parameter. -/
theorem crossing_arc_zero_height (pos up : Bool) (t : ℝ) :
    ((crossing pos true up).arc 0 t).2.2 = t :=
  rfl

/-- The height of a point of arc `1` of a crossing. -/
theorem crossing_arc_one_height (pos up : Bool) (t : ℝ) :
    ((crossing pos true up).arc 1 t).2.2 = if up then t else 1 - t := by
  cases up <;> rfl

/-- Arc `0` of a crossing directed upwards starts at the lower left end point. -/
theorem crossing_arc_zero_bottom (pos up : Bool) :
    (crossing pos true up).arc 0 0 = (1 / 2, 0, 0) := by
  show Curve.directed true (Curve.crossArc (1 / 2) 1 (crossSign pos)) 0 = _
  rw [Curve.directed_zero, if_pos rfl, Curve.crossArc_zero]

/-- Arc `0` of a crossing directed upwards ends at the upper right end point. -/
theorem crossing_arc_zero_top (pos up : Bool) :
    (crossing pos true up).arc 0 1 = (3 / 2, 0, 1) := by
  show Curve.directed true (Curve.crossArc (1 / 2) 1 (crossSign pos)) 1 = _
  rw [Curve.directed_one, if_pos rfl, Curve.crossArc_one]
  norm_num

/-- The end point of arc `1` of a crossing on the bottom face is the lower right one. -/
theorem crossing_arc_one_bottom (pos up : Bool) :
    (crossing pos true up).arc 1 (if up then 0 else 1) = (3 / 2, 0, 0) := by
  show Curve.directed up (Curve.crossArc (3 / 2) (-1) (-crossSign pos)) (if up then 0 else 1) = _
  cases up
  · rw [if_neg (by decide), Curve.directed_one, if_neg (by decide), Curve.crossArc_zero]
  · rw [if_pos rfl, Curve.directed_zero, if_pos rfl, Curve.crossArc_zero]

/-- The end point of arc `1` of a crossing on the top face is the upper left one. -/
theorem crossing_arc_one_top (pos up : Bool) :
    (crossing pos true up).arc 1 (if up then 1 else 0) = (1 / 2, 0, 1) := by
  show Curve.directed up (Curve.crossArc (3 / 2) (-1) (-crossSign pos)) (if up then 1 else 0) = _
  cases up
  · rw [if_neg (by decide), Curve.directed_zero, if_neg (by decide), Curve.crossArc_one]
    norm_num
  · rw [if_pos rfl, Curve.directed_one, if_pos rfl, Curve.crossArc_one]
    norm_num

namespace ExampleData

/-! ### Positions of the darts -/

/-- The component of the elementary crossing `TangleB.crossing` on which each dart of the code
`crossing ov` sits: the ends `1` and `3` at the crossing, the left bottom end point and the right
top end point on arc `0`, the other darts on arc `1`. -/
def crossingComp : (Fin 1 × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → Fin 2 ⊕ Fin 0
  | Sum.inl (_, 0) => Sum.inl 1
  | Sum.inl (_, 1) => Sum.inl 0
  | Sum.inl (_, 2) => Sum.inl 1
  | Sum.inl (_, 3) => Sum.inl 0
  | Sum.inr (Sum.inl 0) => Sum.inl 0
  | Sum.inr (Sum.inl 1) => Sum.inl 1
  | Sum.inr (Sum.inr 0) => Sum.inl 1
  | Sum.inr (Sum.inr 1) => Sum.inl 0

/-- The parameter at which each dart of the code `crossing ov` sits on the elementary crossing
`TangleB.crossing pos true up`: the middle of the arc for the ends at the crossing, and the end of
the arc on the right face for the end points. -/
noncomputable def crossingPar (up : Bool) : (Fin 1 × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → ℝ
  | Sum.inl _ => 1 / 2
  | Sum.inr (Sum.inl 0) => 0
  | Sum.inr (Sum.inl 1) => if up then 0 else 1
  | Sum.inr (Sum.inr 0) => if up then 1 else 0
  | Sum.inr (Sum.inr 1) => 1

/-- The strand on which each dart of the code of vertical strands sits. -/
def strandsComp (n : ℕ) : (Fin 0 × ZMod 4) ⊕ (Fin n ⊕ Fin n) → Fin n ⊕ Fin 0
  | Sum.inl x => x.1.elim0
  | Sum.inr (Sum.inl i) => Sum.inl i
  | Sum.inr (Sum.inr i) => Sum.inl i

/-- The parameter at which each dart of the code of vertical strands sits on the tangle of
parallel strands with the sign word `w`. -/
noncomputable def strandsPar (w : List Bool) : (Fin 0 × ZMod 4) ⊕ (Fin w.length ⊕ Fin w.length) → ℝ
  | Sum.inl x => x.1.elim0
  | Sum.inr (Sum.inl i) => if w.get i then 1 else 0
  | Sum.inr (Sum.inr i) => if w.get i then 0 else 1

end ExampleData

namespace RawPD

namespace Example

/-- Vertical strands with the directions given by a word of signs: the `i`-th strand starts at
its bottom end point when the `i`-th sign is `false`, and at its top end point otherwise. -/
def strandsOrient (w : List Bool) : (strands w.length).Orientation where
  out := fun d => match d with
    | Sum.inl x => x.1.elim0
    | Sum.inr (Sum.inl i) => !w.get i
    | Sum.inr (Sum.inr i) => w.get i
  out_edge := by
    rintro (x | i | i)
    · exact x.1.elim0
    · exact (Bool.not_not _).symm
    · rfl
  out_opp := fun x => x.1.elim0
  loopDir := fun i => i.elim0

end Example

end RawPD

namespace PD

namespace Example

/-- Vertical strands with the directions given by a word of signs: the `i`-th strand starts at
its bottom end point when the `i`-th sign is `false`, and at its top end point otherwise. -/
def strandsOrient (w : List Bool) : (strands w.length).Orientation where
  out := fun d => match d with
    | Sum.inl x => x.1.elim0
    | Sum.inr (Sum.inl i) => !w.get i
    | Sum.inr (Sum.inr i) => w.get i
  out_edge := by
    rintro (x | i | i)
    · exact x.1.elim0
    · exact (Bool.not_not _).symm
    · rfl
  out_opp := fun x => x.1.elim0
  loopDir := fun i => i.elim0

end Example

end PD

end TangleB
