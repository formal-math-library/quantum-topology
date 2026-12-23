/-
A framing of the cube flow category.
-/
import Canon.Lemmas.StatementNotions.FlowCategory.Laws
import Canon.Lemmas.StatementNotions.FlowRealization.Framing
import Canon.Lemmas.StatementNotions.KhovanovFlow.CubePoint
import Canon.Lemmas.StatementNotions.KhovanovFlow.Dropped

/-!
# A framing of the cube flow category

A point of a permutohedron is a Jacobi matrix with fixed eigenvalues.  The entries of this matrix
are the coordinates of an immersion of the flow category, with a frame that is made of the normal
vectors of the matrices.

* `StatementNotions.KhovanovFlow.jacobiFraming F`: this immersion with its frame.
-/

universe u

open CategoryTheory Finset

namespace StatementNotions.KhovanovFlow

variable {n N a b k : ℕ}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n)) Burnside.FiniteSet.{u}}

/-- The vector of the normal frame for the level `k`, at a point of the permutohedron on `S`. -/
noncomputable def levelFrame (N a : ℕ) (W S : Finset (Fin n)) (p : Fin n → ℝ) (k : ℕ) :
    FlowSpace fun _ : Fin N => 1 :=
  if a ≤ k ∧ k < a + S.card then cubeFrame N a W S p (k - a) else 0

section Glue

variable {A B W : Finset (Fin n)} {p q : Fin n → ℝ} (h : Disjoint A B) (hp : p ∈ permutohedron A)
  (hq : q ∈ permutohedron B)
include h hp hq

/-- On a product of permutohedra in the boundary, the Jacobi matrix has two blocks. -/
theorem cubePoint_glue : cubePoint N a (A ∪ B) (glue A B p q) =
    cubePoint N (a + B.card) A p + cubePoint N a B q := by
  rw [cubePoint_union h (mem_permutohedron_iff.mp (glue_mem_permutohedron h hp hq)).2
    (slack_glue h hq), add_comm]
  exact congrArg₂ _ (cubePoint_congr fun c hc => sub_eq_iff_eq_add.mpr (if_pos hc))
    (cubePoint_congr fun c hc => if_neg (Finset.disjoint_right.mp h hc))

/-- On a product of permutohedra in the boundary, the frame is made up of two frames. -/
theorem levelFrame_glue (hW : Disjoint W B) (k : ℕ) : levelFrame N a W (A ∪ B) (glue A B p q) k =
    levelFrame N (a + B.card) (W ∪ B) A p k + levelFrame N a W B q k := by
  have hx := (mem_permutohedron_iff.mp (glue_mem_permutohedron h hp hq)).2
  have h0 := slack_glue (x := p) h hq
  have hc := card_union_of_disjoint h
  unfold levelFrame
  rcases lt_or_ge k (a + B.card) with hk | hk
  · rw [if_neg (c := a + B.card ≤ k ∧ _) (by omega), zero_add]
    split_ifs with h₁ h₂ h₃
    · rw [cubeFrame_union_lower h hx h0 (by omega)]
      exact cubeFrame_congr (fun c hc => if_neg (Finset.disjoint_right.mp h hc)) _
    · omega
    · omega
    · rfl
  · rw [if_neg (c := a ≤ k ∧ k < a + B.card) (by omega), add_zero]
    split_ifs with h₁ h₂ h₃
    · rw [show k - a = B.card + (k - (a + B.card)) by omega, cubeFrame_union_upper h hx h0 hW]
      exact cubeFrame_congr (fun c hc => sub_eq_iff_eq_add.mpr (if_pos hc)) _
    · omega
    · omega
    · rfl

end Glue

/-- The coordinates in which a vertex is `1`. -/
def ones (v : Burnside.Cube n) : Finset (Fin n) :=
  {i | v.vertex i = true}

/-- The coordinates that are `1` at the end of an edge path are not changed along it. -/
theorem disjoint_ones_dropped (v w : Burnside.Cube n) : Disjoint (ones w) (dropped v w) := by
  refine Finset.disjoint_left.mpr fun i => ?_
  simp only [ones, dropped, mem_filter, mem_univ, true_and]
  generalize v.vertex i = a
  generalize w.vertex i = c
  revert a c
  decide

/-- The coordinates that are `1` at the start are those at the end and those that are changed. -/
theorem ones_union_dropped {v w : Burnside.Cube n} (f : v ⟶ w) : ones w ∪ dropped v w = ones v := by
  ext i
  have h₁ := f.down.down i
  simp only [ones, dropped, mem_union, mem_filter, mem_univ, true_and]
  generalize v.vertex i = a at h₁
  generalize w.vertex i = c at h₁
  revert a c
  decide

variable {x y z : FlowCategory F}

/-- The level of the source of a morphism. -/
theorem level_add_card (b : ℕ) (f : x ⟶ y) :
    b + y.vertex.weight + (dropped x.vertex y.vertex).card = b + x.vertex.weight := by
  have := FlowCategory.card_dropped_add_weight f.1.1
  omega

/-- The immersion of the flow category of `F` by Jacobi matrices, with its normal frame: the point
and the vectors of a morphism depend only on the morphism of the cube that it covers. -/
noncomputable def jacobiFraming (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n))
    Burnside.FiniteSet.{u}) (hN : b + n ≤ N) : FlowFraming (FlowCategory F)
      (fun x => b + x.vertex.weight) (fun _ : Fin N => 1) where
  immersion x y f := cubePoint N (b + y.vertex.weight) (dropped x.vertex y.vertex) f.2
  frame x y f k :=
    levelFrame N (b + y.vertex.weight) (ones y.vertex) (dropped x.vertex y.vertex) f.2 k.1
  finite := inferInstance
  compactSpace := inferInstance
  eq_id_or_lt x y f := (FlowCategory.eq_id_or_weight_lt f).imp_right fun h => by omega
  level_le x := by
    have : x.vertex.weight ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
    omega
  continuous_immersion x y := continuous_iff_continuousAt.mpr fun f =>
    (contDiffAt_cubePoint (mem_permutohedron_iff.mp f.2.2).2).continuousAt.comp
      (f := fun f : x ⟶ y => f.2.1) (continuous_subtype_val.comp continuous_snd).continuousAt
  continuous_frame x y k := by
    unfold levelFrame
    split_ifs
    · exact continuous_iff_continuousAt.mpr fun f =>
        (contDiffAt_cubeFrame (mem_permutohedron_iff.mp f.2.2).2 _).continuousAt.comp
          (f := fun f : x ⟶ y => f.2.1) (continuous_subtype_val.comp continuous_snd).continuousAt
    · exact continuous_const
  isBetween_immersion x y f := by
    rw [← level_add_card b f]
    exact isBetween_bandPoint
  isBetween_frame x y f k := by
    rw [← level_add_card b f]
    unfold levelFrame
    split_ifs
    · exact isBetween_bandPoint
    · exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  frame_eq_zero x y f k hk := if_neg (by rwa [level_add_card b f])
  immersion_comp x y z f h := by
    have h' := cubePoint_glue (N := N) (a := b + z.vertex.weight)
      (disjoint_dropped x.vertex y.vertex z.vertex) f.2.2 h.2.2
    rw [dropped_union_dropped f.1.1 h.1.1, level_add_card b h] at h'
    exact h'
  frame_comp x y z f h k := by
    have h' := levelFrame_glue (N := N) (a := b + z.vertex.weight)
      (disjoint_dropped x.vertex y.vertex z.vertex) f.2.2 h.2.2 (disjoint_ones_dropped _ _) k.1
    rw [dropped_union_dropped f.1.1 h.1.1, level_add_card b h, ones_union_dropped h.1.1] at h'
    exact h'
  immersion_nonneg x y f i := by
    rw [cubePoint, bandPoint_inl]
    split_ifs
    · exact jacobi_succ_nonneg (strictMonoOn_eigenvalue _) (mem_permutohedron_iff.mp f.2.2).2
        (by omega)
    · exact le_rfl
  immersion_eq_zero_iff x y f i h₁ h₂ := by
    have hf := level_add_card b f
    rw [cubePoint, bandPoint_inl, if_pos (by omega), jacobi_succ_eq_zero_iff
      (strictMonoOn_eigenvalue _) (mem_permutohedron_iff.mp f.2.2).2 (by omega)]
    constructor
    · rintro ⟨T, hT, hTc, h0⟩
      obtain ⟨z, h, h', rfl, rfl⟩ := exists_comp_eq_of_slack_eq_zero f hT h0
      have := level_add_card b h'
      exact ⟨z, h, h', by omega, rfl⟩
    · rintro ⟨z, h, h', hz, rfl⟩
      have := level_add_card b h'
      exact ⟨dropped z.vertex y.vertex, subset_union_right.trans_eq
        (dropped_union_dropped h.1.1 h'.1.1), by omega, slack_comp h h'⟩

end StatementNotions.KhovanovFlow
