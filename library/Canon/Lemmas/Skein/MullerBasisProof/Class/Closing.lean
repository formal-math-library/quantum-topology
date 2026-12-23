/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Boundary.PlusNormalHeights
import Canon.Lemmas.Skein.Closure.Existence
import Canon.Lemmas.Skein.MullerBasisProof.Class.Heights
import Canon.Lemmas.Skein.MullerBasisProof.Fans.Chords

/-!
# Closing curves and arcs in the fans of a closure

Let `P` be a closure pattern of a labelling `side₀` of the sides of finitely many ideal
triangles, with glued space `S`.  A system of closed curves and arcs of `S`, with the ends
numbered by the ears of `P`, is *closed* by a curve system of the closure when the curves meet
`S` in the given curves and arcs and every triangle of a fan in one arc for each strand of the
triangle, from the side `2` to the side through which the strand leaves, the arcs being joined
as the crossings of the closure are.  The fibres of the projection of the cut closure have at
most two points, so different crossings then lie at different points, and there is a height
function on the closure with given values at them.

## Main definitions

* `Surface.ClosurePattern.IsClosing`: the curves `γ` close the system `δ`, `α` by the arcs `β`.
* `Surface.ClosurePattern.crossingLevel`: the height of a crossing, lower for a later strand.

## Main statements

* `Surface.ClosurePattern.IsClosing.proj_endBase_eq`,
  `Surface.ClosurePattern.IsClosing.exists_contMDiff_crossingLevel`: the crossings as points of
  the closure, and a height function with the levels of the crossings at them.
* `Surface.ClosurePattern.IsClosing.crossingLevel_lt_of_side_eq`: on every side of a triangle of
  a fan the levels increase with the index of the strand counted from the last one.
-/

universe u t

open scoped Manifold ContDiff
open Set Skein

noncomputable section

namespace Surface.ClosurePattern

open IdealRealization

variable {F : Type u} {E : Type t} {side₀ : F → Fin 3 → E} [hs₀ : Fact (SideLeTwo side₀)]
  (P : ClosurePattern side₀) {n m N : ℕ}

/-- The level of a crossing: it falls by `3` from a strand to the next one, and it is `0` on the
final sides. -/
def crossingLevel : P.Crossing → ℝ
  | Sum.inl z => -3 * (z.2 : ℕ)
  | Sum.inr (Sum.inl w) => -3 * (w.2.1 : ℕ)
  | Sum.inr (Sum.inr _) => 0

/-- The base point in the cut closure of an end of the curves and arcs of the surface and of the
arcs of the strands in the fans. -/
def endBase (α : Fin m → ℝ → IdealRealization side₀) (β : P.StrandArc → ℝ → ModelTriangle.{u}) :
    (Fin m ⊕ P.StrandArc) × Bool → IdealRealization P.cutSide
  | (Sum.inl k, b) => P.cutIncl (α k (endParam b))
  | (Sum.inr s, b) => P.earMap s.1 (β s (endParam b))

/-- The curve system `γ` of the closure *closes* the closed curves `δ` and the arcs `α` of the
surface by the arcs `β` of the strands, the end `q` of an arc being the strand `e q`: the part
of the curves in the surface consists of `δ` and `α`, their part in every triangle of a fan of
disjoint regular arcs, one for each strand, which join the sides through which the strand runs,
and the two ends of every crossing lie over one point of the closure. -/
structure IsClosing (e : Fin m × Bool ≃ P.End) (δ : Fin n → ℝ → IdealRealization side₀)
    (α : Fin m → ℝ → IdealRealization side₀) (γ : Fin N → ℝ → IdealRealization P.side)
    (β : P.StrandArc → ℝ → ModelTriangle.{u}) : Prop where
  /-- The curves and arcs of the surface are simple and disjoint. -/
  isLoopArcSystem : IsLoopArcSystem δ α
  /-- The closing curves form a curve system. -/
  isCurveSystem : IsCurveSystem γ
  /-- The arcs in every triangle of a fan are simple and disjoint. -/
  isLoopArcSystem_ear : ∀ y, IsLoopArcSystem (fun i : Fin 0 => i.elim0)
    fun k => β ⟨y, P.strandEquiv y k⟩
  /-- The part of the closing curves in the surface. -/
  preimage_incl : P.incl ⁻¹' (⋃ i, range (γ i)) = (⋃ i, range (δ i)) ∪ ⋃ k, α k '' Icc 0 1
  /-- The part of the closing curves in a triangle of a fan. -/
  preimage_ear : ∀ y, P.proj ∘ P.earMap y ⁻¹' (⋃ i, range (γ i)) =
    ⋃ k, β ⟨y, P.strandEquiv y k⟩ '' Icc 0 1
  /-- The ends of the arcs lie on their boundary sides. -/
  mem_sideSet : ∀ q : Fin m × Bool, α q.1 (endParam q.2) ∈ sideSet (e q).1
  /-- The ends of the strands lie on their sides. -/
  mem_edgeSet : ∀ s b, β s (endParam b) ∈
    ModelTriangle.triangulation.{u}.edgeSet (P.strandSide (s, b))
  /-- On a boundary side the arc of the surface continues in the first triangle of the fan. -/
  glue_base : ∀ z : P.End, P.incl (α (e.symm z).1 (endParam (e.symm z).2)) =
    P.proj (P.earMap ⟨z.1, 0⟩ (β ⟨⟨z.1, 0⟩, ⟨z.2, Nat.zero_le _⟩⟩ 0))
  /-- On a spine a strand continues in the next triangle of the fan. -/
  glue_spine : ∀ w : P.Thread,
    P.proj (P.earMap (P.earOf w.1) (β ⟨P.earOf w.1, ⟨w.2.1, Fin.le_def.1 w.2.2.le⟩⟩ 1)) =
      P.proj (P.earMap (P.earNext w.1) (β ⟨P.earNext w.1, ⟨w.2.1, Fin.lt_def.1 w.2.2⟩⟩ 0))
  /-- On a final side a strand continues as its partner. -/
  glue_final : ∀ x : P.End, P.proj (P.earMap (P.earOf x) (β ⟨P.earOf x, ⟨x.2, le_rfl⟩⟩ 1)) =
    P.proj (P.earMap (P.earOf (P.partner x))
      (β ⟨P.earOf (P.partner x), ⟨(P.partner x).2, le_rfl⟩⟩ 1))

variable {P} {e : Fin m × Bool ≃ P.End} {δ : Fin n → ℝ → IdealRealization side₀}
  {α : Fin m → ℝ → IdealRealization side₀} {γ : Fin N → ℝ → IdealRealization P.side}
  {β : P.StrandArc → ℝ → ModelTriangle.{u}}

omit hs₀ in
/-- The level of the crossing of an end of a strand: `0` for the second end of the strand of the
ear, and `-3` times the number of the strand otherwise. -/
theorem crossingLevel_endCrossing (s : P.StrandArc) (b : Bool) :
    P.crossingLevel (P.endCrossing e (Sum.inr s, b)) =
      if b = true ∧ (s.2.1 : ℕ) = s.1.2 then (0 : ℝ) else -3 * (s.2.1 : ℕ) := by
  obtain ⟨y, i, hi⟩ := s
  cases b
  · change P.crossingLevel (P.baseCrossing y i) = _
    rw [if_neg (fun h => Bool.false_ne_true h.1)]
    unfold baseCrossing
    split_ifs <;> rfl
  · change P.crossingLevel (P.exitCrossing y i hi) = _
    unfold exitCrossing
    by_cases hc : (y.2 : ℕ) < i
    · rw [dif_pos hc, if_neg (fun h => hc.ne' h.2)]
      rfl
    · rw [dif_neg hc, if_pos ⟨rfl, le_antisymm (not_lt.1 hc) hi⟩]
      rfl

omit hs₀ in
/-- On every side of a triangle of a fan the levels of two different strands are in the order
of their indices counted from the last strand. -/
theorem IsClosing.crossingLevel_lt_of_side_eq {y : P.Ear}
    {p q : Fin (P.num y.1 - (y.2 : ℕ)) × Bool}
    (hside : P.strandSide (⟨y, P.strandEquiv y p.1⟩, p.2) =
      P.strandSide (⟨y, P.strandEquiv y q.1⟩, q.2))
    (hlt : p.1 < q.1) :
    P.crossingLevel (P.endCrossing e (Sum.inr ⟨y, P.strandEquiv y p.1⟩, p.2)) + 2 <
      P.crossingLevel (P.endCrossing e (Sum.inr ⟨y, P.strandEquiv y q.1⟩, q.2)) := by
  have hnum : ((P.strandEquiv y q.1).1 : ℕ) < (P.strandEquiv y p.1).1 := by
    have h1 : (p.1 : ℕ) < q.1 := hlt
    have h2 := q.1.2
    change P.num y.1 - 1 - (q.1 : ℕ) < P.num y.1 - 1 - (p.1 : ℕ)
    omega
  have hp : (y.2 : ℕ) ≤ (P.strandEquiv y p.1).1 := (P.strandEquiv y p.1).2
  have hq : (y.2 : ℕ) ≤ (P.strandEquiv y q.1).1 := (P.strandEquiv y q.1).2
  have hcast : ((P.strandEquiv y q.1).1 : ℝ) + 1 ≤ ((P.strandEquiv y p.1).1 : ℕ) := by
    exact_mod_cast hnum
  rw [crossingLevel_endCrossing, crossingLevel_endCrossing]
  obtain ⟨k, bp⟩ := p
  obtain ⟨k', bq⟩ := q
  simp only at hnum hp hq hcast hside ⊢
  have hpne : ((P.strandEquiv y k).1 : ℕ) ≠ y.2 := by omega
  rw [if_neg (fun h => hpne h.2)]
  have hplt : (y.2 : ℕ) < (P.strandEquiv y k).1 := by omega
  cases bp <;> cases bq <;>
    simp only [strandSide, Bool.false_eq_true, if_true, if_false, if_pos hplt] at hside
  · rw [if_neg (fun h => Bool.false_ne_true h.1)]
    linarith
  · split_ifs at hside <;> exact absurd hside (by decide)
  · exact absurd hside (by decide)
  · by_cases hqe : ((P.strandEquiv y k').1 : ℕ) = y.2
    · rw [if_neg hqe.le.not_gt] at hside
      exact absurd hside (by decide)
    · rw [if_neg (fun h => hqe h.2)]
      linarith

/-- Different ends have different base points in the cut closure. -/
theorem endBase_injective (hS : IsLoopArcSystem δ α)
    (hE : ∀ y, IsLoopArcSystem (fun i : Fin 0 => i.elim0)
      fun k => β ⟨y, P.strandEquiv y k⟩) :
    Function.Injective (P.endBase α β) := by
  obtain ⟨r₀, hincl⟩ := P.exists_isSummand_cutIncl
  rintro ⟨k | s, b⟩ ⟨k' | s', b'⟩ h
  · have h1 := Function.LeftInverse.injective hincl.leftInverse h
    obtain ⟨rfl, h2⟩ := hS.eq_imp k k' _ (endParam_mem_bandRect b
      (s := 0) ⟨by norm_num, by norm_num⟩).1 _ (endParam_mem_bandRect b'
      (s := 0) ⟨by norm_num, by norm_num⟩).1 h1
    rw [endParam_injective h2]
  · exact absurd ⟨_, h⟩ (Set.disjoint_right.1 (P.disjoint_range_cutIncl_earMap s'.1) ⟨_, rfl⟩)
  · exact absurd ⟨_, h.symm⟩
      (Set.disjoint_right.1 (P.disjoint_range_cutIncl_earMap s.1) ⟨_, rfl⟩)
  · obtain ⟨y, i⟩ := s
    obtain ⟨y', i'⟩ := s'
    by_cases hy : y = y'
    · subst hy
      obtain ⟨r, hr⟩ := P.exists_isSummand_earMap y
      obtain ⟨k, rfl⟩ := (P.strandEquiv y).surjective i
      obtain ⟨k', rfl⟩ := (P.strandEquiv y).surjective i'
      obtain ⟨rfl, h2⟩ := (hE y).eq_imp k k' _ (endParam_mem_bandRect b
        (s := 0) ⟨by norm_num, by norm_num⟩).1 _ (endParam_mem_bandRect b'
        (s := 0) ⟨by norm_num, by norm_num⟩).1 (Function.LeftInverse.injective hr.leftInverse h)
      rw [endParam_injective h2]
    · exact absurd ⟨_, h⟩ (Set.disjoint_right.1 (P.disjoint_range_earMap hy) ⟨_, rfl⟩)

namespace IsClosing

/-- Two ends of the strands of a triangle of a fan over one component of the boundary lie on one
side. -/
theorem strandSide_eq_of_component (hC : P.IsClosing e δ α γ β) {y : P.Ear}
    {p q : Fin (P.num y.1 - (y.2 : ℕ)) × Bool}
    (h : connectedComponentIn ((𝓡∂ 2).boundary ModelTriangle.{u})
        (β ⟨y, P.strandEquiv y p.1⟩ (endParam p.2)) =
      connectedComponentIn ((𝓡∂ 2).boundary ModelTriangle.{u})
        (β ⟨y, P.strandEquiv y q.1⟩ (endParam q.2))) :
    P.strandSide (⟨y, P.strandEquiv y p.1⟩, p.2) =
      P.strandSide (⟨y, P.strandEquiv y q.1⟩, q.2) := by
  by_contra hne
  exact IdealTriangulation.connectedComponentIn_boundary_ne ModelTriangle.triangulation.{u} ()
    (IdealTriangulation.side_unit_injective _) hne (hC.mem_edgeSet _ _) (hC.mem_edgeSet _ _) h

/-- The two ends of a crossing lie over one point of the closure. -/
theorem proj_endBase_eq (hC : P.IsClosing e δ α γ β) {q q' : (Fin m ⊕ P.StrandArc) × Bool}
    (h : P.endCrossing e q = P.endCrossing e q') :
    P.proj (P.endBase α β q) = P.proj (P.endBase α β q') :=
  P.eq_of_endCrossing_eq e (fun q => P.proj (P.endBase α β q))
    (fun z => (P.proj_cutIncl _).trans (hC.glue_base z)) hC.glue_spine hC.glue_final h

variable [Finite F]

/-- Ends over one point of the closure have one crossing. -/
theorem endCrossing_eq (hsurj : ∀ e, ∃ f k, side₀ f k = e) (hC : P.IsClosing e δ α γ β)
    {q q' : (Fin m ⊕ P.StrandArc) × Bool}
    (h : P.proj (P.endBase α β q) = P.proj (P.endBase α β q')) :
    P.endCrossing e q = P.endCrossing e q' := by
  obtain ⟨qA, qB, hne, hA, hB, hu⟩ := P.exists_endCrossing_eq e (P.endCrossing e q)
  obtain ⟨q₁, hq₁, hne₁⟩ : ∃ q₁, P.endCrossing e q₁ = P.endCrossing e q ∧ q₁ ≠ q := by
    rcases hu q rfl with e' | e'
    · exact ⟨qB, hB, e' ▸ hne.symm⟩
    · exact ⟨qA, hA, e' ▸ hne⟩
  rcases (P.isWallCut hsurj).isCutMap.fibre_le_two _ _ _ (hC.proj_endBase_eq hq₁) h
    with h1 | h1 | h1
  · exact absurd (endBase_injective hC.isLoopArcSystem hC.isLoopArcSystem_ear h1) hne₁
  · rw [endBase_injective hC.isLoopArcSystem hC.isLoopArcSystem_ear h1]
  · rw [← endBase_injective hC.isLoopArcSystem hC.isLoopArcSystem_ear h1, hq₁]

/-- There is a smooth height function on the closure whose value at every crossing is its
level. -/
theorem exists_contMDiff_crossingLevel (hsurj : ∀ e, ∃ f k, side₀ f k = e)
    (hC : P.IsClosing e δ α γ β) :
    ∃ g : IdealRealization P.side → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ g ∧
      ∀ q, g (P.proj (P.endBase α β q)) = P.crossingLevel (P.endCrossing e q) := by
  have := Fintype.ofFinite (BoundarySide side₀)
  have := (P.triangulation hsurj).t2Space
  have hfac : Function.FactorsThrough (fun q => P.crossingLevel (P.endCrossing e q))
      fun q => P.proj (P.endBase α β q) := fun q q' hqq =>
    congrArg P.crossingLevel (hC.endCrossing_eq hsurj hqq)
  obtain ⟨g, hg, hgv⟩ := exists_contMDiff_forall_eq (I := 𝓡∂ 2)
    (Set.finite_range fun q => P.proj (P.endBase α β q))
    (Function.extend (fun q => P.proj (P.endBase α β q))
      (fun q => P.crossingLevel (P.endCrossing e q)) 0)
  exact ⟨g, hg, fun q => (hgv _ ⟨q, rfl⟩).trans (hfac.extend_apply 0 q)⟩

end IsClosing

end Surface.ClosurePattern
