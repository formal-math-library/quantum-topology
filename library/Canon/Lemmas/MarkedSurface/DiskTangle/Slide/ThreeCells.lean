/-
Three cells side by side in the closed domain of a Jordan curve.
-/
import Canon.Lemmas.Jordan.Subdivision

/-!
# Three cells side by side

Let `α` be a crosscut of the Jordan curve `J = J₁ ∪ J₂` between `a` and `b`.  Let `β` be a
crosscut of the cell on the side of `J₂`, let `α'` be a crosscut of the cell on the side of `J₁`,
and let `β'` be a crosscut of the cell between `β` and `J₂`.  The four crosscuts lie in the order
`α'`, `α`, `β`, `β'` from `J₁` to `J₂`, and the inside of `J` consists of five open cells and of
the four open arcs between them.

* `Jordan.IsCut.inside_union_eq`: the curve `α' ∪ β'` bounds the three middle cells and the two
  open arcs `α`, `β` between them, and these three closed cells meet only along `α`, along `β`
  and, the two outer ones, in the points `a`, `b`.
-/

open Set

namespace Jordan

variable {J J₁ J₂ L : Set ℂ} {p q : ℂ}

/-- The position of a point of the plane with respect to a crosscut: the inside of the curve
consists of the two insides and of the open crosscut, which are pairwise disjoint and do not meet
the curve, and the two arcs of the curve meet only in the end points of the crosscut. -/
private theorem IsCut.position (h : IsCut J J₁ J₂ L p q) (z : ℂ) :
    (z ∈ inside J ↔ z ∈ inside (J₁ ∪ L) ∨ z ∈ inside (J₂ ∪ L) ∨ (z ∈ L ∧ z ≠ p ∧ z ≠ q)) ∧
      (z ∈ inside (J₁ ∪ L) → z ∉ inside (J₂ ∪ L) ∧ z ∉ J₁ ∧ z ∉ L) ∧
      (z ∈ inside (J₂ ∪ L) → z ∉ J₂ ∧ z ∉ L) ∧
      (z ∈ inside J → z ∉ J₁ ∧ z ∉ J₂) ∧
      (z ∈ L → z ∈ inside J ∨ z = p ∨ z = q) ∧
      (z = p ∨ z = q → z ∈ J₁ ∧ z ∈ J₂ ∧ z ∈ L) ∧
      (z ∈ J₁ → z ∈ J₂ → z = p ∨ z = q) := by
  refine ⟨?_, fun hz => ⟨disjoint_left.1 h.disjoint_inside hz, ?_, ?_⟩, fun hz => ⟨?_, ?_⟩,
    fun hz => ⟨?_, ?_⟩, fun hz => h.subset hz, ?_, fun hz₁ hz₂ => ?_⟩
  · have hz := Set.ext_iff.1 h.inside_eq z
    simp only [mem_union, mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or] at hz
    grind
  · exact fun hz' => disjoint_left.1 (Jordan.disjoint_inside (J₁ ∪ L)) hz (Or.inl hz')
  · exact fun hz' => disjoint_left.1 (Jordan.disjoint_inside (J₁ ∪ L)) hz (Or.inr hz')
  · exact fun hz' => disjoint_left.1 (Jordan.disjoint_inside (J₂ ∪ L)) hz (Or.inl hz')
  · exact fun hz' => disjoint_left.1 (Jordan.disjoint_inside (J₂ ∪ L)) hz (Or.inr hz')
  · exact fun hz' => disjoint_left.1 (Jordan.disjoint_inside J) hz (h.left_subset hz')
  · exact fun hz' => disjoint_left.1 (Jordan.disjoint_inside J) hz (h.right_subset hz')
  · rintro (rfl | rfl)
    · exact ⟨h.left.left_mem, h.right.left_mem, h.arc.left_mem⟩
    · exact ⟨h.left.right_mem, h.right.right_mem, h.arc.right_mem⟩
  · have hz : z ∈ ({p, q} : Set ℂ) := h.inter_eq ▸ (⟨hz₁, hz₂⟩ : z ∈ J₁ ∩ J₂)
    exact hz

/-- **Three cells side by side.**  Let `α` be a crosscut of the Jordan curve `J = J₁ ∪ J₂` from
`a` to `b`, let `β` be a crosscut on the side of `J₂`, let `α'` be a crosscut of `α ∪ J₁` and
`β'` a crosscut of `β ∪ J₂`.  Then `α'` and `β'` meet only in `a` and `b`, the inside of the
Jordan curve `α' ∪ β'` consists of the insides of `α ∪ α'`, of `α ∪ β` and of `β ∪ β'` and of the
two open arcs `α`, `β`, it lies inside `J`, and the three closed cells meet only along `α`, along
`β` and in the points `a`, `b`. -/
theorem IsCut.inside_union_eq {J J₁ J₂ α β α' β' : Set ℂ} {a b : ℂ}
    (h : IsCut J J₁ J₂ α a b)
    (hβ : IsArc β a b) (hβ₂ : β ⊆ inside (α ∪ J₂) ∪ {a, b})
    (hα' : IsArc α' a b) (hα'₁ : α' ⊆ inside (α ∪ J₁) ∪ {a, b})
    (hβ' : IsArc β' a b) (hβ'₂ : β' ⊆ inside (β ∪ J₂) ∪ {a, b}) :
    α' ∩ β' = {a, b} ∧
      inside (α' ∪ β') = inside (α ∪ α') ∪ (α \ {a, b}) ∪
        inside (α ∪ β) ∪ (β \ {a, b}) ∪ inside (β ∪ β') ∧
      inside (α' ∪ β') ⊆ inside J ∧
      cell (α ∪ α') ∩ cell (α ∪ β) = α ∧
      cell (α ∪ β) ∩ cell (β ∪ β') = β ∧
      cell (α ∪ α') ∩ cell (β ∪ β') = {a, b} := by
  rw [union_comm α J₂] at hβ₂
  rw [union_comm α J₁] at hα'₁
  rw [union_comm β J₂] at hβ'₂
  have P := h.position
  -- `β` cuts the cell of `J₂ ∪ α`
  have h₁ : IsCut (J₂ ∪ α) J₂ α β a b := by
    refine ⟨h.isJordanCurve_right, h.right, h.arc, rfl, ?_, hβ, hβ₂⟩
    ext z
    have := P z
    simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
    grind
  have P₁ := h₁.position
  -- `α'` cuts the cell of `J₁ ∪ α`
  have h₂ : IsCut (J₁ ∪ α) J₁ α α' a b := by
    refine ⟨h.isJordanCurve_left, h.left, h.arc, rfl, ?_, hα', hα'₁⟩
    ext z
    have := P z
    simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
    grind
  have P₂ := h₂.position
  -- `β'` cuts the cell of `J₂ ∪ β`
  have h₃ : IsCut (J₂ ∪ β) J₂ β β' a b := by
    refine ⟨h₁.isJordanCurve_left, h.right, hβ, rfl, ?_, hβ', hβ'₂⟩
    ext z
    have := P₁ z
    simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
    grind
  have P₃ := h₃.position
  -- `α'` is a crosscut of `J`
  have h₄ : IsCut J J₁ J₂ α' a b :=
    ⟨h.isJordanCurve, h.left, h.right, h.union_eq, h.inter_eq, hα', fun z hz => by
      have := P z
      have := P₂ z
      have := hα'₁ hz
      simp only [mem_union, mem_insert_iff, mem_singleton_iff] at this ⊢
      grind⟩
  have P₄ := h₄.position
  -- `β'` is a crosscut of `J₂ ∪ α'`
  have h₅ : IsCut (J₂ ∪ α') J₂ α' β' a b := by
    refine ⟨h₄.isJordanCurve_right, h.right, hα', rfl, ?_, hβ', fun z hz => ?_⟩
    · ext z
      have := P₄ z
      simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
      grind
    · have := P z
      have := P₁ z
      have := P₂ z
      have := P₃ z
      have := P₄ z
      have := hβ'₂ hz
      simp only [mem_union, mem_insert_iff, mem_singleton_iff] at this ⊢
      grind
  have P₅ := h₅.position
  refine ⟨?_, ?_, h₅.inside_right_subset.trans h₄.inside_right_subset, ?_, ?_, ?_⟩
  all_goals
    ext z
    have := P z
    have := P₁ z
    have := P₂ z
    have := P₃ z
    have := P₄ z
    have := P₅ z
    simp only [cell, mem_inter_iff, mem_union, mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or]
    grind

end Jordan
