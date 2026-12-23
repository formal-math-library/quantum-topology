/-
The crossings of a plane diagram in terms of the oriented image, and those of a tensor product.
-/
import Canon.Lemmas.Tangle.ProductGeneric

/-!
# The diagram of a tensor product

The crossings of a plane diagram, their signs and general position are read off the oriented
image of a tangle.  For a tensor product they are those of the two factors, the right factor
being moved to the right.

## Main results

* `TangleB.mem_crossings_iff_orientedCarrier`
* `TangleB.IsTensor.crossings_eq`, `TangleB.IsTensor.isPositiveCrossing_iff`,
  `TangleB.IsTensor.hasGenericProjection`
-/

open Set

namespace TangleB

variable {a c a' c' a₁ c₁ a₂ c₂ : ℕ}

/-! ### The diagram in terms of the oriented image -/

/-- The crossings of a diagram are the points of the plane under two elements of the oriented
image with different points. -/
theorem mem_crossings_iff_orientedCarrier (T : TangleB a c) (x : ℝ × ℝ) :
    x ∈ T.crossings ↔ ∃ q ∈ T.orientedCarrier, ∃ q' ∈ T.orientedCarrier,
      q.1 ≠ q'.1 ∧ proj q.1 = x ∧ proj q'.1 = x := by
  constructor
  · rintro ⟨p, hp, p', hp', hne, h, h'⟩
    rw [← image_fst_orientedCarrier] at hp hp'
    obtain ⟨q, hq, rfl⟩ := hp
    obtain ⟨q', hq', rfl⟩ := hp'
    exact ⟨q, hq, q', hq', hne, h, h'⟩
  · rintro ⟨q, hq, q', hq', hne, h, h'⟩
    refine ⟨q.1, ?_, q'.1, ?_, hne, h, h'⟩
    · rw [← image_fst_orientedCarrier]
      exact ⟨q, hq, rfl⟩
    · rw [← image_fst_orientedCarrier]
      exact ⟨q', hq', rfl⟩

/-- The crossings of a diagram only depend on the oriented image of the tangle. -/
theorem crossings_eq_of_orientedCarrier_eq {T : TangleB a c} {T' : TangleB a' c'}
    (h : T.orientedCarrier = T'.orientedCarrier) : T.crossings = T'.crossings := by
  ext x
  rw [mem_crossings_iff_orientedCarrier, mem_crossings_iff_orientedCarrier, h]

/-- The signs of the crossings only depend on the oriented image of the tangle. -/
theorem isPositiveCrossing_congr_orientedCarrier {T : TangleB a c} {T' : TangleB a' c'}
    (h : T.orientedCarrier = T'.orientedCarrier) (x : ℝ × ℝ) :
    T.IsPositiveCrossing x ↔ T'.IsPositiveCrossing x := by
  rw [isPositiveCrossing_iff_orientedCarrier, isPositiveCrossing_iff_orientedCarrier, h]

/-- General position only depends on the oriented image of the tangle. -/
theorem hasGenericProjection_congr_orientedCarrier {T : TangleB a c} {T' : TangleB a' c'}
    (h : T.orientedCarrier = T'.orientedCarrier) :
    T.HasGenericProjection ↔ T'.HasGenericProjection := by
  rw [hasGenericProjection_iff_orientedCarrier, hasGenericProjection_iff_orientedCarrier, h]

/-! ### The diagram of a tensor product -/

section Tensor

variable {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂} {T : TangleB a c}

/-- An element of the oriented image of a tensor product comes from the left factor and lies on
the left of the line between the two boxes, or comes from the right factor and lies on the
right of it. -/
theorem IsTensor.mem_orientedCarrier_cases (h : IsTensor T₁ T₂ T)
    {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hq : q ∈ T.orientedCarrier) :
    (q ∈ T₁.orientedCarrier ∧ q.1.1 < T₁.width) ∨
      ((q.1 - (T₁.width, 0, 0), q.2) ∈ T₂.orientedCarrier ∧ T₁.width < q.1.1) := by
  have hq' : (q.1, q.2) ∈ T.orientedCarrier := hq
  rcases h.mem_orientedCarrier_iff.1 hq' with h1 | h2
  · exact Or.inl ⟨h1, (T₁.fst_mem_Ioo_of_mem_orientedCarrier h1).2⟩
  · refine Or.inr ⟨h2, ?_⟩
    have := (T₂.fst_mem_Ioo_of_mem_orientedCarrier h2).1
    have e : (q.1 - (T₁.width, (0 : ℝ), (0 : ℝ))).1 = q.1.1 - T₁.width := rfl
    simp only [e] at this
    linarith

/-- The elements of the oriented image of the left factor lie in that of a tensor product. -/
theorem IsTensor.mem_of_left (h : IsTensor T₁ T₂ T) {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hq : q ∈ T₁.orientedCarrier) : q ∈ T.orientedCarrier :=
  h.mem_orientedCarrier_iff.2 (Or.inl hq)

/-- The elements of the oriented image of the right factor, moved to the right by the width of
the left factor, lie in that of a tensor product. -/
theorem IsTensor.mem_of_right (h : IsTensor T₁ T₂ T) {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hq : q ∈ T₂.orientedCarrier) : (q.1 + (T₁.width, 0, 0), q.2) ∈ T.orientedCarrier := by
  refine h.mem_orientedCarrier_iff.2 (Or.inr ?_)
  rw [add_sub_cancel_right]
  exact hq

/-- The projection of a point moved to the left. -/
theorem proj_sub_width (p : ℝ × ℝ × ℝ) (w : ℝ) : proj (p - (w, 0, 0)) = proj p - (w, 0) := by
  simp [proj]

/-- The projection of a point moved to the right. -/
theorem proj_add_width (p : ℝ × ℝ × ℝ) (w : ℝ) : proj (p + (w, 0, 0)) = proj p + (w, 0) := by
  simp [proj]

/-- The crossings of the diagram of a tensor product are those of the left factor and those of
the right factor moved to the right by the width of the left factor. -/
theorem IsTensor.crossings_eq (h : IsTensor T₁ T₂ T) :
    T.crossings = T₁.crossings ∪ (fun x : ℝ × ℝ => x + (T₁.width, 0)) '' T₂.crossings := by
  ext x
  rw [mem_union, mem_crossings_iff_orientedCarrier, mem_crossings_iff_orientedCarrier]
  constructor
  · rintro ⟨q, hq, q', hq', hne, hx, hx'⟩
    have hfst : q.1.1 = q'.1.1 := congrArg (fun p : ℝ × ℝ => p.1) (hx.trans hx'.symm)
    rcases h.mem_orientedCarrier_cases hq with ⟨h1, hl⟩ | ⟨h1, hl⟩ <;>
      rcases h.mem_orientedCarrier_cases hq' with ⟨h2, hl'⟩ | ⟨h2, hl'⟩
    · exact Or.inl ⟨q, h1, q', h2, hne, hx, hx'⟩
    · linarith
    · linarith
    · refine Or.inr ⟨x - (T₁.width, 0), ?_, by simp⟩
      rw [mem_crossings_iff_orientedCarrier]
      refine ⟨_, h1, _, h2, fun e => hne (sub_left_injective e), ?_, ?_⟩
      · rw [proj_sub_width, hx]
      · rw [proj_sub_width, hx']
  · rintro (⟨q, hq, q', hq', hne, hx, hx'⟩ | ⟨y, hy, rfl⟩)
    · exact ⟨q, h.mem_of_left hq, q', h.mem_of_left hq', hne, hx, hx'⟩
    · rw [mem_crossings_iff_orientedCarrier] at hy
      obtain ⟨q, hq, q', hq', hne, hx, hx'⟩ := hy
      refine ⟨_, h.mem_of_right hq, _, h.mem_of_right hq', fun e => hne (add_left_injective _ e),
        ?_, ?_⟩
      · rw [proj_add_width, hx]
      · rw [proj_add_width, hx']

/-- A point of the plane is a positive crossing of the diagram of a tensor product when it is
one for the left factor, or when the point moved to the left by the width of the left factor is
one for the right factor. -/
theorem IsTensor.isPositiveCrossing_iff (h : IsTensor T₁ T₂ T) (x : ℝ × ℝ) :
    T.IsPositiveCrossing x ↔
      T₁.IsPositiveCrossing x ∨ T₂.IsPositiveCrossing (x - (T₁.width, 0)) := by
  rw [isPositiveCrossing_iff_orientedCarrier, isPositiveCrossing_iff_orientedCarrier,
    isPositiveCrossing_iff_orientedCarrier]
  constructor
  · rintro ⟨q, hq, q', hq', hx, hf, hd⟩
    have hfst : q.1.1 = q'.1.1 := congrArg (fun p : ℝ × ℝ => p.1) hf.1
    rcases h.mem_orientedCarrier_cases hq with ⟨h1, hl⟩ | ⟨h1, hl⟩ <;>
      rcases h.mem_orientedCarrier_cases hq' with ⟨h2, hl'⟩ | ⟨h2, hl'⟩
    · exact Or.inl ⟨q, h1, q', h2, hx, hf, hd⟩
    · linarith
    · linarith
    · refine Or.inr ⟨_, h1, _, h2, ?_, ⟨?_, ?_⟩, hd⟩
      · rw [proj_sub_width, hx]
      · rw [proj_sub_width, proj_sub_width, hf.1]
      · simpa using hf.2
  · rintro (⟨q, hq, q', hq', hx, hf, hd⟩ | ⟨q, hq, q', hq', hx, hf, hd⟩)
    · exact ⟨q, h.mem_of_left hq, q', h.mem_of_left hq', hx, hf, hd⟩
    · refine ⟨_, h.mem_of_right hq, _, h.mem_of_right hq', ?_, ⟨?_, ?_⟩, hd⟩
      · rw [proj_add_width, hx]
        simp
      · rw [proj_add_width, proj_add_width, hf.1]
      · simpa using hf.2

/-- A tensor product of two tangles in generic position is in generic position. -/
theorem IsTensor.hasGenericProjection (h : IsTensor T₁ T₂ T) (h₁ : T₁.HasGenericProjection)
    (h₂ : T₂.HasGenericProjection) : T.HasGenericProjection := by
  rw [hasGenericProjection_iff_orientedCarrier] at h₁ h₂ ⊢
  obtain ⟨h11, h12, h13⟩ := h₁
  obtain ⟨h21, h22, h23⟩ := h₂
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    rcases h.mem_orientedCarrier_cases hq with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact h11 q h1
    · exact h21 (q.1 - (T₁.width, 0, 0), q.2) h1
  · intro q hq q' hq' hne hp
    have hfst : q.1.1 = q'.1.1 := congrArg (fun p : ℝ × ℝ => p.1) hp
    rcases h.mem_orientedCarrier_cases hq with ⟨h1, hl⟩ | ⟨h1, hl⟩ <;>
      rcases h.mem_orientedCarrier_cases hq' with ⟨h2, hl'⟩ | ⟨h2, hl'⟩
    · exact h12 q h1 q' h2 hne hp
    · linarith
    · linarith
    · refine h22 (q.1 - (T₁.width, 0, 0), q.2) h1 (q'.1 - (T₁.width, 0, 0), q'.2) h2
        (fun e => hne (sub_left_injective e)) ?_
      show proj (q.1 - (T₁.width, 0, 0)) = proj (q'.1 - (T₁.width, 0, 0))
      rw [proj_sub_width, proj_sub_width, hp]
  · intro q hq q' hq' q'' hq'' hp hp'
    have hfst : q.1.1 = q'.1.1 := congrArg (fun p : ℝ × ℝ => p.1) hp
    have hfst' : q'.1.1 = q''.1.1 := congrArg (fun p : ℝ × ℝ => p.1) hp'
    rcases h.mem_orientedCarrier_cases hq with ⟨h1, hl⟩ | ⟨h1, hl⟩ <;>
      rcases h.mem_orientedCarrier_cases hq' with ⟨h2, hl'⟩ | ⟨h2, hl'⟩ <;>
      rcases h.mem_orientedCarrier_cases hq'' with ⟨h3, hl''⟩ | ⟨h3, hl''⟩
    · exact h13 q h1 q' h2 q'' h3 hp hp'
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · have key := h23 (q.1 - (T₁.width, 0, 0), q.2) h1 (q'.1 - (T₁.width, 0, 0), q'.2) h2
        (q''.1 - (T₁.width, 0, 0), q''.2) h3
        (show proj (q.1 - (T₁.width, 0, 0)) = proj (q'.1 - (T₁.width, 0, 0)) by
          rw [proj_sub_width, proj_sub_width, hp])
        (show proj (q'.1 - (T₁.width, 0, 0)) = proj (q''.1 - (T₁.width, 0, 0)) by
          rw [proj_sub_width, proj_sub_width, hp'])
      rcases key with e | e | e
      · exact Or.inl (sub_left_injective e)
      · exact Or.inr (Or.inl (sub_left_injective e))
      · exact Or.inr (Or.inr (sub_left_injective e))

end Tensor

end TangleB
