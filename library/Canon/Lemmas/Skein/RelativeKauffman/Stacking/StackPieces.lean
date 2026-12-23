/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RelativeKauffman.Stacking.StackBands
import Canon.Lemmas.Skein.RelativeKauffman.Stacking.StackJoined

/-!
# The pieces of a stack of two families of relative links

The pieces `stackPiece a₁ a₂ u` of the stack of two families of relative links of the cylinder
are the rectangles of the first family in the upper half-size copy of the cylinder and those of
the second in the lower copy.  This file collects what is known about them before their ends on
the axis are glued: where they lie, what they sweep out, that they avoid the copies of the closed
bands, and which of their points lie on the boundary of the cylinder.

## Main results

* `stackPiece_mem_cyl`, `iUnion_stackPiece`: the pieces lie in the cylinder and sweep out the
  stack of the sets swept out by the rectangles.
* `stackUp_band_ne_stackPiece`, `stackDown_band_ne_stackPiece`: the copies of the closed bands
  are disjoint from the pieces.
* `exists_stackPiece_inl_end`, `exists_stackPiece_inr_end`: an end of a piece of the upper copy
  on the upper line, or of the lower copy on the lower line, is a framed point, and a straight
  piece runs along the chords over it at half the speed.
* `exists_stackPiece_end_eq`: every framed point is the centre of such an end.
* `stackPiece_inl_mem_frontier`, `stackPiece_inr_mem_frontier`: a piece meets the boundary of the
  cylinder only in such ends.
-/

open scoped Manifold ContDiff Topology

open Set Function

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

variable {k n₁ m₁ n₂ m₂ : ℕ} {ξ : Fin k → ℝ → E3}

/-! ## Ends of rectangles -/

/-- Every end of a rectangle of a family of relative links, read inwards, is a framed point run
through backwards, the same at all times. -/
theorem exists_endChart_eq_of_isRelFamily {n m : ℕ} (hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ)
    {b : ℝ → Fin n → ℝ × ℝ → E3} {a : ℝ → Fin m → ℝ × ℝ → E3} (h : IsRelFamily ξ b a)
    (δ : Fin m × Bool) :
    ∃ i, ∀ v ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
      EndGluing.endChart (a v) δ (0, t) = ξ i (-t) := by
  obtain ⟨i, hi⟩ := exists_endChart_eq (h.2.2 0 ⟨le_rfl, zero_le_one⟩) δ
  exact ⟨i, fun v hv t ht => by rw [endChart_eq_of_isRelFamily hξ h hv δ ht, hi t ht]⟩

/-- A framed point of a system that can be stacked with a point on the upper line lies on the
upper line. -/
theorem IsStackPts.apply_one_eq_one (hξ : IsStackPts ξ) (i : Fin k) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc (-1 : ℝ) 1) (h : ξ i t₀ 1 = 1) : ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 1 = 1 := by
  rcases hξ.apply_one i with h' | h'
  · exact h'
  · have h1 := h' t₀ ht₀
    rw [h] at h1
    norm_num at h1

/-- A framed point of a system that can be stacked with a point on the lower line lies on the
lower line. -/
theorem IsStackPts.apply_one_eq_neg_one (hξ : IsStackPts ξ) (i : Fin k) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc (-1 : ℝ) 1) (h : ξ i t₀ 1 = -1) : ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 1 = -1 := by
  rcases hξ.apply_one i with h' | h'
  · have h1 := h' t₀ ht₀
    rw [h] at h1
    norm_num at h1
  · exact h'

/-! ## The pieces -/

section Pieces

variable {d : ℝ} {b₁ : ℝ → Fin n₁ → ℝ × ℝ → E3} {a₁ : ℝ → Fin m₁ → ℝ × ℝ → E3}
  {b₂ : ℝ → Fin n₂ → ℝ × ℝ → E3} {a₂ : ℝ → Fin m₂ → ℝ × ℝ → E3}

/-- The pieces lie in the cylinder. -/
theorem stackPiece_mem_cyl (h₁ : IsRelFamily ξ b₁ a₁) (h₂ : IsRelFamily ξ b₂ a₂) (u : ℝ)
    (p : Fin m₁ ⊕ Fin m₂) {q : ℝ × ℝ} (hq : q ∈ EndGluing.rect) :
    stackPiece a₁ a₂ u p q ∈ cyl := by
  rcases p with j | j
  · obtain ⟨-, -, -, -, -, -, h7, -⟩ := h₁.2.2 _ (smoothTransition_mem_Icc u)
    exact stackUp_mem_cyl (h7 j q hq).1
  · obtain ⟨-, -, -, -, -, -, h7, -⟩ := h₂.2.2 _ (smoothTransition_mem_Icc u)
    exact stackDown_mem_cyl (h7 j q hq).1

/-- The pieces sweep out the stack of the sets swept out by the rectangles. -/
theorem iUnion_stackPiece (a₁ : ℝ → Fin m₁ → ℝ × ℝ → E3) (a₂ : ℝ → Fin m₂ → ℝ × ℝ → E3)
    (u : ℝ) :
    ⋃ p, stackPiece a₁ a₂ u p '' EndGluing.rect =
      stackSet (arcSet (a₁ (Real.smoothTransition u))) (arcSet (a₂ (Real.smoothTransition u))) := by
  ext x
  simp only [mem_iUnion, mem_image, stackSet, mem_union, arcSet, mem_ofPred_eq]
  constructor
  · rintro ⟨j | j, ⟨s, t⟩, hq, rfl⟩
    · exact Or.inl ⟨_, ⟨j, s, t, hq.1.1, hq.1.2, abs_le.2 hq.2, rfl⟩, rfl⟩
    · exact Or.inr ⟨_, ⟨j, s, t, hq.1.1, hq.1.2, abs_le.2 hq.2, rfl⟩, rfl⟩
  · rintro (⟨_, ⟨j, s, t, hs0, hs1, ht, rfl⟩, rfl⟩ | ⟨_, ⟨j, s, t, hs0, hs1, ht, rfl⟩, rfl⟩)
    · exact ⟨Sum.inl j, (s, t), ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩, rfl⟩
    · exact ⟨Sum.inr j, (s, t), ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩, rfl⟩

/-- The copies of the closed bands of the first family are disjoint from the pieces. -/
theorem stackUp_band_ne_stackPiece (h₁ : IsRelFamily ξ b₁ a₁) (h₂ : IsRelFamily ξ b₂ a₂) (u : ℝ)
    (i : Fin n₁) (s : ℝ) {t : ℝ} (ht : |t| ≤ 1) (p : Fin m₁ ⊕ Fin m₂) {q : ℝ × ℝ}
    (hq : q ∈ EndGluing.rect) :
    stackUp (b₁ (Real.smoothTransition u) i (s, t)) ≠ stackPiece a₁ a₂ u p q := by
  obtain ⟨-, h2, -, -, -, h6, -⟩ := h₁.2.2 _ (smoothTransition_mem_Icc u)
  rcases p with j | j
  · exact fun h => h6 i j s t ht q hq (stackUp_injective h)
  · obtain ⟨-, -, -, -, -, -, h7, -⟩ := h₂.2.2 _ (smoothTransition_mem_Icc u)
    intro h
    obtain ⟨e0, e1, -⟩ :=
      eq_of_stackUp_eq_stackDown (interior_subset (h2 i s t ht)) (h7 j q hq).1 h
    have h3 := sq_add_sq_lt_one_of_mem_interior_cyl (h2 i s t ht)
    rw [e0, e1] at h3
    norm_num at h3

/-- The copies of the closed bands of the second family are disjoint from the pieces. -/
theorem stackDown_band_ne_stackPiece (h₁ : IsRelFamily ξ b₁ a₁) (h₂ : IsRelFamily ξ b₂ a₂)
    (u : ℝ) (i : Fin n₂) (s : ℝ) {t : ℝ} (ht : |t| ≤ 1) (p : Fin m₁ ⊕ Fin m₂) {q : ℝ × ℝ}
    (hq : q ∈ EndGluing.rect) :
    stackDown (b₂ (Real.smoothTransition u) i (s, t)) ≠ stackPiece a₁ a₂ u p q := by
  obtain ⟨-, h2, -, -, -, h6, -⟩ := h₂.2.2 _ (smoothTransition_mem_Icc u)
  rcases p with j | j
  · obtain ⟨-, -, -, -, -, -, h7, -⟩ := h₁.2.2 _ (smoothTransition_mem_Icc u)
    intro h
    obtain ⟨-, -, e0, e1, -⟩ :=
      eq_of_stackUp_eq_stackDown (h7 j q hq).1 (interior_subset (h2 i s t ht)) h.symm
    have h3 := sq_add_sq_lt_one_of_mem_interior_cyl (h2 i s t ht)
    rw [e0, e1] at h3
    norm_num at h3
  · exact fun h => h6 i j s t ht q hq (stackDown_injective h)

/-- An end of a piece of the upper copy on the upper line is a framed point, and the piece runs
along the chords over it, at half the speed, to the depth `d`. -/
theorem exists_stackPiece_inl_end (hξ : IsStackPts ξ) (h₁ : IsRelFamily ξ b₁ a₁)
    (hs₁ : ∀ u ∈ Icc (0 : ℝ) 1, IsStraight d (a₁ u)) (a₂ : ℝ → Fin m₂ → ℝ × ℝ → E3) (j : Fin m₁)
    (e : Bool) (hfree : EndGluing.endChart (a₁ 0) (j, e) (0, 0) 1 = 1) :
    ∃ i, ∀ u, ∀ x ∈ Icc (0 : ℝ) d, ∀ t ∈ Icc (-1 : ℝ) 1,
      EndGluing.endChart (stackPiece a₁ a₂ u) (Sum.inl j, e) (x, t) =
        chordPoint (x / 2) (ξ i (-t)) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨i, hi⟩ := exists_endChart_eq_of_isRelFamily hξ.framed h₁ (j, e)
  rw [hi 0 ⟨le_rfl, zero_le_one⟩ 0 h0, neg_zero] at hfree
  refine ⟨i, fun u x hx t ht => ?_⟩
  have ht' : -t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [endChart_stackPiece_inl,
    endChart_eq_chordPoint (hs₁ _ (smoothTransition_mem_Icc u)) (j, e) hx ht,
    hi _ (smoothTransition_mem_Icc u) t ht]
  exact stackUp_chordPoint (hξ.line i _ ht') (hξ.apply_one_eq_one i h0 hfree _ ht') x

/-- An end of a piece of the lower copy on the lower line is a framed point, and the piece runs
along the chords over it, at half the speed, to the depth `d`. -/
theorem exists_stackPiece_inr_end (hξ : IsStackPts ξ) (h₂ : IsRelFamily ξ b₂ a₂)
    (hs₂ : ∀ u ∈ Icc (0 : ℝ) 1, IsStraight d (a₂ u)) (a₁ : ℝ → Fin m₁ → ℝ × ℝ → E3) (j : Fin m₂)
    (e : Bool) (hfree : EndGluing.endChart (a₂ 0) (j, e) (0, 0) 1 = -1) :
    ∃ i, ∀ u, ∀ x ∈ Icc (0 : ℝ) d, ∀ t ∈ Icc (-1 : ℝ) 1,
      EndGluing.endChart (stackPiece a₁ a₂ u) (Sum.inr j, e) (x, t) =
        chordPoint (x / 2) (ξ i (-t)) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨i, hi⟩ := exists_endChart_eq_of_isRelFamily hξ.framed h₂ (j, e)
  rw [hi 0 ⟨le_rfl, zero_le_one⟩ 0 h0, neg_zero] at hfree
  refine ⟨i, fun u x hx t ht => ?_⟩
  have ht' : -t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [endChart_stackPiece_inr,
    endChart_eq_chordPoint (hs₂ _ (smoothTransition_mem_Icc u)) (j, e) hx ht,
    hi _ (smoothTransition_mem_Icc u) t ht]
  exact stackDown_chordPoint (hξ.line i _ ht') (hξ.apply_one_eq_neg_one i h0 hfree _ ht') x

/-- Every framed point is the centre of an end on the upper line of a piece of the upper copy, or
of an end on the lower line of a piece of the lower copy. -/
theorem exists_stackPiece_end_eq (hξ : IsStackPts ξ) (h₁ : IsRelFamily ξ b₁ a₁)
    (h₂ : IsRelFamily ξ b₂ a₂) (i : Fin k) :
    (∃ j e, EndGluing.endChart (a₁ 0) (j, e) (0, 0) 1 = 1 ∧
      ∀ u, EndGluing.endChart (stackPiece a₁ a₂ u) (Sum.inl j, e) (0, 0) = ξ i 0) ∨
    ∃ j e, EndGluing.endChart (a₂ 0) (j, e) (0, 0) 1 = -1 ∧
      ∀ u, EndGluing.endChart (stackPiece a₁ a₂ u) (Sum.inr j, e) (0, 0) = ξ i 0 := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  rcases hξ.apply_one i with hup | hdown
  · obtain ⟨⟨j, e⟩, he⟩ := exists_endChart_eq_centre (h₁.2.2 0 h01) i
    refine Or.inl ⟨j, e, by rw [he]; exact hup 0 h0, fun u => ?_⟩
    rw [endChart_stackPiece_inl,
      endChart_eq_of_isRelFamily hξ.framed h₁ (smoothTransition_mem_Icc u) (j, e) h0, he]
    exact stackUp_eq_self (hξ.line i 0 h0) (hup 0 h0)
  · obtain ⟨⟨j, e⟩, he⟩ := exists_endChart_eq_centre (h₂.2.2 0 h01) i
    refine Or.inr ⟨j, e, by rw [he]; exact hdown 0 h0, fun u => ?_⟩
    rw [endChart_stackPiece_inr,
      endChart_eq_of_isRelFamily hξ.framed h₂ (smoothTransition_mem_Icc u) (j, e) h0, he]
    exact stackDown_eq_self (hξ.line i 0 h0) (hdown 0 h0)

/-- A point of a piece of the upper copy on the boundary of the cylinder is a point of an end of
the piece on the upper line. -/
theorem stackPiece_inl_mem_frontier (hξ : IsStackPts ξ) (h₁ : IsRelFamily ξ b₁ a₁)
    (a₂ : ℝ → Fin m₂ → ℝ × ℝ → E3) (u : ℝ) (j : Fin m₁) {q : ℝ × ℝ} (hq : q ∈ EndGluing.rect)
    (hfr : stackPiece a₁ a₂ u (Sum.inl j) q ∈ frontier cyl) :
    ∃ e, ∃ τ ∈ Icc (-1 : ℝ) 1, EndGluing.endChart (a₁ 0) (j, e) (0, 0) 1 = 1 ∧
      stackPiece a₁ a₂ u (Sum.inl j) q =
        EndGluing.endChart (stackPiece a₁ a₂ u) (Sum.inl j, e) (0, τ) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hv := smoothTransition_mem_Icc u
  have hpar := h₁.2.2 _ hv
  -- the point of the rectangle lies on the boundary, hence on an end of the rectangle
  have hfr' : a₁ (Real.smoothTransition u) j q ∈ frontier cyl := by
    rw [← mem_regionBoundary_cyl_iff_frontier]
    by_contra hcon
    exact hfr.2 (stackUp_mem_interior_cyl_of_mem_interior
      (mem_interior_of_notMem_regionBoundary (hpar.2.2.2.2.2.2.1 j q hq).1 hcon))
  obtain ⟨e, -, τ, hτ, hr⟩ := exists_endChart_eq_of_mem_frontier hpar j hq hfr'
  have hτ' : -τ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  obtain ⟨i, hi⟩ := exists_endChart_eq_of_isRelFamily hξ.framed h₁ (j, e)
  have hr' : stackPiece a₁ a₂ u (Sum.inl j) q =
      EndGluing.endChart (stackPiece a₁ a₂ u) (Sum.inl j, e) (0, τ) := by
    rw [endChart_stackPiece_inl, ← hr]
    rfl
  refine ⟨e, τ, hτ, ?_, hr'⟩
  -- the framed point at this end lies on the upper line
  rw [hr', endChart_stackPiece_inl, hi _ hv τ hτ] at hfr
  rw [hi 0 ⟨le_rfl, zero_le_one⟩ 0 h0, neg_zero]
  refine hξ.apply_one_eq_one i hτ' ?_ 0 h0
  by_contra hcon
  exact hfr.2 (stackUp_mem_interior_cyl (hξ.mem_cyl i hτ') (hξ.lid i _ hτ').1 (hξ.lid i _ hτ').2
    (Or.inr hcon))

/-- A point of a piece of the lower copy on the boundary of the cylinder is a point of an end of
the piece on the lower line. -/
theorem stackPiece_inr_mem_frontier (hξ : IsStackPts ξ) (h₂ : IsRelFamily ξ b₂ a₂)
    (a₁ : ℝ → Fin m₁ → ℝ × ℝ → E3) (u : ℝ) (j : Fin m₂) {q : ℝ × ℝ} (hq : q ∈ EndGluing.rect)
    (hfr : stackPiece a₁ a₂ u (Sum.inr j) q ∈ frontier cyl) :
    ∃ e, ∃ τ ∈ Icc (-1 : ℝ) 1, EndGluing.endChart (a₂ 0) (j, e) (0, 0) 1 = -1 ∧
      stackPiece a₁ a₂ u (Sum.inr j) q =
        EndGluing.endChart (stackPiece a₁ a₂ u) (Sum.inr j, e) (0, τ) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hv := smoothTransition_mem_Icc u
  have hpar := h₂.2.2 _ hv
  -- the point of the rectangle lies on the boundary, hence on an end of the rectangle
  have hfr' : a₂ (Real.smoothTransition u) j q ∈ frontier cyl := by
    rw [← mem_regionBoundary_cyl_iff_frontier]
    by_contra hcon
    exact hfr.2 (stackDown_mem_interior_cyl_of_mem_interior
      (mem_interior_of_notMem_regionBoundary (hpar.2.2.2.2.2.2.1 j q hq).1 hcon))
  obtain ⟨e, -, τ, hτ, hr⟩ := exists_endChart_eq_of_mem_frontier hpar j hq hfr'
  have hτ' : -τ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  obtain ⟨i, hi⟩ := exists_endChart_eq_of_isRelFamily hξ.framed h₂ (j, e)
  have hr' : stackPiece a₁ a₂ u (Sum.inr j) q =
      EndGluing.endChart (stackPiece a₁ a₂ u) (Sum.inr j, e) (0, τ) := by
    rw [endChart_stackPiece_inr, ← hr]
    rfl
  refine ⟨e, τ, hτ, ?_, hr'⟩
  -- the framed point at this end lies on the lower line
  rw [hr', endChart_stackPiece_inr, hi _ hv τ hτ] at hfr
  rw [hi 0 ⟨le_rfl, zero_le_one⟩ 0 h0, neg_zero]
  refine hξ.apply_one_eq_neg_one i hτ' ?_ 0 h0
  by_contra hcon
  exact hfr.2 (stackDown_mem_interior_cyl (hξ.mem_cyl i hτ') (hξ.lid i _ hτ').1
    (hξ.lid i _ hτ').2 (Or.inr hcon))

end Pieces

end RelKauffmanCylinder

end Skein
