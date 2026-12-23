/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.CapSurgery

/-!
# The pieces of the surgery at the cap and the parts `x₀ ≤ β` of the half-ball

In the picture `(ψ, f)` of an exchange of states the surgery at the cap cuts the two standard
strands of a parametrisation `(c, a)` where they pass `x₀ = 19/8` and joins the cut ends by the
cap (`Skein.KRel.capPieceMap`).  This file locates the pieces with respect to the parts
`x₀ ≤ β` of the half-ball of the picture: a point of the cap piece lies in such a part exactly
when its parameter `q` has `3/2 + q² ≤ β`, and for `β < 19/8` the pieces of the bands of
`(c, a)` do not meet it.

## Main statements

* `Skein.KRel.capPiece_mem_image_halfBall_le_iff`: the points of the cap piece in the part
  `x₀ ≤ β` of the half-ball.
* `Skein.KRel.IsStrandParam.capPieceMap_some_notMem`: the pieces of the bands of `(c, a)` do
  not meet the part `x₀ ≤ β` of the half-ball, for `β < 19/8`.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ} {q : ℝ → ℝ}

omit [TopologicalSpace S] in
/-- A point of the cap piece, where the cap lies in the half-ball, is a point of the part
`x₀ ≤ β` of the half-ball exactly when it lies over `x₀ = 3/2 + q² ≤ β`. -/
theorem capPiece_mem_image_halfBall_le_iff (hψ : InjOn ψ standardHalfDisc)
    (hf' : ∀ h, 0 < deriv f h) {w t : ℝ} (hw : q w ^ 2 ≤ 3 / 2) (ht : t ∈ Icc (-1 : ℝ) 1)
    (β : ℝ) :
    capPiece ψ f q (w, t) ∈ Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ β}) ↔
      3 / 2 + q w ^ 2 ≤ β := by
  have hbox : capCurve (q w, t) ∈ halfBox := capCurve_mem_halfBox_of_sq_le hw ht
  rw [image_halfBall_le_eq, capPiece_eq_halfChart]
  constructor
  · rintro ⟨z, ⟨hz, hzβ⟩, he⟩
    have h1 := injOn_halfChart hψ hf' hz hbox he
    have h2 : z.1.1 = 3 / 2 + q w ^ 2 := by rw [h1]; rfl
    have hzβ' : z.1.1 ≤ β := hzβ
    rwa [h2] at hzβ'
  · intro hβ
    exact ⟨capCurve (q w, t), ⟨hbox, hβ⟩, rfl⟩

variable [IsManifold I ∞ S] {o : Manifold.Orientation I S} {n m : ℕ}
  {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} {ju jl : Fin m} {eu el : Bool}
  {μu μl : ℝ}

/-- **The pieces of the bands do not meet the part `x₀ ≤ β` of the half-ball**, for
`β < 19/8`: a point of a band of a parametrisation with standard strands in this part is a
point of a strand at a distance from its end which the surgery at the cap cuts off. -/
theorem IsStrandParam.capPieceMap_some_notMem (h : IsStrandParam o ψ f c a ju jl eu el μu μl)
    {β : ℝ} (hβ : β < 19 / 8) (k : Fin n ⊕ Fin m) {y : ℝ}
    (hy : y ∈ Icc 0 (capPieceLen ju jl eu el μu μl (some k))) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    capPieceMap ju jl eu el μu μl ψ f q c a (some k) (y, t) ∉
      Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ β}) := by
  intro hmem
  rw [image_halfBall_le_eq] at hmem
  obtain ⟨z, ⟨hz, hzβ⟩, he⟩ := hmem
  have hzβ' : z.1.1 < 19 / 8 := lt_of_le_of_lt hzβ hβ
  have hz52 : z.1.1 ≤ 5 / 2 := hzβ'.le.trans (by norm_num)
  have hz0 : 0 ≤ z.1.1 := hz.1
  have hμu := h.speed_upper_pos
  have hμl := h.speed_lower_pos
  rw [capPieceMap_some] at he
  rcases k with i | j
  · exact h.closed_ne_halfChart i _ (abs_le.2 ht) hz hz52 he.symm
  · obtain ⟨hy0, hy1⟩ := hy
    change y ≤ 1 - capTrim ju jl eu el μu μl j false - capTrim ju jl eu el μu μl j true at hy1
    have hp : (capPieceStart (n := n) ju jl eu el μu μl (Sum.inr j) + y, t) ∈ bandRect :=
      ⟨h.capPieceStart_add_mem (Sum.inr j) ⟨hy0, hy1⟩, ht⟩
    have hstart : capPieceStart (n := n) ju jl eu el μu μl (Sum.inr j) =
        capTrim ju jl eu el μu μl j false := rfl
    -- the distance from the end of the strand is less than the length cut off there
    have key : ∀ (e : Bool) (τ : ℝ), τ < capTrim ju jl eu el μu μl j e →
        capTrim ju jl eu el μu μl j false + y ≠ fromEnd e τ := by
      intro e τ hτ he'
      cases e
      · rw [fromEnd_false] at he'
        linarith
      · rw [fromEnd_true] at he'
        linarith
    rcases h.eq_of_eq_halfChart hp hz hz52 he.symm with ⟨rfl, h1, -⟩ | ⟨rfl, h1, -⟩
    · refine key eu (z.1.1 / μu) ?_ (hstart ▸ h1)
      rw [capTrim_upper]
      exact div_lt_div_of_pos_right hzβ' hμu
    · refine key el (z.1.1 / μl) ?_ (hstart ▸ h1)
      rw [capTrim_lower h.ne_and_lt.1]
      exact div_lt_div_of_pos_right hzβ' hμl

end Skein.KRel
