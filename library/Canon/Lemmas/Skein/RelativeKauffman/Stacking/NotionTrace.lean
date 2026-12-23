/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RelativeKauffman.Stacking.StackMaps
import Canon.Lemmas.Skein.RelativeKauffman.Stacking.Ambient
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.ClosureIsotopy
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.NormalForm

/-!
# The trace of a stack on the middle plane

The two half-size copies of the cylinder touch along the axis, in the plane `y = 0`.  For framed
points that can be stacked, the upper copy of a relative link meets this plane in the copies of
its framed points on the lower line, the lower copy of a relative link meets it in the copies of
its framed points on the upper line, and by the mirror symmetry of the framed points these two
traces are the same set: the lower intervals of the first link are identified with the upper
intervals of the second.

## Main results

* `IsStackPts.stackUp_image_inter`, `IsStackPts.stackDown_image_inter`: the traces of the two
  copies of a relative link on the plane `y = 0`.
* `IsStackPts.stackUp_image_inter_eq`: the two traces agree.
-/

open scoped Manifold ContDiff Topology

open Set Function

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

variable {k : ℕ} {ξ : Fin k → ℝ → E3}

/-- The framed points lie on every relative link of the cylinder. -/
theorem framedPoint_mem_of_isRelLink (hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ) {L : Set E3}
    (hL : Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ L) (i : Fin k) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    ξ i t ∈ L := by
  obtain ⟨n, m, b, a, h, rfl⟩ := hL
  exact Or.inr (mem_arcSet_of_isRelLinkParam hξ h i ht)

/-- The upper copy of a point of the plane `y = -1` is the lower copy of its mirror image. -/
theorem stackUp_eq_stackDown_chordPoint {p : E3} (h1 : p 1 = -1) :
    stackUp p = stackDown (chordPoint 2 p) := by
  refine ext3 (by simp) ?_ (by simp)
  rw [stackUp_apply_one, stackDown_apply_one, chordPoint_apply_one, h1]
  norm_num

/-- The lower copy of a point of the plane `y = 1` is the upper copy of its mirror image. -/
theorem stackDown_eq_stackUp_chordPoint {p : E3} (h1 : p 1 = 1) :
    stackDown p = stackUp (chordPoint 2 p) := by
  refine ext3 (by simp) ?_ (by simp)
  rw [stackUp_apply_one, stackDown_apply_one, chordPoint_apply_one, h1]
  norm_num

/-- A point of the cylinder in the plane `y = -1` or `y = 1` lies on the boundary, in the plane
`x = 0`. -/
theorem mem_frontier_cyl_of_sq_eq_one {p : E3} (hp : p ∈ cyl) (h1 : p 1 ^ 2 = 1) :
    p 0 = 0 ∧ p ∈ frontier cyl := by
  have h0 : p 0 = 0 := by
    have h2 := hp.1
    have : p 0 ^ 2 ≤ 0 := by linarith
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
  exact ⟨h0, (mem_regionBoundary_cyl_iff_frontier p).1
    (NormalForm.mem_regionBoundary_cyl hp (by rw [h0, h1]; norm_num))⟩

/-- **The trace of the upper copy of a relative link on the middle plane**: the copies of the
points of the framed points on the lower line. -/
theorem IsStackPts.stackUp_image_inter (hξ : IsStackPts ξ) {L : Set E3}
    (hL : Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ L) :
    stackUp '' L ∩ {p | p 1 = 0} =
      {p | ∃ i, ∃ t ∈ Icc (-1 : ℝ) 1, ξ i t 1 = -1 ∧ p = stackUp (ξ i t)} := by
  ext q
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hq⟩
    have h1 : p 1 = -1 := by
      have : stackUp p 1 = 0 := hq
      rw [stackUp_apply_one] at this
      linarith
    obtain ⟨-, hf⟩ := mem_frontier_cyl_of_sq_eq_one (hL.subset_region hp) (by rw [h1]; norm_num)
    obtain ⟨i, t, ht, rfl⟩ := hL.exists_eq_of_mem_frontier hp hf
    exact ⟨i, t, ht, h1, rfl⟩
  · rintro ⟨i, t, ht, h1, rfl⟩
    refine ⟨⟨_, framedPoint_mem_of_isRelLink hξ.framed hL i ht, rfl⟩, ?_⟩
    show stackUp (ξ i t) 1 = 0
    rw [stackUp_apply_one, h1]
    norm_num

/-- **The trace of the lower copy of a relative link on the middle plane**: the copies of the
points of the framed points on the upper line. -/
theorem IsStackPts.stackDown_image_inter (hξ : IsStackPts ξ) {L : Set E3}
    (hL : Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ L) :
    stackDown '' L ∩ {p | p 1 = 0} =
      {p | ∃ i, ∃ t ∈ Icc (-1 : ℝ) 1, ξ i t 1 = 1 ∧ p = stackDown (ξ i t)} := by
  ext q
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hq⟩
    have h1 : p 1 = 1 := by
      have : stackDown p 1 = 0 := hq
      rw [stackDown_apply_one] at this
      linarith
    obtain ⟨-, hf⟩ := mem_frontier_cyl_of_sq_eq_one (hL.subset_region hp) (by rw [h1]; norm_num)
    obtain ⟨i, t, ht, rfl⟩ := hL.exists_eq_of_mem_frontier hp hf
    exact ⟨i, t, ht, h1, rfl⟩
  · rintro ⟨i, t, ht, h1, rfl⟩
    refine ⟨⟨_, framedPoint_mem_of_isRelLink hξ.framed hL i ht, rfl⟩, ?_⟩
    show stackDown (ξ i t) 1 = 0
    rw [stackDown_apply_one, h1]
    norm_num

/-- **The lower intervals of the first link are the upper intervals of the second.**  For framed
points that can be stacked, the upper copy of one relative link and the lower copy of another
have the same trace on the middle plane. -/
theorem IsStackPts.stackUp_image_inter_eq (hξ : IsStackPts ξ) {L₁ L₂ : Set E3}
    (h₁ : Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ L₁) (h₂ : Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ L₂) :
    stackUp '' L₁ ∩ {p | p 1 = 0} = stackDown '' L₂ ∩ {p | p 1 = 0} := by
  rw [hξ.stackUp_image_inter h₁, hξ.stackDown_image_inter h₂]
  ext q
  constructor
  · rintro ⟨i, t, ht, h1, rfl⟩
    obtain ⟨i', hi'⟩ := hξ.mirror i
    have ht' : -t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hm := hi' (-t) ht'
    rw [neg_neg] at hm
    refine ⟨i', -t, ht', ?_, ?_⟩
    · rw [hm, chordPoint_apply_one, h1]
      norm_num
    · rw [hm]
      exact stackUp_eq_stackDown_chordPoint h1
  · rintro ⟨i, t, ht, h1, rfl⟩
    obtain ⟨i', hi'⟩ := hξ.mirror i
    have ht' : -t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hm := hi' (-t) ht'
    rw [neg_neg] at hm
    refine ⟨i', -t, ht', ?_, ?_⟩
    · rw [hm, chordPoint_apply_one, h1]
      norm_num
    · rw [hm]
      exact stackDown_eq_stackUp_chordPoint h1

end RelKauffmanCylinder

end Skein
