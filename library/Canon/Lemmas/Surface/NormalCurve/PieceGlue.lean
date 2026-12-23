/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.NormalCurve
import Canon.Lemmas.Surface.IdealTriangulation

/-!
# Gluing the pieces of two cut curves at a cut time

Two closed curves with cut structures (`Surface.IdealTriangulation.IsCutStructure`) with the
same faces and the same sides are joined, piece by piece, by the straight segments of the
triangles.  This file shows that these segments match at the cut times: the end of a piece and
the start of the next are glued points of two sides, for both curves through the same pair of
sides, and the gluing of two sides is affine.

## Main statements

* `Surface.IdealTriangulation.IsCutStructure.sideGlued_succ`: at a cut time, the end of a piece
  and the start of the next one are glued through the sides of the cut structure.
* `Surface.IdealTriangulation.IsCutStructure.faceMap_combo_succ`: the combinations, with the
  same weights, of the ends of the pieces `j` of two such curves and of the starts of their
  pieces `j + 1` have the same image in the surface.
-/

namespace Surface

namespace IdealTriangulation

namespace IsCutStructure

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {lam : IdealTriangulation S F E}
  {γ γ' : ℝ → S} {m : ℕ} {t t' : ℤ → ℝ} {f : ℤ → F} {a b : ℤ → Fin 3}
  {y y' : ℤ → ℝ → Fin 3 → ℝ}

/-- At the cut time `t (j + 1)`, the end of the piece `j` and the start of the piece `j + 1`
correspond under the affine bijection of the side `b j` of the face `f j` with the side
`a (j + 1)` of the face `f (j + 1)` which exchanges their ends. -/
theorem sideGlued_succ (h : lam.IsCutStructure γ m t f a b y) (j : ℤ) :
    y (j + 1) (t (j + 1)) (a (j + 1)) = y j (t (j + 1)) (b j + 1) ∧
      y (j + 1) (t (j + 1)) (a (j + 1) + 1) = y j (t (j + 1)) (b j) := by
  have hlt : t j < t (j + 1) := h.strictMono (by omega)
  have hlt' : t (j + 1) < t (j + 1 + 1) := h.strictMono (by omega)
  obtain ⟨h1, e1⟩ := h.lift j (t (j + 1)) ⟨hlt.le, le_rfl⟩
  obtain ⟨h2, e2⟩ := h.lift (j + 1) (t (j + 1)) ⟨le_rfl, hlt'.le⟩
  rcases lam.faceMap_eq_faceMap_iff.1 (e1.trans e2.symm) with ⟨hf, hy⟩ | ⟨k, l, -, -, hk, hl, e, e'⟩
  · have hy' : y j (t (j + 1)) = y (j + 1) (t (j + 1)) := congrArg Subtype.val hy
    have hstart := h.start (j + 1)
    rw [← hy'] at hstart
    exact absurd (Prod.ext hf (side_unique h1 (h.stop j) hstart)) (h.side_ne j)
  · obtain rfl : k = b j := side_unique h1 hk (h.stop j)
    obtain rfl : l = a (j + 1) := side_unique h2 hl (h.start (j + 1))
    exact ⟨e, e'⟩

/-- The combinations, with the same weights, of the ends of the pieces `j` of two closed curves
with cut structures with the same faces and sides, and of the starts of their pieces `j + 1`,
have the same image in the surface. -/
theorem faceMap_combo_succ (h : lam.IsCutStructure γ m t f a b y)
    (h' : lam.IsCutStructure γ' m t' f a b y') (j : ℤ) {c : ℝ}
    (hx : (1 - c) • y j (t (j + 1)) + c • y' j (t' (j + 1)) ∈ idealTriangle)
    (hx1 : (1 - c) • y (j + 1) (t (j + 1)) + c • y' (j + 1) (t' (j + 1)) ∈ idealTriangle) :
    lam.faceMap (f j) ⟨_, hx⟩ = lam.faceMap (f (j + 1)) ⟨_, hx1⟩ := by
  obtain ⟨e, e1⟩ := h.sideGlued_succ j
  obtain ⟨e', e1'⟩ := h'.sideGlued_succ j
  refine lam.faceMap_eq_faceMap_iff.2 (Or.inr ⟨b j, a (j + 1), h.side_ne j, h.side_eq j, ?_, ?_,
    ?_, ?_⟩)
  · simp [h.stop j, h'.stop j]
  · simp [h.start (j + 1), h'.start (j + 1)]
  · simp [e, e']
  · simp [e1, e1']

end IsCutStructure

end IdealTriangulation

end Surface
