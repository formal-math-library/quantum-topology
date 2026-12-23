/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallExchange.ThinGerm
import Canon.Lemmas.Skein.Wall.ThinIsotopy
import Canon.Lemmas.Skein.BigonLeftWord
import Canon.Lemmas.Skein.BigonWallOrder
import Canon.Lemmas.Skein.BigonWallArc.Basic
import Canon.Lemmas.Skein.BigonRules.Transversal

/-!
# Thinner germs of tangles of the strip

The bands of a germ of a tangle made thinner by a positive factor form a germ of a tangle
(`Skein.KRel.IsTangleGerm.thinBand`).  Here: for the germs of the strip `[0, 1] × ℝ`, the
thinner germ has the same cores, ends and words, and its transversals are the short
transversals of the germ run through more slowly.  So a description of a germ which holds for
small values of the transversal variable only becomes, for a thinner germ, a description of its
transversals.

## Main results

* `Skein.Bigon.isTransversal_thinBand_iff`: the transversals of a thinner germ.
* `Skein.Bigon.IsStraightEnded.thinBand`, `Skein.Bigon.SameEndGerms.thinBand`,
  `Skein.Bigon.isWallOrdered_thinBand_iff`, `Skein.Bigon.rightEnds_thinBand`,
  `Skein.Bigon.leftEnds_thinBand`, `Skein.Bigon.endPt_thinBand`: what does not change (for the
  words see `Skein.Bigon.leftWord_thinBand`).
-/

open scoped Manifold ContDiff
open Set Function Skein.KRel

namespace Skein.Bigon

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}

/-! ### Bands, cores and ends -/

/-- The bands of the thinner system. -/
theorem elim_thinBand (w : ℝ) (c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
    (a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (k : Fin n ⊕ Fin m) (s t : ℝ) :
    Sum.elim (thinBand w c) (thinBand w a) k (s, t) = Sum.elim c a k (s, w * t) := by
  rcases k with i | j
  · exact thinBand_apply w c i s t
  · exact thinBand_apply w a j s t

/-- The thinner bands have the same cores. -/
@[simp]
theorem thinBand_apply_zero {k : ℕ} (w : ℝ) (b : Fin k → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
    (i : Fin k) (s : ℝ) : thinBand w b i (s, 0) = b i (s, 0) := by
  rw [thinBand_apply, mul_zero]

/-- The thinner arcs have the same ends on the walls. -/
@[simp]
theorem endPt_thinBand (w : ℝ) (a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
    (e : Fin m × Bool) : endPt (thinBand w a) e = endPt a e := by
  simp [endPt]

/-- The thinner arcs have the same list of ends on the right edge. -/
@[simp]
theorem rightEnds_thinBand (w : ℝ) (a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    rightEnds (thinBand w a) = rightEnds a :=
  rightEnds_congr fun j _ => thinBand_apply_zero w a j _

/-- The thinner arcs have the same list of ends on the left edge. -/
@[simp]
theorem leftEnds_thinBand (w : ℝ) (a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    leftEnds (thinBand w a) = leftEnds a :=
  leftEnds_congr fun j _ => thinBand_apply_zero w a j _

/-- The ends of the thinner arcs on a wall are in order exactly when those of the arcs are. -/
theorem isWallOrdered_thinBand_iff {w e : ℝ} :
    IsWallOrdered (thinBand w a) e ↔ IsWallOrdered a e := by
  simp only [IsWallOrdered, thinBand_apply_zero]

/-! ### What is kept -/

/-- A thinner germ of a germ which is straight near the walls is straight near the walls. -/
theorem IsStraightEnded.thinBand (h : IsStraightEnded c a) (w : ℝ) :
    IsStraightEnded (Skein.thinBand w c) (Skein.thinBand w a) := by
  refine ⟨fun i s => ?_, fun j => ⟨fun t ht => ?_, fun t ht s => ?_, fun t ht s => ?_⟩⟩
  · rw [thinBand_apply_zero]
    exact h.1 i s
  · rw [thinBand_apply_zero]
    exact (h.2 j).1 t ht
  · simp only [thinBand_apply, mul_zero]
    exact (h.2 j).2.1 t ht (w * s)
  · simp only [thinBand_apply, mul_zero]
    exact (h.2 j).2.2 t ht (w * s)

/-- Arcs whose ends are identically ends of other arcs keep this property when both systems are
made thinner by the same factor. -/
theorem SameEndGerms.thinBand {m' : ℕ} {a' : Fin m' → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {ε : ℝ}
    (h : SameEndGerms a a' ε) (w : ℝ) :
    SameEndGerms (Skein.thinBand w a) (Skein.thinBand w a') ε := by
  intro j' e'
  obtain ⟨j, e, hje⟩ := h j' e'
  refine ⟨j, e, fun τ hτ s => ?_⟩
  rw [thinBand_apply, thinBand_apply]
  exact hje τ hτ (w * s)

/-! ### Transversals -/

/-- The transversals of the thinner system are the maps `t ↦ b (s, w t)`, for the bands `b` of
the system and the parameters `s` of their cores. -/
theorem isTransversal_thinBand_iff {w : ℝ} {f : ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} :
    IsTransversal (thinBand w c) (thinBand w a) f ↔
      ∃ k : Fin n ⊕ Fin m, ∃ s ∈ coreDom (n := n) (m := m) k,
        ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2), Sum.elim c a k (s, w * t) = f t := by
  simp only [IsTransversal, elim_thinBand]

end Skein.Bigon
