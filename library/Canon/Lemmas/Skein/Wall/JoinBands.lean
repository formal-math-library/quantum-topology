/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.ArcMatching
import Canon.Lemmas.Skein.Wall.JoinArcs
import Canon.Lemmas.Skein.Wall.JoinClosed

/-!
# Two parametrisations of one boundary tangle are joined by a family of germs

If two parametrisations of boundary tangles sweep out the same set, the germ of the first is
joined by a family of germs of tangles to a germ which is the second with other parameters, to
first order along the cores (`Skein.KRel.exists_isTangleGermFamily_isReparam`).

The two parametrisations have the same closed bands and the same rectangles
(`Skein.IsTangleParam.exists_arcEquiv`).  The closed bands are joined inside the bands
(`Skein.Fibred.exists_isGermFamily_sameFraming_mem`), and the rectangles inside the rectangles
(`Skein.KRel.exists_isTangleGermFamily_isReparam_of_isGermFamily`).
-/

open Set
open scoped Manifold ContDiff

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
  {c' : Fin n' → ℝ × ℝ → S × ℝ} {a' : Fin m' → ℝ × ℝ → S × ℝ}

/-- **Two parametrisations of one boundary tangle are joined by a family of germs.**  If the
parametrisations `(c, a)` and `(c', a')` of boundary tangles sweep out the same set, there is a
family of germs of tangles from the germ of `(c, a)`, with clamped rectangles, to a germ which
is `(c', a')` with other parameters, to first order along the cores. -/
theorem exists_isTangleGermFamily_isReparam [T2Space S] [IsManifold I ∞ S]
    (h : IsTangleParam I X c a) (h' : IsTangleParam I X c' a')
    (hset : bandSystemSet c a = bandSystemSet c' a') :
    ∃ (C : ℝ → Fin n → ℝ × ℝ → S × ℝ) (A : ℝ → Fin m → ℝ × ℝ → S × ℝ),
      IsTangleGermFamily I X C A ∧ C 0 = c ∧ A 0 = clampArc a ∧
        IsReparam I (C 1) (A 1) c' a' := by
  obtain ⟨hbs, τ, hτ⟩ := h.exists_arcEquiv h' hset
  obtain ⟨G, hG, hG0, hG1, hGmem⟩ :=
    Fibred.exists_isGermFamily_sameFraming_mem h.1.1 h'.1.1 hbs
  obtain ⟨A, hA, hA0, hA1⟩ :=
    exists_isTangleGermFamily_isReparam_of_isGermFamily h h' hbs τ hτ hG hG1 hGmem
  exact ⟨G, A, hA, hG0, hA0, hA1⟩

end Skein.KRel
