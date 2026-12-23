/-
Thin bands of a family of germs of tangles are boundary tangles, with a uniform width.
-/
import Canon.Lemmas.Skein.Wall.ThinArc
import Canon.Lemmas.Skein.Wall.ThinEnds

/-!
# Thin bands of a family of germs of tangles

A smooth family of germs of tangles with ends has tubular neighbourhoods of a uniform width: for
one `ε > 0`, at every time of `[0, 1]` the thin bands of every width `0 < w ≤ ε` parametrise a
boundary tangle.  This is the version with ends of
`Skein.exists_pos_forall_isBandFamily_thinBand`.

## Main results

* `Skein.KRel.IsTangleGermFamily.exists_pos_forall_isTangleParam_thinBand`: the uniform width.
-/

open scoped Manifold ContDiff
open Set

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {n m : ℕ}

/-- **Thin bands of a family of germs of tangles, with a uniform width.**  For a smooth family
`(C u, A u)` of germs of tangles with ends, `u ∈ [0, 1]`, there is `ε > 0` such that for every
`u ∈ [0, 1]` and every `0 < w ≤ ε` the thin bands `(t, s) ↦ C u i (t, w * s)` and
`(t, s) ↦ A u j (t, w * s)` parametrise a boundary tangle. -/
theorem IsTangleGermFamily.exists_pos_forall_isTangleParam_thinBand [T2Space S]
    [IsManifold I ∞ S] {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (h : IsTangleGermFamily I X C A) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ w : ℝ, 0 < w → w ≤ ε →
      IsTangleParam I X (thinBand w (C u)) (thinBand w (A u)) := by
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_pos_forall_isBandFamily_thinBand h.1
    (fun u hu => (h.2.2 u hu).closed)
  obtain ⟨ε₂, hε₂, h₂⟩ := h.exists_pos_forall_injective_mfderivWithin
  obtain ⟨ε₃, hε₃, h₃⟩ := h.exists_pos_forall_arc_eq
  obtain ⟨ε₄, hε₄, h₄⟩ := h.exists_pos_forall_closed_ne_arc
  obtain ⟨ε₅, hε₅, h₅⟩ := h.exists_pos_forall_strictMonoOn_height
  obtain ⟨ε₆, hε₆, h₆⟩ := h.exists_pos_forall_end_height
  obtain ⟨ε, hε, hεi⟩ := NormalBand.exists_pos_forall_le ![ε₁, ε₂, ε₃, ε₄, ε₅, ε₆] (by
    intro i
    fin_cases i <;> simpa)
  have e1 : ε ≤ ε₁ := hεi 0
  have e2 : ε ≤ ε₂ := hεi 1
  have e3 : ε ≤ ε₃ := hεi 2
  have e4 : ε ≤ ε₄ := hεi 3
  have e5 : ε ≤ ε₅ := hεi 4
  have e6 : ε ≤ ε₆ := hεi 5
  refine ⟨ε, hε, fun u hu w hw hwε => ?_⟩
  refine (h.2.2 u hu).isTangleParam_thinBand hw hwε (h₁ u hu w hw (hwε.trans e1))
    (fun j t ht x hx => h₂ u hu j t ht x (hx.trans e2))
    (fun j j' t ht t' ht' x x' hx hx' => h₃ u hu j j' t ht t' ht' x x' (hx.trans e3)
      (hx'.trans e3))
    (fun i s x j t ht x' hx hx' => h₄ u hu i s x j t ht x' (hx.trans e4) (hx'.trans e4))
    (fun j t ht => (h₅ u hu j t ht).mono (Icc_subset_Icc (neg_le_neg e5) e5))
    (fun j j' t ht t' ht' s s' hs hs' => h₆ u hu j j' t ht t' ht' s s' (hs.trans e6)
      (hs'.trans e6))

end Skein.KRel
