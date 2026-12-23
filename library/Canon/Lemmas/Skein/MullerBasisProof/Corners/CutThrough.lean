/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.NormalCurve.ReverseSystem
import Canon.Lemmas.Surface.NormalCurve.PartnerCurve
import Canon.Lemmas.Surface.NormalCurvePieces

/-!
# The cut structure of a curve of a normal system from one of its points on an edge

A curve of a normal system, run in either direction, has a cut structure whose first piece starts
at any given point of it on an edge, with the pieces paired as the numbers of points force it and
each piece ending on another side than that on which it starts.

## Main statements

* `Surface.IdealTriangulation.IsNormalSystem.exists_isCutStructure_through`.
-/

open scoped Manifold ContDiff
open Set

namespace Surface.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {lam : IdealTriangulation S F E}

/-- **The cut structure through a point.**  The curve `γ i`, run with the sign `ε`, has a cut
structure with forced pieces whose piece `0` starts at the time `ε * s₀`. -/
theorem IsNormalSystem.exists_isCutStructure_through {o : Manifold.Orientation (𝓡∂ 2) S}
    (h : lam.IsSmooth (𝓡∂ 2) o) {N : ℕ} {γ : Fin N → ℝ → S} (hn : lam.IsNormalSystem γ)
    (i : Fin N) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {s₀ : ℝ}
    (hs₀ : ∃ e, γ i s₀ ∈ lam.edgeSet e) :
    ∃ (m : ℕ) (t : ℤ → ℝ) (f : ℤ → F) (a b : ℤ → Fin 3) (y : ℤ → ℝ → Fin 3 → ℝ),
      lam.IsCutStructure (fun s => γ i (ε * s)) m t f a b y ∧ (∀ j, b j ≠ a j) ∧
      (∀ j, IsForcedPair (fun k => (lam.sideParams (⋃ i, range (γ i)) (f j) k).ncard) (a j)
        (lam.sideRank (⋃ i, range (γ i)) (f j) (a j) (y j (t j) (a j + 1))) (b j)
        (lam.sideRank (⋃ i, range (γ i)) (f j) (b j) (y j (t (j + 1)) (b j + 1)))) ∧
      t 0 = ε * s₀ := by
  have hn' := hn.comp_equiv_mul (Equiv.refl _) (ε := fun _ => ε) fun _ => hε
  have hrange : (⋃ i, range fun s => γ i (ε * s)) = ⋃ i, range (γ i) :=
    (hn.toIsCurveSystem.comp_equiv_mul (Equiv.refl _) (ε := fun _ => ε) fun _ => hε).2
  choose m t f a b y hcs using fun i => (hn'.isEdgeTransverse i).exists_isCutStructure h
    (hn'.contMDiff i) (hn'.periodic i) (hn'.exists_mem_edgeSet i)
  obtain ⟨j₀, hj₀⟩ : ε * s₀ ∈ range (t i) := by
    refine ((hcs i).mem_edgeSet_iff _).1 ?_
    have e : ε * (ε * s₀) = s₀ := by rcases hε with rfl | rfl <;> ring
    simpa only [Equiv.refl_apply, e] using hs₀
  refine ⟨m i, _, _, _, _, _, (hcs i).shift j₀, fun j e => ?_, fun j => ?_,
    by simpa only [zero_add] using hj₀⟩
  · refine hn'.hasNoReturn i (f i (j + j₀)) (a i (j + j₀)) (y i (j + j₀)) _ _
      ((hcs i).strictMono (by omega : j + j₀ < j + j₀ + 1)) ((hcs i).contDiffOn _).continuousOn
      ((hcs i).lift _) ((hcs i).pos_of_mem_Ioo _) ((hcs i).start _) ?_
    rw [← e]
    exact (hcs i).stop _
  · have h1 := (hn'.isForcedPair hcs i (j + j₀)).1
    simp only [Equiv.refl_apply] at h1
    rw [hrange] at h1
    simp only [show j + 1 + j₀ = j + j₀ + 1 by ring]
    exact h1

end Surface.IdealTriangulation
