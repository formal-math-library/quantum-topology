/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Kauffman.SmoothingStrip

/-!
# The pairing of the four directions by a smoothing

Each of the two standard smoothings of a crossing (`Skein.KauffmanSphere.zeroSmoothing`,
`Skein.KauffmanSphere.inftySmoothing`) joins the four half-axes of the plane in pairs by two
rounded corners.  This file records the pairing as an involution of the four directions and
writes the smoothing and its cores, for any two directions that are not joined, as the union of
the bands and of the corners at these two directions.

## Main results

* `Skein.KauffmanSphere.exists_pairing_of_smoothing`: the pairing of the four directions by a
  standard smoothing.
-/

open scoped Manifold ContDiff Topology

open Diagram

noncomputable section

namespace Skein

namespace KauffmanSphere

/-- A decomposition of a set and of its cores into two disjoint bands and their corners may be
written with the two directions of the first corner in the other order. -/
private theorem pairing_flip {T C : Set E3} {a b c e : ℝ × ℝ}
    (h : T = smoothingRegion a b ∪ smoothingRegion c e ∧
      C = smoothingCore a b ∪ smoothingCore c e ∧
      Disjoint (smoothingRegion a b) (smoothingRegion c e)) :
    T = smoothingRegion b a ∪ smoothingRegion c e ∧
      C = smoothingCore b a ∪ smoothingCore c e ∧
      Disjoint (smoothingRegion b a) (smoothingRegion c e) := by
  rw [smoothingRegion_comm a b, smoothingCore_comm a b]
  exact h

/-- A decomposition of a set and of its cores into two disjoint bands and their corners may be
written with the two corners in the other order. -/
private theorem pairing_swap {T C : Set E3} {a b c e : ℝ × ℝ}
    (h : T = smoothingRegion a b ∪ smoothingRegion c e ∧
      C = smoothingCore a b ∪ smoothingCore c e ∧
      Disjoint (smoothingRegion a b) (smoothingRegion c e)) :
    T = smoothingRegion c e ∪ smoothingRegion a b ∧
      C = smoothingCore c e ∪ smoothingCore a b ∧
      Disjoint (smoothingRegion c e) (smoothingRegion a b) :=
  ⟨h.1.trans (Set.union_comm _ _), h.2.1.trans (Set.union_comm _ _), h.2.2.symm⟩

/-- A decomposition of a set and of its cores into two disjoint bands and their corners, in all
the eight ways of writing it. -/
private theorem pairing_all {T C : Set E3} {μ : Fin 4 → Fin 4} {a b c e : Fin 4}
    (h : T = smoothingRegion (axis a) (axis b) ∪ smoothingRegion (axis c) (axis e) ∧
      C = smoothingCore (axis a) (axis b) ∪ smoothingCore (axis c) (axis e) ∧
      Disjoint (smoothingRegion (axis a) (axis b)) (smoothingRegion (axis c) (axis e)))
    (hab : μ a = b) (hba : μ b = a) (hce : μ c = e) (hec : μ e = c)
    {d d' : Fin 4}
    (hd : (d = a ∨ d = b) ∧ (d' = c ∨ d' = e) ∨ (d = c ∨ d = e) ∧ (d' = a ∨ d' = b)) :
    T = smoothingRegion (axis d) (axis (μ d)) ∪ smoothingRegion (axis d') (axis (μ d')) ∧
      C = smoothingCore (axis d) (axis (μ d)) ∪ smoothingCore (axis d') (axis (μ d')) ∧
      Disjoint (smoothingRegion (axis d) (axis (μ d)))
        (smoothingRegion (axis d') (axis (μ d'))) := by
  rcases hd with ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩
  · rw [hab, hce]
    exact h
  · rw [hab, hec]
    exact pairing_swap (pairing_flip (pairing_swap h))
  · rw [hba, hce]
    exact pairing_flip h
  · rw [hba, hec]
    exact pairing_swap (pairing_flip (pairing_swap (pairing_flip h)))
  · rw [hab, hce]
    exact pairing_swap h
  · rw [hba, hce]
    exact pairing_swap (pairing_flip h)
  · rw [hab, hec]
    exact pairing_flip (pairing_swap h)
  · rw [hba, hec]
    exact pairing_flip (pairing_swap (pairing_flip h))

/-- **The pairing of the four directions by a smoothing.**  Each of the two smoothings joins the
four half-axes in pairs; for two directions `d`, `d'` which are not joined, the smoothing is the
union of the two disjoint bands around the corners at `d` and at `d'`, and its cores are the two
corners. -/
theorem exists_pairing_of_smoothing {T C : Set E3}
    (hT : (T = zeroSmoothing ∧ C = zeroArcs) ∨ (T = inftySmoothing ∧ C = inftyArcs)) :
    ∃ μ : Fin 4 → Fin 4, (∀ d, μ (μ d) = d) ∧ (∀ d, μ d = d + 1 ∨ μ d = d + 3) ∧
      ∀ d d' : Fin 4, d' ≠ d → d' ≠ μ d →
        T = smoothingRegion (axis d) (axis (μ d)) ∪ smoothingRegion (axis d') (axis (μ d')) ∧
        C = smoothingCore (axis d) (axis (μ d)) ∪ smoothingCore (axis d') (axis (μ d')) ∧
        Disjoint (smoothingRegion (axis d) (axis (μ d)))
          (smoothingRegion (axis d') (axis (μ d'))) := by
  rcases hT with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨![3, 2, 1, 0], by decide, by decide, fun d d' h1 h2 => ?_⟩
    refine pairing_all (a := 0) (b := 3) (c := 2) (e := 1)
      ⟨zeroSmoothing_eq_union, zeroArcs_eq_union,
        disjoint_smoothingRegion (d := 0) (d' := 3) (Or.inr rfl)⟩ rfl rfl rfl rfl ?_
    revert h1 h2
    revert d d'
    decide
  · refine ⟨![1, 0, 3, 2], by decide, by decide, fun d d' h1 h2 => ?_⟩
    refine pairing_all (a := 0) (b := 1) (c := 2) (e := 3)
      ⟨inftySmoothing_eq_union, inftyArcs_eq_union,
        disjoint_smoothingRegion (d := 0) (d' := 1) (Or.inl rfl)⟩ rfl rfl rfl rfl ?_
    revert h1 h2
    revert d d'
    decide

end KauffmanSphere

end Skein
