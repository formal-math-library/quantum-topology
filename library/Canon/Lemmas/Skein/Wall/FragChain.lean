/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.Fragmentation
import Canon.Lemmas.Skein.Wall.OffWallCover
import Canon.Lemmas.Skein.Wall.Steps

/-!
# Fragmentation relative to a wall, as a chain

A smooth family of germs of tangles in the thickening of an oriented surface with a wall curve
`W` is replaced by a chain (`Skein.KRel.IsChain`) of families each of which moves only over the
unit disc of a wall chart, or only over a closed set which does not meet the wall
(`Skein.KRel.IsOffWallFamily`).  Nothing is asked of the surface at its boundary: off the wall
the pieces need no chart.

## Main results

* `Skein.KRel.IsTangleGermFamily.isChain_local`: the fragmentation relative to a wall.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X W : Set S} {n m : ℕ}

/-- **Fragmentation relative to a wall.**  Let `W` be a wall curve of the oriented surface `S`.
A smooth family of germs of tangles in `S × ℝ` is replaced by a chain of families of germs of
tangles, from its first germ to its last, each of which moves only over the unit disc of a wall
chart, or only off the wall. -/
theorem IsTangleGermFamily.isChain_local [T2Space S] [FiniteDimensional ℝ E] [IsManifold I ∞ S]
    (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I S) (hW : IsWallCurve I W)
    {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (h : IsTangleGermFamily I X C A) :
    IsChain (fun K L => IsTangleGermFamily I X K L ∧
      ((∃ e ψ, IsWallChart o W e ψ ∧ IsLocalTangleFamily e K L) ∨ IsOffWallFamily W K L))
      (C 0) (C 1) (A 0) (A 1) := by
  obtain ⟨N, K, L, hK0, hL0, hKN, hLN, hstep⟩ := h.exists_chain_isLocalTangleFamilyOn _
    (h.exists_pos_forall_exists_wallDisc_or_isClosed hE o hW)
  refine ⟨N, K, L, hK0, hL0, hKN, hLN, fun k hk => ?_⟩
  obtain ⟨h1, h2, hfam, D, hD, hloc⟩ := hstep k hk
  refine ⟨h1, h2, hfam, ?_⟩
  rcases hD with ⟨e, ψ, hψ, rfl⟩ | ⟨hDc, hDW⟩
  · exact Or.inl ⟨e, ψ, hψ, hloc⟩
  · exact Or.inr ⟨D, hDc, hDW, hloc⟩

end Skein.KRel
