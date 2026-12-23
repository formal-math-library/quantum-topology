/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RelKauffman.GatedGerm
import Canon.Lemmas.Skein.RelKauffman.GatedTransfer

/-!
# A gated family over its windows lies outside the disc of radius `5/8`

The cores of a gated family lie over the open disc of radius `5/8` outside the extended
windows.  Over the extended windows it is the other way round: the core points over the
windows, the collar pieces and the transit pieces, and all points of the bands over the windows
and the collar pieces, lie outside that disc.

## Main results

* `Skein.RelKauffmanCylinder.IsGated.le_radius_of_inWindow`: the core points.
* `Skein.RelKauffmanCylinder.IsGated.le_radius_of_inWindow_band`: all points of the bands.
-/

open scoped Manifold ContDiff

open Set Diagram

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

open KauffmanSphere (E3)

variable {n : ℕ} {θ : Fin (2 * n) → ℝ} {w : ℝ} {σ : Fin n → ℝ × ℝ → E3}

/-- The core points of a gated family over its extended windows, that is over the windows, the
collar pieces and the transit pieces, lie outside the open disc of radius `5/8`. -/
theorem IsGated.le_radius_of_inWindow (hσ : IsOuterStrips θ w σ) {k : ℕ}
    {Ψ : Fin k → ℝ × ℝ → E3} {iW : Fin n → Fin k} {tW cW eW : Fin n → ℝ}
    (hg : IsGated σ Ψ iW tW cW eW) {i : Fin k} {s : ℝ}
    (h : InWindow iW tW cW (-(1 / 8)) (9 / 8) i s) :
    (5 / 8 : ℝ) ^ 2 ≤ Ψ i (s, 0) 0 ^ 2 + Ψ i (s, 0) 1 ^ 2 := by
  obtain ⟨l, m, x, rfl, hx, hx', rfl⟩ := h
  rw [apply_add_int_of_periodic (hg.band.2.1 (iW l)) m]
  exact hg.le_core_sq_add_sq hσ l hx hx'

/-- All points of the bands of a gated family over its windows and collar pieces lie outside
the open disc of radius `5/8`. -/
theorem IsGated.le_radius_of_inWindow_band (hσ : IsOuterStrips θ w σ) {k : ℕ}
    {Ψ : Fin k → ℝ × ℝ → E3} {iW : Fin n → Fin k} {tW cW eW : Fin n → ℝ}
    (hg : IsGated σ Ψ iW tW cW eW) {i : Fin k} {s a : ℝ}
    (h : InWindow iW tW cW (-(1 / 16)) (17 / 16) i s) (ha : |a| ≤ 1) :
    (5 / 8 : ℝ) ^ 2 ≤ Ψ i (s, a) 0 ^ 2 + Ψ i (s, a) 1 ^ 2 :=
  le_trans (by norm_num) (hg.sq_radius_ge hσ h ha)

end RelKauffmanCylinder

end Skein
