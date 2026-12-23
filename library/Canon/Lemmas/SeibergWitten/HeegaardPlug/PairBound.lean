/-
How near the explicit pairs of a line are to the solutions on the planes.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineBound
import Canon.Lemmas.SeibergWitten.VortexEnd.GivenLines
import Canon.Lemmas.SeibergWitten.VortexEnd.LineRows
import Canon.Lemmas.SeibergWitten.VortexEnd.StaticPairs

/-!
# The closeness of the explicit pairs in a plug

Near the zeros of the field the explicit pairs along a surface are near solutions on planes. If they
are near enough, there are exact solutions near the pairs, with wide strips. How near is enough
depends on the three-manifold, the number of handles and the profile only. We fix one such number,
so that one pair may serve for all lines.

## Main definition

* `SeibergWitten.HeegaardPlug.pairBound`: this number.
-/

open SeibergWitten.VortexEnd SeibergWitten.VortexLine
open scoped Manifold ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] (g : ℕ) (f : ℂ → ℝ)

open Classical in
/-- **How near the explicit pairs are to the solutions on the planes**: at most `lineBound M g`, the
first number of the theorem on the modes of a page, and for connected `M` the first numbers of the
theorems on moving and on static solutions near given pairs. -/
def pairBound : ℝ :=
  if h : ConnectedSpace M ∧ IsProfile (1 / 2) f then
    haveI := h.1
    min (min (lineBound M g) (StillSet.HasSurface.eventually_exists_eq_of_rows (Y := M) h.2).choose)
      (min (StillSet.HasSurface.exists_lineStart_of_isSurfaceStart (Y := M) h.2).choose
        (StillSet.HasSurface.exists_isStatic_of_isSurfaceStart (Y := M) h.2).choose)
  else lineBound M g

theorem pairBound_le_lineBound : pairBound M g f ≤ lineBound M g := by
  rw [pairBound]
  split_ifs
  exacts [(min_le_left _ _).trans (min_le_left _ _), le_rfl]

variable [ConnectedSpace M] {f} (hf : IsProfile (1 / 2) f)
include hf

theorem pairBound_le_rows : pairBound M g f ≤
    (StillSet.HasSurface.eventually_exists_eq_of_rows (Y := M) hf).choose := by
  rw [pairBound, dif_pos ⟨‹_›, hf⟩]
  exact (min_le_left _ _).trans (min_le_right _ _)

theorem pairBound_le_lineStart : pairBound M g f ≤
    (StillSet.HasSurface.exists_lineStart_of_isSurfaceStart (Y := M) hf).choose := by
  rw [pairBound, dif_pos ⟨‹_›, hf⟩]
  exact (min_le_right _ _).trans (min_le_left _ _)

theorem pairBound_le_static : pairBound M g f ≤
    (StillSet.HasSurface.exists_isStatic_of_isSurfaceStart (Y := M) hf).choose := by
  rw [pairBound, dif_pos ⟨‹_›, hf⟩]
  exact (min_le_right _ _).trans (min_le_right _ _)

/-- The number is positive. -/
theorem pairBound_pos : 0 < pairBound M g f := by
  rw [pairBound, dif_pos ⟨‹_›, hf⟩]
  exact lt_min (lt_min (lineBound_pos M g)
      (StillSet.HasSurface.eventually_exists_eq_of_rows (Y := M) hf).choose_spec.choose_spec.1)
    (lt_min
      (StillSet.HasSurface.exists_lineStart_of_isSurfaceStart (Y := M) hf).choose_spec.choose_spec.1
      (StillSet.HasSurface.exists_isStatic_of_isSurfaceStart (Y := M) hf).choose_spec.choose_spec.1)

end SeibergWitten.HeegaardPlug
