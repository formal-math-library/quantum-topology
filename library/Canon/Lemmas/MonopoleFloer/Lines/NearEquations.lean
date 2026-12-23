/-
Degrees and values of the limits of monopoles on moving cylinders between changed data.
-/
import Canon.Lemmas.MonopoleFloer.Levels.LineSteps
import Canon.Lemmas.MonopoleFloer.Levels.NearEquations
import Canon.Lemmas.MonopoleFloer.Lines.Control

/-!
# Degrees and values between changed data

The relation which compares the degrees and the values of critical classes holds for the limits of
all solutions of near equations, whatever perturbations and allowed pairs the data have.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.isWideControl_isNext`: degrees and values.
-/

open MonopoleFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Degrees and values** are controlled, whatever perturbations the data have. -/
theorem isWideControl_isNext (P : DataPath Y V) (t : V) : P.IsWideControl t SliceDatum.IsNext where
  mono hη := fun ⟨x, y, k, hx, hy, hk, hl, h⟩ => ⟨x, y, k, hx, hy, hk, hl, by linarith⟩
  trans := isNext_trans
  of_isNext _ h := h
  of_isRepresentedBy {s c c' a b x k η} ha hb hk hk' h :=
    ⟨⟨x, ha.isGenerator⟩, ⟨x, hb.isGenerator⟩, k, (SliceDatum.Monopole.isRepresentedBy _).eq ha,
      (SliceDatum.Monopole.isRepresentedBy _).eq hb, hk, (add_zero k).symm ▸ hk', by
        linarith [le_abs_self (c'.datum.value x 0 - c.datum.value x 0)]⟩
  of_solution n _ hη := by
    obtain ⟨ρ, hρ, h⟩ := P.exists_forall_isNext_of_isShift t n hη
    exact ⟨ρ, hρ, fun L hL c c' hr d hr' d' _ hQ1 hQ hT _ _ _ _ _ hv hz hd =>
      h L hL (SpincBundle.Ends.isShift_late _ _) hQ1 hQ hT hv hz hd⟩

end FurtherProofs.MonopoleKnot.DataPath
