/-
Holonomies along lines.
-/
import Canon.Lemmas.MonopoleFloer.Lines.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cut.Holonomy

/-!
# The holonomy along a line

On a line between two data the characters of the slices at both ends belong to one line bundle over
the fields.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.Line.exists_isSection`: the section without zeros.
-/

open scoped Manifold ContDiff ComplexConjugate
open Manifold

namespace FurtherProofs.MonopoleKnot.SliceDatum.Line

open InstantonKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] {D D' : SliceDatum}
  {f : D.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {f' : D'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}

/-- **The holonomy along a line** turns the character of one slice to that of another one. -/
theorem exists_isSection (V : D.Line D' f f') (A : PhaseAtlas D.frame) (A' : PhaseAtlas D'.frame)
    {t t' : ℝ} (ht : t < 0) (ht' : 0 < t') : ∃ θ : (ℝ × Y → PairSpace) → ℂ, (∀ v, ‖θ v‖ = 1) ∧
      V.bundle.IsSection (fun g =>
        A.character (fun y => g ((SpincBundle.Ends.toEnd V.ends (.inl ())).map (t, y))) *
          conj (A'.character fun y =>
            g ((SpincBundle.Ends.toEnd V.ends (.inr ())).map (t', y)))) θ := by
  have := f.toHomeomorph.t2Space
  refine (SpincBundle.Ends.toEnd V.ends (.inl ())).toNeck.exists_isSection_holonomy
    (SpincBundle.Ends.toEnd V.ends (.inr ())).toNeck f f' (c := id)
    (Diffeomorph.refl _ _ _).isLocalDiffeomorph (a := V.start + (t + -1 * 20))
    (a' := V.stop + (t' + 1 * 20)) ?_ ?_ ?_ (fun y => ?_) (fun y => ?_) A A'
  · show (0 : ℝ) < -1 * t
    linarith
  · show (0 : ℝ) < 1 * t'
    linarith
  · linarith [V.start_lt_stop]
  · exact V.map_inl (t + -1 * 20) y (by linarith)
  · exact V.map_inr (t' + 1 * 20) y (by linarith)

end FurtherProofs.MonopoleKnot.SliceDatum.Line
