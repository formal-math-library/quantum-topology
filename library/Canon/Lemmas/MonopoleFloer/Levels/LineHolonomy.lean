/-
The holonomy along the moving cylinders of a path of data.
-/
import Canon.Lemmas.MonopoleFloer.Levels.LineFamily
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cut.Holonomy

/-!
# The holonomy along moving cylinders

The characters of the slices at both ends of a moving cylinder are those of sections over the
fields.  Their quotient is the character of a section without zeros.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_isSection`: the section.
-/

open MonopoleFloer Set Manifold
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

open InstantonKnot SpincBundle.Continuation

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] (P : DataPath Y)

/-- **The holonomy along a moving cylinder** turns the character of one end to that of the other. -/
theorem exists_isSection {s s' : ℝ} (L : TimeLine s s') {q q'}
    {hq : IsTame (P.datum s).isLocalFrameOn (P.datum s).field q}
    {hq' : IsTame (P.datum s').isLocalFrameOn (P.datum s').field q'} (hr d hr' d')
    (A : PhaseAtlas (P.counted (hq := hq) hr d).frame)
    (A' : PhaseAtlas (P.counted (hq := hq') hr' d').frame) {τ τ' : ℝ} (hτ : τ < 0) (hτ' : 0 < τ') :
    ∃ θ : (ℝ × Y → PairSpace) → ℂ, (∀ v, ‖θ v‖ = 1) ∧ (P.line L).IsSection (fun g =>
      A.character (fun y =>
        g ((SpincBundle.Ends.toEnd (P.ends L hr d hr' d') (.inl ())).map (τ, y))) *
      conj (A'.character fun y =>
        g ((SpincBundle.Ends.toEnd (P.ends L hr d hr' d') (.inr ())).map (τ', y)))) θ := by
  have hR := L.one_le_bound
  refine SpincBundle.Neck.exists_isSection_holonomy
    (SpincBundle.Ends.toEnd (P.ends L hr d hr' d') (.inl ())).toNeck
    (SpincBundle.Ends.toEnd (P.ends L hr d hr' d') (.inr ())).toNeck (.refl (𝓡 3) Y ∞)
    (.refl (𝓡 3) Y ∞) (c := id) (Diffeomorph.refl _ _ _).isLocalDiffeomorph
    (show (0 : ℝ) < -1 * τ by linarith) (show (0 : ℝ) < 1 * τ' by linarith)
    (show τ + -1 * L.bound ≤ τ' + 1 * L.bound by linarith) (fun _ => rfl) (fun _ => rfl) A A'

end FurtherProofs.MonopoleKnot.DataPath
