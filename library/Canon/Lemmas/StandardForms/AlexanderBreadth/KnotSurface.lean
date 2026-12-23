/-
Seifert's algorithm builds a surface from every diagram of a knot.
-/
import Canon.Diagram.SeifertCircles
import Canon.Lemmas.Diagram.CircleCard
import Canon.Lemmas.Knot.SeifertAlgorithm.Main
import Canon.Lemmas.Knot.SeifertMatrixExistence
import Canon.Lemmas.StandardForms.AlexanderBreadth.LayoutPosition
import Canon.Lemmas.StandardForms.AlexanderBreadth.Transport

/-!
# The surface of Seifert's algorithm of a knot diagram

From every diagram of a knot, with `c` crossings and `s` Seifert circles, Seifert's algorithm
builds a surface, which is a Seifert surface of a genus `g` with `2 g + s = c + 1`.

## Main statements

* `StandardForms.AlexanderBreadth.exists_isSeifertAlgorithmSurface_of_knot`.
-/

noncomputable section

open Set Diagram Knot Knot.SeifertAlgorithm
open scoped Manifold ContDiff

namespace StandardForms.AlexanderBreadth

/-- **Seifert's algorithm builds a surface from every diagram of a knot**: for `c` crossings and
`s` Seifert circles it is a Seifert surface of a genus `g` with `2 g + s = c + 1`. -/
theorem exists_isSeifertAlgorithmSurface_of_knot {P : PD} {o : P.Orientation}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hL : P.IsDiagramOf o L) :
    ∃ (F : Set (EuclideanSpace ℝ (Fin 3))) (g : ℕ), IsSeifertAlgorithmSurface P o L F ∧
      IsConnectedSeifertSurface L F g ∧ 2 * g + P.numSeifertCircles o = P.numCrossings + 1 := by
  -- a diagram with straight crossings, and the knot over it
  obtain ⟨D₀, hP, hDL⟩ := hL
  obtain ⟨D, par, step, l, hiso, h⟩ := exists_isLayout hP
  obtain ⟨L₀, hproj, hcar⟩ := h.exists_link bandModel
  have hLL₀ : L.IsotopicB L₀ := (hiso.isDiagramOf hDL).isotopic hproj.isDiagramOf
  have hedge : L₀.carrier = (layoutPicture o D par step l bandModel).edge bandModel := by
    rw [hcar, ← h.iUnion_circle_diff bandModel]
    rfl
  -- the surface of the layout
  obtain ⟨cup, hcup⟩ := (h.isValid bandModel).exists_isCupSystem
  obtain ⟨g, hF₀, hg, hcount⟩ := (h.isValid bandModel).isSeifertSurface_surface hcup L₀ hedge
  obtain ⟨ν₀, -, hν₀, -⟩ := hF₀.exists_isSeifertMatrixOn hg
  obtain ⟨Ψ, hΨ, hfix, hpos⟩ := exists_isDiscBandPosition_of_isLayout h hedge hcup
  -- carried back to the given knot
  obtain ⟨Φ, F, ν, hΦ, hΦL, hΦF, hν, htype⟩ := exists_isOrientedSurface_of_isotopicB hLL₀ hν₀
  refine ⟨F, g, ⟨⟨ν, hν.2⟩, Ψ ∘ Φ, L₀, D, hΦ.trans (hΨ.comp_right Φ), fun i t => ?_, hproj,
    ⟨_, par, h.isMarking⟩, ?_⟩, ⟨⟨ν, hν⟩, htype hg⟩, ?_⟩
  · rw [Function.comp_apply, ← hΦL]
    exact (hfix _ (mem_iUnion.2 ⟨i, t, rfl⟩)).symm
  · rwa [image_comp, hΦF]
  · rwa [PD.card_circle, Fintype.card_fin] at hcount

end StandardForms.AlexanderBreadth
