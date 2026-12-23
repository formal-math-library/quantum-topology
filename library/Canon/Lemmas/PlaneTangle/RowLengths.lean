/-
The strands of the words of plane tangles, and the points of their pictures.
-/
import Canon.Lemmas.PlaneTangle.Turns

/-!
# Strands and points

At each height a picture of a word of cups and caps has as many points as the word has strands.

## Main results

* `PlaneTangle.length_row`: the number of points at a height.
-/

open Set Filter Topology ShadedPlanar Autonomous.WordCat FurtherNotions.PlanarIsotopy

noncomputable section

namespace PlaneTangle

variable {a b : List Bool} {ω : List (Slab strandSig)} {X : Empty → Colour} {v : Empty → ℂ}
  {s t r : ℝ} {A B : Set ℝ} {w : List (Slice Empty)} {S : Set ℂ} {y : ℝ}

/-- **At each height a picture has as many points as the word has strands.** -/
theorem length_row (hS : IsDrawing X v s t r A (ω.map slice) B S) (h : IsPath a ω b)
    (hA : A.ncard = a.length) (hy : y ∉ turns S) :
    (row a ω (turns S ∩ Iio y).ncard).length = {x : ℝ | (⟨x, y⟩ : ℂ) ∈ S}.ncard := by
  obtain ⟨z, hz⟩ := hS.exists_hasEvents
  have h1 := hS.runs_take hz (y := y) fun i hi h1 => hy
    ⟨z i, (hz.event i hi).1, h1, not_isRegularAt_of_isEvent (hz.event i hi)⟩
  have h2 := (reads_iff_map (d := nofun).2 ⟨h, rfl⟩).runs_take (X := X) nofun
    (storey_le (z := z) (n := (ω.map slice).length) (y := y))
  rw [hA] at h1
  rw [ncard_turns hz]
  exact h2.eq h1

end PlaneTangle
