/-
The operators on the wide strip of a holomorphic curve at the ends of the time.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.StripExchange
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveEnds

/-!
# The operators on the strip at the ends of the time

The linearised equation of a holomorphic curve on its wide strip comes to rest with the curve.

## Main result

* `SeibergWitten.VortexSurface.WideCurve.IsEnd.tendsto_stripTerm`
-/

open Filter FloerAnalysis Manifold MeasureTheory FurtherProofs.InstantonKnot Set Topology
open scoped BoundedContinuousFunction ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

open private norm_wallMap_le from Canon.Lemmas.FloerAnalysis.SquareStrip.StripExchange

/-- Near functions on the strip at one time. -/
private theorem norm_sliceTerm_sub_le {g : ℕ} {α β t ε : ℝ}
    {S S' : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)} (hε : 0 ≤ ε)
    (h : ∀ s ∈ Icc α β, ‖S (s, t) - S' (s, t)‖ ≤ ε) :
    ‖sliceTerm α β S t - sliceTerm α β S' t‖ ≤ ε := by
  rw [sliceTerm_apply, sliceTerm_apply, ← map_sub]
  exact norm_fibreMul_restrict_le hε h

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ} {Z : StripSize g} {ς : ℝ} {X X' : WideCurve Y g}

/-- **The linearised equation on the strip comes to rest** at the end `ς` of the time. -/
theorem WideCurve.IsEnd.tendsto_stripTerm (h : X.IsEnd he u Z ς X') (hς : ς * ς = 1) :
    Tendsto (fun t => X.stripTerm Z (ς * t)) atTop (𝓝 (X'.stripTerm Z 0)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨T, hT⟩ := h.exists_norm_coefficient_le (show 0 < ε / 8 by positivity)
  filter_upwards [eventually_ge_atTop (T * Z.c)] with t ht
  have hc := Z.c_pos
  have h1 (s : ℝ) := hT ⟨s, ς * t / Z.c⟩ (by
    rw [← mul_div_assoc, ← mul_assoc, hς, one_mul, le_div_iff₀ hc]
    exact ht)
  have h2 : ‖sliceTerm Z.α Z.β (wallField X.m X.c) (ς * t / Z.c) -
      sliceTerm Z.α Z.β (wallField X'.m X'.c) (ς * t / Z.c)‖ ≤ 3 * (ε / 8) := by
    refine norm_sliceTerm_sub_le (by positivity) fun s hs => ?_
    have h3 : wallField X.m X.c (s, ς * t / Z.c) - wallField X'.m X'.c (s, ς * t / Z.c) =
        wallMap (fun j => X.m j (s, ς * t / Z.c) - X'.m j (s, ς * t / Z.c))
          fun j => X.c j (s, ς * t / Z.c) - X'.c j (s, ς * t / Z.c) := by
      ext a j
      simp only [wallField_apply, wallMap_apply, sub_apply, PiLp.sub_apply]
      push_cast
      ring
    rw [h3]
    refine norm_wallMap_le (by positivity) fun j => ?_
    obtain ⟨h4, h5⟩ := ((h1 s).2 j).1 hs
    linarith
  have h3 : ‖sliceTerm 0 1 X.S (ς * t / Z.c) - sliceTerm 0 1 X'.S (ς * t / Z.c)‖ ≤ ε / 8 :=
    norm_sliceTerm_sub_le (by positivity) fun s hs => (h1 s).1 hs
  have h4 : X.stripTerm Z (ς * t) - X'.stripTerm Z (ς * t) =
      (sliceTerm Z.α Z.β (wallField X.m X.c) (ς * t / Z.c) -
        sliceTerm Z.α Z.β (wallField X'.m X'.c) (ς * t / Z.c)) +
      changeInterval 0 1 Z.α Z.β ∘L (sliceTerm 0 1 X.S (ς * t / Z.c) -
        sliceTerm 0 1 X'.S (ς * t / Z.c)) ∘L changeInterval Z.α Z.β 0 1 := by
    ext1 x
    change (sliceTerm Z.α Z.β (wallField X.m X.c) (ς * t / Z.c) +
      pageStripTerm Z.α Z.β X.S (ς * t / Z.c)) x - (sliceTerm Z.α Z.β (wallField X'.m X'.c)
        (ς * t / Z.c) + pageStripTerm Z.α Z.β X'.S (ς * t / Z.c)) x = _
    simp only [pageStripTerm_apply, add_apply, sub_apply, ContinuousLinearMap.comp_apply, map_sub]
    abel
  rw [← h.stripTerm_eq (ς * t), dist_eq_norm, h4]
  refine (norm_add_le _ _).trans_lt ?_
  have h5 : ‖(changeInterval 0 1 Z.α Z.β : IntervalFunctions g 0 1 →L[ℝ] _) ∘L
      (sliceTerm 0 1 X.S (ς * t / Z.c) - sliceTerm 0 1 X'.S (ς * t / Z.c)) ∘L
        changeInterval Z.α Z.β 0 1‖ ≤ ε / 8 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    have h6 := (changeInterval (d := g) Z.α Z.β 0 1).le_of_opNorm_le norm_changeInterval_le x
    have h7 := ContinuousLinearMap.le_of_opNorm_le_of_le _ h3 h6
    have h8 := (changeInterval (d := g) 0 1 Z.α Z.β).le_of_opNorm_le_of_le norm_changeInterval_le h7
    simp only [ContinuousLinearMap.comp_apply]
    linarith
  linarith

/-- The late end. -/
theorem WideCurve.IsEnd.tendsto_stripTerm_atTop (h : X.IsEnd he u Z 1 X') :
    Tendsto (X.stripTerm Z) atTop (𝓝 (X'.stripTerm Z 0)) := by
  simpa using h.tendsto_stripTerm (one_mul 1)

/-- The early end. -/
theorem WideCurve.IsEnd.tendsto_stripTerm_atBot (h : X.IsEnd he u Z (-1) X') :
    Tendsto (X.stripTerm Z) atBot (𝓝 (X'.stripTerm Z 0)) := by
  have h1 := (h.tendsto_stripTerm (by norm_num)).comp tendsto_neg_atBot_atTop
  exact h1.congr fun t => by simp

end SeibergWitten.VortexSurface
