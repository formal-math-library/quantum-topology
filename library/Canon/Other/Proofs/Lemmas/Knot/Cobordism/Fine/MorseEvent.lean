import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.SaddleEvent

/-!
# The Morse events of a fine surface

After an isotopy of a short window about a nondegenerate critical point seen without a vertical
tangent, apart from the rest of its picture, the surface has a movie of one birth, death or saddle
over the window.

## Main results

* `LinkCobordism.hasEventMove_of_isNondegenerateCriticalPoint`.
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁}

/-- A Morse event of a fine surface has an event move. -/
theorem hasEventMove_of_isNondegenerateCriticalPoint {p : SpaceTime}
    (hcrit : T.IsNondegenerateCriticalPoint p) (hvert : T.HasNoVerticalTangent p)
    (halone : ∀ q ∈ T.carrier, q.2 = p.2 → shadowPoint q = shadowPoint p → q = p)
    (hgen : T.IsGenericOver p.2 {shadowPoint p}ᶜ) : T.HasEventMove p.2 := fun η hη => by
  obtain ⟨a, b, F, ha, hat, htb, hb, hF, h⟩ :=
    T.exists_handleWindow hcrit hvert halone hgen hη
  refine ⟨a, b, F, ha, hat, htb, hb, hF, fun T' hT' _ => ?_⟩
  obtain ⟨ε, r, σ, σ', w, g, hσ, hwin, -, -, hl, hr⟩ := h T' hT'
  rcases hσ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hwin.movieBetween_of_extremum (.inl rfl) hl hr
  · exact hwin.movieBetween_of_extremum (.inr rfl) hl hr
  · exact hwin.movieBetween_of_saddle hl hr

end Canon.LinkCobordism
