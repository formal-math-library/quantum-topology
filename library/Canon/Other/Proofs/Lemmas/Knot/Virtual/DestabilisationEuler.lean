import Canon.Other.Proofs.Knot.Virtual.StableEquivalence
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CutEuler

/-!
# Destabilisation raises the Euler characteristic by two

The surface of a destabilisation is the old one off a circle, with two points added back.
-/

noncomputable section

namespace Canon.LinkInThickenedSurface

/-- A destabilisation adds two to the Euler characteristic of the surface. -/
theorem IsDestabilisation.hasEulerChar_add_two {L L' : LinkInThickenedSurface}
    (h : L.IsDestabilisation L') {χ : ℤ} (hχ : HasEulerChar L.surface.carrier χ) :
    HasEulerChar L'.surface.carrier (χ + 2) := by
  obtain ⟨C, p, q, f, g, -, hpq, hf, hg, hfm, hgm, hgf, hfg, -, -⟩ := h
  exact ClosedOrientedManifold.hasEulerChar_add_two_of_cut C hpq hf.continuousOn hg.continuousOn
    hfm hgm hgf hfg hχ

end Canon.LinkInThickenedSurface

end
