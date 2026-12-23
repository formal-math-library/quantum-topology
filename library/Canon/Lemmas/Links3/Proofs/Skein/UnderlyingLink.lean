import Canon.Lemmas.Links3.Proofs.Skein.TwistedBands
import Canon.Published3.Skein.UnderlyingLink

/-!
# The cores of annuli and Möbius bands

The link that `Published3.TwistedBands.underlyingLink` reads off a family of annuli and Möbius bands
consists of the cores of the band link `Published3.Links.TwistedBands.bandLink` of that family, and
every band link in the interior of a manifold is of this form.

## Main results

* `Published3.Links.TwistedBands.bandLink_curve`: the cores of the band link of a family of bands
  are the components of its underlying link.
* `Published3.Links.TwistedBands.exists_underlyingLink`: the cores of any band link in the interior
  are the components of the underlying link of a family of bands.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Published3.Links.TwistedBands

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- The core of a component of the band link of a family of annuli and Möbius bands is the
component of the underlying link of the family, run through once in unit time. -/
theorem bandLink_curve {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : Skein.IsTwistedBandFamily I b)
    (i : Fin n) (t : ℝ) :
    (bandLink hb).curve i t =
      Published3.TwistedBands.underlyingLink hb i (2 * Real.pi * t) := rfl

/-- The cores of a band link in the interior of a manifold are the components of the underlying
link of a family of annuli and Möbius bands whose band link it is. -/
theorem exists_underlyingLink [FiniteDimensional ℝ E] (L : Canon.BandLink I M)
    (h : ∀ i t, I.IsInteriorPoint (L.curve i t)) :
    ∃ (b : Fin L.numComponents → ℝ × ℝ → M) (hb : Skein.IsTwistedBandFamily I b),
      bandLink hb = L ∧ ∀ i t,
        L.curve i t = Published3.TwistedBands.underlyingLink hb i (2 * Real.pi * t) := by
  obtain ⟨b, hb, hL⟩ := (exists_bandLink_eq_iff L).1 h
  have key : ∀ (L' : Canon.BandLink I M) (hn : L'.numComponents = L.numComponents), L' = L →
      ∀ i t, L.curve i t = L'.curve (Fin.cast hn.symm i) t := by
    rintro _ _ rfl _ _
    rfl
  exact ⟨b, hb, hL, fun i t => key (bandLink hb) rfl hL i t⟩

end Published3.Links.TwistedBands
