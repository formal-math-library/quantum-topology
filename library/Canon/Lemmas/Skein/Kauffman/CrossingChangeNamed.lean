/-
The change of a crossing in standard position, with the two windows of the bands named.
-/
import Canon.Lemmas.Skein.Kauffman.CrossingChangeBands
import Canon.Lemmas.Skein.Kauffman.StandardQuadruple
import Canon.Lemmas.QuantumRep.FiniteImage.CrossingChangeStrips

/-!
# The crossing change of a standard crossing, for numbered bands

A family of bands of `ℝ³` in standard position at a crossing
(`Skein.KauffmanSphere.IsStandardCrossing`) has a family of bands with the crossing changed
(`Skein.KauffmanSphere.exists_bands_of_crossingChange_of_windows`).  The change keeps the
numbering and the parametrisation of the bands
(`Skein.KCF.IsCrossing.isCrossingChange_of_isCrossStrip`): if a window of the band `i₁` is the
upper band of the crossing and a window of the band `i₂` the lower one, the same windows of the
same bands of the new family are the two bands of the crossing with their heights reversed.  So
the two families are a crossing and its change in the sense of `Skein.KCF.IsCrossing` and
`Skein.KCF.IsCrossingChange`, which is what the transparency of a threaded polynomial at a
crossing change asks for.

## Main results

* `Skein.KauffmanSphere.IsStandardCrossing.exists_isCrossingChange`: the crossing change of a
  standard crossing, with the bands and the windows named.
-/

open Set

open scoped Manifold ContDiff

open Diagram

noncomputable section

namespace Skein

namespace KauffmanSphere

namespace IsStandardCrossing

variable {n : ℕ} {b : Fin n → ℝ × ℝ → E3} {hb : IsBandFamily 𝓘(ℝ, E3) b} {D : PlaneDiagram n}
  {q₀ : E3} {ε η : ℝ}

/-- **The crossing change of a standard crossing, with the bands and the windows named.**  Let
the family of bands `b` of `ℝ³` be in standard position at a crossing and be the standard
crossing in the standard ball of the chart; let the window `(t, s) ↦ (t₁ + c₁ t, e₁ s)` of the
band `i₁` be the upper band of the crossing and the window `(t, s) ↦ (t₂ + c₂ t, e₂ s)` of the
band `i₂` the lower one.  Then there is a family of bands `bm`, with the same numbering, which
is `b` with the crossing changed: the same windows of the bands `i₁` and `i₂` of `bm` are the
two bands of the crossing with their heights reversed, and `bm` is `b` outside the ball.  The
cores of `bm` have the same vertical projection as those of `b`, are equal to them outside the
box of the crossing and have the opposite height over the centre of the chart inside. -/
theorem exists_isCrossingChange (hs : IsStandardCrossing b hb D q₀ ε η)
    (hball : bandSet b ∩ boxChart q₀ ε η '' standardBall =
      boxChart q₀ ε η '' (crossingTangle ∩ standardBall))
    {i₁ i₂ : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (hc₁ : c₁ ≠ 0) (he₁ : |e₁| = 1)
    (h₁ : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₁ (t₁ + c₁ * t, e₁ * s) = boxChart q₀ ε η (overStrip (t, s)))
    (hc₂ : c₂ ≠ 0) (he₂ : |e₂| = 1)
    (h₂ : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₂ (t₂ + c₂ * t, e₂ * s) = boxChart q₀ ε η (underStrip (t, s))) :
    ∃ (bm : Fin n → ℝ × ℝ → E3) (_ : IsBandFamily 𝓘(ℝ, E3) bm),
      KCF.IsCrossing (Manifold.Orientation.euclidean 3) (boxChart q₀ ε η) b i₁ i₂
        t₁ c₁ e₁ t₂ c₂ e₂ ∧
      KCF.IsCrossingChange (I := 𝓘(ℝ, E3)) (boxChart q₀ ε η) b bm i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ ∧
      (∀ i s, vertProj (bm i (s, 0)) = vertProj (b i (s, 0))) ∧
      (∀ i s, b i (s, 0) ∉ boxChart q₀ ε η '' crossBox → bm i (s, 0) = b i (s, 0)) ∧
      ∀ i s, b i (s, 0) ∈ boxChart q₀ ε η '' crossBox →
        bm i (s, 0) 2 - q₀ 2 = -(b i (s, 0) 2 - q₀ 2) := by
  obtain ⟨bm, hbm, -, hmo, hmu, hproj, hout, hin, -, hoff⟩ :=
    exists_bands_of_crossingChange_of_windows hs
  have hcr : KCF.IsCrossing (Manifold.Orientation.euclidean 3) (boxChart q₀ ε η) b i₁ i₂
      t₁ c₁ e₁ t₂ c₂ e₂ :=
    ⟨isOrientedBall_boxChart q₀ hs.pos_fst hs.pos_snd, hb, hc₁, hc₂, he₁, he₂, h₁, h₂, hball⟩
  exact ⟨bm, hbm, hcr, hcr.isCrossingChange_of_isCrossStrip hbm hmo hmu hoff, hproj, hout, hin⟩

end IsStandardCrossing

end KauffmanSphere

end Skein
