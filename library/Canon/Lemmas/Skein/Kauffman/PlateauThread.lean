/-
Threading along the thin bands of a plateau crossing moved to standard position.
-/
import Canon.Lemmas.Skein.Kauffman.PlateauStandard
import Canon.Lemmas.Skein.ThreadFamily

/-!
# A plateau crossing in standard position, with the numbering of the bands

Let `F` be a framed link of `ℝ³`, given by curves and a normal field, with a plateau crossing:
near a crossing of its vertical projection it consists of two straight horizontal pieces at the
heights `z₀ + η₀` and `z₀ - η₀` with horizontal field.  The thin bands along `F` are moved into
standard position at the crossing by the vertical maps `Skein.KauffmanSphere.plateauMap`
(`Skein.KauffmanSphere.exists_isStandardCrossing_of_plateau`).  This file records what the move
does to the bands one by one: the `i`-th band of `F` goes to the `i`-th band in standard
position, so threading polynomials along the bands of `F` and along the moved bands gives the
same element of the skein module, and the two bands of the standard crossing are windows, with
named parameters, of the bands of the two pieces of `F`.

## Main results

* `Skein.KauffmanSphere.thread_plateauMap_comp`: the vertical map does not change threadings.
* `Skein.KauffmanSphere.exists_isStandardCrossing_of_plateau_thread`: the bands in standard
  position, with the threading and the two windows.
-/

open scoped Manifold ContDiff

open Diagram Polynomial

noncomputable section

namespace Skein

namespace KauffmanSphere

variable {R : Type*} [CommRing R]

/-- **Threading is not changed by the vertical maps.**  Threading polynomials along the images
of a family of bands of `ℝ³` under the vertical map of parameter `1` gives the same element of
the skein module as threading along the bands, band by band: the vertical maps of parameter in
`[0, 1]` move the bands through families of bands. -/
theorem thread_plateauMap_comp {n : ℕ} {b : Fin n → ℝ × ℝ → E3} (hb : IsBandFamily 𝓘(ℝ, E3) b)
    (q₀ : E3) (ε η : ℝ) (A : Rˣ) (P : Fin n → R[X]) :
    threadFamily (Manifold.Orientation.euclidean 3) A P (fun i p => plateauMap q₀ ε η 1 (b i p)) =
      threadFamily (Manifold.Orientation.euclidean 3) A P b := by
  have key := thread_eq_of_family (Manifold.Orientation.euclidean 3) A
    (B := fun u i p => plateauMap q₀ ε η u (b i p)) (fun i => ?_) (fun u hu => ?_) P
  · have e0 : (fun i p => plateauMap q₀ ε η 0 (b i p)) = b :=
      funext fun i => funext fun p => plateauMap_zero q₀ ε η (b i p)
    rw [e0] at key
    exact key.symm
  · exact contMDiff_iff_contDiff.2 ((contDiff_plateauMap q₀ ε η).comp
      (contDiff_fst.prodMk ((contMDiff_iff_contDiff.1 (hb.1 i)).comp contDiff_snd)))
  · have hΦ : ContDiff ℝ ∞ (plateauMap q₀ ε η u) :=
      (contDiff_plateauMap q₀ ε η).comp (contDiff_const.prodMk contDiff_id)
    have hΨΦ := plateauInv_plateauMap q₀ ε η hu
    exact hb.comp_of_injOn hΦ.contMDiff (Function.LeftInverse.injective hΨΦ).injOn
      (fun x _ => injective_mfderiv_of_leftInverse (hΦ.contMDiff.mdifferentiableAt (by simp))
        ((contDiff_plateauInv q₀ ε η hu).contMDiff.mdifferentiableAt (by simp)) hΨΦ)
      (fun x _ => BoundarylessManifold.isInteriorPoint)

/-- **A plateau crossing in standard position, band by band.**  Let the framed link `F` of
`ℝ³`, with vertical projection `D₁`, run for `|ϑ| ≤ ρ` along the first axis at the height
`z₀ + η₀` with field `(0, 1, 0)` and along the second axis, in the direction of the sign `σ`, at
the height `z₀ - η₀` with field `(-σ, 0, 0)`, and let nothing else of `D₁` enter the square of
half-side `r₀` about the crossing `x₀`.  Then for some admissible half-width `w > 0` there is a
family of bands `b₁`, in standard position at the crossing for the chart
`boxChart (x₀, z₀) (4 w) η₀` and the same projection `D₁`, along which threading polynomials
gives the same element of the skein module as along the bands of half-width `w` of `F`, band by
band.  The family `b₁` meets the image of the standard ball in the image of the standard
crossing, whose upper band is a window of the band `i₁` of `b₁` and whose lower band is a window
of the band `i₂`. -/
theorem exists_isStandardCrossing_of_plateau_thread {n : ℕ} (F : Knot.FramedLink E3 n)
    {D₁ : PlaneDiagram n} (hD₁ : D₁.IsProjectionOf F.toLink) {i₁ i₂ : Fin n} {θ₁ θ₂ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {z₀ η₀ ρ v₁ v₂ σ r₀ : ℝ} (hη₀ : 0 < η₀)
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hσ : |σ| = 1) (hr₀ : 0 < r₀)
    (hr₁ : r₀ ≤ v₁ * ρ) (hr₂ : r₀ ≤ v₂ * ρ)
    (hover : ∀ ϑ, |ϑ| ≤ ρ → F.toFun i₁ (θ₁ + ϑ) = !₂[x₀ 0 + v₁ * ϑ, x₀ 1, z₀ + η₀] ∧
      F.framing i₁ (θ₁ + ϑ) = !₂[0, 1, 0])
    (hunder : ∀ ϑ, |ϑ| ≤ ρ → F.toFun i₂ (θ₂ + ϑ) = !₂[x₀ 0, x₀ 1 + σ * v₂ * ϑ, z₀ - η₀] ∧
      F.framing i₂ (θ₂ + ϑ) = !₂[-σ, 0, 0])
    (hsep : ∀ i θ, |D₁ i θ 0 - x₀ 0| ≤ r₀ → |D₁ i θ 1 - x₀ 1| ≤ r₀ →
      ∃ (ϑ : ℝ) (k : ℤ), |ϑ| ≤ ρ ∧ ((i = i₁ ∧ θ = θ₁ + ϑ + k * (2 * Real.pi)) ∨
        (i = i₂ ∧ θ = θ₂ + ϑ + k * (2 * Real.pi)))) :
    ∃ (w : ℝ) (b₁ : Fin n → ℝ × ℝ → E3) (hb₁ : IsBandFamily 𝓘(ℝ, E3) b₁)
      (t₁ c₁ e₁ t₂ c₂ e₂ : ℝ), 0 < w ∧ IsBandFamily 𝓘(ℝ, E3) (F.bandOfWidth w) ∧
      (∀ (A : Rˣ) (P : Fin n → R[X]),
        threadFamily (Manifold.Orientation.euclidean 3) A P (F.bandOfWidth w) =
          threadFamily (Manifold.Orientation.euclidean 3) A P b₁) ∧
      IsStandardCrossing b₁ hb₁ D₁ !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀ ∧
      bandSet b₁ ∩ boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀ '' standardBall =
        boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀ '' (crossingTangle ∩ standardBall) ∧
      c₁ ≠ 0 ∧ |e₁| = 1 ∧
      (∀ t ∈ Set.Icc (-3 : ℝ) 3, ∀ s ∈ Set.Icc (-1 : ℝ) 1, b₁ i₁ (t₁ + c₁ * t, e₁ * s) =
        boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀ (overStrip (t, s))) ∧
      c₂ ≠ 0 ∧ |e₂| = 1 ∧
      ∀ t ∈ Set.Icc (-3 : ℝ) 3, ∀ s ∈ Set.Icc (-1 : ℝ) 1, b₁ i₂ (t₂ + c₂ * t, e₂ * s) =
        boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀ (underStrip (t, s)) := by
  obtain ⟨w, hw, hb, hb₁, hs, hball, hover', hunder'⟩ :=
    exists_pos_isStandardCrossing_plateauMap F hD₁ hη₀ hv₁ hv₂ hσ hr₀ hr₁ hr₂ hover hunder hsep
  have h4w : (0 : ℝ) < 4 * w := by linarith
  have hσ0 : σ ≠ 0 := by
    intro h
    rw [h, abs_zero] at hσ
    exact zero_ne_one hσ
  have hc₁ : 0 < 4 * w / (2 * Real.pi * v₁) := div_pos h4w (mul_pos Real.two_pi_pos hv₁)
  have hc₂ : 0 < 4 * w / (2 * Real.pi * v₂) := div_pos h4w (mul_pos Real.two_pi_pos hv₂)
  exact ⟨w, _, hb₁, θ₁ / (2 * Real.pi), 4 * w / (2 * Real.pi * v₁), 1, θ₂ / (2 * Real.pi),
    σ * (4 * w / (2 * Real.pi * v₂)), -σ, hw, hb,
    fun A P => (thread_plateauMap_comp hb _ (4 * w) η₀ A P).symm, hs, hball, hc₁.ne', abs_one,
    hover', mul_ne_zero hσ0 hc₂.ne', by rw [abs_neg, hσ], hunder'⟩

end KauffmanSphere

end Skein
