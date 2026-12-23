/-
The two ends of a smooth family of bands are isotopic framed links.
-/
import Canon.Lemmas.Skein.Cable

/-!
# The ends of a smooth family of bands

A family of bands `F u : ℝ × ℝ → M`, smooth in the time `u` jointly with the two variables of
the band and an embedded annulus for every time `1 ≤ u ≤ 2`, is an isotopy of framed knots.  The
framed knots swept out by its two ends `F 1` and `F 2` are isotopic.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The framed knots swept out by the two ends of a smooth family of bands over the times from
`1` to `2` are joined by an isotopy of bands. -/
theorem FramedLink.bandIsotopic_ofSet_of_band_family [T2Space M] [IsManifold I ∞ M]
    {F : ℝ → ℝ × ℝ → M}
    (hF : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => F q.1 q.2)
    (hband : ∀ u ∈ Set.Icc (1 : ℝ) 2, IsBandFamily I fun _ : Fin 1 => F u) :
    (FramedLink.ofSet I (bandSet fun _ : Fin 1 => F 1)).BandIsotopic
      (FramedLink.ofSet I (bandSet fun _ : Fin 1 => F 2)) := by
  have h1 : (1 : ℝ) ∈ Set.Icc (1 : ℝ) 2 := ⟨le_rfl, by norm_num⟩
  have h2 : (2 : ℝ) ∈ Set.Icc (1 : ℝ) 2 := ⟨by norm_num, le_rfl⟩
  have hshift : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => ((q.1 + 1, q.2) : ℝ × ℝ × ℝ) :=
    (contDiff_fst.add contDiff_const).prodMk contDiff_snd
  refine ⟨1, fun u _ => F (u + 1), fun _ => hF.comp hshift.contMDiff, fun u hu => ?_, ?_, ?_⟩
  · exact hband (u + 1) ⟨by linarith [hu.1], by linarith [hu.2]⟩
  · rw [FramedLink.coe_ofSet_bandSet (hband 1 h1)]
    show (bandSet fun _ : Fin 1 => F 1) = bandSet fun _ : Fin 1 => F (0 + 1)
    rw [zero_add]
  · rw [FramedLink.coe_ofSet_bandSet (hband 2 h2)]
    show (bandSet fun _ : Fin 1 => F 2) = bandSet fun _ : Fin 1 => F (1 + 1)
    rw [one_add_one_eq_two]

/-- The framed knots swept out by the two ends of a smooth family of bands over the times from
`1` to `2` are isotopic. -/
theorem FramedLink.isotopicB_ofSet_of_band_family [T2Space M] [IsManifold I ∞ M] {F : ℝ → ℝ × ℝ → M}
    (hF : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => F q.1 q.2)
    (hband : ∀ u ∈ Set.Icc (1 : ℝ) 2, IsBandFamily I fun _ : Fin 1 => F u) :
    (FramedLink.ofSet I (bandSet fun _ : Fin 1 => F 1)).IsotopicB
      (FramedLink.ofSet I (bandSet fun _ : Fin 1 => F 2)) :=
  (FramedLink.bandIsotopic_ofSet_of_band_family hF hband).isotopic

end Skein

end
