/-
Tapering a pair of bands which crosses a chart in a pair of strips about the axis.
-/
import Canon.Lemmas.Skein.TwoStrand.PairData
import Canon.Lemmas.Skein.PairPicture

/-!
# Tapering a pair of bands in a chart

A family of bands which crosses a chart in a pair of strips of constant half-width `w` about
the axis (`Skein.StripTube.IsPairPicture` with the data of `Skein.TwoStrand.pairCentre`,
`Skein.TwoStrand.pairWidth`) is joined by an isotopy of bands to a family which crosses the
chart in the pair with the same centre lines and the half-width `Skein.TwoStrand.taper w μ`:
thin, of half-width `μ / 2`, for `|y| ≤ 33 μ`, and unchanged for `34 μ ≤ |y|`.

* `Skein.TwoStrand.exists_pairTaper`
-/

open Set Function
open Complex (I exp)
open scoped Manifold ContDiff

noncomputable section

namespace Skein.TwoStrand

open StripTube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {IM : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {c : EuclideanSpace ℝ (Fin 3) → M} {c' : M → EuclideanSpace ℝ (Fin 3)}
  {Z : Set (EuclideanSpace ℝ (Fin 3))} {n : ℕ} {δ ρ : ℝ} {b : Fin n → ℝ × ℝ → M}
  {ι : Fin 2 → Fin n} {τ κ e : Fin 2 → ℝ}

/-- The half-width vectors of the tapered pair. -/
theorem ofReal_taper_div_mul_pairWidth {w : ℝ} (hw : 0 < w) (μ : ℝ) (Θ : ℝ → ℝ) :
    (fun (k : Fin 2) (y : ℝ) => ((taper w μ y / w : ℝ) : ℂ) * pairWidth (fun _ => w) Θ k y) =
      pairWidth (taper w μ) Θ := by
  funext k y
  rw [pairWidth, pairWidth, mul_left_comm, ← Complex.ofReal_mul, div_mul_cancel₀ _ hw.ne']

/-- **Tapering a pair of bands in a chart.**  Let the family of bands `b` cross the chart `c`
in a pair of strips of constant half-width `w`.  Then there is a family of bands `b₁` which
crosses the chart in the pair with the same centre lines and the half-width `taper w μ`, with
the same windows and the same cores, and agrees with `b` outside the image of the cylinder of
half-length `34 μ`;
the framed links swept out by `b` and by `b₁` are joined by an isotopy of bands. -/
theorem exists_pairTaper {R Θ : ℝ → ℝ} {w μ : ℝ}
    (P : IsPairPicture c δ ρ b ι τ κ e (pairCentre R Θ) (pairWidth (fun _ => w) Θ))
    (hb : IsBandFamily IM b) (hc : IsChartOn IM c c' Z) (hZ : cyl (Icc (-δ) δ) ρ ⊆ Z)
    (hw : 0 < w) (hμ : 0 < μ) (hμw : μ ≤ 2 * w) (hμδ : 34 * μ < δ) :
    ∃ b₁ : Fin n → ℝ × ℝ → M, IsBandFamily IM b₁ ∧
      IsPairPicture c δ ρ b₁ ι τ κ e (pairCentre R Θ) (pairWidth (taper w μ) Θ) ∧
      (∀ i s t, |t| ≤ 1 → b i (s, t) ∉ c '' cyl (Icc (-(34 * μ)) (34 * μ)) ρ →
        b₁ i (s, t) = b i (s, t)) ∧
      bandSet b₁ \ c '' cyl (Icc (-δ) δ) ρ = bandSet b \ c '' cyl (Icc (-δ) δ) ρ ∧
      (∀ i s, b₁ i (s, 0) = b i (s, 0)) ∧
      ∀ L L₁ : FramedLink IM M,
        (L : Set M) = bandSet b → (L₁ : Set M) = bandSet b₁ → L.BandIsotopic L₁ := by
  have hδ : 0 < δ := by nlinarith
  have htp : ∀ y, 0 < taper w μ y := fun y => by linarith [le_taper hμw y]
  obtain ⟨π, hπ, hper, hpos, hle, P₁, hone⟩ := P.exists_taper hb hc hZ hδ
    (r := fun y => taper w μ y / w) ((contDiff_taper w μ).div_const w)
    (fun y => div_pos (htp y) hw) (fun y => (div_le_one hw).2 (taper_le hμw y)) hμδ
    (fun y hy => by rw [taper_of_le_abs hμ hy, div_self hw.ne'])
  rw [ofReal_taper_div_mul_pairWidth hw] at P₁
  have hsub : c '' cyl (Icc (-(34 * μ)) (34 * μ)) ρ ⊆ c '' cyl (Icc (-δ) δ) ρ :=
    image_mono fun p hp => ⟨Icc_subset_Icc (by linarith) hμδ.le hp.1, hp.2⟩
  refine ⟨taperBand π b, hb.taperBand hπ hper hpos hle, P₁, fun i s t ht hx => ?_, ?_,
    fun i s => by rw [taperBand_apply, mul_zero],
    fun L L₁ hL hL₁ => FramedLink.bandIsotopic_taperBand hb hπ hper hpos hle hL hL₁⟩
  · rw [taperBand_apply, hone i s t ht hx, one_mul]
  · ext x
    constructor
    · rintro ⟨⟨i, s, t, ht, rfl⟩, hx⟩
      refine ⟨⟨i, s, π i s * t, ?_, rfl⟩, hx⟩
      rw [abs_mul, abs_of_pos (hpos i s)]
      exact (mul_le_of_le_one_right (hpos i s).le ht).trans (hle i s)
    · rintro ⟨⟨i, s, t, ht, rfl⟩, hx⟩
      have h1 : π i s = 1 := hone i s t ht fun hmem => hx (hsub hmem)
      exact ⟨⟨i, s, t, ht, by rw [taperBand_apply, h1, one_mul]⟩, hx⟩

end Skein.TwoStrand
