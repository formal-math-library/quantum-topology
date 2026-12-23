/-
Bands run through with a width profile.
-/
import Canon.Lemmas.Skein.BandProfile

/-!
# Bands made thinner along part of their length

The bands of a family may be made thinner along part of their length: if `π i` is a smooth
function of period `1` with values in `(0, 1]`, the maps `(s, t) ↦ b i (s, π i s * t)` sweep out
the parts of the bands `b i` of width `π i` about their cores.  They form a family of bands
again, and the framed link which they sweep out is joined to the given one by an isotopy of
bands, along which the widths shrink linearly.

## Main definitions and results

* `Skein.taperBand π b`: the bands `b i` run through with the widths `π i`.
* `Skein.IsBandFamily.taperBand`: they form a family of bands.
* `Skein.FramedLink.bandIsotopic_taperBand`: the isotopy of bands from the given framed link.
-/

open Set

open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- The bands of a family run through with the widths `π i`: the `i`-th band is
`(s, t) ↦ b i (s, π i s * t)`. -/
def taperBand (π : Fin n → ℝ → ℝ) (b : Fin n → ℝ × ℝ → M) (i : Fin n) (p : ℝ × ℝ) : M :=
  b i (p.1, π i p.1 * p.2)

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- The value of a tapered band: the transverse parameter is multiplied by the width at the
lengthwise parameter. -/
theorem taperBand_apply (π : Fin n → ℝ → ℝ) (b : Fin n → ℝ × ℝ → M) (i : Fin n) (s t : ℝ) :
    taperBand π b i (s, t) = b i (s, π i s * t) :=
  rfl

/-- The bands of a family, run through with smooth widths of period `1` with values in
`(0, 1]`, form a family of bands. -/
theorem IsBandFamily.taperBand {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    {π : Fin n → ℝ → ℝ} (hπ : ∀ i, ContDiff ℝ ∞ (π i)) (hper : ∀ i x, π i (x + 1) = π i x)
    (hpos : ∀ i x, 0 < π i x) (hle : ∀ i x, π i x ≤ 1) : IsBandFamily I (taperBand π b) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hb
  have habs : ∀ i s (t : ℝ), |t| ≤ 1 → |π i s * t| ≤ 1 := fun i s t ht => by
    rw [abs_mul, abs_of_pos (hpos i s)]
    exact (mul_le_of_le_one_right (hpos i s).le ht).trans (hle i s)
  have hint : ∀ i s (k : ℤ), π i (s + k) = π i s := fun i s k => by
    have h := (show Function.Periodic (π i) 1 from hper i).int_mul k s
    rwa [mul_one] at h
  refine ⟨fun i => (h1 i).comp (contDiff_widthProfile (hπ i)).contMDiff, fun i s t => ?_,
    fun i s t ht => ?_, fun i j s t s' t' ht ht' heq => ?_, fun i s t ht => ?_⟩
  · rw [taperBand_apply, taperBand_apply, hper i s]
    exact h2 i s _
  · exact injective_mfderiv_comp_widthProfile (h1 i) (hπ i) (s, t) (hpos i s).ne'
      (h3 i s (π i s * t) (habs i s t ht))
  · rw [taperBand_apply, taperBand_apply] at heq
    obtain ⟨hij, htt, k, hk⟩ := h4 i j s (π i s * t) s' (π j s' * t') (habs i s t ht)
      (habs j s' t' ht') heq
    subst hij
    rw [hk, hint i s k] at htt
    exact ⟨rfl, mul_left_cancel₀ (hpos i s).ne' htt, k, hk⟩
  · rw [taperBand_apply]
    exact h5 i s (π i s * t) (habs i s t ht)

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- Running through the bands with the constant width `1` changes nothing. -/
theorem taperBand_one (b : Fin n → ℝ × ℝ → M) : taperBand (fun _ _ => 1) b = b := by
  funext i p
  simp [taperBand]

/-- A framed link is joined by an isotopy of bands to the framed link swept out by its bands run
through with smooth widths of period `1` with values in `(0, 1]`: the widths shrink
linearly. -/
theorem FramedLink.bandIsotopic_taperBand {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    {π : Fin n → ℝ → ℝ} (hπ : ∀ i, ContDiff ℝ ∞ (π i)) (hper : ∀ i x, π i (x + 1) = π i x)
    (hpos : ∀ i x, 0 < π i x) (hle : ∀ i x, π i x ≤ 1) {L L' : FramedLink I M}
    (hL : (L : Set M) = bandSet b) (hL' : (L' : Set M) = bandSet (taperBand π b)) :
    L.BandIsotopic L' := by
  refine ⟨n, fun u => taperBand (fun i x => (1 - u) + u * π i x) b, fun i => ?_, fun u hu => ?_,
    ?_, ?_⟩
  · have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
        (p.2.1, ((1 - p.1) + p.1 * π i p.2.1) * p.2.2) :=
      (contDiff_fst.comp contDiff_snd).prodMk
        (((contDiff_const.sub contDiff_fst).add
          (contDiff_fst.mul ((hπ i).comp (contDiff_fst.comp contDiff_snd)))).mul
          (contDiff_snd.comp contDiff_snd))
    exact (hb.1 i).comp h1.contMDiff
  · refine hb.taperBand (fun i => contDiff_const.add (contDiff_const.mul (hπ i)))
      (fun i x => by rw [hper i x]) (fun i x => ?_) fun i x => ?_
    · rcases hu.1.eq_or_lt with h0 | h0
      · rw [← h0]
        norm_num
      · have := mul_pos h0 (hpos i x)
        linarith [hu.2]
    · have := mul_le_mul_of_nonneg_left (hle i x) hu.1
      linarith
  · rw [hL]
    simp [taperBand_one]
  · rw [hL']
    simp

end Skein
