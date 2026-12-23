/-
The total linking integral of the standard unlink with flat and turned bands.
-/
import Canon.Lemmas.Skein.TwistLinking
import Canon.Lemmas.Skein.FramedSkein.LinkingInvariance

/-!
# The total linking integral of the standard framed unlink

The flat bands about the circles of the standard unlink of `ℝ³` lie in one plane, so their total
linking integral vanishes; with one flat band replaced by the band which makes one right-handed
turn about its circle, the total linking integral is `4π`.

* `Skein.totalLinkingIntegral_flatBands`, `Skein.totalLinkingIntegral_update_flatBands`: the two
  values.
* `Skein.isBandFamily_finZero`: the empty family is a family of bands, with total linking
  integral `0` (`Skein.totalLinkingIntegral_finZero`).
* `Skein.contMDiff_segment`: the straight segment between two families of smooth maps into a
  normed space is a smooth one-parameter family.
-/

open Set

open scoped Manifold ContDiff

noncomputable section

namespace Skein

open GaussLinking KauffmanSphere Unlink

open KauffmanSphere (E3)

/-- The flat bands about the circles of the standard unlink have total linking integral `0`. -/
theorem totalLinkingIntegral_flatBands (n : ℕ) : totalLinkingIntegral (flatBands n) = 0 := by
  rw [totalLinkingIntegral]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  exact gaussLinking_eq_zero_of_coplanar (k := 0)
    (fun s => by simp [edgeCurve, flatBands, twistBand_apply, unlinkCentre, Knot.coords3_apply])
    (fun s => by simp [edgeCurve, flatBands, twistBand_apply, unlinkCentre, Knot.coords3_apply])

/-- The flat bands about the circles of the standard unlink, one of them replaced by the band
which makes one right-handed turn about its circle, have total linking integral `4π`. -/
theorem totalLinkingIntegral_update_flatBands (n : ℕ) (i : Fin n) :
    totalLinkingIntegral (Function.update (flatBands n) i (turnedBand i)) = 4 * Real.pi := by
  have h : IsFramingTwistAt (Manifold.Orientation.euclidean 3) (flatBands n) i (turnedBand i) :=
    ⟨isBandFamily_flatBands n, isBandFamily_update_flatBands n i,
      ⟨id, strictMono_id, fun s => turnedBand_zero n i s⟩,
      ⟨_, n, _, isBandFamily_flatBands n, rfl⟩,
      ⟨_, n, _, isBandFamily_update_flatBands n i, rfl⟩, rfl, rfl,
      isFramingTwist_update_flatBands n i rfl rfl⟩
  rw [totalLinkingIntegral_update_of_isFramingTwistAt h, totalLinkingIntegral_flatBands, zero_add]

section Empty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

/-- The empty family is a family of bands. -/
theorem isBandFamily_finZero (b : Fin 0 → ℝ × ℝ → M) : IsBandFamily I b :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

end Empty

/-- The empty family of bands has total linking integral `0`. -/
theorem totalLinkingIntegral_finZero (b : Fin 0 → ℝ × ℝ → E3) : totalLinkingIntegral b = 0 := by
  simp [totalLinkingIntegral]

/-- The straight segment between two families of smooth maps into a normed space is a smooth
one-parameter family. -/
theorem contMDiff_segment {n : ℕ} {b b' : Fin n → ℝ × ℝ → E3}
    (hb : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E3) ∞ (b i))
    (hb' : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E3) ∞ (b' i)) (i : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E3) ∞ fun p : ℝ × ℝ × ℝ =>
      (fun (u : ℝ) (i : Fin n) (q : ℝ × ℝ) => (1 - u) • b i q + u • b' i q) p.1 i p.2 := by
  rw [contMDiff_iff_contDiff]
  have h1 : ContDiff ℝ ∞ (b i) := contMDiff_iff_contDiff.1 (hb i)
  have h2 : ContDiff ℝ ∞ (b' i) := contMDiff_iff_contDiff.1 (hb' i)
  exact ((contDiff_const.sub contDiff_fst).smul (h1.comp contDiff_snd)).add
    (contDiff_fst.smul (h2.comp contDiff_snd))

end Skein
