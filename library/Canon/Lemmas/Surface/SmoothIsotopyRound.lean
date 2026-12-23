/-
A moving isotopy between the two round circles about the puncture of the punctured half-plane.
-/
import Canon.Lemmas.Surface.SmoothPrimitive
import Canon.Lemmas.SurfaceDiagram.RoundAnnulus
import Canon.Lemmas.Skein.BandLevelSlide

/-!
# An isotopy between concentric round circles

In the half-plane without the point `(2, 0)` the round circles of radii `1` and `1 / 2` about the
puncture are smoothly isotopic, by an isotopy that moves the points of the surface: the circles
are two levels strictly inside a band, the annulus swept out by the round circles of radii
`3 / (3 + 2 T + T ^ 2)` for `-1 / 2 ≤ T ≤ 3 / 2`, and an isotopy supported in the band slides
one level onto the other (`Skein.IsBandFamily.exists_isotopy_level`).

## Main results

* `Skein.SurfaceDiagram.PuncturedPlane.isBandFamily_roundBand`: the band about the two circles.
* `Surface.PuncturedPlane.smoothIsotopic_core_halfCircle`: the two circles are smoothly
  isotopic.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.SurfaceDiagram.PuncturedPlane

/-- Above the level `-1` the radius determines the level. -/
theorem injOn_levelRadius_Ioi : Set.InjOn levelRadius (Set.Ioi (-1 : ℝ)) := by
  intro t ht t' ht' h
  unfold levelRadius at h
  rw [div_eq_div_iff (levelRadius_den_pos t).ne' (levelRadius_den_pos t').ne'] at h
  have h1 : (t - t') * (2 + t + t') = 0 := by linarith
  rcases mul_eq_zero.1 h1 with h2 | h2
  · linarith
  · linarith [Set.mem_Ioi.1 ht, Set.mem_Ioi.1 ht']

/-- The radius has a non-zero derivative at each level `t > -1`. -/
theorem exists_hasDerivAt_levelRadius_of_lt {t : ℝ} (ht : -1 < t) :
    ∃ d : ℝ, d ≠ 0 ∧ HasDerivAt levelRadius d t := by
  have hden : HasDerivAt (fun t : ℝ => 3 + 2 * t + t ^ 2) (2 + 2 * t) t := by
    have h1 : HasDerivAt (fun t : ℝ => 3 + 2 * t) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2).const_add 3
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    exact h1.add h2
  have h := (hasDerivAt_const t (3 : ℝ)).div hden (levelRadius_den_pos t).ne'
  refine ⟨_, ?_, h⟩
  have hpos := levelRadius_den_pos t
  have hnum : (0 : ℝ) * (3 + 2 * t + t ^ 2) - 3 * (2 + 2 * t) ≠ 0 := by
    have : (0 : ℝ) * (3 + 2 * t + t ^ 2) - 3 * (2 + 2 * t) < 0 := by nlinarith
    exact this.ne
  exact div_ne_zero hnum (pow_ne_zero 2 hpos.ne')

/-- The band about the round circles of radii `1` and `1 / 2` about the puncture, as a map of
the plane into the punctured half-plane: the level `t` is the round circle of radius
`levelRadius (t + 1 / 2)`, so that the two circles are the levels `-1 / 2` and `1 / 2`. -/
def roundBand (q : ℝ × ℝ) : surface :=
  annulusMap (q.1, q.2 + 1 / 2)

/-- The band is a smooth map into the punctured half-plane. -/
theorem contMDiff_roundBand : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ roundBand :=
  contMDiff_annulusMap.comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_const)).contMDiff

/-- The level `t` of the band is the round circle of radius `levelRadius (t + 1 / 2)` about the
puncture. -/
theorem range_roundBand (t : ℝ) :
    (Set.range fun s => roundBand (s, t)) =
      {x : surface | (x.1.1 0 - 2) ^ 2 + x.1.1 1 ^ 2 = levelRadius (t + 1 / 2) ^ 2} :=
  range_annulusMap (t + 1 / 2)

/-- On the strip `ℝ × [-1, 1]` the band is injective modulo the period. -/
theorem eq_of_roundBand_eq {s s' t t' : ℝ} (ht : |t| ≤ 1) (ht' : |t'| ≤ 1)
    (h : roundBand (s, t) = roundBand (s', t')) : t = t' ∧ ∃ k : ℤ, s' = s + k := by
  have h1 : t + 1 / 2 ∈ Set.Ioi (-1 : ℝ) := by
    rw [Set.mem_Ioi]
    linarith [(abs_le.1 ht).1]
  have h2 : t' + 1 / 2 ∈ Set.Ioi (-1 : ℝ) := by
    rw [Set.mem_Ioi]
    linarith [(abs_le.1 ht').1]
  obtain ⟨h3, h4⟩ := eq_of_roundAnnulus_eq 2 0 levelRadius_pos levelRadius_le_two
    injOn_levelRadius_Ioi h1 h2 (congrArg Subtype.val h)
  exact ⟨by linarith, h4⟩

/-- The differential of the band is injective at the points of the strip `ℝ × [-1, 1]`. -/
theorem injective_mfderiv_roundBand (s : ℝ) {t : ℝ} (ht : |t| ≤ 1) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) roundBand (s, t)) := by
  have ht' : -1 < t + 1 / 2 := by linarith [(abs_le.1 ht).1]
  obtain ⟨d, hd0, hd⟩ := exists_hasDerivAt_levelRadius_of_lt ht'
  have hd' : HasDerivAt (fun t : ℝ => levelRadius (t + 1 / 2)) d t := hd.comp_add_const t (1 / 2)
  refine injective_mfderiv_of_subtype_val contMDiff_roundBand ?_
  exact injective_mfderiv_roundAnnulus 2 0 (ρ := fun t : ℝ => levelRadius (t + 1 / 2))
    (fun t => levelRadius_pos _) (fun t => levelRadius_le_two _)
    (contDiff_levelRadius.comp (contDiff_id.add contDiff_const)) s hd' hd0

/-- The band about the two round circles is a family of one band of the punctured half-plane. -/
theorem isBandFamily_roundBand : IsBandFamily (𝓡∂ 2) (fun _ : Fin 1 => roundBand) :=
  ⟨fun _ => contMDiff_roundBand, fun _ s t => annulusMap_add_one s (t + 1 / 2),
    fun _ s _ ht => injective_mfderiv_roundBand s ht,
    fun i j _ _ _ _ ht ht' h => ⟨Subsingleton.elim i j, eq_of_roundBand_eq ht ht' h⟩,
    fun _ s _ ht => Surface.isInteriorPoint_of_injective_mfderiv contMDiff_roundBand
      (injective_mfderiv_roundBand s ht)⟩

end Skein.SurfaceDiagram.PuncturedPlane

namespace Surface.PuncturedPlane

open Skein Skein.SurfaceDiagram Skein.SurfaceDiagram.PuncturedPlane

/-- The round circles of radii `1` and `1 / 2` about the puncture of the punctured half-plane are
smoothly isotopic: an isotopy of the surface, supported in a band about the two circles, slides
the first onto the second. -/
theorem smoothIsotopic_core_halfCircle :
    SmoothIsotopic (Subtype.val ⁻¹' Circle.circle 0 : Set surface)
      {x : surface | (x.1.1 0 - 2) ^ 2 + x.1.1 1 ^ 2 = 1 / 4} := by
  obtain ⟨Φ, h1, h0, hΦ⟩ := isBandFamily_roundBand.exists_isotopy_level
    (fun _ => -(1 / 2)) (fun _ => 1 / 2) (fun _ => by norm_num [abs_lt])
    (fun _ => by norm_num [abs_lt])
  refine ⟨Φ, h1, h0, ?_⟩
  have h := hΦ 0
  have e0 : (Set.range fun s : ℝ => roundBand (s, -(1 / 2))) =
      (Subtype.val ⁻¹' Circle.circle 0 : Set surface) := by
    rw [range_roundBand, show -(1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, levelRadius_zero]
    ext x
    show (x.1.1 0 - 2) ^ 2 + x.1.1 1 ^ 2 = 1 ^ 2 ↔ (x.1.1 0 - 2) ^ 2 + (x.1.1 1 - 0) ^ 2 = 1
    rw [sub_zero, one_pow]
  have e1 : (Set.range fun s : ℝ => roundBand (s, 1 / 2)) =
      {x : surface | (x.1.1 0 - 2) ^ 2 + x.1.1 1 ^ 2 = 1 / 4} := by
    rw [range_roundBand, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, levelRadius_one]
    ext x
    show (x.1.1 0 - 2) ^ 2 + x.1.1 1 ^ 2 = (1 / 2) ^ 2 ↔ (x.1.1 0 - 2) ^ 2 + x.1.1 1 ^ 2 = 1 / 4
    norm_num
  rw [← e0, ← e1]
  exact h

end Surface.PuncturedPlane
