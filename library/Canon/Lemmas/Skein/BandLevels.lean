/-
Levels of the bands of a surface: smooth simple closed curves, pairwise disjoint, any two levels
of one band cobounding a smooth annulus.
-/
import Canon.Surface.SmoothPrimitive
import Canon.Lemmas.Manifold.CurveCrossings
import Canon.Lemmas.Skein.CurveClassProduct
import Canon.Lemmas.Skein.SubBand

/-!
# Levels of the bands of a surface

A band of a surface `F` is one of the maps `b i : ℝ × ℝ → F` of a family of bands
(`Skein.IsBandFamily`); its level `t`, for `|t| ≤ 1`, is the closed curve `s ↦ b i (s, t)`.

## Main definitions and results

* `Skein.bandLevel b t`: the level `t` of the band `b`, as a subset of the surface.

* `Skein.isSmoothSimpleClosedCurve_bandLevel`: every level of a band is a smooth simple closed
  curve.
* `Skein.disjoint_bandLevel`: two levels of a family of bands meet only if they are the same
  level of the same band.
* `Skein.coboundSmoothAnnulus_bandLevel`: two different levels of a band cobound a smooth
  annulus, the part of the band between them.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

open Surface

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The level `t` of a band of the surface: the closed curve `s ↦ b (s, t)`, as a subset. -/
def bandLevel (b : ℝ × ℝ → F) (t : ℝ) : Set F :=
  range fun s => b (s, t)

/-- Every level of a band of the surface is a smooth simple closed curve. -/
theorem isSmoothSimpleClosedCurve_bandLevel {n : ℕ} {b : Fin n → ℝ × ℝ → F}
    (hb : IsBandFamily (𝓡∂ 2) b) (i : Fin n) {t : ℝ} (ht : |t| ≤ 1) :
    IsSmoothSimpleClosedCurve (bandLevel (b i) t) :=
  ⟨fun s => b i (s, t), hb.contMDiff_level i t, hb.periodic_level i t,
    fun s => Manifold.clm_real_injective_of_ne_zero (E := EuclideanSpace ℝ (Fin 2))
      (hb.mfderiv_level_ne_zero i ht s),
    fun s s' h => (hb.2.2.2.1 i i s t s' t ht ht h).2.2, fun s => hb.2.2.2.2 i s t ht, rfl⟩

omit [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- Two levels of a family of bands meet only if they are the same level of the
same band. -/
theorem disjoint_bandLevel {n : ℕ} {b : Fin n → ℝ × ℝ → F} (hb : IsBandFamily (𝓡∂ 2) b)
    {i j : Fin n} {t t' : ℝ} (ht : |t| ≤ 1) (ht' : |t'| ≤ 1) (h : i ≠ j ∨ t ≠ t') :
    Disjoint (bandLevel (b i) t) (bandLevel (b j) t') := by
  rw [Set.disjoint_left]
  rintro _ ⟨s, rfl⟩ ⟨s', hs'⟩
  obtain ⟨hij, htt, -⟩ := hb.2.2.2.1 i j s t s' t' ht ht' hs'.symm
  exact h.elim (fun h => h hij) fun h => h htt

/-- Two different levels of a band cobound a smooth annulus. -/
theorem coboundSmoothAnnulus_bandLevel {n : ℕ} {b : Fin n → ℝ × ℝ → F}
    (hb : IsBandFamily (𝓡∂ 2) b) (i : Fin n) {t t' : ℝ} (ht : |t| ≤ 1) (ht' : |t'| ≤ 1)
    (h : t ≠ t') : CoboundSmoothAnnulus (bandLevel (b i) t) (bandLevel (b i) t') := by
  have hr : t' - t ≠ 0 := sub_ne_zero.2 h.symm
  -- the levels between the two given ones lie in the band
  have hW : ∀ u ∈ Icc (0 : ℝ) 1, |t + (t' - t) * u| ≤ 1 := by
    intro u hu
    rw [abs_le] at ht ht' ⊢
    have h0 := mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 ht.1)
    have h1 := mul_nonneg hu.1 (sub_nonneg.2 ht'.1)
    have h2 := mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 ht.2)
    have h3 := mul_nonneg hu.1 (sub_nonneg.2 ht'.2)
    constructor <;> linarith
  have hinj : ∀ s u s' u', u ∈ Icc (0 : ℝ) 1 → u' ∈ Icc (0 : ℝ) 1 →
      b i (widthAffine t (t' - t) (s, u)) = b i (widthAffine t (t' - t) (s', u')) →
      u = u' ∧ ∃ k : ℤ, s' = s + k := by
    intro s u s' u' hu hu' e
    obtain ⟨-, h2, h3⟩ := hb.2.2.2.1 i i s _ s' _ (hW u hu) (hW u' hu') e
    exact ⟨mul_left_cancel₀ hr (add_left_cancel h2), h3⟩
  refine ⟨fun q => b i (widthAffine t (t' - t) q),
    (hb.1 i).comp (contDiff_widthAffine t (t' - t)).contMDiff, fun s u => hb.2.1 i s _,
    fun s u hu => injective_mfderiv_comp_widthAffine (hb.1 i) t hr (s, u)
      (hb.2.2.1 i s _ (hW u hu)), ?_, ?_, ?_⟩
  · intros
    exact hinj _ _ _ _ ‹_› ‹_› ‹_›
  · simp [bandLevel]
  · simp [bandLevel]

end Skein
