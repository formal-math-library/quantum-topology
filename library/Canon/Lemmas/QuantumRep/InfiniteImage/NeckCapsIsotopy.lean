/-
The capped dumbbell: two bands round the holes `0` and `1`.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.NeckCapsRegion
import Canon.Lemmas.QuantumRep.InfiniteImage.NeckCapsSet

/-!
# The bands of the capped dumbbell

The capped dumbbell `Surface.StandardModel.neckCapped g` of the standard surface of genus
`g ≥ 2` consists of two closed curves, one round each of the holes `0` and `1`.  This file
shows that it is swept out by two bands of the region of the sheets, and that its lift to the
upper sheet is isotopic to the lift of two round annuli about the two holes.

Each of the two bands is given in the oval chart `Skein.TwoCentre.ovalChart` of its hole: it is
the annulus between the radii of `Surface.StandardModel.exists_neckCapped_radii`
(`Surface.StandardModel.iUnion_chartAnnulus_eq_neckCapped`), and the round annuli about the
holes are annuli of the same charts in the same regions
(`Surface.StandardModel.exists_region_neckCapped`).

## Main statements

* `Surface.StandardModel.exists_isStarRadii_neckCapped`: the capped dumbbell and the round
  annuli as annuli of the oval charts.
* `Surface.StandardModel.exists_bands_neckCapped`: the capped dumbbell is swept out by two
  bands of the region of the sheets, away from the centre of the hole `0`.
* `Surface.StandardModel.isotopicB_neckCapped_holeAnnulus`: its lift is isotopic to the lift of
  the round annuli.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Surface.StandardModel

open Skein Skein.PlanarAnnuli Skein.CircleBand Skein.TwoCentre Skein.TwoStrand

variable {g : ℕ}

/-- **The capped dumbbell and the round annuli in the oval charts.**  For `g ≥ 2` the two oval
charts about the holes `0` and `1` are charts of angle and radius on regions of the region of
the sheets, further than `3/2 ρ` from the centre of the hole `0`, in which the capped dumbbell
is the union of the annuli between two curves, the same in both charts, and the round annuli
between `8/5 ρ` and `9/5 ρ` about the hole `0` and between `6/5 ρ` and `7/5 ρ` about the
hole `1` are annuli between two curves as well. -/
theorem exists_isStarRadii_neckCapped (hg : 2 ≤ g) :
    ∃ (a b D₁ D₂ : Fin 2 → ℝ → ℝ) (r₁ r₂ : ℝ → ℝ),
      IsChartRegion (fun (i : Fin 2) (q : ℝ × ℝ × ℝ) =>
        ovalChart (neckCentre g : ℂ) (3 * holeRadius g) (2 * (i : ℝ) - 1) q.2) a b ∧
      IsStarRadii a b (fun _ => r₁) (fun _ => r₂) ∧ IsStarRadii a b D₁ D₂ ∧
      (∀ (i : Fin 2) (s R : ℝ), a i s < R → R < b i s →
        ovalChart (neckCentre g : ℂ) (3 * holeRadius g) (2 * (i : ℝ) - 1) (s, R) ∈
            sheetRegion g ∧
          3 / 2 * holeRadius g < ‖ovalChart (neckCentre g : ℂ) (3 * holeRadius g)
            (2 * (i : ℝ) - 1) (s, R) - (holeCentre g 0 : ℂ)‖) ∧
      ⋃ i : Fin 2, chartAnnulus
        (ovalChart (neckCentre g : ℂ) (3 * holeRadius g) (2 * (i : ℝ) - 1)) r₁ r₂ =
          neckCapped g ∧
      ⋃ i : Fin 2, chartAnnulus
        (ovalChart (neckCentre g : ℂ) (3 * holeRadius g) (2 * (i : ℝ) - 1)) (D₁ i) (D₂ i) =
          holeAnnulus g 0 (8 / 5) (9 / 5) ∪ holeAnnulus g 1 (6 / 5) (7 / 5) := by
  have hρ := holeRadius_pos (by omega : 0 < g)
  obtain ⟨r₁, r₂, hr₁, hr₂, pr₁, pr₂, h0, h12, hup, hcut, hiff⟩ := exists_neckCapped_radii hg
  have hcut' : ∀ s, curve s = -1 → r₂ s < (3 * holeRadius g) ^ 2 := fun s hs =>
    (hcut s hs).trans_le (sub_le_self _ (sq_nonneg _))
  have hset := iUnion_chartAnnulus_eq_neckCapped hg h0 hiff
  obtain ⟨a, b, D₁, D₂, hreg, hD, hb, ha, hΩ, hround⟩ :=
    exists_region_neckCapped hg hr₂ pr₂ hup hcut
  refine ⟨a, b, D₁, D₂, r₁, r₂, hreg, ⟨fun _ => hr₁, fun _ => hr₂, fun _ => pr₁, fun _ => pr₂,
    fun i s => ?_, fun _ => h12, hb⟩, hD, hΩ, hset, hround⟩
  refine ha i s (r₁ s) (h0 s) (fun hs => (h12 s).trans (hcut' s hs))
    (lt_norm_sub_of_mem_neckCapped hg ?_ i)
  rw [← hset]
  exact mem_iUnion.2 ⟨i, s, r₁ s, le_rfl, (h12 s).le, rfl⟩

/-- The capped dumbbell is swept out by two bands of the region of the sheets, further than
`3/2 ρ` from the centre of the hole `0`. -/
theorem exists_bands_neckCapped (hg : 2 ≤ g) :
    ∃ Ke : Fin 2 → ℝ × ℝ → ℂ, IsBandFamily 𝓘(ℝ, ℂ) Ke ∧ bandSet Ke = neckCapped g ∧
      (∀ i p, Ke i p ∈ sheetRegion g) ∧
      ∀ i p, 3 / 2 * holeRadius g < ‖Ke i p - (holeCentre g 0 : ℂ)‖ := by
  obtain ⟨a, b, D₁, D₂, r₁, r₂, hreg, hr, -, hΩ, hset, -⟩ := exists_isStarRadii_neckCapped hg
  have hF := isBandRadius_radiusBand hreg.contDiff_lower hreg.contDiff_upper
    hreg.periodic_lower hreg.periodic_upper hr
  refine ⟨_, hreg.isBandFamily_chartBand hF (u := 0) ⟨le_rfl, zero_le_one⟩, ?_,
    fun i p => (hΩ i p.1 _ (hF.lower_lt i p.1 p.2) (hF.lt_upper i p.1 p.2)).1,
    fun i p => (hΩ i p.1 _ (hF.lower_lt i p.1 p.2) (hF.lt_upper i p.1 p.2)).2⟩
  rw [← hset]
  exact hr.bandSet_chartBand hreg.contDiff_lower hreg.contDiff_upper hreg.periodic_lower
    hreg.periodic_upper _

/-- **The capped dumbbell is isotopic to two round annuli.**  Let `V` be an open subset of `ℝ³`
containing the points of the handlebody of genus `g ≥ 2` whose projection to the plane is
further than `3/2 ρ` from the centre of the hole `0`.  A framed link of `V` that is the lift to
the upper sheet of the capped dumbbell is isotopic in `V` to every framed link of `V` that is
the lift of the round annuli between `8/5 ρ` and `9/5 ρ` about the hole `0` and between
`6/5 ρ` and `7/5 ρ` about the hole `1`. -/
theorem isotopicB_neckCapped_holeAnnulus (hg : 2 ≤ g)
    {V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hV : {q | defect g q ≤ 0 ∧
      3 / 2 * holeRadius g < ‖planeProj q - (holeCentre g 0 : ℂ)‖} ⊆
        (V : Set (EuclideanSpace ℝ (Fin 3))))
    {Ne Lv : FramedLink (𝓡 3) V}
    (hNe : Subtype.val '' (Ne : Set V) = sheet g 1 '' neckCapped g)
    (hLv : Subtype.val '' (Lv : Set V) =
      sheet g 1 '' (holeAnnulus g 0 (8 / 5) (9 / 5) ∪ holeAnnulus g 1 (6 / 5) (7 / 5))) :
    Ne.IsotopicB Lv := by
  obtain ⟨a, b, D₁, D₂, r₁, r₂, hreg, hr, hD, hΩ, hset, hround⟩ :=
    exists_isStarRadii_neckCapped hg
  refine (bandIsotopic_sheet_chartAnnulus hreg hr hD (fun i _ s R h1 h2 => (hΩ i s R h1 h2).1)
    (fun i _ s R h1 h2 => ?_) ?_ ?_).isotopic
  · obtain ⟨hin, hoff⟩ := hΩ i s R h1 h2
    exact sheetChart_mem_of_lt_norm hV (p := (ovalChart (neckCentre g : ℂ) (3 * holeRadius g)
      (2 * (i : ℝ) - 1) (s, R), (1 : ℝ))) hin (by simp) hoff
  · rw [hNe, ← hset]
  · rw [hLv, ← hround]

end Surface.StandardModel
