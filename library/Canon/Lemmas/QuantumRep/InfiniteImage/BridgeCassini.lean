/-
The round annuli about the holes `0` and `1` of the standard surface are isotopic to the ovals
of the two-centre coordinate.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.ChartAnnuli
import Canon.Lemmas.QuantumRep.InfiniteImage.TwoCentreRegion
import Canon.Lemmas.Skein.TwoCentre.Cassini

/-!
# The annuli of `v` as ovals of the two-centre coordinate

Let `x₀` be the point half-way between the centres `c₀`, `c₁` of the holes `0` and `1` of the
standard surface of genus `g ≥ 2`, and `f = 3 ρ` their distance from `x₀`.  The two-centre
coordinate `ζ = (z - x₀)² - f²` is the product of the differences of `z` and the two centres.
The curves `|ζ| = R`, `7 ρ² < R < 9 ρ²`, are pairs of ovals, one round each of the two holes,
lying in the region over which the surface has two sheets.  This file joins the lifts to the
upper sheet of round annuli about the two centres to the lifts of the annuli between such
ovals, by the moving chart `Skein.TwoCentre.cassiniChart`.

## Main statements

* `Surface.StandardModel.cassiniChart_mem_sheetRegion`: the moving chart stays in the region of
  the sheets.
* `Surface.StandardModel.bandIsotopic_cassiniChart`: two framed links that are the lifts of
  annuli of the chart at the time `0` and at the time `1`, in the region `7 ρ² < R < 9 ρ²`, are
  joined by an isotopy of bands.
* `Surface.StandardModel.bandIsotopic_holeAnnuli_cassini`: the lift of the round annuli of `v`
  is joined by an isotopy of bands to the lift of the annuli `36/5 ρ² ≤ |ζ| ≤ 42/5 ρ²`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Surface.StandardModel

open Skein Skein.PlanarAnnuli Skein.CircleBand Skein.TwoCentre

variable {g : ℕ}

/-- The centres of the holes `0` and `1` are the points `x₀ ∓ 3 ρ`. -/
theorem holeCentre_eq_neckCentre_add (hg : 0 < g) (i : Fin 2) :
    holeCentre g i = neckCentre g + (2 * ((i : ℕ) : ℝ) - 1) * (3 * holeRadius g) := by
  fin_cases i
  · simp only [holeCentre_zero hg, Nat.cast_zero]
    ring
  · simp only [holeCentre_one hg, Nat.cast_one]
    ring

/-- **The moving chart stays in the region of the sheets.**  For `g ≥ 2` the points of the
moving charts about the centres of the holes `0` and `1` with radius `R` between `7 ρ²` and
`9 ρ²` lie, at every time, in the region over which the standard surface has two sheets. -/
theorem cassiniChart_mem_sheetRegion (hg : 2 ≤ g) (i : Fin 2) (u s : ℝ) {R : ℝ}
    (h1 : 7 * holeRadius g ^ 2 < R) (h2 : R < 9 * holeRadius g ^ 2) :
    cassiniChart (neckCentre g) (3 * holeRadius g) (2 * ((i : ℕ) : ℝ) - 1) (u, s, R) ∈
      sheetRegion g := by
  have hg0 : 0 < g := by omega
  have hρ := holeRadius_pos hg0
  have hf : 0 < 3 * holeRadius g := by linarith
  have hR : |R| < (3 * holeRadius g) ^ 2 := by
    rw [abs_lt]
    constructor <;> nlinarith
  have hlt := norm_cassiniChart_sub_lt hf (abs_sign i) (neckCentre g) u s hR
  have hgt := lt_norm_cassiniChart_sub hf (abs_sign i) (neckCentre g) u s
    (R := R) (by nlinarith)
  rw [← holeCentre_eq_neckCentre_add hg0 i] at hlt hgt
  set z := cassiniChart (neckCentre g) (3 * holeRadius g) (2 * ((i : ℕ) : ℝ) - 1) (u, s, R)
  have hd01 : (holeCentre g 1 : ℂ) - (holeCentre g 0 : ℂ) = ((6 * holeRadius g : ℝ) : ℂ) := by
    rw [holeCentre_zero hg0, holeCentre_one hg0]
    push_cast
    ring
  have hn6 : ‖((6 * holeRadius g : ℝ) : ℂ)‖ = 6 * holeRadius g := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  refine mem_sheetRegion.2 ?_
  fin_cases i
  · dsimp only at hlt hgt
    have h3 : ‖((6 * holeRadius g : ℝ) : ℂ)‖ ≤
        ‖z - (holeCentre g 0 : ℂ)‖ + ‖z - (holeCentre g 1 : ℂ)‖ := by
      have := norm_sub_le (z - (holeCentre g 0 : ℂ)) (z - (holeCentre g 1 : ℂ))
      rwa [sub_sub_sub_cancel_left, hd01] at this
    have h4 : ‖z - (neckCentre g : ℂ)‖ ≤ ‖z - (holeCentre g 0 : ℂ)‖ + 3 * holeRadius g := by
      have e : z - (neckCentre g : ℂ) =
          z - (holeCentre g 0 : ℂ) - ((3 * holeRadius g : ℝ) : ℂ) := by
        rw [holeCentre_zero hg0]
        push_cast
        ring
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hf]
    rw [hn6] at h3
    exact profile_pos_of_two_centre hg (by linarith) (by linarith) (by linarith)
  · dsimp only at hlt hgt
    have h3 : ‖((6 * holeRadius g : ℝ) : ℂ)‖ ≤
        ‖z - (holeCentre g 0 : ℂ)‖ + ‖z - (holeCentre g 1 : ℂ)‖ := by
      have := norm_sub_le (z - (holeCentre g 0 : ℂ)) (z - (holeCentre g 1 : ℂ))
      rwa [sub_sub_sub_cancel_left, hd01] at this
    have h4 : ‖z - (neckCentre g : ℂ)‖ ≤ ‖z - (holeCentre g 1 : ℂ)‖ + 3 * holeRadius g := by
      have e : z - (neckCentre g : ℂ) =
          z - (holeCentre g 1 : ℂ) + ((3 * holeRadius g : ℝ) : ℂ) := by
        rw [holeCentre_one hg0]
        push_cast
        ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hf]
    rw [hn6] at h3
    exact profile_pos_of_two_centre hg (by linarith) (by linarith) (by linarith)

/-- The moving charts about the centres of the holes `0` and `1` are charts of angle and radius
on the region `7 ρ² < R < 9 ρ²`. -/
theorem isChartRegion_cassiniChart_holes (hg : 0 < g) :
    IsChartRegion
      (fun i : Fin 2 => cassiniChart (neckCentre g) (3 * holeRadius g) (2 * ((i : ℕ) : ℝ) - 1))
      (fun _ _ => 7 * holeRadius g ^ 2) fun _ _ => 9 * holeRadius g ^ 2 := by
  have hρ := holeRadius_pos hg
  exact isChartRegion_cassiniChart (by linarith) (neckCentre g) (fun _ => contDiff_const)
    (fun _ => contDiff_const) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => by nlinarith)
    (fun _ _ => by positivity) (fun _ _ => by nlinarith)

/-- **Annuli of the moving chart at the times `0` and `1` lift to isotopic links.**  Let
`g ≥ 2` and let `U` be an open subset of `ℝ³` containing the standard surface of genus `g`.
Two framed links of `U` that are the lifts to the upper sheet of annuli of the moving charts
about the centres of the holes `0` and `1`, between curves of radii `r₁ i < r₂ i` in the charts
at the time `0` for the one and `R₁ i < R₂ i` in the charts at the time `1` for the other, all
radii between `7 ρ²` and `9 ρ²`, are joined by an isotopy of bands of `U`. -/
theorem bandIsotopic_cassiniChart (hg : 2 ≤ g)
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hU : Surface.standard g ⊆ (U : Set (EuclideanSpace ℝ (Fin 3))))
    {r₁ r₂ R₁ R₂ : Fin 2 → ℝ → ℝ}
    (hr : IsStarRadii (fun _ _ => 7 * holeRadius g ^ 2) (fun _ _ => 9 * holeRadius g ^ 2) r₁ r₂)
    (hR : IsStarRadii (fun _ _ => 7 * holeRadius g ^ 2) (fun _ _ => 9 * holeRadius g ^ 2) R₁ R₂)
    {N N' : FramedLink (𝓡 3) U}
    (hN : Subtype.val '' (N : Set U) = sheet g 1 '' ⋃ i : Fin 2, chartAnnulus
      (fun p : ℝ × ℝ => cassiniChart (neckCentre g) (3 * holeRadius g)
        (2 * ((i : ℕ) : ℝ) - 1) (0, p)) (r₁ i) (r₂ i))
    (hN' : Subtype.val '' (N' : Set U) = sheet g 1 '' ⋃ i : Fin 2, chartAnnulus
      (fun p : ℝ × ℝ => cassiniChart (neckCentre g) (3 * holeRadius g)
        (2 * ((i : ℕ) : ℝ) - 1) (1, p)) (R₁ i) (R₂ i)) :
    N.BandIsotopic N' :=
  bandIsotopic_sheet_chartAnnulus (isChartRegion_cassiniChart_holes (by omega)) hr hR
    (fun i u s _ h1 h2 => cassiniChart_mem_sheetRegion hg i u s h1 h2)
    (fun i u s _ h1 h2 =>
      sheet_mem_of_standard_subset hU (cassiniChart_mem_sheetRegion hg i u s h1 h2)) hN hN'

/-- **The annuli of `v` are isotopic to ovals of the two-centre coordinate.**  Let `g ≥ 2` and
let `U` be an open subset of `ℝ³` containing the standard surface of genus `g`.  A framed link
of `U` that is the lift to the upper sheet of the round annuli of `v`, about the centres of the
holes `0` and `1`, is joined by an isotopy of bands of `U` to every framed link of `U` that is
the lift of the two annuli `36/5 ρ² ≤ |ζ| ≤ 42/5 ρ²`, `ζ = (z - x₀)² - (3 ρ)²`, given in the
oval charts round the two holes. -/
theorem bandIsotopic_holeAnnuli_cassini (hg : 2 ≤ g)
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hU : Surface.standard g ⊆ (U : Set (EuclideanSpace ℝ (Fin 3))))
    {N N' : FramedLink (𝓡 3) U}
    (hN : Subtype.val '' (N : Set U) = sheet g 1 '' holeAnnuli g)
    (hN' : Subtype.val '' (N' : Set U) = sheet g 1 '' ⋃ i : Fin 2, chartAnnulus
      (ovalChart (neckCentre g) (3 * holeRadius g) (2 * (i : ℝ) - 1))
      (fun _ => 36 / 5 * holeRadius g ^ 2) fun _ => 42 / 5 * holeRadius g ^ 2) :
    N.BandIsotopic N' := by
  have hg0 : 0 < g := by omega
  have hρ := holeRadius_pos hg0
  have hf : 0 < 3 * holeRadius g := by linarith
  have hrad : IsStarRadii (fun (_ : Fin 2) (_ : ℝ) => 7 * holeRadius g ^ 2)
      (fun _ _ => 9 * holeRadius g ^ 2) (fun _ _ => 36 / 5 * holeRadius g ^ 2)
      fun _ _ => 42 / 5 * holeRadius g ^ 2 :=
    isStarRadii_const (ρ₁ := fun _ => 36 / 5 * holeRadius g ^ 2)
      (ρ₂ := fun _ => 42 / 5 * holeRadius g ^ 2) (fun _ _ => by nlinarith)
      (fun _ => by nlinarith) (fun _ _ => by nlinarith)
  refine bandIsotopic_cassiniChart hg hU hrad hrad ?_ ?_
  · rw [hN]
    congr 1
    ext w
    simp only [mem_iUnion]
    refine exists_congr fun i => ?_
    rw [chartAnnulus_cassiniChart_zero hf (neckCentre g) (abs_sign i) (by positivity),
      ← holeCentre_eq_neckCentre_add hg0 i,
      show 36 / 5 * holeRadius g ^ 2 / (2 * (3 * holeRadius g)) = 6 / 5 * holeRadius g by
        field_simp; ring,
      show 42 / 5 * holeRadius g ^ 2 / (2 * (3 * holeRadius g)) = 7 / 5 * holeRadius g by
        field_simp; ring]
    rfl
  · rw [hN']
    congr 1
    refine iUnion_congr fun i => ?_
    rw [chartAnnulus_cassiniChart_one hf (neckCentre g) _ (fun _ => by nlinarith)
      (fun _ => by nlinarith)]

end Surface.StandardModel
