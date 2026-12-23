/-
The capped dumbbell and its radii in the two-centre coordinate.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.NeckDumbbellBox
import Canon.Lemmas.Skein.TwoCentre.NeckCapped

/-!
# The capped dumbbell

For `g ≥ 2` the dumbbell `Surface.StandardModel.neckDumbbell g`, the picture of the curve `u`
of the standard surface, crosses the neck between the holes `0` and `1` in two horizontal
strips.  The twist about the neck turns its lift into a combination of itself and of the lift of
the picture in which the strips are cut along the slab `|x - x₀| ≤ 1 / (5 g)` and closed on both
sides by the planar turn-backs of `Skein.TwoStrand.turnBacks`: the capped dumbbell.

This file defines the capped dumbbell and describes it in the two-centre coordinate
`(z - x₀) ^ 2 - (3 ρ) ^ 2` about the centres of the two holes: on every ray of this coordinate
it is the interval between two smooth radii, which are the radii of the dumbbell away from the
slab and the radii of the turn-backs of `Skein.TwoCentre.exists_neckCappedRadii` near it.

## Main definitions and statements

* `Skein.TwoStrand.mem_image_turnBacks_iff`: the planar turn-backs about a centre.
* `Surface.StandardModel.neckCapped`: the capped dumbbell.
* `Surface.StandardModel.mem_neckCapped_iff`: its points.
* `Surface.StandardModel.exists_neckCapped_radii`: its radii in the two-centre coordinate.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.TwoStrand

/-- **The turn-backs in the plane**, moved to the centre `x₀`: the points `z` with
`8 μ ≤ |x - x₀| ≤ δ` whose rounded distance from the axis differs from the distance of the
centre lines of the legs by at most `w`, for `μ = 2 w`. -/
theorem mem_image_turnBacks_iff {h w μ δ : ℝ} (hμ : 0 < μ) (hw : μ = 2 * w) (hμh : 8 * μ ≤ h)
    {x₀ : ℝ} {z : ℂ} :
    z ∈ (fun p : EuclideanSpace ℝ (Fin 3) => (⟨x₀ + p 0, p 1⟩ : ℂ)) '' turnBacks h w μ δ ↔
      8 * μ ≤ |z.re - x₀| ∧ |z.re - x₀| ≤ δ ∧
        |legCentre h μ (z.re - x₀) - μ * smoothAbs (z.im / μ)| ≤ w := by
  rw [mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨-, h8, hδ, hgau⟩ := (mem_turnBacks_iff_of_eq hμ hw hμh).1 hp
    rw [legCentre_abs] at hgau
    simpa using ⟨h8, hδ, hgau⟩
  · rintro ⟨h8, hδ, hgau⟩
    refine ⟨!₂[z.re - x₀, z.im, 0],
      (mem_turnBacks_iff_of_eq hμ hw hμh).2 ⟨by simp, by simpa using h8, by simpa using hδ, ?_⟩,
      by apply Complex.ext <;> simp⟩
    rw [legCentre_abs]
    simpa using hgau

end Skein.TwoStrand

namespace Surface.StandardModel

open Skein Skein.PlanarAnnuli Skein.CircleBand Skein.TwoCentre Skein.TwoStrand

variable {g : ℕ}

/-- The capped dumbbell: the dumbbell with its part over `|x - x₀| ≤ 1 / (5 g)` replaced by
the planar turn-backs. -/
def neckCapped (g : ℕ) : Set ℂ :=
  neckDumbbell g \ {z | |z.re - neckCentre g| ≤ 1 / (5 * g)} ∪
    (fun p : EuclideanSpace ℝ (Fin 3) => (⟨neckCentre g + p 0, p 1⟩ : ℂ)) ''
      turnBacks (1 / (20 * g)) (1 / (1600 * g)) (1 / (800 * g)) (1 / (5 * g))

/-- The lengths of the capped dumbbell in terms of `μ = 1 / (800 g)`. -/
theorem neckCapped_lengths (hg : 0 < g) :
    (0 : ℝ) < 1 / (800 * g) ∧ (1 : ℝ) / (20 * g) = 40 * (1 / (800 * g)) ∧
      (1 : ℝ) / (1600 * g) = 1 / (800 * g) / 2 ∧ (1 : ℝ) / (5 * g) = 160 * (1 / (800 * g)) ∧
      3 * holeRadius g = 800 * (1 / (800 * g)) := by
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
  unfold holeRadius
  refine ⟨by positivity, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> norm_num

/-- **The points of the capped dumbbell**: the points of the dumbbell beyond the slab
`|x - x₀| ≤ 1 / (5 g)`, and in the slab the points of the turn-backs. -/
theorem mem_neckCapped_iff (hg : 0 < g) {z : ℂ} :
    z ∈ neckCapped g ↔ (z ∈ neckDumbbell g ∧ 1 / (5 * g) < |z.re - neckCentre g|) ∨
      (8 * (1 / (800 * g)) ≤ |z.re - neckCentre g| ∧ |z.re - neckCentre g| ≤ 1 / (5 * g) ∧
        |legCentre (1 / (20 * g)) (1 / (800 * g)) (z.re - neckCentre g) -
          1 / (800 * g) * smoothAbs (z.im / (1 / (800 * g)))| ≤ 1 / (1600 * g)) := by
  obtain ⟨hμ, eh, ew, eδ, -⟩ := neckCapped_lengths hg
  have hw : (1 : ℝ) / (800 * g) = 2 * (1 / (1600 * g)) := by rw [ew]; ring
  have hμh : 8 * (1 / (800 * (g : ℝ))) ≤ 1 / (20 * g) := by rw [eh]; linarith
  rw [neckCapped, mem_union, mem_sdiff, mem_ofPred_eq, not_le,
    mem_image_turnBacks_iff hμ hw hμh]

/-- **The radii of the capped dumbbell.**  For `g ≥ 2` there are smooth radii `0 < r₁ < r₂` of
period one, at most `18 ρ²` and less than `(3 ρ)² - (3/100 ρ)²` at the angle of the cut of the
oval charts, such that a point `z` off the centres of the holes `0` and `1`, with
`(z - x₀) ^ 2 - (3 ρ) ^ 2` of polar coordinates `(R, 2πs)`, lies on the capped dumbbell exactly
when `R` lies between `r₁ s` and `r₂ s`. -/
theorem exists_neckCapped_radii (hg : 2 ≤ g) :
    ∃ r₁ r₂ : ℝ → ℝ, ContDiff ℝ ∞ r₁ ∧ ContDiff ℝ ∞ r₂ ∧ (∀ s, r₁ (s + 1) = r₁ s) ∧
      (∀ s, r₂ (s + 1) = r₂ s) ∧ (∀ s, 0 < r₁ s) ∧ (∀ s, r₁ s < r₂ s) ∧
      (∀ s, r₂ s ≤ 18 * holeRadius g ^ 2) ∧
      (∀ s, curve s = -1 → r₂ s < (3 * holeRadius g) ^ 2 - (3 / 100 * holeRadius g) ^ 2) ∧
      ∀ (z : ℂ) (s R : ℝ), 0 < R →
        (z - (neckCentre g : ℂ)) ^ 2 = ((3 * holeRadius g : ℝ) : ℂ) ^ 2 + R * curve s →
        (z ∈ neckCapped g ↔ r₁ s ≤ R ∧ R ≤ r₂ s) := by
  have hg0 : 0 < g := by omega
  have hρ := holeRadius_pos hg0
  obtain ⟨hμ, eh, ew, eδ, ef⟩ := neckCapped_lengths hg0
  have hw : (1 : ℝ) / (800 * g) = 2 * (1 / (1600 * g)) := by rw [ew]; ring
  have hμh : 40 * (1 / (800 * (g : ℝ))) ≤ 1 / (20 * g) := by rw [eh]
  have hhf : 20 * (1 / (20 * (g : ℝ))) ≤ 3 * holeRadius g := by rw [eh, ef]; linarith
  have hδ : 34 * (1 / (800 * (g : ℝ))) ≤ 1 / (5 * g) := by rw [eδ]; linarith
  have e8 : 8 * (1 / (800 * (g : ℝ))) = 3 / 100 * holeRadius g := by linarith
  -- the edges of the dumbbell on the rays of the window
  have hwin : ∀ s, Real.cos (2 * Real.pi * s) < 0 →
      (3 * holeRadius g) ^ 2 * Real.sin (2 * Real.pi * s) ^ 2 < (8 * (1 / (800 * (g : ℝ)))) ^ 2 →
      neckInner g s = horizRadius (3 * holeRadius g) (1 / (20 * g) - 1 / (1600 * g))
          (2 * Real.pi * s) ∧
        neckOuter g s = horizRadius (3 * holeRadius g) (1 / (20 * g) + 1 / (1600 * g))
          (2 * Real.pi * s) := by
    intro s hc hs
    have hs' : Real.sin (2 * Real.pi * s) ^ 2 < (1 / 100) ^ 2 := by
      rw [e8] at hs
      have hρ2 : 0 < holeRadius g ^ 2 := by positivity
      nlinarith
    exact ⟨neckInner_eq_horizRadius hg hc hs', neckOuter_eq_horizRadius hg hc hs'⟩
  -- the box of the neck
  have hbox : ∀ (s R : ℝ) (W : ℂ), 0 < R →
      W ^ 2 = (R : ℂ) * Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I) +
        ((3 * holeRadius g : ℝ) : ℂ) ^ 2 →
      |W.re| ≤ 1 / (5 * g) →
      ((neckInner g s ≤ R ∧ R ≤ neckOuter g s) ↔ |(|W.im|) - 1 / (20 * g)| ≤ 1 / (1600 * g)) := by
    intro s R W hR hW hre
    have hz : ((neckCentre g : ℂ) + W - (neckCentre g : ℂ)) ^ 2 =
        ((3 * holeRadius g : ℝ) : ℂ) ^ 2 + R * curve s := by
      rw [add_sub_cancel_left, hW, curve_eq_exp]
      ring
    have e1 : ((neckCentre g : ℂ) + W).re - neckCentre g = W.re := by simp
    have e2 : ((neckCentre g : ℂ) + W).im = W.im := by simp
    rw [← mem_neckDumbbell_iff hg hR hz]
    constructor
    · intro hzD
      have h := abs_abs_im_sub_le_of_mem_neckDumbbell hg hzD (by rw [e1]; exact hre)
      rwa [e2] at h
    · intro him
      exact mem_neckDumbbell_of_abs_le hg (by rw [e1]; exact hre) (by rw [e2]; exact him)
  obtain ⟨r₁, r₂, hr₁, hr₂, pr₁, pr₂, hoff, hwinr, hiff⟩ :=
    exists_neckCappedRadii hμ hw hμh hhf hδ (contDiff_neckInner g) (contDiff_neckOuter g)
      (neckInner_add_one g) (neckOuter_add_one g) hwin hbox
  -- the core lies in the window
  have hcw : ∀ s, Real.cos (2 * Real.pi * s) ≤ 0 ∧
      (3 * holeRadius g) ^ 2 * Real.sin (2 * Real.pi * s) ^ 2 ≤
        (4 * (1 / (800 * (g : ℝ)))) ^ 2 →
      Real.cos (2 * Real.pi * s) < 0 ∧
        (3 * holeRadius g) ^ 2 * Real.sin (2 * Real.pi * s) ^ 2 <
          (8 * (1 / (800 * (g : ℝ)))) ^ 2 := by
    rintro s ⟨hc, hs⟩
    have hμ2 : 0 < (1 / (800 * (g : ℝ))) ^ 2 := by positivity
    refine ⟨lt_of_le_of_ne hc fun h0 => ?_, by nlinarith⟩
    have hcs := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
    rw [h0] at hcs
    rw [ef] at hs
    nlinarith
  have hpos : ∀ s, 0 < r₁ s ∧ r₁ s < r₂ s := by
    intro s
    by_cases hcore : Real.cos (2 * Real.pi * s) ≤ 0 ∧
        (3 * holeRadius g) ^ 2 * Real.sin (2 * Real.pi * s) ^ 2 ≤
          (4 * (1 / (800 * (g : ℝ)))) ^ 2
    · obtain ⟨hc, hs⟩ := hcw s hcore
      exact ⟨(hwinr s hc hs).1, (hwinr s hc hs).2.1⟩
    · obtain ⟨e1, e2⟩ := hoff s hcore
      rw [e1, e2]
      exact ⟨neckInner_pos hg s, neckInner_lt_neckOuter hg s⟩
  have hup : ∀ s, r₂ s ≤ 18 * holeRadius g ^ 2 := by
    intro s
    by_cases hcore : Real.cos (2 * Real.pi * s) ≤ 0 ∧
        (3 * holeRadius g) ^ 2 * Real.sin (2 * Real.pi * s) ^ 2 ≤
          (4 * (1 / (800 * (g : ℝ)))) ^ 2
    · obtain ⟨hc, hs⟩ := hcw s hcore
      have h1 := (hwinr s hc hs).2.2
      have h2 := vertRadius_le_neg_mul_cos (f := 3 * holeRadius g)
        (by positivity : (0 : ℝ) < 8 * (1 / (800 * (g : ℝ)))) hc hs.le
      have h3 := Real.neg_one_le_cos (2 * Real.pi * s)
      have hρ2 : 0 < holeRadius g ^ 2 := by positivity
      nlinarith
    · rw [(hoff s hcore).2]
      exact neckLevel_le hg0 s (by norm_num)
  have hcut : ∀ s, curve s = -1 →
      r₂ s < (3 * holeRadius g) ^ 2 - (3 / 100 * holeRadius g) ^ 2 := by
    intro s hs
    have hc : Real.cos (2 * Real.pi * s) = -1 := by
      rw [← curve_re, hs]
      simp
    have hsn : Real.sin (2 * Real.pi * s) = 0 := by
      rw [← curve_im, hs]
      simp
    have hμ2 : 0 < (8 * (1 / (800 * (g : ℝ)))) ^ 2 := by positivity
    have h1 := (hwinr s (by rw [hc]; norm_num) (by rw [hsn]; simpa using hμ2)).2.2
    rwa [vertRadius_of_cos_eq_neg_one _ (by positivity) hc, e8] at h1
  refine ⟨r₁, r₂, hr₁, hr₂, pr₁, pr₂, fun s => (hpos s).1, fun s => (hpos s).2, hup, hcut, ?_⟩
  intro z s R hR hz
  have hW : (z - (neckCentre g : ℂ)) ^ 2 =
      (R : ℂ) * Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I) +
        ((3 * holeRadius g : ℝ) : ℂ) ^ 2 := by
    rw [hz, curve_eq_exp]
    ring
  rw [mem_neckCapped_iff hg0, hiff s R _ hR hW, mem_neckDumbbell_iff hg hR hz]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero,
    and_assoc]

end Surface.StandardModel
