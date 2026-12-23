/-
The capped ovals: one band round the first two holes.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgeOvals
import Canon.Lemmas.QuantumRep.InfiniteImage.LoopAnnuli
import Canon.Lemmas.Skein.TwoCentre.CappedScale
import Canon.Lemmas.Skein.TwoCentre.LoopOvals

/-!
# The capped ovals

For `g ≥ 2` the two ovals of `Surface.StandardModel.ovalBand` round the holes `0` and `1` of
the standard surface cross the bridge between the holes in two vertical strips.  The bridge
twist turns their lift into a combination of itself and of the lift of the picture in which the
strips are cut at the box `|y| ≤ 1 / (10 g)`, `|x - x₀| ≤ 1 / (5 g)` and joined by the planar
turn-backs of `Skein.TwoStrand.turnBacks`.  This file shows that the new picture is one band
round both holes, whose lift is isotopic to the lift of the round annulus of `u`.

The band is given in the loop chart `Skein.TwoCentre.loopChart` about the centres of the two
holes: it is the annulus between two smooth radii.  These are found for any two ovals round
the two holes which cross the box in two vertical strips of half-width `w ≤ 1 / (800 g)` about
the lines `|x - x₀| = 3 / (20 g)`, with the turn-backs of width `2 w`: the radii of the ovals
are first glued to radii of the loop chart (`Skein.TwoCentre.exists_loopRadii`), and these are
then capped near the box (`Skein.TwoCentre.exists_cappedRadii_of_le`).

## Main statements

* `Surface.StandardModel.exists_cappedRadii_of_ovalRadii`: the two radii, and the set between
  them, for any two ovals which are straight strips in the box.
* `Surface.StandardModel.exists_cappedOvalRadii`: the case of the ovals of
  `Surface.StandardModel.ovalBand`.
* `Surface.StandardModel.exists_bridgeCaps`: the band of the capped ovals, in the region of the
  sheets, with the set it sweeps out and the isotopy of its lift to the lift of the annulus
  of `u`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Surface.StandardModel

open Skein Skein.PlanarAnnuli Skein.CircleBand Skein.TwoCentre Skein.TwoStrand

variable {g : ℕ}

/-- **The radii of two capped ovals.**  Let `ρ₁ i < ρ₂ i` be smooth radii of the oval charts
about the centres of the holes `0` and `1`, between `71/10 ρ²` and `18 ρ²`, which at the angles
`2πs` with `1 + cos (2πs) < 1/500` are the radii at which the rays cross the vertical lines at
the distances `3 / (20 g) + w` and `3 / (20 g) - w` from `x₀`, where `0 < w ≤ 1 / (800 g)`.
Then there are smooth radii `r₁ < r₂` of the loop chart such that the annulus between them is
the union of the two ovals with the box `|y| ≤ 1 / (10 g)`, `|x - x₀| ≤ 1 / (5 g)` removed and
the planar turn-backs of width `2 w` put in. -/
theorem exists_cappedRadii_of_ovalRadii (hg : 2 ≤ g) {w : ℝ} (hw : 0 < w)
    (hw' : w ≤ 1 / (800 * g)) {ρ₁ ρ₂ : Fin 2 → ℝ → ℝ} (h₁ : ∀ i, ContDiff ℝ ∞ (ρ₁ i))
    (h₂ : ∀ i, ContDiff ℝ ∞ (ρ₂ i)) (p₁ : ∀ i s, ρ₁ i (s + 1) = ρ₁ i s)
    (p₂ : ∀ i s, ρ₂ i (s + 1) = ρ₂ i s) (hlow : ∀ i s, 71 / 10 * holeRadius g ^ 2 < ρ₁ i s)
    (h12 : ∀ i s, ρ₁ i s < ρ₂ i s) (hup : ∀ i s, ρ₂ i s ≤ 18 * holeRadius g ^ 2)
    (hwin : ∀ i s, 1 + Real.cos (2 * Real.pi * s) < 1 / 500 →
      ρ₁ i s = vertRadius (3 * holeRadius g) (3 / (20 * g) + w) (2 * Real.pi * s) ∧
      ρ₂ i s = vertRadius (3 * holeRadius g) (3 / (20 * g) - w) (2 * Real.pi * s)) :
    ∃ r₁ r₂ : ℝ → ℝ, ContDiff ℝ ∞ r₁ ∧ ContDiff ℝ ∞ r₂ ∧ (∀ s, r₁ (s + 1) = r₁ s) ∧
      (∀ s, r₂ (s + 1) = r₂ s) ∧ (∀ s, 71 / 10 * holeRadius g ^ 2 < r₁ s) ∧
      (∀ s, r₁ s < r₂ s) ∧ (∀ s, r₂ s ≤ 18 * holeRadius g ^ 2) ∧
      (∀ s, curve (2 * s) = -1 → (3 * holeRadius g) ^ 2 + (16 * w) ^ 2 < r₁ s) ∧
      chartAnnulus (loopChart (neckCentre g) (3 * holeRadius g)) r₁ r₂ =
        (⋃ i : Fin 2, chartAnnulus
            (ovalChart (neckCentre g) (3 * holeRadius g) (2 * (i : ℝ) - 1)) (ρ₁ i) (ρ₂ i)) \
            {z | |z.im| ≤ 1 / (10 * g) ∧ |z.re - neckCentre g| ≤ 1 / (5 * g)} ∪
          (fun p : EuclideanSpace ℝ (Fin 3) => (⟨neckCentre g + p 1, p 0⟩ : ℂ)) ''
            turnBacks (3 / (20 * g)) w (2 * w) (1 / (10 * g)) := by
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  have hρ := holeRadius_pos (by omega : 0 < g)
  have hρ2 : 0 < holeRadius g ^ 2 := by positivity
  -- the scale `ν` of the box and the width `μ` of the turn-backs
  set ν : ℝ := 3 / 400 * holeRadius g with hνdef
  have hν : 0 < ν := by positivity
  have ef : 3 * holeRadius g = 400 * ν := by
    rw [hνdef]
    ring
  have eν : (1 : ℝ) / (400 * g) = ν := by
    rw [hνdef, holeRadius]
    field_simp
  have eh : (3 : ℝ) / (20 * g) = 60 * ν := by
    rw [hνdef, holeRadius]
    field_simp
    norm_num
  have eδ : (1 : ℝ) / (10 * g) = 40 * ν := by
    rw [hνdef, holeRadius]
    field_simp
    norm_num
  have eb : (1 : ℝ) / (5 * g) = 80 * ν := by
    rw [hνdef, holeRadius]
    field_simp
    norm_num
  have ew : (1 : ℝ) / (800 * g) = ν / 2 := by
    rw [hνdef, holeRadius]
    field_simp
    norm_num
  obtain ⟨μ, rfl⟩ : ∃ μ, w = μ / 2 := ⟨2 * w, by ring⟩
  have hμ : 0 < μ := by linarith
  have hμν : μ ≤ ν := by
    rw [ew] at hw'
    linarith
  have e2w : 2 * (μ / 2) = μ := by ring
  have e16 : (16 * (μ / 2)) ^ 2 = (8 * μ) ^ 2 := by ring
  rw [eh, eδ, eb, ef, e2w, e16]
  rw [eh, ef] at hwin
  have hf : (0 : ℝ) < 400 * ν := by positivity
  have eα : ∀ s, 4 * Real.pi * s = 2 * Real.pi * (2 * s) := fun s => by ring
  -- the radii of the ovals in the loop chart
  obtain ⟨o₁, o₂, ho₁, ho₂, ho₁per, ho₂per, hsome, hboth, hG1, hG2⟩ :=
    exists_loopRadii (neckCentre g : ℂ) (400 * ν) h₁ h₂ p₁ p₂ (η := 1 / 500) (by norm_num)
      (fun s hs => ⟨((hwin 0 s hs).1).trans ((hwin 1 s hs).1).symm,
        ((hwin 0 s hs).2).trans ((hwin 1 s hs).2).symm⟩)
  have ho : ∀ s, 1 + Real.cos (4 * Real.pi * s) < 1 / 500 →
      o₁ s = vertRadius (400 * ν) (60 * ν + μ / 2) (4 * Real.pi * s) ∧
        o₂ s = vertRadius (400 * ν) (60 * ν - μ / 2) (4 * Real.pi * s) := by
    intro s hs
    have h := hwin 0 (2 * s) (by rw [← eα]; exact hs)
    rw [(hboth s 0 hs).1, (hboth s 0 hs).2, eα]
    exact h
  obtain ⟨r₁, r₂, hr₁, hr₂, hr₁per, hr₂per, hro, hcore, hcut, hiff⟩ :=
    exists_cappedRadii_of_le hμ hμν ho₁ ho₁per ho₂ ho₂per ho
  have hr₁low : ∀ s, 71 / 10 * holeRadius g ^ 2 < r₁ s := by
    intro s
    by_cases hs : 1 + Real.cos (4 * Real.pi * s) ≤ 1 / 1000
    · have h1 := (hcore s hs).1
      have h2 : (60 * ν + μ / 2) ^ 2 ≤ (121 / 2 * ν) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      rw [hνdef] at h1 h2
      nlinarith
    · obtain ⟨i, hi, -⟩ := hsome s
      rw [(hro s (not_le.1 hs)).1, hi]
      exact hlow i (2 * s)
  have hr₁₂ : ∀ s, r₁ s < r₂ s := by
    intro s
    by_cases hs : 1 + Real.cos (4 * Real.pi * s) ≤ 1 / 1000
    · exact (hcore s hs).2.1
    · obtain ⟨i, hi1, hi2⟩ := hsome s
      rw [(hro s (not_le.1 hs)).1, (hro s (not_le.1 hs)).2, hi1, hi2]
      exact h12 i (2 * s)
  have hr₂up : ∀ s, r₂ s ≤ 18 * holeRadius g ^ 2 := by
    intro s
    by_cases hs : 1 + Real.cos (4 * Real.pi * s) ≤ 1 / 1000
    · have h1 := (hcore s hs).2.2
      have h2 := Real.neg_one_le_cos (4 * Real.pi * s)
      rw [← ef] at h1
      nlinarith
    · obtain ⟨i, -, hi2⟩ := hsome s
      rw [(hro s (not_le.1 hs)).2, hi2]
      exact hup i (2 * s)
  have hcut' : ∀ s, curve (2 * s) = -1 → (400 * ν) ^ 2 + (8 * μ) ^ 2 < r₁ s := by
    intro s hs
    refine hcut s ?_
    rw [eα, ← curve_re, hs]
    simp
  refine ⟨r₁, r₂, hr₁, hr₂, hr₁per, hr₂per, hr₁low, hr₁₂, hr₂up, hcut', ?_⟩
  have hre : ∀ z : ℂ, (z - (neckCentre g : ℂ)).re = z.re - neckCentre g := fun z => by simp
  have him : ∀ z : ℂ, (z - (neckCentre g : ℂ)).im = z.im := fun z => by simp
  -- the points of the loop chart between the two radii
  have hz_iff : ∀ s R : ℝ, 0 < R → ((r₁ s ≤ R ∧ R ≤ r₂ s) ↔
      (o₁ s ≤ R ∧ R ≤ o₂ s ∧
        ¬(|(loopChart (neckCentre g) (400 * ν) (s, R)).im| ≤ 40 * ν ∧
          |(loopChart (neckCentre g) (400 * ν) (s, R)).re - neckCentre g| ≤ 80 * ν)) ∨
      (8 * μ < |(loopChart (neckCentre g) (400 * ν) (s, R)).im| ∧
        |(loopChart (neckCentre g) (400 * ν) (s, R)).im| ≤ 40 * ν ∧
        |legCentre (60 * ν) μ |(loopChart (neckCentre g) (400 * ν) (s, R)).im| -
          μ * smoothAbs (((loopChart (neckCentre g) (400 * ν) (s, R)).re - neckCentre g) /
            μ)| ≤ μ / 2)) := by
    intro s R hR
    have h := hiff s R _ hR (loopChart_sub_sq_exp (neckCentre g : ℂ) (400 * ν) s R)
    rwa [hre, him] at h
  have hμh : 8 * μ ≤ 60 * ν := by linarith
  ext z
  constructor
  · rintro ⟨s, R, hR1, hR2, rfl⟩
    have hR : 0 < R := lt_of_lt_of_le (lt_trans (by positivity) (hr₁low s)) hR1
    rcases (hz_iff s R hR).1 ⟨hR1, hR2⟩ with ⟨ho1, ho2, hbox⟩ | hcap
    · refine Or.inl ⟨?_, hbox⟩
      rw [mem_iUnion]
      have hW := loopChart_sub_sq_exp (neckCentre g : ℂ) (400 * ν) s R
      have hne := re_ne_zero_of_le_strip_of_le hμ hμν (fun s hs => (ho s hs).2) hR hW ho2
      obtain ⟨i, hi, hi1, hi2⟩ := hG1 s R hR hne
      exact ⟨i, 2 * s, R, hi1 ▸ ho1, hi2 ▸ ho2, hi.symm⟩
    · exact Or.inr ((mem_image_turnBacks_iff hμ hμh (neckCentre g)).2 hcap)
  · rintro (⟨hzK, hzbox⟩ | hzcap)
    · rw [mem_iUnion] at hzK
      obtain ⟨i, σ, R, hR1, hR2, rfl⟩ := hzK
      have hR : 0 < R := lt_of_lt_of_le (lt_trans (by positivity) (hlow i σ)) hR1
      obtain ⟨s, hs, hs1, hs2⟩ := hG2 i σ R hR
      have h := (hz_iff s R hR).2 (Or.inl ⟨hs1 ▸ hR1, hs2 ▸ hR2, by rw [hs]; exact hzbox⟩)
      exact ⟨s, R, h.1, h.2, hs.symm⟩
    · obtain ⟨h8, him', hcap⟩ :=
        (mem_image_turnBacks_iff hμ hμh (neckCentre g)).1 hzcap
      have hne : (z - (neckCentre g : ℂ)) ^ 2 ≠ ((400 * ν : ℝ) : ℂ) ^ 2 := by
        intro h
        have h3 := congrArg norm h
        rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hf,
          sq_norm_sub_ofReal] at h3
        have h4 := abs_re_le_of_abs_legCentre_sub_le (W := ⟨z.re - neckCentre g, z.im⟩) hμ
          hμh hcap
        have h5 : (z.re - neckCentre g) ^ 2 ≤ (60 * ν + μ / 2) ^ 2 :=
          sq_le_sq' (by linarith [(abs_le.1 h4).1]) (abs_le.1 h4).2
        have h6 : z.im ^ 2 ≤ (40 * ν) ^ 2 :=
          sq_le_sq' (by linarith [(abs_le.1 him').1]) (abs_le.1 him').2
        have h7 : (60 * ν + μ / 2) ^ 2 ≤ (121 / 2 * ν) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        nlinarith
      obtain ⟨s, R, hR, rfl⟩ := exists_loopChart_eq (neckCentre g : ℂ) hne
      have h := (hz_iff s R hR).2 (Or.inr ⟨h8, him', hcap⟩)
      exact ⟨s, R, h.1, h.2, rfl⟩

/-- **The radii of the capped ovals.**  For `g ≥ 2` there are smooth radii `r₁ < r₂` of the
loop chart about the centres of the holes `0` and `1` such that the annulus between them is the
set swept out by the two ovals with the box `|y| ≤ 1 / (10 g)`, `|x - x₀| ≤ 1 / (5 g)` removed
and the planar turn-backs put in.  The inner radius is more than `71/10 ρ²`, and more than
`(3 ρ)² + 9/2500 ρ²` at the angles of the cut of the loop chart; the outer radius is at most
`18 ρ²`. -/
theorem exists_cappedOvalRadii (hg : 2 ≤ g) :
    ∃ r₁ r₂ : ℝ → ℝ, ContDiff ℝ ∞ r₁ ∧ ContDiff ℝ ∞ r₂ ∧ (∀ s, r₁ (s + 1) = r₁ s) ∧
      (∀ s, r₂ (s + 1) = r₂ s) ∧ (∀ s, 71 / 10 * holeRadius g ^ 2 < r₁ s) ∧
      (∀ s, r₁ s < r₂ s) ∧ (∀ s, r₂ s ≤ 18 * holeRadius g ^ 2) ∧
      (∀ s, curve (2 * s) = -1 →
        (3 * holeRadius g) ^ 2 + 9 / 2500 * holeRadius g ^ 2 < r₁ s) ∧
      chartAnnulus (loopChart (neckCentre g) (3 * holeRadius g)) r₁ r₂ =
        bandSet (ovalBand g) \
            {z | |z.im| ≤ 1 / (10 * g) ∧ |z.re - neckCentre g| ≤ 1 / (5 * g)} ∪
          (fun p : EuclideanSpace ℝ (Fin 3) => (⟨neckCentre g + p 1, p 0⟩ : ℂ)) ''
            turnBacks (3 / (20 * g)) (1 / (800 * g)) (1 / (400 * g)) (1 / (10 * g)) := by
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  have hstar := isStarRadii_ovalInner_ovalOuter hg
  -- in the window the ovals are the strips of half-width `1 / (800 g)`
  have hwin : ∀ (_ : Fin 2) (s : ℝ), 1 + Real.cos (2 * Real.pi * s) < 1 / 500 →
      ovalInner g s = vertRadius (3 * holeRadius g) (3 / (20 * g) + 1 / (800 * g))
        (2 * Real.pi * s) ∧
      ovalOuter g s = vertRadius (3 * holeRadius g) (3 / (20 * g) - 1 / (800 * g))
        (2 * Real.pi * s) := by
    intro _ s hs
    have e1 : (3 : ℝ) / (20 * g) + 1 / (800 * g) = 363 / 800 * holeRadius g := by
      rw [holeRadius]
      field_simp
      norm_num
    have e2 : (3 : ℝ) / (20 * g) - 1 / (800 * g) = 357 / 800 * holeRadius g := by
      rw [holeRadius]
      field_simp
      norm_num
    rw [ovalInner, ovalOuter, ovalCut_of_le hs.le, e1, e2, sub_self, zero_mul, zero_add,
      one_mul, zero_mul, zero_add, one_mul]
    exact ⟨rfl, rfl⟩
  obtain ⟨r₁, r₂, hr₁, hr₂, hr₁per, hr₂per, hr₁low, hr₁₂, hr₂up, hcut, hset⟩ :=
    exists_cappedRadii_of_ovalRadii hg (w := 1 / (800 * g)) (by positivity) le_rfl
      (ρ₁ := fun _ => ovalInner g) (ρ₂ := fun _ => ovalOuter g) hstar.contDiff_inner
      hstar.contDiff_outer hstar.periodic_inner hstar.periodic_outer hstar.lower_lt hstar.lt
      (fun i s => (hstar.lt_upper i s).le.trans (ovalUpper_le hg s)) hwin
  refine ⟨r₁, r₂, hr₁, hr₂, hr₁per, hr₂per, hr₁low, hr₁₂, hr₂up, fun s hs => ?_, ?_⟩
  · have h := hcut s hs
    have e : (16 * (1 / (800 * (g : ℝ)))) ^ 2 = 9 / 2500 * holeRadius g ^ 2 := by
      rw [holeRadius]
      field_simp
      norm_num
    rwa [e] at h
  · have e : 2 * (1 / (800 * (g : ℝ))) = 1 / (400 * g) := by
      field_simp
      norm_num
    rw [hset, bandSet_ovalBand hg, e]

/-- **The capped ovals.**  For `g ≥ 2` there is a band of the region of the sheets which sweeps
out the two ovals with the box `|y| ≤ 1 / (10 g)`, `|x - x₀| ≤ 1 / (5 g)` removed and the planar
turn-backs put in, and whose lift to the upper sheet is isotopic to the lift of the round
annulus of `u`, in every open set containing the standard surface. -/
theorem exists_bridgeCaps (hg : 2 ≤ g) :
    ∃ Ke : Fin 1 → ℝ × ℝ → ℂ, IsBandFamily 𝓘(ℝ, ℂ) Ke ∧ (∀ i p, Ke i p ∈ sheetRegion g) ∧
      bandSet Ke = bandSet (ovalBand g) \
          {z | |z.im| ≤ 1 / (10 * g) ∧ |z.re - neckCentre g| ≤ 1 / (5 * g)} ∪
        (fun p : EuclideanSpace ℝ (Fin 3) => (⟨neckCentre g + p 1, p 0⟩ : ℂ)) ''
          turnBacks (3 / (20 * g)) (1 / (800 * g)) (1 / (400 * g)) (1 / (10 * g)) ∧
      ∀ {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))},
        Surface.standard g ⊆ (U : Set (EuclideanSpace ℝ (Fin 3))) →
        ∀ {Ne Nu : FramedLink (𝓡 3) U},
          Subtype.val '' (Ne : Set U) = sheet g 1 '' bandSet Ke →
          Subtype.val '' (Nu : Set U) = sheet g 1 '' neckAnnulus g → Ne.BandIsotopic Nu := by
  have hρ := holeRadius_pos (by omega : 0 < g)
  have hρ2 : 0 < holeRadius g ^ 2 := by positivity
  obtain ⟨r₁, r₂, hr₁, hr₂, hr₁per, hr₂per, hr₁low, hr₁₂, hr₂le, hcut, hset⟩ :=
    exists_cappedOvalRadii hg
  have hf : ∀ {c : ℝ}, 3 < c → |3 * holeRadius g| < c * holeRadius g := fun {c} hc => by
    rw [abs_of_pos (by positivity)]
    nlinarith
  have hr₂up : ∀ s, r₂ s <
      circleRadius (3 * holeRadius g) (26 / 5 * holeRadius g) (4 * Real.pi * s) := fun s => by
    have h1 := sq_sub_sq_le_circleRadius (hf (show (3 : ℝ) < 26 / 5 by norm_num))
      (4 * Real.pi * s)
    have h2 := hr₂le s
    nlinarith
  have hα : ContDiff ℝ ∞ fun s : ℝ => 4 * Real.pi * s := contDiff_const.mul contDiff_id
  have hcper : ∀ (P s : ℝ), circleRadius (3 * holeRadius g) P (4 * Real.pi * (s + 1)) =
      circleRadius (3 * holeRadius g) P (4 * Real.pi * s) := fun P s => by
    rw [show 4 * Real.pi * (s + 1) = 4 * Real.pi * s + 2 * Real.pi + 2 * Real.pi by ring,
      circleRadius_add_two_pi, circleRadius_add_two_pi]
  -- the region of the loop chart
  set a : Fin 1 → ℝ → ℝ := fun _ s => r₁ s - 9 / 2500 * holeRadius g ^ 2 with hadef
  set b : Fin 1 → ℝ → ℝ := fun _ s =>
    circleRadius (3 * holeRadius g) (6 * holeRadius g) (4 * Real.pi * s) with hbdef
  have h26 : ∀ s, circleRadius (3 * holeRadius g) (26 / 5 * holeRadius g) (4 * Real.pi * s) <
      circleRadius (3 * holeRadius g) (11 / 2 * holeRadius g) (4 * Real.pi * s) := fun s =>
    circleRadius_lt_circleRadius (hf (by norm_num)) (by linarith) _
  have h11 : ∀ s, circleRadius (3 * holeRadius g) (11 / 2 * holeRadius g) (4 * Real.pi * s) <
      circleRadius (3 * holeRadius g) (6 * holeRadius g) (4 * Real.pi * s) := fun s =>
    circleRadius_lt_circleRadius (hf (by norm_num)) (by linarith) _
  have hreg : IsChartRegion (fun (_ : Fin 1) (q : ℝ × ℝ × ℝ) =>
      loopChart (neckCentre g) (3 * holeRadius g) q.2) a b :=
    isChartRegion_loopChart _ _ (fun _ => hr₁.sub contDiff_const)
      (fun _ => contDiff_circleRadius_comp (hf (by norm_num)) hα)
      (fun _ s => by simp only [hadef, hr₁per]) (fun _ s => hcper _ s)
      (fun _ s => by
        have := hr₁₂ s
        have := hr₂up s
        have := h26 s
        have := h11 s
        simp only [hadef, hbdef]
        linarith)
      (fun _ s => by
        have := hr₁low s
        simp only [hadef]
        linarith)
      (fun _ s hs => by
        have := hcut s hs
        simp only [hadef]
        linarith)
  have hr : IsStarRadii a b (fun _ => r₁) fun _ => r₂ :=
    ⟨fun _ => hr₁, fun _ => hr₂, fun _ => hr₁per, fun _ => hr₂per,
      fun _ s => by simp only [hadef]; linarith,
      fun _ s => hr₁₂ s, fun _ s => (hr₂up s).trans ((h26 s).trans (h11 s))⟩
  have hR : IsStarRadii a b
      (fun _ s => circleRadius (3 * holeRadius g) (26 / 5 * holeRadius g) (4 * Real.pi * s))
      fun _ s => circleRadius (3 * holeRadius g) (11 / 2 * holeRadius g) (4 * Real.pi * s) :=
    ⟨fun _ => contDiff_circleRadius_comp (hf (by norm_num)) hα,
      fun _ => contDiff_circleRadius_comp (hf (by norm_num)) hα, fun _ s => hcper _ s,
      fun _ s => hcper _ s,
      fun _ s => by
        have := hr₁₂ s
        have := hr₂up s
        simp only [hadef]
        linarith,
      fun _ s => h26 s, fun _ s => h11 s⟩
  have hΩ : ∀ (i : Fin 1) (u s R : ℝ), a i s < R → R < b i s →
      loopChart (neckCentre g) (3 * holeRadius g) (s, R) ∈ sheetRegion g := by
    intro i u s R h1 h2
    have hR0 : 0 < R := by
      have := hr₁low s
      simp only [hadef] at h1
      linarith
    refine mem_sheetRegion_of_sq_eq_of_norm_lt hg
      (loopChart_sub_sq (neckCentre g : ℂ) (3 * holeRadius g) (s, R)) ?_ ?_
    · rw [norm_mul, norm_curve, mul_one, Complex.norm_real, Real.norm_of_nonneg hR0.le]
      have := hr₁low s
      simp only [hadef] at h1
      linarith
    · exact (norm_lt_iff_lt_circleRadius (hf (by norm_num)) hR0.le
        (loopChart_sub_sq_exp (neckCentre g : ℂ) (3 * holeRadius g) s R)).2 h2
  have hF := isBandRadius_radiusBand hreg.contDiff_lower hreg.contDiff_upper
    hreg.periodic_lower hreg.periodic_upper hr
  have hbs : bandSet (fun i : Fin 1 => chartBand (loopChart (neckCentre g) (3 * holeRadius g))
      (radiusBand (a i) (b i) r₁ r₂)) =
      chartAnnulus (loopChart (neckCentre g) (3 * holeRadius g)) r₁ r₂ := by
    rw [hr.bandSet_chartBand hreg.contDiff_lower hreg.contDiff_upper hreg.periodic_lower
      hreg.periodic_upper fun _ => loopChart (neckCentre g) (3 * holeRadius g), iUnion_const]
  refine ⟨fun i => chartBand (loopChart (neckCentre g) (3 * holeRadius g))
    (radiusBand (a i) (b i) r₁ r₂), hreg.isBandFamily_chartBand hF (u := 0)
      ⟨le_rfl, zero_le_one⟩, fun i p => hΩ i 0 p.1 _ (hF.lower_lt i p.1 p.2)
      (hF.lt_upper i p.1 p.2), by rw [hbs, hset], ?_⟩
  intro U hU Ne Nu hNe hNu
  refine bandIsotopic_sheet_chartAnnulus hreg hr hR hΩ
    (fun i u s R h1 h2 => sheet_mem_of_standard_subset hU (hΩ i u s R h1 h2)) ?_ ?_
  · rw [hNe, hbs, iUnion_const]
  · rw [hNu, iUnion_const, chartAnnulus_loopChart_circleRadius _ (hf (by norm_num))
      (by linarith)]
    rfl

end Surface.StandardModel
