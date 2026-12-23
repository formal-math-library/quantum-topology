/-
The region of the capped dumbbell in the two oval charts.
-/
import Canon.Lemmas.Analysis.SoftMinBound
import Canon.Lemmas.QuantumRep.InfiniteImage.BlockAnnuli
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgeCassini
import Canon.Lemmas.QuantumRep.InfiniteImage.ChartAnnuli
import Canon.Lemmas.QuantumRep.InfiniteImage.TwoCentreRegion
import Canon.Lemmas.Skein.TwoCentre.RoundAnnuli

/-!
# The region of the capped dumbbell

The capped dumbbell of the standard surface of genus `g ≥ 2` is swept out by two bands, one
round each of the holes `0` and `1`, each of which is an annulus of the oval chart
`Skein.TwoCentre.ovalChart` of its hole about the point half-way between the two holes.  This
file provides the regions of the two charts in which these bands are moved to round annuli
about the holes: regions `a i s < R < b i s` of angle and radius which reach above any given
outer radius of the capped dumbbell, stay in the region of the sheets and away from the centre
of the hole `0`, and contain the round annuli as annuli of the charts.

The lower bound of a region is the radius of a circle about the hole and its round annulus lies
between two further such radii (`Skein.TwoCentre.exists_roundRadii`); the upper bound is a
smooth maximum of the given radius and the outer radius of the round annulus.

## Main statements

* `Skein.TwoCentre.lt_norm_ovalChart_sub_and`: a point of an oval chart is further than `f`
  from the other centre.
* `Surface.StandardModel.exists_region_ovalChart`: the region of one oval chart round its hole.
* `Surface.StandardModel.exists_region_neckCapped`: the regions of the two charts.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.TwoCentre

open Skein.CircleBand

variable {m : ℂ} {f e r R s : ℝ}

/-- **The points of the oval chart near their centre, at the angle of the cut.**  At the angle
of the cut a point of the oval chart of radius `R ≤ f ^ 2` whose distance from its centre is at
most `r ≤ f` has `R ≤ f ^ 2 - (f - r) ^ 2`. -/
theorem le_sq_sub_sq_of_norm_ovalChart_sub_le (he : e ^ 2 = 1) (hr : r ≤ f)
    (hs : curve s = -1) (hR : R ≤ f ^ 2)
    (h : ‖ovalChart m f e (s, R) - (m + e * f)‖ ≤ r) : R ≤ f ^ 2 - (f - r) ^ 2 := by
  have hsq := ovalChart_sub_sq m f he (s, R)
  simp only [hs] at hsq
  have hn : ‖ovalChart m f e (s, R) - m‖ ^ 2 = f ^ 2 - R := by
    have e1 : (f : ℂ) ^ 2 + (R : ℂ) * -1 = ((f ^ 2 - R : ℝ) : ℂ) := by
      push_cast
      ring
    rw [← norm_pow, hsq, e1, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have habs : |e| = 1 :=
    (pow_eq_one_iff_of_nonneg (abs_nonneg e) two_ne_zero).1 (by rw [sq_abs, he])
  have hef : ‖(e : ℂ) * (f : ℂ)‖ = |f| := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      habs, one_mul]
  have htri : ‖(e : ℂ) * (f : ℂ)‖ ≤ ‖ovalChart m f e (s, R) - m‖ +
      ‖ovalChart m f e (s, R) - (m + e * f)‖ := by
    have := norm_sub_le (ovalChart m f e (s, R) - m) (ovalChart m f e (s, R) - (m + e * f))
    rwa [sub_sub_sub_cancel_left, add_sub_cancel_left] at this
  rw [hef] at htri
  have h1 : f - r ≤ ‖ovalChart m f e (s, R) - m‖ := by
    linarith [le_abs_self f]
  have h2 : (f - r) ^ 2 ≤ ‖ovalChart m f e (s, R) - m‖ ^ 2 :=
    pow_le_pow_left₀ (by linarith) h1 2
  linarith

/-- **The two centres seen from a point of an oval chart.**  A point of the oval chart about
the centre `m + e f`, `e = 1` or `e = -1`, of positive radius less than `f ^ 2` at the angle of
the cut, is further than `f` from the other centre `m - e f`, and its distance `d` from the
midpoint `m` has `d ^ 2 ≤ f ^ 2 + R`. -/
theorem lt_norm_ovalChart_sub_and (m : ℂ) (he : e ^ 2 = 1) (hR : 0 < R)
    (h : curve s = -1 → R < f ^ 2) :
    f < ‖ovalChart m f e (s, R) - (m - e * f)‖ ∧
      ‖ovalChart m f e (s, R) - m‖ ^ 2 ≤ f ^ 2 + R := by
  have hslit := sq_add_mul_curve_mem_slitPlane hR h
  have hre := re_ovalChart_sub_pos m he hslit
  constructor
  · have e1 : ovalChart m f e (s, R) - (m - e * f) = (ovalChart m f e (s, R) - m) + e * f := by
      ring
    have h1 : f < e * (ovalChart m f e (s, R) - (m - e * f)).re := by
      rw [e1, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, mul_add, ← mul_assoc,
        ← sq, he, one_mul]
      linarith
    have habs : |e| = 1 :=
      (pow_eq_one_iff_of_nonneg (abs_nonneg e) two_ne_zero).1 (by rw [sq_abs, he])
    have h2 : e * (ovalChart m f e (s, R) - (m - e * f)).re ≤
        ‖ovalChart m f e (s, R) - (m - e * f)‖ := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, habs, one_mul]
      exact Complex.abs_re_le_norm _
    linarith
  · rw [← norm_pow, ovalChart_sub_sq m f he (s, R)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_pow, Complex.norm_real, norm_mul, Complex.norm_real, norm_curve, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, abs_of_pos hR]

end Skein.TwoCentre

namespace Surface.StandardModel

open Skein Skein.PlanarAnnuli Skein.CircleBand Skein.TwoCentre

variable {g : ℕ}

/-- The centre of the hole `i`, for `i = 0` or `i = 1`, is as a complex number the centre of
the `i`-th oval chart about the point half-way between the two holes. -/
theorem coe_holeCentre_eq_neckCentre_add (hg : 0 < g) (i : Fin 2) :
    (holeCentre g i : ℂ) =
      (neckCentre g : ℂ) + ((2 * (i : ℝ) - 1 : ℝ) : ℂ) * ((3 * holeRadius g : ℝ) : ℂ) := by
  rw [holeCentre_eq_neckCentre_add hg i]
  push_cast
  ring

/-- The centre of the other of the holes `0` and `1` is the centre of the other oval chart. -/
theorem coe_holeCentre_eq_neckCentre_sub (hg : 0 < g) {i j : Fin 2} (hij : j ≠ i) :
    (holeCentre g j : ℂ) =
      (neckCentre g : ℂ) - ((2 * (i : ℝ) - 1 : ℝ) : ℂ) * ((3 * holeRadius g : ℝ) : ℂ) := by
  rw [coe_holeCentre_eq_neckCentre_add hg j]
  have h : (2 * ((j : ℕ) : ℝ) - 1) = -(2 * ((i : ℕ) : ℝ) - 1) := by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num
  rw [h]
  push_cast
  ring

/-- **The region of one oval chart round its hole.**  Let `i` be `0` or `1`, let
`ρ ≤ ρ₀ < ρ₁ < ρ₂ ≤ 9/5 ρ`, and let `r₂` be a smooth radius of period one, at most `18 ρ²` and
less than `(3 ρ)² - (3/100 ρ)²` at the angle of the cut.  Then the oval chart about the hole
`i` has a region `a s < R < b s`, with smooth bounds of period one, `0 < a` and `b` at most
`(3 ρ)²` at the angle of the cut, which lies above `r₂`, consists of the points of the chart
below `b` further than `ρ₀` from the centre of the hole, lies in the region of the sheets
further than `3 ρ` from the centre of the other hole, and contains the round annulus between
`ρ₁` and `ρ₂` about the hole as the annulus of the chart between two smooth radii. -/
theorem exists_region_ovalChart (hg : 2 ≤ g) (i : Fin 2) {ρ₀ ρ₁ ρ₂ : ℝ}
    (h0 : holeRadius g ≤ ρ₀) (h01 : ρ₀ < ρ₁) (h12 : ρ₁ < ρ₂) (h2 : ρ₂ ≤ 9 / 5 * holeRadius g)
    {r₂ : ℝ → ℝ} (hr₂ : ContDiff ℝ ∞ r₂) (pr₂ : ∀ s, r₂ (s + 1) = r₂ s)
    (hup : ∀ s, r₂ s ≤ 18 * holeRadius g ^ 2)
    (hcut : ∀ s, curve s = -1 →
      r₂ s < (3 * holeRadius g) ^ 2 - (3 / 100 * holeRadius g) ^ 2) :
    ∃ a b D₁ D₂ : ℝ → ℝ, (ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ b ∧ ContDiff ℝ ∞ D₁ ∧ ContDiff ℝ ∞ D₂) ∧
      ((∀ s, a (s + 1) = a s) ∧ (∀ s, b (s + 1) = b s) ∧ (∀ s, D₁ (s + 1) = D₁ s) ∧
        ∀ s, D₂ (s + 1) = D₂ s) ∧
      ((∀ s, 0 < a s) ∧ (∀ s, a s < D₁ s) ∧ (∀ s, D₁ s < D₂ s) ∧ (∀ s, D₂ s < b s) ∧
        (∀ s, r₂ s < b s) ∧ ∀ s, curve s = -1 → b s ≤ (3 * holeRadius g) ^ 2) ∧
      (∀ s R : ℝ, 0 < R → (curve s = -1 → R < (3 * holeRadius g) ^ 2) →
        ρ₀ < ‖ovalChart (neckCentre g : ℂ) (3 * holeRadius g) (2 * (i : ℝ) - 1) (s, R) -
          (holeCentre g i : ℂ)‖ → a s < R) ∧
      (∀ s R : ℝ, a s < R → R < b s →
        ovalChart (neckCentre g : ℂ) (3 * holeRadius g) (2 * (i : ℝ) - 1) (s, R) ∈
            sheetRegion g ∧
          ρ₀ < ‖ovalChart (neckCentre g : ℂ) (3 * holeRadius g) (2 * (i : ℝ) - 1) (s, R) -
            (holeCentre g i : ℂ)‖ ∧
          ∀ j : Fin 2, j ≠ i → 3 * holeRadius g <
            ‖ovalChart (neckCentre g : ℂ) (3 * holeRadius g) (2 * (i : ℝ) - 1) (s, R) -
              (holeCentre g j : ℂ)‖) ∧
      chartAnnulus (ovalChart (neckCentre g : ℂ) (3 * holeRadius g) (2 * (i : ℝ) - 1)) D₁ D₂ =
        {z | ρ₁ ≤ ‖z - (holeCentre g i : ℂ)‖ ∧ ‖z - (holeCentre g i : ℂ)‖ ≤ ρ₂} := by
  have hg0 : 0 < g := by omega
  have hρ := holeRadius_pos hg0
  have hρ2 : 0 < holeRadius g ^ 2 := by positivity
  have he : (2 * ((i : ℕ) : ℝ) - 1) ^ 2 = 1 := by
    fin_cases i <;> norm_num
  have hci := coe_holeCentre_eq_neckCentre_add hg0 i
  obtain ⟨A, D₁, D₂, hA, hD₁, hD₂, pA, pD₁, pD₂, posA, hAD, hDD, hDle, hDcut, hcirc⟩ :=
    exists_roundRadii (f := 3 * holeRadius g) (hρ.trans_le h0) h01 h12 (by linarith)
      (neckCentre g : ℂ)
  obtain ⟨hiff, hann⟩ := hcirc _ he
  rw [← hci] at hiff hann
  -- the scale of the smooth maximum
  set ε : ℝ := holeRadius g ^ 2 / 2500 with hε
  have hε0 : 0 < ε := by positivity
  refine ⟨A, fun s => -Real.softMin ε (-(r₂ s)) (-(D₂ s)) + ε, D₁, D₂,
    ⟨hA, ((ContDiff.softMin ε hr₂.neg hD₂.neg).neg).add contDiff_const, hD₁, hD₂⟩,
    ⟨pA, fun s => by simp only [pr₂ s, pD₂ s], pD₁, pD₂⟩, ?_⟩
  have hb1 : ∀ s, r₂ s + ε ≤ -Real.softMin ε (-(r₂ s)) (-(D₂ s)) + ε := fun s => by
    linarith [Real.softMin_le_left hε0 (-(r₂ s)) (-(D₂ s))]
  have hb2 : ∀ s, D₂ s + ε ≤ -Real.softMin ε (-(r₂ s)) (-(D₂ s)) + ε := fun s => by
    linarith [Real.softMin_le_right hε0 (-(r₂ s)) (-(D₂ s))]
  have hb3 : ∀ s M, r₂ s ≤ M → D₂ s ≤ M →
      -Real.softMin ε (-(r₂ s)) (-(D₂ s)) + ε ≤ M + 2 * ε := fun s M h1 h2 => by
    have h3 := Real.min_sub_le_softMin hε0 (-(r₂ s)) (-(D₂ s))
    have h4 : -M ≤ min (-(r₂ s)) (-(D₂ s)) := le_min (by linarith) (by linarith)
    linarith
  -- the outer round radius is at most `351/25 ρ²`, and at most `189/25 ρ²` at the cut
  have hD18 : ∀ s, D₂ s ≤ 18 * holeRadius g ^ 2 := fun s => by
    refine (hDle s).trans ?_
    have hρ₂ : 0 ≤ ρ₂ := by linarith
    nlinarith
  have hDc : ∀ s, curve s = -1 →
      D₂ s ≤ (3 * holeRadius g) ^ 2 - (3 / 100 * holeRadius g) ^ 2 := fun s hs => by
    have hmem : ovalChart (neckCentre g : ℂ) (3 * holeRadius g) (2 * (i : ℝ) - 1) (s, D₂ s) ∈
        chartAnnulus (ovalChart (neckCentre g : ℂ) (3 * holeRadius g) (2 * (i : ℝ) - 1)) D₁ D₂ :=
      ⟨s, D₂ s, (hDD s).le, le_rfl, rfl⟩
    rw [hann] at hmem
    have hle := le_sq_sub_sq_of_norm_ovalChart_sub_le (m := (neckCentre g : ℂ)) he
      (by linarith : ρ₂ ≤ 3 * holeRadius g) hs (hDcut s hs).le (by rw [← hci]; exact hmem.2)
    nlinarith
  have hcutb : ∀ s, curve s = -1 →
      -Real.softMin ε (-(r₂ s)) (-(D₂ s)) + ε ≤ (3 * holeRadius g) ^ 2 := fun s hs => by
    have h := hb3 s _ (hcut s hs).le (hDc s hs)
    rw [hε] at h
    nlinarith
  refine ⟨⟨posA, hAD, hDD, fun s => by linarith [hb2 s], fun s => by linarith [hb1 s], hcutb⟩,
    fun s R hR hc hd => (hiff s R hR hc).1 (lt_of_le_of_lt le_rfl hd), fun s R h1 h2 => ?_, hann⟩
  -- the points of the region
  have hR : 0 < R := (posA s).trans h1
  have hc : curve s = -1 → R < (3 * holeRadius g) ^ 2 := fun hs => h2.trans_le (hcutb s hs)
  have hR27 : R < 27 * holeRadius g ^ 2 := by
    have h := hb3 s _ (hup s) (hD18 s)
    rw [hε] at h
    linarith
  have hown := (hiff s R hR hc).2 h1
  obtain ⟨hoth, hmid⟩ := lt_norm_ovalChart_sub_and (neckCentre g : ℂ) he hR hc
  have hother : ∀ j : Fin 2, j ≠ i → 3 * holeRadius g <
      ‖ovalChart (neckCentre g : ℂ) (3 * holeRadius g) (2 * (i : ℝ) - 1) (s, R) -
        (holeCentre g j : ℂ)‖ := fun j hj => by
    rw [coe_holeCentre_eq_neckCentre_sub hg0 hj]
    exact hoth
  have hall : ∀ k : Fin 2, holeRadius g <
      ‖ovalChart (neckCentre g : ℂ) (3 * holeRadius g) (2 * (i : ℝ) - 1) (s, R) -
        (holeCentre g k : ℂ)‖ := fun k => by
    by_cases hk : k = i
    · rw [hk]
      linarith
    · linarith [hother k hk]
  refine ⟨mem_sheetRegion.2 (profile_pos_of_two_centre hg (hall 0) (hall 1) ?_), hown, hother⟩
  have hsq : ‖ovalChart (neckCentre g : ℂ) (3 * holeRadius g) (2 * (i : ℝ) - 1) (s, R) -
      (neckCentre g : ℂ)‖ ^ 2 < (6 * holeRadius g) ^ 2 := by
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (by linarith) hsq

/-- **The region of the capped dumbbell.**  Above every smooth radius `r₂` of period one, at
most `18 ρ²` and less than `(3 ρ)² - (3/100 ρ)²` at the angle of the cut, the two oval charts
about the holes `0` and `1` are charts of angle and radius on regions `a i s < R < b i s` with
`r₂ < b i`, which lie in the region of the sheets further than `3/2 ρ` from the centre of the
hole `0`, contain every point of the charts further than `3/2 ρ` from the centre of its own
hole up to `b`, and contain the round annuli between `8/5 ρ` and `9/5 ρ` about the hole `0` and
between `6/5 ρ` and `7/5 ρ` about the hole `1` as annuli of the charts. -/
theorem exists_region_neckCapped (hg : 2 ≤ g) {r₂ : ℝ → ℝ} (hr₂ : ContDiff ℝ ∞ r₂)
    (pr₂ : ∀ s, r₂ (s + 1) = r₂ s) (hup : ∀ s, r₂ s ≤ 18 * holeRadius g ^ 2)
    (hcut : ∀ s, curve s = -1 →
      r₂ s < (3 * holeRadius g) ^ 2 - (3 / 100 * holeRadius g) ^ 2) :
    ∃ a b D₁ D₂ : Fin 2 → ℝ → ℝ,
      IsChartRegion (fun (i : Fin 2) (q : ℝ × ℝ × ℝ) =>
        ovalChart (neckCentre g : ℂ) (3 * holeRadius g) (2 * (i : ℝ) - 1) q.2) a b ∧
      IsStarRadii a b D₁ D₂ ∧ (∀ i s, r₂ s < b i s) ∧
      (∀ (i : Fin 2) (s R : ℝ), 0 < R → (curve s = -1 → R < (3 * holeRadius g) ^ 2) →
        3 / 2 * holeRadius g < ‖ovalChart (neckCentre g : ℂ) (3 * holeRadius g)
          (2 * (i : ℝ) - 1) (s, R) - (holeCentre g i : ℂ)‖ → a i s < R) ∧
      (∀ (i : Fin 2) (s R : ℝ), a i s < R → R < b i s →
        ovalChart (neckCentre g : ℂ) (3 * holeRadius g) (2 * (i : ℝ) - 1) (s, R) ∈
            sheetRegion g ∧
          3 / 2 * holeRadius g < ‖ovalChart (neckCentre g : ℂ) (3 * holeRadius g)
            (2 * (i : ℝ) - 1) (s, R) - (holeCentre g 0 : ℂ)‖) ∧
      ⋃ i : Fin 2, chartAnnulus
        (ovalChart (neckCentre g : ℂ) (3 * holeRadius g) (2 * (i : ℝ) - 1)) (D₁ i) (D₂ i) =
          holeAnnulus g 0 (8 / 5) (9 / 5) ∪ holeAnnulus g 1 (6 / 5) (7 / 5) := by
  have hρ := holeRadius_pos (by omega : 0 < g)
  -- the radii of the three circles about the hole `i`: `3/2 ρ, 8/5 ρ, 9/5 ρ` about the hole
  -- `0` and `11/10 ρ, 6/5 ρ, 7/5 ρ` about the hole `1`
  have hi : ∀ i : Fin 2, ((i : ℕ) : ℝ) = 0 ∨ ((i : ℕ) : ℝ) = 1 := fun i => by
    fin_cases i <;> simp
  have key : ∀ i : Fin 2, _ := fun i =>
    exists_region_ovalChart hg i (ρ₀ := (3 / 2 - 2 / 5 * ((i : ℕ) : ℝ)) * holeRadius g)
      (ρ₁ := (8 / 5 - 2 / 5 * ((i : ℕ) : ℝ)) * holeRadius g)
      (ρ₂ := (9 / 5 - 2 / 5 * ((i : ℕ) : ℝ)) * holeRadius g)
      (by rcases hi i with h | h <;> rw [h] <;> nlinarith)
      (by rcases hi i with h | h <;> rw [h] <;> nlinarith)
      (by rcases hi i with h | h <;> rw [h] <;> nlinarith)
      (by rcases hi i with h | h <;> rw [h] <;> nlinarith) hr₂ pr₂ hup hcut
  choose a b D₁ D₂ hsm hper hord hlow hreg hann using key
  refine ⟨a, b, D₁, D₂, ?_, ?_, fun i s => (hord i).2.2.2.2.1 s, fun i s R hR hc hd => ?_,
    fun i s R h1 h2 => ?_, ?_⟩
  · exact isChartRegion_ovalChart (neckCentre g : ℂ) (3 * holeRadius g) (fun i => (hsm i).1)
      (fun i => (hsm i).2.1) (fun i => (hper i).1) (fun i => (hper i).2.1)
      (fun i s => ((hord i).2.1 s).trans (((hord i).2.2.1 s).trans ((hord i).2.2.2.1 s)))
      (fun i s => ((hord i).1 s).le) fun i s hs => (hord i).2.2.2.2.2 s hs
  · exact ⟨fun i => (hsm i).2.2.1, fun i => (hsm i).2.2.2, fun i => (hper i).2.2.1,
      fun i => (hper i).2.2.2, fun i => (hord i).2.1, fun i => (hord i).2.2.1,
      fun i => (hord i).2.2.2.1⟩
  · refine hlow i s R hR hc (lt_of_le_of_lt ?_ hd)
    rcases hi i with h | h <;> rw [h] <;> nlinarith
  · obtain ⟨hmem, hown, hother⟩ := hreg i s R h1 h2
    refine ⟨hmem, ?_⟩
    by_cases h0 : (0 : Fin 2) = i
    · subst h0
      simpa using hown
    · exact lt_trans (by linarith) (hother 0 h0)
  · ext z
    simp only [mem_iUnion, Fin.exists_fin_two, hann, mem_union, holeAnnulus, mem_ofPred_eq]
    norm_num

end Surface.StandardModel
