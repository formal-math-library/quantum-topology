/-
The dumbbell of the neck lies in the region of the sheets, off the holes `0` and `1`, and its
lift to the upper sheet is isotopic to the link `u` of the model.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.NeckDumbbell
import Canon.Lemmas.Skein.TwoCentre.RoundRadii

/-!
# The dumbbell of the neck is isotopic to the annulus of `u`

For `g ≥ 2` let `x₀` be the point half-way between the centres `x₀ ∓ 3ρ` of the holes `0` and
`1` of the standard surface of genus `g`, `ρ = 1 / (3 g)`, and let `ζ = (z - x₀)² - (3ρ)²` be
the two-centre coordinate.  The dumbbell `Surface.StandardModel.neckDumbbell` is the annulus
of the loop chart between the curves of the levels `-1` and `1`.  This file shows that the
region of the loop chart above the level `-2` and inside the circle of radius `23/4 ρ` about
`x₀` lies in the region of the sheets, further than `3/2 ρ` from the centres of the two holes,
and that the lift of the dumbbell to the upper sheet is isotopic to the lift of the annulus of
the link `u`, in every open set containing the points of the handlebody further than `3/2 ρ`
from the vertical line through the centre of the hole `0`.

## Main statements

* `Surface.StandardModel.lt_norm_sub_holeCentre_of_neckLevel_lt`: the points above the level
  `-2` are further than `3/2 ρ` from the two centres.
* `Surface.StandardModel.loopChart_mem_sheetRegion_of_neckLower_lt`: the region of the
  dumbbell lies in the region of the sheets, off the two holes.
* `Surface.StandardModel.isotopicB_neckAnnulus_neckDumbbell`: the lift of the annulus of `u`
  is isotopic to the lift of the dumbbell.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Surface.StandardModel

open Skein Skein.PlanarAnnuli Skein.CircleBand Skein.TwoCentre

variable {g : ℕ}

/-! ### The clearance from the two centres -/

/-- A square root `W` of `(3ρ)² + R c`, for a point `c` of the unit circle with real part
`cos (2πs)` and a radius `R` above the level `-2` of the dumbbell, is further than `3/2 ρ`
from the centre `3ρ`. -/
theorem lt_norm_sub_of_sq_eq_of_neckLevel_lt (hg : 0 < g) {W : ℂ} {s R : ℝ}
    (h : W ^ 2 = ((3 * holeRadius g : ℝ) : ℂ) ^ 2 + R * curve s)
    (hR : neckLevel g s (-2) < R) :
    3 / 2 * holeRadius g < ‖W - ((3 * holeRadius g : ℝ) : ℂ)‖ := by
  have hρ := holeRadius_pos hg
  have hρ2 : 0 < holeRadius g ^ 2 := by positivity
  by_cases hc : 1 / 25 ≤ 1 + Real.cos (2 * Real.pi * s)
  · rw [neckLevel_of_ge hc] at hR
    have h1 := le_norm_sub_of_mul_le h (norm_curve s) (by positivity)
      (r := 8 / 5 * holeRadius g) (by positivity) (by nlinarith)
    linarith
  · have hc' : Real.cos (2 * Real.pi * s) < -(24 / 25) := by linarith [not_le.1 hc]
    have hlev := lt_neckLevel hg s (l := -2) (by norm_num)
    by_contra hcon
    have hle : ‖W - ((3 * holeRadius g : ℝ) : ℂ)‖ ≤ 3 / 2 * holeRadius g := not_lt.1 hcon
    have hsq : ‖W - ((3 * holeRadius g : ℝ) : ℂ)‖ ^ 2 ≤ (3 / 2 * holeRadius g) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [sq_norm_sub_ofReal] at hsq
    have hre : W.re ^ 2 - W.im ^ 2 =
        (3 * holeRadius g) ^ 2 + R * Real.cos (2 * Real.pi * s) := by
      have := congrArg Complex.re h
      rw [sq, Complex.mul_re, Complex.add_re, ← Complex.ofReal_pow, Complex.ofReal_re,
        Complex.re_ofReal_mul, curve_re] at this
      linarith
    have h1 : R * Real.cos (2 * Real.pi * s) < -(36 / 5) * holeRadius g ^ 2 := by
      have h2 : 0 < (R - 15 / 2 * holeRadius g ^ 2) * (-(24 / 25) - Real.cos (2 * Real.pi * s)) :=
        mul_pos (by linarith) (by linarith)
      nlinarith
    nlinarith [sq_nonneg (W.re - 3 / 2 * holeRadius g)]

/-- Above the level `-2` the points are further than `3/2 ρ` from the two centres. -/
theorem lt_norm_sub_holeCentre_of_neckLevel_lt (hg : 2 ≤ g) {z : ℂ} {s R : ℝ}
    (h : (z - (neckCentre g : ℂ)) ^ 2 = ((3 * holeRadius g : ℝ) : ℂ) ^ 2 + R * curve s)
    (hR : neckLevel g s (-2) < R) (i : Fin 2) :
    3 / 2 * holeRadius g < ‖z - (holeCentre g i : ℂ)‖ := by
  have hg0 : 0 < g := by omega
  obtain ⟨i, hi⟩ := i
  interval_cases i
  · have h' : (-(z - (neckCentre g : ℂ))) ^ 2 =
        ((3 * holeRadius g : ℝ) : ℂ) ^ 2 + R * curve s := by rw [neg_sq, h]
    have key := lt_norm_sub_of_sq_eq_of_neckLevel_lt hg0 h' hR
    have e : z - ((holeCentre g ((⟨0, hi⟩ : Fin 2) : ℕ) : ℝ) : ℂ) =
        -(-(z - (neckCentre g : ℂ)) - ((3 * holeRadius g : ℝ) : ℂ)) := by
      show z - ((holeCentre g 0 : ℝ) : ℂ) = _
      rw [holeCentre_zero hg0]
      push_cast
      ring
    rw [e, norm_neg]
    exact key
  · have key := lt_norm_sub_of_sq_eq_of_neckLevel_lt hg0 h hR
    have e : z - ((holeCentre g ((⟨1, hi⟩ : Fin 2) : ℕ) : ℝ) : ℂ) =
        z - (neckCentre g : ℂ) - ((3 * holeRadius g : ℝ) : ℂ) := by
      show z - ((holeCentre g 1 : ℝ) : ℂ) = _
      rw [holeCentre_one hg0]
      push_cast
      ring
    rw [e]
    exact key

/-! ### The region of the dumbbell -/

/-- The radii of the levels between `-2` and `2` are less than the upper bound of the region
of the dumbbell. -/
theorem neckLevel_lt_neckUpper (hg : 0 < g) (s : ℝ) {l : ℝ} (hl : |l| ≤ 2) :
    neckLevel g (2 * s) l < neckUpper g s := by
  have hρ2 : 0 < holeRadius g ^ 2 := pow_pos (holeRadius_pos hg) 2
  have h1 := neckLevel_le hg (2 * s) hl
  have h2 := le_circleRadius hg (P := 23 / 4) (by norm_num) (4 * Real.pi * s)
  unfold neckUpper
  nlinarith

/-- The region of the dumbbell lies in the region of the sheets, further than `3/2 ρ` from the
centres of the holes `0` and `1`. -/
theorem loopChart_mem_sheetRegion_of_neckLower_lt (hg : 2 ≤ g) {s R : ℝ}
    (h1 : neckLower g s < R) (h2 : R < neckUpper g s) :
    loopChart (neckCentre g) (3 * holeRadius g) (s, R) ∈ sheetRegion g ∧
      ∀ i : Fin 2, 3 / 2 * holeRadius g <
        ‖loopChart (neckCentre g) (3 * holeRadius g) (s, R) - (holeCentre g i : ℂ)‖ := by
  have hg0 : 0 < g := by omega
  have hρ2 : 0 < holeRadius g ^ 2 := pow_pos (holeRadius_pos hg0) 2
  have hlev := lt_neckLevel hg0 (2 * s) (l := -2) (by norm_num)
  refine ⟨loopChart_mem_sheetRegion hg ?_ h2, fun i => ?_⟩
  · unfold neckLower at h1
    linarith
  · exact lt_norm_sub_holeCentre_of_neckLevel_lt hg
      (loopChart_sub_sq (neckCentre g : ℂ) (3 * holeRadius g) (s, R)) h1 i

/-- The points of the dumbbell are points of the loop chart in the region of the dumbbell. -/
theorem exists_loopChart_eq_of_mem_neckDumbbell (hg : 0 < g) {z : ℂ} (hz : z ∈ neckDumbbell g) :
    ∃ s R : ℝ, neckLower g s < R ∧ R < neckUpper g s ∧
      z = loopChart (neckCentre g) (3 * holeRadius g) (s, R) := by
  obtain ⟨s, R, hR1, hR2, rfl⟩ := hz
  refine ⟨s, R, lt_of_lt_of_le ?_ hR1, lt_of_le_of_lt hR2 ?_, rfl⟩
  · exact neckLevel_lt_neckLevel hg (2 * s) le_rfl (by norm_num) (by norm_num)
  · exact neckLevel_lt_neckUpper hg s (by norm_num)

/-! ### The isotopy -/

/-- The circles of the radii `26/5 ρ` and `11/2 ρ` about `x₀`, the edges of the annulus of
`u`, are curves of the region of the dumbbell. -/
theorem isStarRadii_neckAnnulus (hg : 0 < g) :
    IsStarRadii (fun (_ : Fin 1) => neckLower g) (fun _ => neckUpper g)
      (fun _ s => circleRadius (3 * holeRadius g) (26 / 5 * holeRadius g) (4 * Real.pi * s))
      fun _ s => circleRadius (3 * holeRadius g) (11 / 2 * holeRadius g) (4 * Real.pi * s) := by
  have hρ := holeRadius_pos hg
  have hρ2 : 0 < holeRadius g ^ 2 := by positivity
  have hf0 := abs_three_mul_holeRadius_lt hg (P := 26 / 5) (by norm_num)
  have hf1 := abs_three_mul_holeRadius_lt hg (P := 11 / 2) (by norm_num)
  refine ⟨fun _ => contDiff_circleRadius_comp hf0 (contDiff_const.mul contDiff_id),
    fun _ => contDiff_circleRadius_comp hf1 (contDiff_const.mul contDiff_id),
    fun _ s => circleRadius_loop_add_one _ _ s, fun _ s => circleRadius_loop_add_one _ _ s,
    fun _ s => ?_, fun _ s => circleRadius_lt_circleRadius hf0 (by linarith) _, fun _ s => ?_⟩
  · have h1 := neckLevel_le hg (2 * s) (l := -2) (by norm_num)
    have h2 := le_circleRadius hg (P := 26 / 5) (by norm_num) (4 * Real.pi * s)
    show neckLevel g (2 * s) (-2) < _
    nlinarith
  · exact circleRadius_lt_circleRadius hf1 (by linarith) _

/-- The edges of the dumbbell are curves of the region of the dumbbell. -/
theorem isStarRadii_neckDumbbell (hg : 0 < g) :
    IsStarRadii (fun (_ : Fin 1) => neckLower g) (fun _ => neckUpper g)
      (fun _ s => neckInner g (2 * s)) fun _ s => neckOuter g (2 * s) := by
  have hcd : ∀ l : ℝ, |l| ≤ 2 → ContDiff ℝ ∞ fun s : ℝ => neckLevel g (2 * s) l := fun l hl =>
    contDiff_neckLevel_comp hg (σ := fun s : ℝ => 2 * s) (L := fun _ => l)
      (contDiff_const.mul contDiff_id) contDiff_const fun _ => hl
  refine ⟨fun _ => hcd (-1) (by norm_num), fun _ => hcd 1 (by norm_num),
    fun _ s => neckLevel_two_mul_add_one g s _, fun _ s => neckLevel_two_mul_add_one g s _,
    fun _ s => ?_, fun _ s => ?_, fun _ s => ?_⟩
  · exact neckLevel_lt_neckLevel hg (2 * s) le_rfl (by norm_num) (by norm_num)
  · exact neckLevel_lt_neckLevel hg (2 * s) (by norm_num) (by norm_num) (by norm_num)
  · exact neckLevel_lt_neckUpper hg s (by norm_num)

/-- **The annulus of `u` is isotopic to the dumbbell.**  Let `V` be an open subset of `ℝ³`
containing the points of the handlebody of genus `g ≥ 2` whose projection to the plane is
further than `3/2 ρ` from the centre of the hole `0`.  A framed link of `V` that is the lift to
the upper sheet of the annulus of `u` is isotopic in `V` to every framed link of `V` that is
the lift of the dumbbell. -/
theorem isotopicB_neckAnnulus_neckDumbbell (hg : 2 ≤ g)
    {V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hV : {q | defect g q ≤ 0 ∧
      3 / 2 * holeRadius g < ‖planeProj q - (holeCentre g 0 : ℂ)‖} ⊆
        (V : Set (EuclideanSpace ℝ (Fin 3))))
    {Lu Nk : FramedLink (𝓡 3) V}
    (hLu : Subtype.val '' (Lu : Set V) = sheet g 1 '' neckAnnulus g)
    (hNk : Subtype.val '' (Nk : Set V) = sheet g 1 '' neckDumbbell g) :
    Lu.IsotopicB Nk := by
  have hg0 : 0 < g := by omega
  refine (bandIsotopic_sheet_chartAnnulus (isChartRegion_neckDumbbell hg0)
    (isStarRadii_neckAnnulus hg0) (isStarRadii_neckDumbbell hg0)
    (fun _ _ s R h1 h2 => (loopChart_mem_sheetRegion_of_neckLower_lt hg h1 h2).1)
    (fun _ _ s R h1 h2 => ?_) ?_ ?_).isotopic
  · obtain ⟨hΩ, hoff⟩ := loopChart_mem_sheetRegion_of_neckLower_lt hg h1 h2
    exact sheetChart_mem_of_lt_norm hV
      (p := (loopChart (neckCentre g) (3 * holeRadius g) (s, R), (1 : ℝ))) hΩ (by simp) (hoff 0)
  · rw [hLu, iUnion_const, neckAnnulus_eq_chartAnnulus_loopChart hg]
  · rw [hNk, iUnion_const]
    rfl

end Surface.StandardModel
