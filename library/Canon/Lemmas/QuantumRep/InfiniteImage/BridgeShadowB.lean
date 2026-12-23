/-
The bands `inn` and `far` across the bridge, with and without their turn-backs, stay away from
the band `out`.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgeCollarInner
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgePicA
import Canon.Lemmas.Skein.TripleTwistDuo

/-!
# The shadows of the pair `far`, `inn` with its turn-backs

The second and the third band of the bridge triple (`Surface.StandardModel.tripleBand`), the
bands `inn` and `far`, and the picture of their strands across the bridge with the turn-backs of
the zone `B` (`Skein.TripleTwist.duoCapB`) stay away from the first band, the band `out`, while
this band is made round and carried to the collar of the handlebody: they miss the region swept
by the first band (`Surface.StandardModel.innerSweep`), and their shadows in the plane stay at
the distance `3/2 ρ` from the centre of the hole `0`.  The band `inn` lies on a lower level than
the swept region, and everything else lies to the right of it.

## Main statements

* `Skein.TripleTwist.apply_mem_Icc_of_mem_duoCapB`: the extent of the pair with its turn-backs.
* `Surface.StandardModel.disjoint_tripleBand_innerSweep`,
  `Surface.StandardModel.le_norm_planeProj_sub_of_mem_tripleBand`: the bands `inn` and `far`.
* `Surface.StandardModel.disjoint_image_duoCapB_innerSweep`,
  `Surface.StandardModel.le_norm_planeProj_sub_of_mem_duoCapB`: the image of the pair with its
  turn-backs under the model chart of the bridge arm.
-/

open Set Function QuantumRep.InfiniteImage
open scoped Manifold ContDiff

noncomputable section

namespace Skein.TripleTwist

open StripTube

variable {s w a δ : ℝ}

/-- **The extent of the pair `far`, `inn` with its turn-backs.**  A point of the picture lies
over the heights `[-δ, δ]`, and its coordinate in the direction from the axis to the strip `far`
lies between `-w` and `3 s + w`: the picture does not pass the plane through the strip `inn`
orthogonal to this direction by more than `w`, nor the centre line of `far` by more than `w`. -/
theorem apply_mem_Icc_of_mem_duoCapB (hw : 0 < w) (hws : 32 * w ≤ s) (ha : 0 < a) (haδ : a < δ)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ duoCapB s w a δ) :
    p 0 ∈ Icc (-δ) δ ∧ p 1 ∈ Icc (-w) (3 * s + w) := by
  rcases hp with ⟨hduo, -⟩ | hcap
  · obtain ⟨h0, k, hk⟩ := mem_duoPic.1 hduo
    have h1 := (Complex.abs_re_le_norm (cx p - duoPos s k)).trans
      (norm_cx_sub_le_of_mem hw.le hk)
    have h2 : (cx p - duoPos s k).re = p 1 - (duoPos s k).re := rfl
    rw [h2] at h1
    obtain ⟨h3, h4⟩ := abs_le.1 h1
    refine ⟨h0, ?_⟩
    fin_cases k
    · have h5 : (duoPos s ⟨0, by norm_num⟩).re = 3 * s := by
        show (farPos s).re = _
        simp [farPos]
      rw [h5] at h3 h4
      constructor <;> linarith
    · have h5 : (duoPos s ⟨1, by norm_num⟩).re = 0 := by
        show (innPos s).re = _
        simp [innPos]
      rw [h5] at h3 h4
      constructor <;> linarith
  · obtain ⟨⟨r, hr, hpr⟩, -, h0⟩ := mem_aff_image_turnBacks (by linarith : (0 : ℝ) < 2 * w)
      le_rfl (by linarith : 9 * (2 * w) ≤ 5 * s / 2) hcap
    obtain ⟨hr1, hr2⟩ := abs_le.1 hr
    obtain ⟨h01, h02⟩ := abs_le.1 h0
    have h1 : p 1 = 3 * s / 2 + 3 / 5 * r := by
      have h := congrArg Complex.re hpr
      rw [exp_neg_tilt] at h
      simp only [midB] at h
      have h2 : (cx p).re = p 1 := rfl
      rw [h2] at h
      rw [h]
      simp
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rw [h1]
    constructor <;> linarith

end Skein.TripleTwist

namespace Surface.StandardModel

open Skein Skein.PlanarAnnuli Skein.CircleBand Skein.StripTube Skein.TripleTwist

variable {g : ℕ}

/-! ### The bands `inn` and `far` of the bridge triple -/

/-- The points of the third band of the bridge triple lie at least `9/20 ρ - η` to the right of
the point half-way between the holes `0` and `1`. -/
theorem le_apply_zero_of_mem_tripleBand_two (hg : 0 < g) {η : ℝ} (hη : 0 ≤ η)
    (hη' : η ≤ 1 / (100 * g)) {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ tripleBand g η 2) :
    neckCentre g + 9 / 20 * holeRadius g - η ≤ q 0 := by
  have hρ := holeRadius_pos hg
  have c3 : 1 / (100 * (g : ℝ)) = 3 / 100 * holeRadius g := by unfold holeRadius; field_simp
  rw [c3] at hη'
  obtain ⟨_, ⟨s, ρ', h1, h2, rfl⟩, rfl⟩ := hq
  have h1' : bulge (-1) (6 / 5 * holeRadius g) (51 / 20 * holeRadius g - η) s ≤ ρ' := h1
  have h2' : ρ' ≤ bulge (-1) (7 / 5 * holeRadius g) (51 / 20 * holeRadius g + η) s := h2
  have he : |(-1 : ℝ)| = 1 := by rw [abs_neg, abs_one]
  have h0 : 0 ≤ ρ' := le_trans (by positivity)
    ((le_bulge he (by positivity : (0 : ℝ) ≤ 6 / 5 * holeRadius g) (by linarith) s).trans h1')
  have h3 := side_mul_re_sub_le (g := g) he
    (by positivity : (0 : ℝ) ≤ 7 / 5 * holeRadius g) (by linarith) h0 h2'
  have h4 : (sheetChart g (boxBend g (1 / 2) 1 (colScale (bridgeFactor g) 1
      (tripleCentre g 2 + (ρ' : ℂ) * curve s, tripleLevel g 2)))) 0 =
      ((sideCentre g (-1) : ℂ) + (ρ' : ℂ) * curve s).re := rfl
  rw [h4]
  unfold sideCentre at h3 ⊢
  linarith

/-- The bands `inn` and `far` of the bridge triple miss the region swept by the band `out`. -/
theorem disjoint_tripleBand_innerSweep (hg : 2 ≤ g) {η : ℝ} (hη : 0 < η)
    (hη' : η ≤ 1 / (100 * g)) {i : Fin 3} (hi : i ≠ 0) :
    Disjoint (tripleBand g η i) (innerSweep g η) := by
  have hg0 : 0 < g := by omega
  have hρ := holeRadius_pos hg0
  have c3 : 1 / (100 * (g : ℝ)) = 3 / 100 * holeRadius g := by unfold holeRadius; field_simp
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rw [Set.disjoint_left]
  intro q hq hq'
  rcases hi' with rfl | rfl | rfl
  · exact hi rfl
  · -- the band `inn` lies on a lower level
    rw [c3] at hη'
    have hδ := isColFactor_bridgeFactor hg0
    obtain ⟨z, hz, rfl⟩ := hq
    obtain ⟨z', hz', h⟩ := hq'
    have hz1 : z ∈ starAnnulus (holeCentre g 0 : ℂ)
        (bulge 1 (8 / 5 * holeRadius g) (3 * holeRadius g - η))
        (bulge 1 (9 / 5 * holeRadius g) (3 * holeRadius g + η)) := by
      rw [← sideCentre_one hg0]
      exact hz
    have hz1' : z' ∈ starAnnulus (holeCentre g 0 : ℂ) (fun _ => 6 / 5 * holeRadius g)
        (bulge 1 (7 / 5 * holeRadius g) (51 / 20 * holeRadius g + η)) := by
      rw [← sideCentre_one hg0]
      exact hz'
    obtain ⟨h1, h2, -⟩ := mem_sheetRegion_of_mem_starAnnulus_bulge hg (by positivity)
      (by linarith) (by linarith) (by linarith) (fun s => lt_of_lt_of_le (by linarith)
        (le_bulge abs_one (by positivity : (0 : ℝ) ≤ 8 / 5 * holeRadius g) (by linarith) s)) hz1
    obtain ⟨h1', h2', -⟩ := mem_sheetRegion_of_mem_starAnnulus_bulge hg (by positivity)
      (by linarith) (by linarith) (by linarith) (fun _ => by linarith) hz1'
    have hmem : boxBend g (1 / 2) 1 (colScale (bridgeFactor g) 1 (z, tripleLevel g 1)) ∈
        sheetDomain g := hδ.colScale_mem_sheetDomain hg 1 (p := (z, tripleLevel g 1)) h1 h2
    have hmem' : boxBend g (1 / 2) 1 (colScale (bridgeFactor g) 1 (z', 1)) ∈ sheetDomain g :=
      hδ.colScale_mem_sheetDomain hg 1 (p := (z', 1)) h1' h2'
    have h3 := injective_boxBend hg (by norm_num : (0 : ℝ) < 1 / 2) 1
      (injOn_sheetChart g hmem' hmem h)
    have h4 : (1 : ℝ) = tripleLevel g 1 := congrArg Prod.snd h3
    have h5 : tripleLevel g 1 = 1 - 6 / 5 * holeRadius g := rfl
    linarith
  · -- the band `far` lies to the right
    have h1 := le_apply_zero_of_mem_tripleBand_two hg0 hη.le hη' hq
    have h2 := apply_zero_le_of_mem_innerSweep hg0 hη.le hq'
    rw [c3] at hη'
    linarith

/-- The shadows of the bands `inn` and `far` of the bridge triple stay away from the centre of
the hole `0`. -/
theorem le_norm_planeProj_sub_of_mem_tripleBand (hg : 2 ≤ g) {η : ℝ} (hη : 0 < η)
    (hη' : η ≤ 1 / (100 * g)) {i : Fin 3} (hi : i ≠ 0) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ tripleBand g η i) :
    3 / 2 * holeRadius g ≤ ‖planeProj q - (holeCentre g 0 : ℂ)‖ := by
  have hg0 : 0 < g := by omega
  have hρ := holeRadius_pos hg0
  have c3 : 1 / (100 * (g : ℝ)) = 3 / 100 * holeRadius g := by unfold holeRadius; field_simp
  have h0 := holeCentre_zero hg0
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi' with rfl | rfl | rfl
  · exact absurd rfl hi
  · rw [c3] at hη'
    obtain ⟨_, ⟨s, ρ', h1, h2, rfl⟩, rfl⟩ := hq
    have h1' : bulge 1 (8 / 5 * holeRadius g) (3 * holeRadius g - η) s ≤ ρ' := h1
    have h3 : 8 / 5 * holeRadius g ≤ ρ' :=
      (le_bulge abs_one (by positivity) (by linarith) s).trans h1'
    rw [planeProj_sheetChart, boxBend_fst]
    rcases le_or_gt (holeRadius g)
      |(tripleCentre g 1 + (ρ' : ℂ) * curve s).re - neckCentre g| with h | h
    · rw [colScale_of_eq_one ((isColFactor_bridgeFactor hg0).eq_one _ h)]
      show 3 / 2 * holeRadius g ≤
        ‖(sideCentre g 1 : ℂ) + (ρ' : ℂ) * curve s - (holeCentre g 0 : ℂ)‖
      rw [sideCentre_one hg0, norm_add_mul_curve_sub _ (by linarith)]
      linarith
    · have h4 := (le_abs_self _).trans (Complex.abs_re_le_norm
        ((colScale (bridgeFactor g) 1
          (tripleCentre g 1 + (ρ' : ℂ) * curve s, tripleLevel g 1)).1 - (holeCentre g 0 : ℂ)))
      rw [Complex.sub_re, Complex.ofReal_re, colScale_fst_re] at h4
      have h6 := (abs_lt.1 h).1
      linarith
  · have h1 := le_apply_zero_of_mem_tripleBand_two hg0 hη.le hη' hq
    have h2 := (le_abs_self _).trans
      (Complex.abs_re_le_norm (planeProj q - (holeCentre g 0 : ℂ)))
    rw [Complex.sub_re, Complex.ofReal_re] at h2
    have h3 : (planeProj q).re = q 0 := rfl
    rw [c3] at hη'
    linarith

/-! ### The pair `far`, `inn` with its turn-backs -/

/-- The shadow of the image under the model chart of the bridge arm of a point of the pair
`far`, `inn` with its turn-backs lies at most `w` to the left of the point half-way between the
holes `0` and `1`. -/
theorem sub_le_re_planeProj_of_mem_duoCapB (hg : 2 ≤ g) {w a δ : ℝ} (hw : 0 < w)
    (hws : 32 * w ≤ 1 / (20 * g)) (ha : 0 < a) (haδ : a < δ) (hδ' : δ ≤ 1 / (10 * g))
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ duoCapB (1 / (20 * g)) w a δ) :
    neckCentre g - w ≤ (planeProj (bridgeModelChart g p)).re := by
  have hgr : (0 : ℝ) < g := Nat.cast_pos.2 (by omega)
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := apply_mem_Icc_of_mem_duoCapB hw hws ha haδ hp
  have e : 3 * (1 / (20 * (g : ℝ))) + 1 / (20 * g) = 1 / (5 * g) := by
    field_simp
    norm_num
  rw [planeProj_bridgeModelChart hg (abs_le.2 ⟨by linarith, by linarith⟩)
    (abs_le.2 ⟨by linarith, by linarith⟩)]
  show neckCentre g - w ≤ neckCentre g + p 1
  linarith

/-- The image under the model chart of the bridge arm of the pair `far`, `inn` with its
turn-backs misses the region swept by the first band of the bridge triple. -/
theorem disjoint_image_duoCapB_innerSweep (hg : 2 ≤ g) {w a δ : ℝ} (hw : 0 < w)
    (hws : 32 * w ≤ 1 / (20 * g)) (ha : 0 < a) (haδ : a < δ) (hδ' : δ ≤ 1 / (10 * g)) :
    Disjoint (bridgeModelChart g '' duoCapB (1 / (20 * g)) w a δ) (innerSweep g w) := by
  have hg0 : 0 < g := by omega
  have c3 : 1 / (20 * (g : ℝ)) = 3 / 20 * holeRadius g := by unfold holeRadius; field_simp
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ hq
  have h1 := sub_le_re_planeProj_of_mem_duoCapB hg hw hws ha haδ hδ' hp
  have h2 : (planeProj (bridgeModelChart g p)).re ≤ neckCentre g - 9 / 20 * holeRadius g + w :=
    apply_zero_le_of_mem_innerSweep hg0 hw.le hq
  rw [c3] at hws
  linarith

/-- The shadow of the image under the model chart of the bridge arm of the pair `far`, `inn`
with its turn-backs stays away from the centre of the hole `0`. -/
theorem le_norm_planeProj_sub_of_mem_duoCapB (hg : 2 ≤ g) {w a δ : ℝ} (hw : 0 < w)
    (hws : 32 * w ≤ 1 / (20 * g)) (ha : 0 < a) (haδ : a < δ) (hδ' : δ ≤ 1 / (10 * g))
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ duoCapB (1 / (20 * g)) w a δ) :
    3 / 2 * holeRadius g ≤ ‖planeProj (bridgeModelChart g p) - (holeCentre g 0 : ℂ)‖ := by
  have hg0 : 0 < g := by omega
  have hρ := holeRadius_pos hg0
  have c3 : 1 / (20 * (g : ℝ)) = 3 / 20 * holeRadius g := by unfold holeRadius; field_simp
  have h1 := sub_le_re_planeProj_of_mem_duoCapB hg hw hws ha haδ hδ' hp
  have h2 := (le_abs_self _).trans
    (Complex.abs_re_le_norm (planeProj (bridgeModelChart g p) - (holeCentre g 0 : ℂ)))
  rw [Complex.sub_re, Complex.ofReal_re] at h2
  have h3 := holeCentre_zero hg0
  rw [c3] at hws
  linarith

end Surface.StandardModel
