/-
Pairings and admissibility on the diagram of genus one of `S² × S¹` whose circles meet twice.
-/
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.SphereCircleVolume
import Canon.Models.FloerAnalysis.SphereCircleFinger

/-!
# Admissibility of the diagram of `S² × S¹` with two crossings

With the basepoint outside the bigons the periodic domains are the multiples of the difference of
the bigons, with multiplicities of both signs; they pair to zero with the class of the frame,
whose first Chern class is torsion, so the diagram is weakly and strongly admissible for it.
With the class of the radial field they pair to twice the multiple, so the diagram is then weakly
but not strongly admissible; with the basepoint in a bigon it is strongly admissible for that
class, the multiplicities reaching twice half of the pairing.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Module Manifold3.SphereCircle HeegaardFloer
open HeegaardFloer.SphereCircleModel (Space)

noncomputable section

namespace FloerAnalysis

namespace SphereCircleFinger

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- Off the two circles on the torus. -/
abbrev offCircles : Set Space :=
  (lower ∩ upper) \ (Manifold3.circleSet lowerCircle ∪ Manifold3.circleSet upperCircle)

/-- A point of the torus by its two angles is off the circles when the second angle is off `0`
and off the sine of the first. -/
theorem point_mem_offCircles {s t : ℝ} (h0 : t ≠ 0) (hh : t ≠ Real.sin s) (hl : -π < t)
    (hu : t ≤ π) : point s t ∈ offCircles := by
  refine ⟨equator_mem _ _, ?_⟩
  rintro (h | h)
  · exact h0 (eq_of_exp_eq (y := 0) (by
      simpa [equator_snd] using (mem_lowerCircle (equator_mem _ _)).1 h)
      (by rw [sub_zero, abs_lt]; constructor <;> linarith [Real.pi_pos]))
  · have h' := (mem_upperCircle (equator_mem _ _)).1 h
    rw [height_point] at h'
    exact hh (eq_of_exp_eq h' (by
      rw [abs_lt]
      constructor <;> linarith [Real.neg_one_le_sin s, Real.sin_le_one s, Real.pi_gt_three]))

/-- The value of the difference of the bigons at a point given by its angles. -/
theorem bigons_point {s t : ℝ} (hl : -π < t) (hu : t ≤ π) :
    bigons (point s t) = if 0 < t ∧ t < Real.sin s then -1
      else if t < 0 ∧ Real.sin s < t then 1 else 0 := by
  have h : Complex.arg ((point s t).2 : ℂ) = t := Circle.arg_exp hl hu
  simp only [bigons, h, height_point]

/-- The bigon `0 < t < h`. -/
theorem bigons_bigonPoint : bigonPoint ∈ offCircles ∧ bigons bigonPoint = -1 := by
  have hπ := Real.pi_gt_three
  refine ⟨point_mem_offCircles (by norm_num) (by rw [Real.sin_pi_div_two]; norm_num)
    (by linarith) (by linarith), ?_⟩
  rw [bigons_point (by linarith) (by linarith), Real.sin_pi_div_two]
  norm_num

/-- The bigon `h < t < 0`. -/
theorem bigons_lowPoint : point (-(π / 2)) (-(1 / 2)) ∈ offCircles ∧
    bigons (point (-(π / 2)) (-(1 / 2))) = 1 := by
  have hπ := Real.pi_gt_three
  refine ⟨point_mem_offCircles (by norm_num) (by rw [Real.sin_neg, Real.sin_pi_div_two]; norm_num)
    (by linarith) (by linarith), ?_⟩
  rw [bigons_point (by linarith) (by linarith), Real.sin_neg, Real.sin_pi_div_two]
  norm_num

/-- The region outside the bigons. -/
theorem bigons_outerPoint : outerPoint ∈ offCircles ∧ bigons outerPoint = 0 := by
  have h : outerPoint = point 0 π := by simp [outerPoint, point]
  have hπ := Real.pi_gt_three
  refine ⟨h ▸ point_mem_offCircles Real.pi_ne_zero (by simp [Real.pi_ne_zero]) (by linarith)
    le_rfl, ?_⟩
  rw [h, bigons_point (by linarith) le_rfl, Real.sin_zero]
  simp [Real.pi_pos.not_gt]

/-- Every combination of the surface and the bigons pairs to zero with the class of the frame. -/
theorem hasChernPairing_frame (a m : ℤ) {φ : Space → ℤ}
    (hφ : ∀ y ∈ offCircles, φ y = a + m * bigons y) :
    HasChernPairing SphereCircleModel.orientation lower upper lowerCircle upperCircle φ
      SphereCircleModel.frameClass 0 := by
  borelize Space
  refine ⟨SphereCircleModel.frame, SphereCircleModel.isLocalFrameOn_frame,
    SphereCircleModel.frame 0, _, _, fun _ => rfl, rfl, SphereCircleModel.contMDiff_frame 0,
    SphereCircleModel.contMDiff_circlePow m, fun p => Circle.norm_coe _, isDual_circlePow a m hφ, ?_⟩
  unfold SeibergWitten.IsTuraevClass.degree
  rw [SeibergWitten.integral_wedgeOne_halfChernForm_of_direction_const
    SphereCircleModel.orientation SphereCircleModel.isLocalFrameOn_frame _
    (SphereCircleModel.frame 0) (Pi.single 0 1) fun y => congrFun
      (SeibergWitten.direction_frame_eq SphereCircleModel.isLocalFrameOn_frame 0) y]
  simp

/-- On this diagram the value is one, for any basepoint. -/
theorem hasChernPairing_unique {z : Space} (hz : z ∈ offCircles)
    {o : Manifold.Orientation (𝓡 3) Space} {s : Manifold.VectorFieldClass (𝓡 3) Space}
    {φ : Space → ℤ} {k k' : ℤ}
    (h : HasChernPairing o lower upper lowerCircle upperCircle φ s k)
    (h' : HasChernPairing o lower upper lowerCircle upperCircle φ s k') : k = k' :=
  SpinAdmissible.hasChernPairing_unique (isPointedHeegaardDiagram hz) h h'

/-- The difference of the bigons is a periodic domain for the outer basepoint, is not zero, and
pairs to zero with the class of the frame. -/
theorem bigons_periodic_pairing :
    Manifold3.IsPeriodicDomain (lower ∩ upper) (Manifold3.circleSet lowerCircle)
        (Manifold3.circleSet upperCircle) {outerPoint} bigons ∧
      bigons bigonPoint = -1 ∧ bigons (point (-(π / 2)) (-(1 / 2))) = 1 ∧
      HasChernPairing SphereCircleModel.orientation lower upper lowerCircle upperCircle bigons
        SphereCircleModel.frameClass 0 := by
  refine ⟨?_, bigons_bigonPoint.2, bigons_lowPoint.2, hasChernPairing_frame 0 1 fun _ _ => by ring⟩
  have h := isPeriodicDomain_add_mul 0 1 (z := outerPoint) (by rw [bigons_outerPoint.2]; ring)
  have e : (fun y => 0 + 1 * bigons y) = bigons := funext fun y => by ring
  rwa [e] at h

/-- A periodic domain for the outer basepoint is a multiple of the difference of the bigons. -/
theorem exists_eq_mul_bigons {φ : Space → ℤ}
    (hφ : Manifold3.IsPeriodicDomain (lower ∩ upper) (Manifold3.circleSet lowerCircle)
      (Manifold3.circleSet upperCircle) {outerPoint} φ) :
    ∃ m : ℤ, ∀ y ∈ offCircles, φ y = m * bigons y := by
  obtain ⟨a, m, h⟩ := exists_eq_of_isPeriodicDomain hφ
  have h0 := h outerPoint bigons_outerPoint.1
  rw [hφ.2.1 _ rfl, bigons_outerPoint.2] at h0
  exact ⟨m, fun y hy => by rw [h y hy]; linarith⟩

/-- A periodic domain for the outer basepoint that is not zero has multiplicities of both
signs. -/
theorem exists_pos_and_neg {φ : Space → ℤ}
    (hφ : Manifold3.IsPeriodicDomain (lower ∩ upper) (Manifold3.circleSet lowerCircle)
      (Manifold3.circleSet upperCircle) {outerPoint} φ) (hne : ∃ y ∈ offCircles, φ y ≠ 0) :
    (∃ y ∈ offCircles, 0 < φ y) ∧ ∃ y ∈ offCircles, φ y < 0 := by
  obtain ⟨m, hm⟩ := exists_eq_mul_bigons hφ
  have h1 := hm _ bigons_bigonPoint.1
  have h2 := hm _ bigons_lowPoint.1
  rw [bigons_bigonPoint.2] at h1
  rw [bigons_lowPoint.2] at h2
  obtain ⟨y, hy, hne⟩ := hne
  have hm0 : m ≠ 0 := fun h => hne (by rw [hm y hy, h, zero_mul])
  rcases hm0.lt_or_gt with h | h
  · exact ⟨⟨_, bigons_bigonPoint.1, by omega⟩, _, bigons_lowPoint.1, by omega⟩
  · exact ⟨⟨_, bigons_lowPoint.1, by omega⟩, _, bigons_bigonPoint.1, by omega⟩

/-- **Admissible with a periodic domain of pairing zero.**  For the class of the frame, whose
first Chern class is torsion, and the outer basepoint the diagram is weakly admissible. -/
theorem isWeaklyAdmissible_frame : IsWeaklyAdmissible SphereCircleModel.orientation lower upper
    lowerCircle upperCircle outerPoint SphereCircleModel.frameClass :=
  fun _ hφ hne _ => exists_pos_and_neg hφ hne

/-- For the class of the frame it is strongly admissible: every pairing is zero. -/
theorem isStronglyAdmissible_frame : IsStronglyAdmissible SphereCircleModel.orientation lower
    upper lowerCircle upperCircle outerPoint SphereCircleModel.frameClass := by
  intro φ hφ hne n hk
  obtain ⟨m, hm⟩ := exists_eq_mul_bigons hφ
  have h0 := hasChernPairing_unique bigons_outerPoint.1 hk
    (hasChernPairing_frame 0 m fun y hy => by rw [hm y hy, zero_add])
  obtain rfl : n = 0 := by omega
  exact (exists_pos_and_neg hφ hne).1

/-- With the basepoint in a bigon the same diagram is not weakly admissible for the class of the
frame: the other bigon taken twice plus the outer region has pairing zero. -/
theorem not_isWeaklyAdmissible_frame_bigonPoint :
    ¬ IsWeaklyAdmissible SphereCircleModel.orientation lower upper lowerCircle upperCircle
      bigonPoint SphereCircleModel.frameClass := by
  intro h
  have hz : (1 : ℤ) + 1 * bigons bigonPoint = 0 := by rw [bigons_bigonPoint.2]; ring
  obtain ⟨-, y, -, hy⟩ := h _ (isPeriodicDomain_add_mul 1 1 hz)
    ⟨_, bigons_outerPoint.1, by rw [bigons_outerPoint.2]; norm_num⟩
    (hasChernPairing_frame 1 1 fun _ _ => rfl)
  simp only [one_mul, bigons] at hy
  split_ifs at hy <;> omega

/-- The `m`-th multiple pairs to `2 m` with the class of the radial field. -/
theorem hasChernPairing_radial (a m : ℤ) {φ : Space → ℤ}
    (hφ : ∀ y ∈ offCircles, φ y = a + m * bigons y) :
    HasChernPairing SphereCircleModel.orientation lower upper lowerCircle upperCircle φ
      SphereCircleModel.radialClass (2 * m) := by
  refine ⟨SphereCircleModel.frame, SphereCircleModel.isLocalFrameOn_frame,
    SphereCircleModel.radialField, _, _, fun _ => rfl, rfl,
    SphereCircleModel.contMDiff_radialField, SphereCircleModel.contMDiff_circlePow m,
    fun p => Circle.norm_coe _, isDual_circlePow a m hφ, ?_⟩
  rw [SpinAdmissible.degree_circlePow_radialField]
  push_cast
  ring

/-- **Weak and not strong.**  For the outer basepoint and the class of the radial field no
periodic domain that is not zero pairs to zero, and the difference of the bigons pairs to two
without a multiplicity above one. -/
theorem isWeaklyAdmissible_not_isStronglyAdmissible_radial :
    IsWeaklyAdmissible SphereCircleModel.orientation lower upper lowerCircle upperCircle outerPoint
        SphereCircleModel.radialClass ∧
      ¬ IsStronglyAdmissible SphereCircleModel.orientation lower upper lowerCircle upperCircle
        outerPoint SphereCircleModel.radialClass := by
  refine ⟨fun φ hφ hne hk => exists_pos_and_neg hφ hne, fun h => ?_⟩
  obtain ⟨y, -, hy⟩ := h bigons bigons_periodic_pairing.1
    ⟨_, bigons_bigonPoint.1, by rw [bigons_bigonPoint.2]; norm_num⟩ 1
    (hasChernPairing_radial 0 1 fun _ _ => by ring)
  simp only [bigons] at hy
  split_ifs at hy <;> omega

/-- **Strong with positive pairing.**  With the basepoint in a bigon every periodic domain of
pairing `2 n ≥ 0` with the class of the radial field has the multiplicity `2 n`. -/
theorem isStronglyAdmissible_radial_bigonPoint : IsStronglyAdmissible SphereCircleModel.orientation
    lower upper lowerCircle upperCircle bigonPoint SphereCircleModel.radialClass := by
  intro φ hφ hne n hk
  obtain ⟨a, m, hm⟩ := exists_eq_of_isPeriodicDomain hφ
  have h0 := hm _ bigons_bigonPoint.1
  rw [hφ.2.1 _ rfl, bigons_bigonPoint.2] at h0
  have hn := hasChernPairing_unique bigons_bigonPoint.1 hk (hasChernPairing_radial a m hm)
  obtain ⟨y, hy, hyne⟩ := hne
  have hn0 : n ≠ 0 := by
    intro h
    apply hyne
    rw [hm y hy, show m = 0 by omega, show a = 0 by omega]
    ring
  refine ⟨_, bigons_lowPoint.1, ?_⟩
  rw [hm _ bigons_lowPoint.1, bigons_lowPoint.2]
  omega

/-- Its multiplicities do not exceed twice half of the pairing: one plus the difference of the
bigons pairs to two and is at most two. -/
theorem exists_pairing_two_le_two :
    ∃ φ : Space → ℤ, Manifold3.IsPeriodicDomain (lower ∩ upper)
        (Manifold3.circleSet lowerCircle) (Manifold3.circleSet upperCircle) {bigonPoint} φ ∧
      HasChernPairing SphereCircleModel.orientation lower upper lowerCircle upperCircle φ
        SphereCircleModel.radialClass 2 ∧ (∃ y ∈ offCircles, φ y = 2) ∧ ∀ y, φ y ≤ 2 := by
  refine ⟨fun y => 1 + 1 * bigons y,
    isPeriodicDomain_add_mul 1 1 (by rw [bigons_bigonPoint.2]; ring),
    hasChernPairing_radial 1 1 fun _ _ => rfl,
    ⟨_, bigons_lowPoint.1, by show 1 + 1 * bigons _ = 2; rw [bigons_lowPoint.2]; ring⟩,
    fun y => ?_⟩
  simp only [bigons]
  split_ifs <;> omega

end SphereCircleFinger

end FloerAnalysis
