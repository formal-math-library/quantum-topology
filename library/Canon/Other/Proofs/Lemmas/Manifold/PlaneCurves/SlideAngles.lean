import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.AxisTurn

/-!
# The two angles along the edge of a union of two discs

Two discs with centres on the axis overlap about a point `z` of it. Over one period from a base
angle at which the far disc reaches further, first the turn about its centre increases, then the
turn about the near centre, while the near disc reaches further, then again the first one.

## Main definitions

* `periodShift ε t`: the parameter `t + ε` brought back to `[0, 1)`.

## Main results

* `slideAngles_mem`, `slideAngles_order`: the two angles and their order.
-/

noncomputable section

open Set Function Filter Topology
open scoped Real

namespace Canon

/-- The parameter `t + ε` brought back to one period. -/
def periodShift (ε t : ℝ) : ℝ :=
  if t + ε < 1 then t + ε else t + ε - 1

variable {ε t t' : ℝ}

/-- The shifted parameter lies in the period and misses the base. -/
theorem periodShift_mem (hε : ε ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    periodShift ε t ∈ Ico (0 : ℝ) 1 ∧ periodShift ε t ≠ ε ∧
      ∃ n : ℤ, t + ε = periodShift ε t + n := by
  unfold periodShift
  split_ifs with h
  · exact ⟨⟨by linarith [ht.1, hε.1], h⟩, by linarith [ht.1], 0, by simp⟩
  · exact ⟨⟨by linarith, by linarith [ht.2, hε.2]⟩, by linarith [ht.2], 1, by simp⟩

/-- The order of parameters in terms of the shifted ones. -/
theorem lt_iff_periodShift (ht : t ∈ Ioo (0 : ℝ) 1) (ht' : t' ∈ Ioo (0 : ℝ) 1) :
    t < t' ↔ (ε < periodShift ε t ∧ periodShift ε t' < ε) ∨
      ((ε < periodShift ε t ↔ ε < periodShift ε t') ∧ periodShift ε t < periodShift ε t') := by
  unfold periodShift
  split_ifs with h h' h'
  · simp [ht.1, ht'.1, not_lt.2 ht'.1.le]
  · exact ⟨fun _ => .inl ⟨by linarith [ht.1], by linarith [ht'.2]⟩, fun _ => by linarith⟩
  · refine ⟨fun _ => by linarith, fun hh => ?_⟩
    rcases hh with hh | hh
    · linarith [hh.1, ht.2]
    · linarith [hh.1.2 (by linarith [ht'.1]), ht.2]
  · refine ⟨fun hlt => .inr ⟨⟨fun _ => by linarith [ht.2], fun _ => by linarith [ht'.2]⟩,
      by linarith⟩, fun hh => ?_⟩
    rcases hh with hh | hh
    · linarith [hh.1, ht.2]
    · linarith [hh.2]

/-- Every parameter of the period but the base is a shifted one. -/
theorem exists_periodShift_eq (hε : ε ∈ Ioo (0 : ℝ) 1) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1)
    (hne : u ≠ ε) : ∃ t ∈ Ioo (0 : ℝ) 1, periodShift ε t = u := by
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨u - ε + 1, ⟨by linarith [hu.1, hε.2], by linarith⟩, ?_⟩
    rw [periodShift, if_neg (by linarith [hu.1])]
    ring
  · exact ⟨u - ε, ⟨by linarith, by linarith [hu.2, hε.1]⟩, by simp [periodShift, hu.2]⟩

variable {L τ R' ρ : ℝ}

/-- The turn about the origin of the circle of radius `R'` seen from the point `τ` of the axis. -/
def nearTurn (τ R' u : ℝ) : ℝ :=
  planeAngle (starPoint (turnPolar (0, τ))
    (rayRadius (turnPolar (0, 0)) (turnPolar (0, τ)) R') u)

/-- The turn about the point `L` of the axis, counted from the side of the origin, of the circle of
radius `ρ` seen from the point `τ`. -/
def farTurn (L τ ρ u : ℝ) : ℝ :=
  planeAngle (turnPolar (0, L) - starPoint (turnPolar (0, τ))
    (rayRadius (turnPolar (0, L)) (turnPolar (0, τ)) ρ) u)

/-- The disc about the origin reaches at least as far at the angle `u` as the other. -/
def IsNearArc (L τ R' ρ u : ℝ) : Prop :=
  rayRadius (turnPolar (0, L)) (turnPolar (0, τ)) ρ u ≤
    rayRadius (turnPolar (0, 0)) (turnPolar (0, τ)) R' u

/-- The point of the near circle is given by its turn. -/
theorem turnPolar_nearTurn (hτ : 0 < τ) (hτR : τ < R') (u : ℝ) :
    turnPolar (nearTurn τ R' u, R') = starPoint (turnPolar (0, τ))
      (rayRadius (turnPolar (0, 0)) (turnPolar (0, τ)) R') u := by
  have hz : ‖turnPolar ((0 : ℝ), (0 : ℝ)) - turnPolar (0, τ)‖ < R' := by
    rwa [turnPolar_sub_turnPolar, norm_turnPolar, zero_sub, abs_neg, abs_of_pos hτ]
  set x := starPoint (turnPolar (0, τ)) (rayRadius (turnPolar (0, 0)) (turnPolar (0, τ)) R') u
  have hx : ‖x‖ = R' := by
    have := norm_starPoint_rayRadius_sub hz u
    have h00 : turnPolar ((0 : ℝ), (0 : ℝ)) = 0 := by rw [turnPolar_smul, zero_smul]
    simpa [x, h00] using this
  conv_rhs => rw [← turnPolar_planeAngle x, hx]
  rfl

/-- The point of the far circle is given by its turn. -/
theorem turnPolar_farTurn (hτL : τ < L) (hρ : L - τ < ρ) (u : ℝ) :
    turnPolar (farTurn L τ ρ u, ρ) = turnPolar (0, L) - starPoint (turnPolar (0, τ))
      (rayRadius (turnPolar (0, L)) (turnPolar (0, τ)) ρ) u := by
  have hz : ‖turnPolar ((0 : ℝ), L) - turnPolar (0, τ)‖ < ρ := by
    rwa [turnPolar_sub_turnPolar, norm_turnPolar, abs_of_pos (sub_pos.2 hτL)]
  set x := turnPolar (0, L) - starPoint (turnPolar (0, τ))
    (rayRadius (turnPolar (0, L)) (turnPolar (0, τ)) ρ) u
  have hx : ‖x‖ = ρ := by rw [norm_sub_rev]; exact norm_starPoint_rayRadius_sub hz u
  conv_rhs => rw [← turnPolar_planeAngle x, hx]
  rfl

/-- The turn about the far centre has period one. -/
theorem farTurn_sub_one (u : ℝ) : farTurn L τ ρ (u - 1) = farTurn L τ ρ u := by
  simp only [farTurn, starPoint]
  rw [periodic_rayRadius.sub_eq u, ← turnPolar_add_one (u - 1), sub_add_cancel]

variable (hτ : 0 < τ) (hτR : τ < R') (hτL : τ < L) (hρ : L - τ < ρ)
include hτ hτR hτL hρ

/-- Where the cosine is smaller the near disc still reaches further. -/
theorem IsNearArc.of_cos_le {u v : ℝ} (h : IsNearArc L τ R' ρ u)
    (hc : Real.cos (2 * π * v) ≤ Real.cos (2 * π * u)) : IsNearArc L τ R' ρ v :=
  rayRadius_axis_le (by rwa [abs_of_pos (sub_pos.2 hτL)])
    (by rwa [zero_sub, abs_neg, abs_of_pos hτ]) hτL hτ hc h

/-- The near disc reaches further opposite to the far centre. -/
theorem isNearArc_half (hρ' : ρ ≤ L + R') : IsNearArc L τ R' ρ (1 / 2) := by
  have h1 : Real.cos (2 * π * (1 / 2)) = -1 := by
    rw [show 2 * π * (1 / 2) = π by ring, Real.cos_pi]
  simp only [IsNearArc, rayRadius_axis, h1]
  rw [show ((L - τ) * -1) ^ 2 + (ρ ^ 2 - (L - τ) ^ 2) = ρ ^ 2 by ring,
    show ((0 - τ) * -1) ^ 2 + (R' ^ 2 - (0 - τ) ^ 2) = R' ^ 2 by ring,
    Real.sqrt_sq (by linarith : 0 ≤ ρ), Real.sqrt_sq (by linarith : 0 ≤ R')]
  linarith

variable (hhalf : IsNearArc L τ R' ρ (1 / 2)) {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) (1 / 4))
  (hbn : ¬IsNearArc L τ R' ρ b)
include hhalf hb hbn

omit hhalf in
/-- The arc of the near disc comes after the base. -/
theorem lt_of_isNearArc {u : ℝ} (hu : 0 ≤ u) (h : IsNearArc L τ R' ρ u) : b < u := by
  by_contra hle
  exact hbn (h.of_cos_le hτ hτR hτL hρ (Real.cos_le_cos_of_nonneg_of_le_pi
    (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos, hb.2])
    (by nlinarith [Real.pi_pos, not_lt.1 hle])))

/-- The turns along the two arcs lie in `(0, 1)`, are differentiable and increase locally. -/
theorem slideAngles_mem {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    (IsNearArc L τ R' ρ u → nearTurn τ R' u ∈ Ioo (0 : ℝ) 1 ∧
      DifferentiableAt ℝ (nearTurn τ R') u ∧ ∃ W ∈ 𝓝 u, StrictMonoOn (nearTurn τ R') W) ∧
    (¬IsNearArc L τ R' ρ u → farTurn L τ ρ u ∈ Ioo (0 : ℝ) 1 ∧
      DifferentiableAt ℝ (farTurn L τ ρ) u ∧ ∃ W ∈ 𝓝 u, StrictMonoOn (farTurn L τ ρ) W) := by
  have hzero : turnPolar ((0 : ℝ), (0 : ℝ)) = 0 := by rw [turnPolar_smul, zero_smul]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h0 : 0 < u := hb.1.trans (lt_of_isNearArc hτ hτR hτL hρ hb hbn hu.1 h)
    obtain ⟨hm, hA⟩ := strictMonoOn_planeAngle_rayRadius (c := 0) (τ := τ) (ρ := R')
      (by rwa [zero_sub, abs_neg, abs_of_pos hτ])
    simp only [hzero, sub_zero] at hm hA
    unfold nearTurn
    rw [hzero]
    obtain ⟨h1, -, -, h4⟩ := hA u ⟨h0, hu.2⟩
    exact ⟨h1, h4, _, Ioo_mem_nhds h0 hu.2, hm⟩
  · have hne : u ≠ 1 / 2 := fun h' => h (h' ▸ hhalf)
    obtain ⟨hm, hB⟩ := strictMonoOn_planeAngle_neg_rayRadius (c := L) (τ := τ) (ρ := ρ)
      (by rwa [abs_of_pos (sub_pos.2 hτL)])
    rcases lt_or_gt_of_ne hne with hlo | hhi
    · obtain ⟨h1, -, -, h4⟩ := hB u ⟨by linarith [hu.1], hlo⟩
      exact ⟨h1, h4, _, Ioo_mem_nhds (by linarith [hu.1]) hlo, hm⟩
    · obtain ⟨h1, -, -, h4⟩ := hB (u - 1) ⟨by linarith, by linarith [hu.2]⟩
      refine ⟨farTurn_sub_one (L := L) u ▸ h1, ?_, _, Ioo_mem_nhds hhi hu.2,
        fun v hv v' hv' hlt => ?_⟩
      · have hd : DifferentiableAt ℝ (fun v => farTurn L τ ρ (v - 1)) u :=
          DifferentiableAt.comp u (g := farTurn L τ ρ) (f := fun v => v - 1) h4
            (differentiableAt_id.sub_const _)
        rwa [funext farTurn_sub_one] at hd
      · rw [← farTurn_sub_one v, ← farTurn_sub_one v']
        exact hm ⟨by linarith [hv.1], by linarith [hv.2]⟩
          ⟨by linarith [hv'.1], by linarith [hv'.2]⟩ (by linarith)

omit hτ hτR hbn in
/-- Before the middle from the base the far turn is at least its value at the base. -/
theorem farTurn_base_le_iff {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) (h : ¬IsNearArc L τ R' ρ u)
    (hne : u ≠ b) : farTurn L τ ρ b ≤ farTurn L τ ρ u ↔ b < u ∧ u < 1 / 2 := by
  obtain ⟨hm, hB⟩ := strictMonoOn_planeAngle_neg_rayRadius (c := L) (τ := τ) (ρ := ρ)
    (by rwa [abs_of_pos (sub_pos.2 hτL)])
  have hbI : b ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := ⟨by linarith [hb.1], by linarith [hb.2]⟩
  rcases lt_or_gt_of_ne (show u ≠ 1 / 2 from fun h' => h (h' ▸ hhalf)) with hlo | hhi
  · refine (hm.le_iff_le hbI ⟨by linarith [hu.1], hlo⟩).trans ?_
    exact ⟨fun h' => ⟨h'.lt_of_ne' hne, hlo⟩, fun h' => h'.1.le⟩
  · have hge : 1 / 2 ≤ farTurn L τ ρ b :=
      not_lt.1 fun h' => by linarith [(hB b hbI).2.2.1.1 h', hb.1]
    have hlt : farTurn L τ ρ u < 1 / 2 := farTurn_sub_one (L := L) u ▸
      (hB (u - 1) ⟨by linarith, by linarith [hu.2]⟩).2.2.1.2 (by linarith [hu.2])
    exact ⟨fun h' => absurd hlt (not_lt.2 (hge.trans h')), fun h' => absurd h'.2 (not_lt.2 hhi.le)⟩

/-- The order of the two turns over the period from the base. -/
theorem slideAngles_order (ht : t ∈ Ioo (0 : ℝ) 1) (ht' : t' ∈ Ioo (0 : ℝ) 1) :
    let u := periodShift b t
    let u' := periodShift b t'
    let P := IsNearArc L τ R' ρ
    let A := nearTurn τ R'
    let B := farTurn L τ ρ
    (P u → P u' → t < t' → A u < A u') ∧
      (¬P u → ¬P u' → t < t' → (B b ≤ B u ↔ B b ≤ B u') → B u < B u') ∧
      (¬P u → P u' → (t < t' ↔ B b ≤ B u)) ∧
      (¬P u → ¬P u' → B b ≤ B u → B u' < B b → t < t') := by
  intro u u' P A B
  have hb1 : b ∈ Ioo (0 : ℝ) 1 := ⟨hb.1, by linarith [hb.2]⟩
  obtain ⟨hu, hne, -⟩ := periodShift_mem hb1 ht
  obtain ⟨hu', hne', -⟩ := periodShift_mem hb1 ht'
  have hord := lt_iff_periodShift (ε := b) ht ht'
  have hc := fun h => farTurn_base_le_iff hτL hρ hhalf hb hu h hne
  have hc' := fun h => farTurn_base_le_iff hτL hρ hhalf hb hu' h hne'
  refine ⟨fun h h' hlt => ?_, fun h h' hlt hiff => ?_, fun h h' => ?_, fun h h' h1 h2 => ?_⟩
  · have h1 := lt_of_isNearArc hτ hτR hτL hρ hb hbn hu.1 h
    have h1' := lt_of_isNearArc hτ hτR hτL hρ hb hbn hu'.1 h'
    obtain ⟨hm, -⟩ := strictMonoOn_planeAngle_rayRadius (c := 0) (τ := τ) (ρ := R')
      (by rwa [zero_sub, abs_neg, abs_of_pos hτ])
    simp only [show turnPolar ((0 : ℝ), (0 : ℝ)) = 0 by rw [turnPolar_smul, zero_smul],
      sub_zero] at hm
    simp only [A, nearTurn, show turnPolar ((0 : ℝ), (0 : ℝ)) = 0 by
      rw [turnPolar_smul, zero_smul]]
    refine hm ⟨hb.1.trans h1, hu.2⟩ ⟨hb.1.trans h1', hu'.2⟩ ?_
    rcases hord.1 hlt with hh | hh
    · exact absurd h1' hh.2.not_gt
    · exact hh.2
  · obtain ⟨hm, -⟩ := strictMonoOn_planeAngle_neg_rayRadius (c := L) (τ := τ) (ρ := ρ)
      (by rwa [abs_of_pos (sub_pos.2 hτL)])
    have hn : u ≠ 1 / 2 := fun he => h (he ▸ hhalf)
    have hn' : u' ≠ 1 / 2 := fun he => h' (he ▸ hhalf)
    rw [hc h, hc' h'] at hiff
    show farTurn L τ ρ u < farTurn L τ ρ u'
    rcases hord.1 hlt with hh | hh
    · have hhi : 1 / 2 < u := lt_of_le_of_ne (not_lt.1 fun he =>
        lt_asymm hh.2 (hiff.1 ⟨hh.1, he⟩).1) hn.symm
      rw [← farTurn_sub_one u]
      exact hm ⟨by linarith, by linarith [hu.2]⟩ ⟨by linarith [hu'.1], by linarith [hb.2, hh.2]⟩
        (by linarith [hu.2, hu'.1])
    · rcases lt_or_gt_of_ne hn with hlo | hhi <;> rcases lt_or_gt_of_ne hn' with hlo' | hhi'
      · exact hm ⟨by linarith [hu.1], hlo⟩ ⟨by linarith [hu'.1], hlo'⟩ hh.2
      · have hlt' : u < b := not_le.1 fun he => by
          linarith [(hiff.1 ⟨he.lt_of_ne hne.symm, hlo⟩).2]
        exact absurd (hh.1.2 (by linarith [hb.2])) hlt'.not_gt
      · linarith [hh.2]
      · rw [← farTurn_sub_one u, ← farTurn_sub_one u']
        exact hm ⟨by linarith, by linarith [hu.2]⟩ ⟨by linarith, by linarith [hu'.2]⟩
          (by linarith [hh.2])
  · have h1' := lt_of_isNearArc hτ hτR hτL hρ hb hbn hu'.1 h'
    rw [hord, hc h]
    refine ⟨fun hh => ?_, fun hh => .inr ⟨⟨fun _ => h1', fun _ => hh.1⟩, not_le.1 fun hge => ?_⟩⟩
    · rcases hh with hh | hh
      · exact absurd h1' hh.2.not_gt
      · refine ⟨hh.1.2 h1', not_le.1 fun hge => h (h'.of_cos_le hτ hτR hτL hρ ?_)⟩
        rw [← Real.cos_two_pi_sub (2 * π * u'), ← Real.cos_two_pi_sub (2 * π * u)]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos, hu'.2])
          (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos, hh.2])
    · exact h (h'.of_cos_le hτ hτR hτL hρ (Real.cos_le_cos_of_nonneg_of_le_pi
        (by nlinarith [Real.pi_pos, hu'.1]) (by nlinarith [Real.pi_pos, hh.2])
        (by nlinarith [Real.pi_pos])))
  · obtain ⟨hlo, -⟩ := (hc h).1 h1
    rw [hord]
    rcases lt_or_gt_of_ne hne' with he | he
    · exact .inl ⟨hlo, he⟩
    · refine .inr ⟨⟨fun _ => he, fun _ => hlo⟩, ?_⟩
      have : 1 / 2 < u' := lt_of_le_of_ne (not_lt.1 fun hh =>
        (not_le.2 h2) ((hc' h').2 ⟨he, hh⟩)) fun hh => h' (hh ▸ hhalf)
      linarith [((hc h).1 h1).2]

end Canon

end
