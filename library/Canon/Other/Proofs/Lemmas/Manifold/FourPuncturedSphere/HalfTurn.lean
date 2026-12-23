import Canon.Other.Proofs.Lemmas.Manifold.FourPuncturedSphere.PushOff
import Canon.Other.Proofs.Lemmas.Manifold.FourPuncturedSphere.Rotation

/-!
# The half turn about two neighbouring points

The disc about the midpoint of two points at distance one turns by a given number of turns, and
small discs about the two points turn back by as much, so near the points the motion is a
translation. After half a turn it exchanges the two points and, for two neighbours among the three
points, commutes with the push off the discs about them.

## Main definitions

* `Canon.FourPuncturedSphere.turnPath`: the motion.

## Main results

* `Canon.FourPuncturedSphere.turnPath_near`: near the two points it is a translation;
* `Canon.FourPuncturedSphere.turnPath_half_pushOff`: the half turn commutes with the push.
-/

noncomputable section

open Set Complex
open scoped ContDiff ComplexConjugate

namespace Canon.FourPuncturedSphere

/-- The profile of the small turns: one up to squared radius `1 / 24`, zero from `1 / 16` on. -/
def spinProfile (u : ℝ) : ℝ := nearProfile (48 * u)

/-- The profile of the large turn: one up to squared radius `2 / 3`, zero from `1` on. -/
def discProfile (u : ℝ) : ℝ := nearProfile (3 * u)

/-- The profile of the small turns is smooth. -/
theorem contDiff_spinProfile : ContDiff ℝ ∞ spinProfile :=
  contDiff_nearProfile.comp (contDiff_const.mul contDiff_id)

/-- The profile of the large turn is smooth. -/
theorem contDiff_discProfile : ContDiff ℝ ∞ discProfile :=
  contDiff_nearProfile.comp (contDiff_const.mul contDiff_id)

/-- The small turns are complete within squared radius `1 / 24`. -/
theorem spinProfile_of_le {u : ℝ} (h : u ≤ 1 / 24) : spinProfile u = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The small turns rest from squared radius `1 / 16` on. -/
theorem spinProfile_of_ge {u : ℝ} (h : 1 / 16 ≤ u) : spinProfile u = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The large turn is complete within squared radius `2 / 3`. -/
theorem discProfile_of_le {u : ℝ} (h : u ≤ 2 / 3) : discProfile u = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The large turn rests from squared radius `1` on. -/
theorem discProfile_of_ge {u : ℝ} (h : 1 ≤ u) : discProfile u = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The point at one half to the right or to the left of a point of the real line. -/
def pairPoint (c : ℝ) (side : Bool) : ℂ := ((c + cond side (1 / 2) (-(1 / 2)) : ℝ) : ℂ)

/-- The two small turns about the points next to `c`, by `-t` turns. -/
def spins (c t : ℝ) : ℂ ≃ₜ ℂ :=
  (rotation (pairPoint c true) spinProfile contDiff_spinProfile (-t)).trans
    (rotation (pairPoint c false) spinProfile contDiff_spinProfile (-t))

/-- The motion: small turns back, then the disc turned by `t` turns. -/
def turnPath (c t : ℝ) : ℂ ≃ₜ ℂ :=
  (spins c t).trans (rotation (c : ℂ) discProfile contDiff_discProfile t)

variable {c t : ℝ} {z : ℂ}

/-- The small turns follow each other. -/
theorem spins_apply (c t : ℝ) (z : ℂ) : spins c t z =
    rotation (pairPoint c false) spinProfile contDiff_spinProfile (-t)
      (rotation (pairPoint c true) spinProfile contDiff_spinProfile (-t) z) := rfl

/-- The large turn follows the small ones. -/
theorem turnPath_apply (c t : ℝ) (z : ℂ) :
    turnPath c t z = rotation (c : ℂ) discProfile contDiff_discProfile t (spins c t z) := rfl

/-- A rotation keeps the distance from its centre. -/
theorem norm_rotation_sub {a : ℂ} {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (t : ℝ) (z : ℂ) :
    ‖rotation a β hβ t z - a‖ = ‖z - a‖ := by
  show ‖a + (z - a) * phase β t (z - a) - a‖ = _
  rw [add_sub_cancel_left, norm_mul, phase, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- A rotation with profile one at the point turns it by the angle `2 π t`. -/
theorem rotation_apply_of_eq_one {a : ℂ} {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (t : ℝ) {z : ℂ}
    (h : β (Complex.normSq (z - a)) = 1) :
    rotation a β hβ t z = a + (z - a) * circlePoint t := by
  show a + (z - a) * phase β t (z - a) = _
  rw [phase, h, mul_one, circlePoint]

/-- The two points are at distance one. -/
theorem norm_pairPoint_sub (c : ℝ) (side : Bool) :
    ‖pairPoint c side - pairPoint c (!side)‖ = 1 ∧ ‖pairPoint c side - c‖ = 1 / 2 := by
  rw [pairPoint, pairPoint, ← ofReal_sub, ← ofReal_sub, Complex.norm_real, Complex.norm_real]
  cases side <;> norm_num

/-- The small turn about one of the points fixes what is at distance a quarter or more. -/
theorem rotation_spin_eq_self {a z : ℂ} (t : ℝ) (h : 1 / 4 ≤ ‖z - a‖) :
    rotation a spinProfile contDiff_spinProfile t z = z :=
  rotation_apply_eq_self _ (.inr (spinProfile_of_ge (by
    rw [Complex.normSq_eq_norm_sq]; nlinarith)))

/-- Away from both points the small turns rest. -/
theorem spins_of_forall_le (h : ∀ side, 1 / 4 ≤ ‖z - pairPoint c side‖) (t : ℝ) :
    spins c t z = z := by
  rw [spins_apply]
  rw [rotation_spin_eq_self _ (h true), rotation_spin_eq_self _ (h false)]

/-- Within a quarter of one of the points only the turn about it moves. -/
theorem spins_of_lt (side : Bool) (h : ‖z - pairPoint c side‖ < 1 / 4) (t : ℝ) :
    spins c t z = rotation (pairPoint c side) spinProfile contDiff_spinProfile (-t) z := by
  have h2 : ∀ {w : ℂ}, ‖w - pairPoint c side‖ < 1 / 4 → 1 / 4 ≤ ‖w - pairPoint c (!side)‖ :=
    fun {w} hw => by
      linarith [(norm_pairPoint_sub c side).1,
        norm_sub_le_norm_sub_add_norm_sub (pairPoint c side) w (pairPoint c (!side)),
        norm_sub_rev (pairPoint c side) w]
  rw [spins_apply]
  cases side
  · have h3 : 1 / 4 ≤ ‖z - pairPoint c true‖ := h2 h
    rw [rotation_spin_eq_self _ h3]
  · exact rotation_spin_eq_self _ (h2 (w := rotation _ spinProfile contDiff_spinProfile (-t) z)
      ((norm_rotation_sub _ _ _).trans_lt h))

/-- Outside the disc of radius one nothing moves. -/
theorem turnPath_of_one_le (h : 1 ≤ ‖z - c‖) (t : ℝ) : turnPath c t z = z := by
  rw [turnPath_apply]
  rw [spins_of_forall_le (fun side => by
      linarith [(norm_pairPoint_sub c side).2,
        norm_sub_le_norm_sub_add_norm_sub z (pairPoint c side) c]) t]
  exact rotation_apply_eq_self _ (.inr (discProfile_of_ge (by
    rw [Complex.normSq_eq_norm_sq]; nlinarith)))

/-- At time zero nothing moves. -/
theorem turnPath_zero (c : ℝ) (z : ℂ) : turnPath c 0 z = z := by
  rw [turnPath_apply, spins_apply]
  simp [rotation, phase]

/-- The disc within squared radius `2 / 3` is turned rigidly. -/
theorem rotation_disc_of_le (t : ℝ) (h : ‖z - c‖ ≤ 4 / 5) :
    rotation (c : ℂ) discProfile contDiff_discProfile t z = c + (z - c) * circlePoint t :=
  rotation_apply_of_eq_one _ _ (discProfile_of_le (by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg (z - c)]))

/-- The motion within a quarter of one of the points. -/
theorem turnPath_of_lt (side : Bool) (h : ‖z - pairPoint c side‖ < 1 / 4) (t : ℝ) :
    turnPath c t z = c + (pairPoint c side - c) * circlePoint t +
      (z - pairPoint c side) * phase spinProfile (-t) (z - pairPoint c side) * circlePoint t := by
  rw [turnPath_apply]
  rw [spins_of_lt side h, rotation_disc_of_le]
  · show (c : ℂ) + (pairPoint c side +
      (z - pairPoint c side) * phase spinProfile (-t) (z - pairPoint c side) - c) *
        circlePoint t = _
    ring
  · linarith [norm_sub_le_norm_sub_add_norm_sub
      (rotation (pairPoint c side) spinProfile contDiff_spinProfile (-t) z) (pairPoint c side) c,
      norm_rotation_sub contDiff_spinProfile (a := pairPoint c side) (-t) z,
      (norm_pairPoint_sub c side).2]

/-- Near one of the points the motion is a translation. -/
theorem turnPath_near (side : Bool) (h : ‖z - pairPoint c side‖ ≤ 1 / 5) (t : ℝ) :
    turnPath c t z = c + (pairPoint c side - c) * circlePoint t + (z - pairPoint c side) := by
  rw [turnPath_of_lt side (by linarith), phase, spinProfile_of_le (by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg (z - pairPoint c side)]), mul_one,
    mul_assoc, circlePoint]
  rw [← Complex.exp_add, show ((2 * Real.pi * -t : ℝ) : ℂ) * I + ((2 * Real.pi * t : ℝ) : ℂ) * I = 0
    by push_cast; ring, Complex.exp_zero, mul_one]

/-- A half turn carries a point next to the centre to the other. -/
theorem pairPoint_half (c : ℝ) (side : Bool) {u : ℂ} (hu : u = -1) :
    (c : ℂ) + (pairPoint c side - c) * u = pairPoint c (!side) := by
  subst hu
  rw [pairPoint, pairPoint]
  cases side <;> simp

/-- The value of a half turn in either direction. -/
theorem circlePoint_neg_half : circlePoint (-(1 / 2)) = -1 := by
  rw [circlePoint, show ((2 * Real.pi * -(1 / 2) : ℝ) : ℂ) * I = -(Real.pi * I) by push_cast; ring,
    Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

/-- The half turn exchanges the two points. -/
theorem turnPath_half_pairPoint (c : ℝ) (side : Bool) :
    turnPath c (1 / 2) (pairPoint c side) = pairPoint c (!side) := by
  rw [turnPath_near side (by simp), sub_self, add_zero, pairPoint_half c side circlePoint_half]

/-- Complex conjugation reverses the motion. -/
theorem turnPath_conj (c t : ℝ) (z : ℂ) : turnPath c t (conj z) = conj (turnPath c (-t) z) := by
  have key : ∀ (a : ℝ) (β : ℝ → ℝ) (hβ : ContDiff ℝ ∞ β) (s : ℝ) (w : ℂ),
      rotation (a : ℂ) β hβ s (conj w) = conj (rotation (a : ℂ) β hβ (-s) w) := fun a β hβ s w => by
    show (a : ℂ) + (conj w - a) * phase β s (conj w - a) =
      conj ((a : ℂ) + (w - a) * phase β (-s) (w - a))
    rw [map_add, map_mul, map_sub, Complex.conj_ofReal, phase, phase, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal, Complex.conj_I, show conj w - (a : ℂ) = conj (w - a) by simp,
      Complex.normSq_conj]
    congr 3
    push_cast
    ring
  rw [turnPath_apply, spins_apply, turnPath_apply, spins_apply]
  rw [pairPoint, pairPoint, key, key, key]

/-- The half turn backwards undoes the half turn. -/
theorem turnPath_neg_half (c : ℝ) (z : ℂ) :
    turnPath c (-(1 / 2)) (turnPath c (1 / 2) z) = z := by
  by_cases hA : ∃ side, ‖z - pairPoint c side‖ < 1 / 4
  · obtain ⟨side, h⟩ := hA
    rw [turnPath_of_lt side h, circlePoint_half, pairPoint_half c side rfl]
    set v := (z - pairPoint c side) * phase spinProfile (-(1 / 2)) (z - pairPoint c side) * -1
    have hv : ‖v‖ = ‖z - pairPoint c side‖ := by
      simp only [v, norm_mul, phase, Complex.norm_exp_ofReal_mul_I, norm_neg, norm_one, mul_one]
    rw [turnPath_of_lt (!side) (by rwa [add_sub_cancel_left, hv]), circlePoint_neg_half,
      pairPoint_half c (!side) rfl, Bool.not_not, add_sub_cancel_left, neg_neg]
    have e : phase spinProfile (1 / 2) v =
        phase spinProfile (1 / 2) (z - pairPoint c side) := by
      rw [phase, phase, Complex.normSq_eq_norm_sq v, hv, ← Complex.normSq_eq_norm_sq]
    rw [e]
    simp only [v]
    linear_combination (z - pairPoint c side) *
      phase_neg_mul spinProfile (1 / 2) (z - pairPoint c side)
  push Not at hA
  have e : turnPath c (1 / 2) z = rotation (c : ℂ) discProfile contDiff_discProfile (1 / 2) z := by
    rw [turnPath_apply, spins_of_forall_le hA]
  rw [e]
  set y := rotation (c : ℂ) discProfile contDiff_discProfile (1 / 2) z with hy
  have hfar : ∀ side, 1 / 4 ≤ ‖y - pairPoint c side‖ := fun side => by
    by_contra hlt
    have hyc : ‖z - c‖ ≤ 4 / 5 := by
      rw [← norm_rotation_sub contDiff_discProfile (1 / 2) z, ← hy]
      linarith [norm_sub_le_norm_sub_add_norm_sub y (pairPoint c side) c,
        (norm_pairPoint_sub c side).2]
    rw [hy, rotation_disc_of_le _ hyc, circlePoint_half,
      show (c : ℂ) + (z - c) * -1 - pairPoint c side = -(z - pairPoint c (!side)) by
        rw [← pairPoint_half c side rfl]; ring, norm_neg] at hlt
    exact hlt (hA _)
  rw [turnPath_apply, spins_of_forall_le hfar, hy]
  exact (rotation (c : ℂ) discProfile contDiff_discProfile (1 / 2)).symm_apply_apply z

/-- The half turn undoes the half turn backwards. -/
theorem turnPath_half_neg (c : ℝ) (z : ℂ) :
    turnPath c (1 / 2) (turnPath c (-(1 / 2)) z) = z := by
  have h := turnPath_neg_half c (conj z)
  rw [turnPath_conj, turnPath_conj, neg_neg] at h
  exact (starRingEnd ℂ).injective h

/-- The centres of the half turns of neighbours among the three points. -/
def IsTurnCentre (c : ℝ) : Prop := c = -(1 / 2) ∨ c = 1 / 2

/-- The two points turned are among the three. -/
theorem pairPoint_mem_points (hc : IsTurnCentre c) (side : Bool) :
    pairPoint c side ∈ points := by
  rcases hc with rfl | rfl <;> cases side <;> simp [pairPoint, points] <;> norm_num

/-- A point among the three that is not turned is far from the centre. -/
theorem pairPoint_or_far (hc : IsTurnCentre c) {p : ℂ} (hp : p ∈ points) :
    (∃ side, p = pairPoint c side) ∨ ‖p - c‖ = 3 / 2 := by
  simp only [points, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hc with rfl | rfl <;> rcases hp with rfl | rfl | rfl <;>
    first
    | (refine .inl ⟨true, ?_⟩; norm_num [pairPoint]; done)
    | (refine .inl ⟨false, ?_⟩; norm_num [pairPoint]; done)
    | (refine .inr ?_; norm_num [Complex.norm_def, Complex.normSq_apply])

/-- The half turn permutes the three points. -/
theorem turnPath_half_mem_points (hc : IsTurnCentre c) (hz : z ∈ points) :
    turnPath c (1 / 2) z ∈ points := by
  rcases pairPoint_or_far hc hz with ⟨side, rfl⟩ | h
  · rw [turnPath_half_pairPoint]; exact pairPoint_mem_points hc _
  · rw [turnPath_of_one_le (by linarith) _]; exact hz

/-- The half turn keeps the complement of the three points. -/
theorem turnPath_half_notMem_points (hc : IsTurnCentre c) (hz : z ∉ points) :
    turnPath c (1 / 2) z ∉ points := fun h => hz <| by
  have := turnPath_half_mem_points hc (turnPath_half_mem_points hc h)
  rcases pairPoint_or_far hc h with ⟨side, e⟩ | hfar
  · have hz' : z = pairPoint c (!side) := (turnPath c (1 / 2)).injective <| by
      rw [e, turnPath_half_pairPoint, Bool.not_not]
    exact hz' ▸ pairPoint_mem_points hc _
  · have hz' : z = turnPath c (1 / 2) z := (turnPath c (1 / 2)).injective
      (turnPath_of_one_le (by linarith) _).symm
    exact hz'.symm ▸ h

/-- **The half turn commutes with the push.** -/
theorem turnPath_half_pushOff (hc : IsTurnCentre c) (hz : z ∉ points) :
    pushOff (turnPath c (1 / 2) z) = turnPath c (1 / 2) (pushOff z) := by
  have hc' : ‖(c : ℂ)‖ = 1 / 2 := by rcases hc with rfl | rfl <;> norm_num
  have htri : ∀ w : ℂ, ‖w‖ ≤ ‖w - c‖ + 1 / 2 ∧ ‖w - c‖ ≥ ‖w‖ - 1 / 2 := fun w => by
    constructor <;> linarith [norm_le_norm_add_norm_sub' w (c : ℂ)]
  have hnear : ∀ {side : Bool} {w : ℂ}, ‖w - pairPoint c side‖ ≤ 1 / 5 →
      turnPath c (1 / 2) w = pairPoint c (!side) + (w - pairPoint c side) := fun {side w} hw => by
    rw [turnPath_near side hw, circlePoint_half, pairPoint_half c side rfl]
  rcases pushOff_cases hz with ⟨p, hp, hA, -, hA'⟩ | ⟨hB, hB', -⟩ | ⟨hC, hC', eC⟩
  · rcases pairPoint_or_far hc hp with ⟨side, rfl⟩ | hfar
    · rw [hnear hA'.le, hnear hA.le, pushOff_eq_add_smul hp hA,
        pushOff_eq_add_smul (pairPoint_mem_points hc _) (by rwa [add_sub_cancel_left]),
        add_sub_cancel_left, add_sub_cancel_left]
    · have h1 : ∀ w : ℂ, ‖w - p‖ < 1 / 5 → 1 ≤ ‖w - c‖ := fun w hw => by
        linarith [norm_sub_le_norm_sub_add_norm_sub p w c, norm_sub_rev p w]
      rw [turnPath_of_one_le (h1 _ hA) _, turnPath_of_one_le (h1 _ hA') _]
  · rw [turnPath_of_one_le (by linarith [(htri z).2]) _,
      turnPath_of_one_le (by linarith [(htri (pushOff z)).2]) _]
  rw [eC]
  rcases le_or_gt 1 ‖z - c‖ with h1 | h1
  · rw [turnPath_of_one_le h1 _, eC]
  set y := turnPath c (1 / 2) z with hy
  suffices h : ‖y - c‖ ≤ 21 / 20 ∧ ∀ side, 1 / 5 ≤ ‖y - pairPoint c side‖ by
    refine pushOff_eq_self (by linarith [(htri y).1]) fun p hp => ?_
    rcases pairPoint_or_far hc hp with ⟨side, rfl⟩ | hfar
    · exact h.2 side
    · linarith [norm_sub_le_norm_sub_add_norm_sub p y c, norm_sub_rev p y]
  by_cases hA : ∃ side, ‖z - pairPoint c side‖ < 1 / 4
  · obtain ⟨side, hs⟩ := hA
    have e : ‖y - pairPoint c (!side)‖ = ‖z - pairPoint c side‖ := by
      rw [hy, turnPath_of_lt side hs, circlePoint_half, pairPoint_half c side rfl,
        add_sub_cancel_left, norm_mul, norm_mul, phase, Complex.norm_exp_ofReal_mul_I, norm_neg,
        norm_one, mul_one, mul_one]
    refine ⟨by linarith [norm_sub_le_norm_sub_add_norm_sub y (pairPoint c (!side)) c,
      (norm_pairPoint_sub c (!side)).2], fun side' => ?_⟩
    rcases eq_or_ne side' (!side) with rfl | hne
    · rw [e]; exact hC' _ (pairPoint_mem_points hc side)
    · obtain rfl : side' = side := by cases side <;> cases side' <;> simp_all
      linarith [(norm_pairPoint_sub c side').1,
        norm_sub_le_norm_sub_add_norm_sub (pairPoint c side') y (pairPoint c (!side')),
        norm_sub_rev (pairPoint c side') y]
  push Not at hA
  have ey : y = rotation (c : ℂ) discProfile contDiff_discProfile (1 / 2) z := by
    rw [hy, turnPath_apply, spins_of_forall_le hA]
  have hyc : ‖y - c‖ = ‖z - c‖ := by rw [ey, norm_rotation_sub]
  refine ⟨by linarith, fun side => ?_⟩
  by_contra hlt
  have hzc : ‖z - c‖ ≤ 4 / 5 := by
    linarith [norm_sub_le_norm_sub_add_norm_sub y (pairPoint c side) c,
      (norm_pairPoint_sub c side).2]
  rw [ey, rotation_disc_of_le _ hzc, circlePoint_half,
    show (c : ℂ) + (z - c) * -1 - pairPoint c side = -(z - pairPoint c (!side)) by
      rw [← pairPoint_half c side rfl]; ring, norm_neg] at hlt
  linarith [hA (!side)]

/-- The motion is smooth in time and space together. -/
theorem contDiff_turnPath (c : ℝ) : ContDiff ℝ ∞ fun p : ℝ × ℂ => turnPath c p.1 p.2 := by
  have h₁ := (contDiff_rotation (c := pairPoint c true) contDiff_spinProfile).comp
    ((contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℂ)).neg.prodMk contDiff_snd)
  have h₂ := (contDiff_rotation (c := pairPoint c false) contDiff_spinProfile).comp
    ((contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℂ)).neg.prodMk h₁)
  exact (contDiff_rotation (c := (c : ℂ)) contDiff_discProfile).comp (contDiff_fst.prodMk h₂)

/-- The inverse motion is smooth in time and space together. -/
theorem contDiff_turnPath_symm (c : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℂ => (turnPath c p.1).symm p.2 := by
  have h₁ := contDiff_rotation_symm (c := (c : ℂ)) contDiff_discProfile
  have h₂ := (contDiff_rotation_symm (c := pairPoint c false) contDiff_spinProfile).comp
    ((contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℂ)).neg.prodMk h₁)
  exact (contDiff_rotation_symm (c := pairPoint c true) contDiff_spinProfile).comp
    ((contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℂ)).neg.prodMk h₂)

end Canon.FourPuncturedSphere

end
