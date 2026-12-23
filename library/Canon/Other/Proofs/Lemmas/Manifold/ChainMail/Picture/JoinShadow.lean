import Canon.Other.Proofs.Knot.Diagram.Projection
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.Route
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The shadows at the end of a pair of legs

In the vertical projection the arches of different pairs or of different radii are disjoint. The
meridian in the disc of a pair meets the left branch of each arch of its pair twice: lower down
where the arch is over, higher up where the meridian is over, and nothing else.

## Main definitions

* `Canon.ChainMail.archShadow`: the projection of an arch;
* `Canon.ChainMail.pairMeridian`: the meridian in the disc of a pair;
* `Canon.ChainMail.meetingAngle`: where it meets the branch with a given disc coordinate.

## Main results

* `Canon.ChainMail.archShadow_eq_iff`, `Canon.ChainMail.archShadow_eq_meridianShadow_iff`.
-/

open Set Real
open scoped ContDiff

noncomputable section

namespace Canon.ChainMail


/-- The vertical projection of the arch about `(c, H)` of radius `r`. -/
def archShadow (c H r t : ℝ) : ℝ × ℝ := (c + r * archTurn t, H + r * archRise t)

theorem archShadow_eq (c H r v t : ℝ) :
    archShadow c H r t = (archPoint c H r v t 0, archPoint c H r v t 1) := by
  simp [archShadow, archPoint]

theorem hasDerivAt_archShadow (c H r t : ℝ) :
    HasDerivAt (archShadow c H r) (r * deriv archTurn t, r * deriv archRise t) t :=
  (((contDiff_archTurn.differentiable (by simp) t).hasDerivAt.const_mul r).const_add c).prodMk
    (((contDiff_archRise.differentiable (by simp) t).hasDerivAt.const_mul r).const_add H)

/-- The projection of an arch is immersed. -/
theorem deriv_archShadow_ne_zero (c H : ℝ) {r : ℝ} (hr : r ≠ 0) (t : ℝ) :
    deriv (archShadow c H r) t ≠ 0 := by
  rw [(hasDerivAt_archShadow c H r t).deriv]
  intro h
  rw [Prod.mk_eq_zero, mul_eq_zero, mul_eq_zero, or_iff_right hr, or_iff_right hr] at h
  have := cross_arch_pos t
  rw [h.1, h.2] at this
  simp at this

/-- The middle third of an arch stays above one radius below its centre. -/
theorem neg_one_lt_archRise {t : ℝ} (ht : |t| < 1) : -1 < archRise t := by
  have hg := abs_archTurn_le t
  have h : t * archTurn t < 1 := by
    refine (le_abs_self _).trans_lt ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg t) hg).trans_lt ht
  obtain ⟨g₀, g₁⟩ := abs_le.1 hg
  rw [archRise]
  nlinarith

/-- The middle part of an arch stays above three halves of a radius below its centre. -/
theorem neg_three_halves_le_archRise {t : ℝ} (ht : |t| ≤ 3 / 2) : -(3 / 2 : ℝ) ≤ archRise t := by
  rcases lt_or_ge |t| 1 with h | h
  · linarith [neg_one_lt_archRise h]
  rcases le_abs'.1 h with h | h
  · rw [archRise_of_le_neg_one h]
    linarith [abs_le.1 ht]
  · rw [archRise_of_one_le h]
    linarith [abs_le.1 ht]

theorem archCentre_sub_eight {p : ℕ} (hp : p % 2 = 0) : archCentre p - 8 = 16 * p := by
  have h : (p : ℝ) = 2 * (p / 2 : ℕ) := by
    exact_mod_cast (show p = 2 * (p / 2) by omega)
  rw [archCentre, h]
  ring

/-- Arches meet in projection only if they are the same. -/
theorem archShadow_eq_iff {p q : ℕ} {H u u' s t : ℝ} (hu : |u| ≤ 1 / 8) (hu' : |u'| ≤ 1 / 8) :
    archShadow (archCentre p) H (archRadius p u) s =
        archShadow (archCentre q) H (archRadius q u') t ↔
      p / 2 = q / 2 ∧ archRadius p u = archRadius q u' ∧ s = t := by
  refine ⟨fun e => ?_, ?_⟩
  · obtain ⟨r0, r1⟩ := archRadius_mem p hu
    obtain ⟨r0', r1'⟩ := archRadius_mem q hu'
    have e₀ : archCentre p + archRadius p u * archTurn s =
        archCentre q + archRadius q u' * archTurn t := congrArg Prod.fst e
    have e₁ : H + archRadius p u * archRise s = H + archRadius q u' * archRise t :=
      congrArg Prod.snd e
    have hpq : p / 2 = q / 2 := by
      obtain ⟨a0, a1⟩ := abs_le.1 (abs_archTurn_le s)
      obtain ⟨b0, b1⟩ := abs_le.1 (abs_archTurn_le t)
      simp only [archCentre] at e₀
      rcases lt_trichotomy (p / 2) (q / 2) with h | h | h
      · have : ((p / 2 : ℕ) : ℝ) + 1 ≤ (q / 2 : ℕ) := by exact_mod_cast h
        nlinarith
      · exact h
      · have : ((q / 2 : ℕ) : ℝ) + 1 ≤ (p / 2 : ℕ) := by exact_mod_cast h
        nlinarith
    have ec : archCentre p = archCentre q := by simp only [archCentre, hpq]
    rw [ec] at e₀
    exact ⟨hpq, arch_injective (by linarith) (by linarith) (by linarith) (by linarith)⟩
  · rintro ⟨h, hr, rfl⟩
    simp only [archCentre, h, hr]

variable {β : Type*} (L' : List β)

/-- The meridian in the disc of the pair whose left leg ends at the place `p`. -/
def pairMeridian (p : ℕ) (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[16 * (p : ℝ) + 3 / 40 * cos θ, joinHeight L' + 3 / 40 * sin θ / 4, 3 / 40 * sin θ]

/-- The vertical projection of the meridian. -/
def meridianShadow (p : ℕ) (θ : ℝ) : ℝ × ℝ :=
  (16 * (p : ℝ) + 3 / 40 * cos θ, joinHeight L' + 3 / 40 * sin θ / 4)

theorem meridianShadow_eq (p : ℕ) (θ : ℝ) :
    meridianShadow L' p θ = (pairMeridian L' p θ 0, pairMeridian L' p θ 1) := by
  simp [meridianShadow, pairMeridian]

/-- The meridian is made of leg points in the disc of its pair. -/
theorem pairMeridian_eq_legPoint [DecidableEq β] {L L' : List β} (hp : L.Perm L') (x : β)
    (θ : ℝ) : pairMeridian L' (L'.idxOf x) θ =
      legPoint L L' x (joinHeight L' + 3 / 40 * sin θ / 4) (3 / 40 * cos θ) (3 / 40 * sin θ) := by
  rw [legPoint_final hp x, pairMeridian]
  simp only [joinHeight]
  linarith [neg_one_le_sin θ]

theorem hasDerivAt_meridianShadow (p : ℕ) (θ : ℝ) :
    HasDerivAt (meridianShadow L' p) (-(3 / 40 * sin θ), 3 / 40 * cos θ / 4) θ := by
  refine ((((hasDerivAt_cos θ).const_mul (3 / 40 : ℝ)).const_add (16 * (p : ℝ))).congr_deriv
    ?_).prodMk ((((hasDerivAt_sin θ).const_mul (3 / 40 : ℝ)).div_const 4).const_add _)
  ring

/-- The projection of the meridian is immersed. -/
theorem deriv_meridianShadow_ne_zero (p : ℕ) (θ : ℝ) : deriv (meridianShadow L' p) θ ≠ 0 := by
  rw [(hasDerivAt_meridianShadow L' p θ).deriv]
  intro h
  have hs : sin θ = 0 := by simpa using congrArg Prod.fst h
  have hc : cos θ = 0 := by simpa using congrArg Prod.snd h
  simpa [hs, hc] using sin_sq_add_cos_sq θ

/-- Two meridians meet in projection only at one point of one meridian. -/
theorem meridianShadow_eq_iff {p q : ℕ} {θ θ' : ℝ} :
    meridianShadow L' p θ = meridianShadow L' q θ' ↔
      p = q ∧ ∃ m : ℤ, θ' = θ + m * (2 * π) := by
  constructor
  · intro e
    have e₀ : 16 * (p : ℝ) + 3 / 40 * cos θ = 16 * q + 3 / 40 * cos θ' := congrArg Prod.fst e
    have e₁ : joinHeight L' + 3 / 40 * sin θ / 4 = joinHeight L' + 3 / 40 * sin θ' / 4 :=
      congrArg Prod.snd e
    have hpq : p = q := by
      have := neg_one_le_cos θ
      have := cos_le_one θ
      have := neg_one_le_cos θ'
      have := cos_le_one θ'
      rcases lt_trichotomy p q with h | h | h
      · have : (p : ℝ) + 1 ≤ q := by exact_mod_cast h
        linarith
      · exact h
      · have : (q : ℝ) + 1 ≤ p := by exact_mod_cast h
        linarith
    subst hpq
    have h : (θ' : Real.Angle) = θ :=
      Real.Angle.cos_sin_inj (by linarith) (by linarith)
    obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
    exact ⟨rfl, m, by linarith⟩
  · rintro ⟨rfl, m, rfl⟩
    simp [meridianShadow, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

/-- The parameter at which the meridian meets the branch with the disc coordinate `u`. -/
def meridianArchParameter (p : ℕ) (u θ : ℝ) : ℝ :=
  (joinHeight L' + 3 / 40 * sin θ / 4 - archHeight L') / archRadius p u

theorem meridianArchParameter_lt_neg_one (p : ℕ) {u : ℝ} (hu : |u| ≤ 1 / 8) (θ : ℝ) :
    meridianArchParameter L' p u θ < -1 := by
  obtain ⟨r0, r1⟩ := archRadius_mem p hu
  rw [meridianArchParameter, div_lt_iff₀ (by linarith)]
  simp only [joinHeight, archHeight]
  linarith [sin_le_one θ]

/-- **An arch meets the meridian in projection only on the left branch of its pair.** -/
theorem archShadow_eq_meridianShadow_iff {p q : ℕ} (hp : p % 2 = 0) {u t θ : ℝ}
    (hu : |u| ≤ 1 / 8) :
    archShadow (archCentre q) (archHeight L') (archRadius q u) t = meridianShadow L' p θ ↔
      q / 2 = p / 2 ∧ 3 / 40 * cos θ = (if q % 2 = 0 then u else -u) ∧
        t = meridianArchParameter L' q u θ := by
  obtain ⟨r0, r1⟩ := archRadius_mem q hu
  have hlt := meridianArchParameter_lt_neg_one L' q hu θ
  have hval : -archRadius q u = -8 + (if q % 2 = 0 then u else -u) := by
    rw [archRadius]
    split_ifs <;> ring
  constructor
  · intro e
    have e₀ : archCentre q + archRadius q u * archTurn t = 16 * p + 3 / 40 * cos θ :=
      congrArg Prod.fst e
    have e₁ : archHeight L' + archRadius q u * archRise t =
        joinHeight L' + 3 / 40 * sin θ / 4 := congrArg Prod.snd e
    have hh : archRadius q u * archRise t < -archRadius q u := by
      simp only [joinHeight, archHeight] at e₁
      linarith [sin_le_one θ]
    have ht : 1 ≤ |t| := by
      by_contra! ht
      nlinarith [neg_one_lt_archRise ht]
    rw [← archCentre_sub_eight hp] at e₀
    obtain ⟨c0, c1⟩ : -1 ≤ cos θ ∧ cos θ ≤ 1 := ⟨neg_one_le_cos θ, cos_le_one θ⟩
    obtain ⟨a0, a1⟩ := abs_le.1 (abs_archTurn_le t)
    have hpq : q / 2 = p / 2 := by
      simp only [archCentre] at e₀
      rcases lt_trichotomy (q / 2) (p / 2) with h | h | h
      · have : ((q / 2 : ℕ) : ℝ) + 1 ≤ (p / 2 : ℕ) := by exact_mod_cast h
        nlinarith
      · exact h
      · have : ((p / 2 : ℕ) : ℝ) + 1 ≤ (q / 2 : ℕ) := by exact_mod_cast h
        nlinarith
    have ec : archCentre q = archCentre p := by simp only [archCentre, hpq]
    rcases le_abs'.1 ht with ht | ht
    · rw [archTurn_of_le_neg_one ht, ec] at e₀
      rw [archRise_of_le_neg_one ht] at e₁
      refine ⟨hpq, by linarith, ?_⟩
      rw [meridianArchParameter, eq_div_iff (by linarith)]
      linarith
    · rw [archTurn_of_one_le ht, ec] at e₀
      linarith
  · rintro ⟨hpq, hc, rfl⟩
    have ec : archCentre q = archCentre p := by simp only [archCentre, hpq]
    rw [archShadow, meridianShadow, archTurn_of_le_neg_one hlt.le,
      archRise_of_le_neg_one hlt.le, meridianArchParameter, mul_div_cancel₀ _ (by linarith), ec,
      ← archCentre_sub_eight hp, hc]
    refine Prod.ext ?_ ?_ <;> simp only <;> linarith

/-- The angle in `(0, π)` at which the meridian meets the branch with the disc coordinate `u`. -/
def meetingAngle (u : ℝ) : ℝ := arccos (40 / 3 * u)

theorem meetingAngle_mem {u : ℝ} (hu : |u| ≤ 1 / 16) : meetingAngle u ∈ Ioo 0 π := by
  obtain ⟨u0, u1⟩ := abs_le.1 hu
  exact ⟨arccos_pos.2 (by linarith), (arccos_le_pi _).lt_of_ne fun h => by
    linarith [arccos_eq_pi.1 h]⟩

/-- The meridian meets the branch twice, at opposite angles. -/
theorem cos_eq_iff_meetingAngle {u θ : ℝ} (hu : |u| ≤ 1 / 16) (hθ : θ ∈ Ioc (-π) π) :
    3 / 40 * cos θ = u ↔ θ = meetingAngle u ∨ θ = -meetingAngle u := by
  obtain ⟨u0, u1⟩ := abs_le.1 hu
  have hc : cos (meetingAngle u) = 40 / 3 * u := cos_arccos (by linarith) (by linarith)
  constructor
  · intro h
    have e : 40 / 3 * u = cos θ := by linarith
    rcases le_total 0 θ with h0 | h0
    · exact .inl (by rw [meetingAngle, e, arccos_cos h0 hθ.2])
    · refine .inr ?_
      rw [meetingAngle, e, ← cos_neg, arccos_cos (by linarith) (by linarith [hθ.1]), neg_neg]
  · rintro (rfl | rfl)
    · linarith
    · rw [cos_neg]
      linarith

/-- The further right a branch lies, the smaller is the angle at which it is met. -/
theorem strictAntiOn_meetingAngle : StrictAntiOn meetingAngle (Icc (-(1 / 16)) (1 / 16)) :=
  fun a ha b hb h => strictAntiOn_arccos
    (show 40 / 3 * a ∈ Icc (-1 : ℝ) 1 from ⟨by linarith [ha.1], by linarith [ha.2]⟩)
    (show 40 / 3 * b ∈ Icc (-1 : ℝ) 1 from ⟨by linarith [hb.1], by linarith [hb.2]⟩)
    (by linarith)

/-- The meridian is over a branch exactly where it meets it above the middle of the disc. -/
theorem depth_lt_pairMeridian_iff {p : ℕ} {u v θ : ℝ} (hv : v < 0)
    (huv : u ^ 2 + v ^ 2 ≤ (1 / 16) ^ 2) (hc : 3 / 40 * cos θ = u) :
    (v < pairMeridian L' p θ 2 ↔ 0 < sin θ) ∧ (pairMeridian L' p θ 2 < v ↔ sin θ < 0) := by
  have e : pairMeridian L' p θ 2 = 3 / 40 * sin θ := by simp [pairMeridian]
  rw [e]
  have hs : v ^ 2 < (3 / 40 * sin θ) ^ 2 := by
    have : (3 / 40 * sin θ) ^ 2 + u ^ 2 = (3 / 40) ^ 2 := by
      rw [← hc]
      linear_combination (9 / 1600 : ℝ) * sin_sq_add_cos_sq θ
    nlinarith
  rcases lt_trichotomy (sin θ) 0 with h | h | h
  · have hlt : 3 / 40 * sin θ < v := by nlinarith
    exact ⟨⟨fun h' => absurd h' hlt.not_gt, fun h' => absurd h' h.not_gt⟩,
      ⟨fun _ => h, fun _ => hlt⟩⟩
  · rw [h] at hs
    nlinarith
  · have hgt : v < 3 / 40 * sin θ := by linarith
    exact ⟨⟨fun _ => h, fun _ => hgt⟩,
      ⟨fun h' => absurd h' hgt.not_gt, fun h' => absurd h' h.not_gt⟩⟩

end Canon.ChainMail

end
