import Canon.Other.Proofs.Knot.Diagram.Plane
import Canon.Other.Proofs.Lemmas.Knot.Tangle.ClosureChart
import Canon.Other.Proofs.Lemmas.Knot.Tangle.StraightMotion
import Canon.Other.Proofs.Lemmas.Knot.TangleReidemeister.Events
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Family
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# A motion of tangles closed up to a moving link

The slab is carried into the unit disc by its chart, each arc is closed up outside the disc by
the mirror image of its initial position, and the rim of the disc is one further component above
all others. A motion whose arcs are straight near their ends thus gives a smooth moving link.
-/

noncomputable section

open Set Filter Topology Real
open scoped ContDiff

namespace Canon

/-- A time that runs from zero to one with nonzero speed in between and stays in `[0, 1]`. -/
def squeezeTime (τ : ℝ) : ℝ := (1 - cos (π * τ)) / 2

lemma squeezeTime_mem (τ : ℝ) : squeezeTime τ ∈ Icc (0 : ℝ) 1 := by
  constructor <;> simp only [squeezeTime] <;> linarith [neg_one_le_cos (π * τ), cos_le_one (π * τ)]

@[simp] lemma squeezeTime_zero : squeezeTime 0 = 0 := by simp [squeezeTime]

@[simp] lemma squeezeTime_one : squeezeTime 1 = 1 := by norm_num [squeezeTime]

lemma contDiff_squeezeTime : ContDiff ℝ ∞ squeezeTime :=
  (contDiff_const.sub (contDiff_cos.comp (contDiff_const.mul contDiff_id))).div_const 2

lemma deriv_squeezeTime_pos {τ : ℝ} (h : τ ∈ Ioo (0 : ℝ) 1) : 0 < deriv squeezeTime τ := by
  have hd : HasDerivAt squeezeTime (π * sin (π * τ) / 2) τ := by
    have := ((((hasDerivAt_id τ).const_mul π).cos).const_sub 1).div_const 2
    refine this.congr_deriv ?_
    simp [mul_comm]
  rw [hd.deriv]
  have := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos h.1) (mul_lt_of_lt_one_right pi_pos h.2)
  positivity

/-- The reflection in the lower face. -/
def reflectFace : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)

@[simp] lemma reflectFace_apply (p : ℝ × ℝ) : reflectFace p = (p.1, -p.2) := rfl

/-- Two whole periods apart means equal for heights less than one period apart. -/
lemma eq_zero_of_abs_lt_two {k : ℤ} (h : |2 * (k : ℝ)| < 2) : k = 0 := by
  rw [abs_lt] at h
  have h₁ : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith
  have h₂ : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
  rw [Int.cast_lt] at h₁ h₂
  omega

namespace Tangle

variable {n m : ℕ} {T : Tangle n m}

/-- The numbering of the components of the closed-up tangle, `none` being the rim. -/
def closureIndex (T : Tangle n m) :
    Option T.Component ≃ Fin (T.numArcs + T.numCircles + 1) :=
  finSumFinEquiv.optionCongr.trans (finSuccEquiv _).symm

namespace Motion

variable (G : T.Motion)

lemma exists_closureRange : ∃ R > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ c, ∀ t ∈ Icc (0 : ℝ) 1,
    |G.curve c (u, t) 0| < R ∧ |G.curve c (u, t) 1| < R := by
  obtain ⟨R, hR⟩ := (isCompact_iUnion fun c => (isCompact_Icc.prod isCompact_Icc).image
    (G.contDiff c).continuous).isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin 3))
  refine ⟨max R 1, lt_max_of_lt_right one_pos, fun u hu c t ht => ?_⟩
  have hmem : ‖G.curve c (u, t)‖ < R := by
    simpa [dist_zero_right] using hR (mem_iUnion.2 ⟨c, (u, t), ⟨hu, ht⟩, rfl⟩)
  constructor <;>
    exact lt_max_of_lt_left ((Real.norm_eq_abs _).symm.trans_lt
      ((PiLp.norm_apply_le _ _).trans_lt hmem))

/-- A bound for the horizontal coordinates of the points of the motion. -/
def closureRange : ℝ := G.exists_closureRange.choose

lemma closureRange_pos : 0 < G.closureRange := G.exists_closureRange.choose_spec.1

variable {G} in
lemma circle_add_int {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (i : Fin T.numCircles) (t : ℝ) (k : ℤ) :
    G.curve (.inr i) (u, t + k) = G.curve (.inr i) (u, t) :=
  (G.admits u hu).add_period (c := .inr i) (k := k) trivial t

/-- The parameters of a component that are used. -/
lemma abs_lt_closureRange {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (c : T.Component) {t : ℝ}
    (ht : t ∈ T.paramSet c) :
    |G.curve c (u, t) 0| < G.closureRange ∧ |G.curve c (u, t) 1| < G.closureRange := by
  rcases c with i | i
  · exact G.exists_closureRange.choose_spec.2 u hu _ t ht
  · rw [show t = Int.fract t + (⌊t⌋ : ℝ) from (Int.fract_add_floor t).symm,
      circle_add_int hu]
    exact G.exists_closureRange.choose_spec.2 u hu _ _
      ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩

lemma neg_closureRange_lt {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (c : T.Component) {t : ℝ}
    (ht : t ∈ T.paramSet c) : -G.closureRange < (G.plane c (u, t)).1 :=
  (abs_lt.1 (G.abs_lt_closureRange hu c ht).1).1

/-- The projection of the closed-up motion. -/
def closurePlane : Option T.Component → ℝ × ℝ → ℝ × ℝ
  | some (.inl i), w =>
    if Int.fract w.2 ≤ 1 / 2 then
      slabChart G.closureRange (G.plane (.inl i) (squeezeTime w.1, 2 * Int.fract w.2))
    else slabChart G.closureRange (reflectFace (G.plane (.inl i) (0, 2 - 2 * Int.fract w.2)))
  | some (.inr i), w => slabChart G.closureRange (G.plane (.inr i) (squeezeTime w.1, w.2))
  | none, w => (sin (2 * π * w.2), -cos (2 * π * w.2))

/-- The height of the closed-up motion. -/
def closureHeight : Option T.Component → ℝ × ℝ → ℝ
  | some (.inl i), w =>
    if Int.fract w.2 ≤ 1 / 2 then -G.curve (.inl i) (squeezeTime w.1, 2 * Int.fract w.2) 1
    else -G.curve (.inl i) (0, 2 - 2 * Int.fract w.2) 1
  | some (.inr i), w => -G.curve (.inr i) (squeezeTime w.1, w.2) 1
  | none, _ => G.closureRange

/-- The parameter `s` of the motion is the one of the closed-up component at `t`, in the disc. -/
def IsUpperParam (c : T.Component) (t s : ℝ) : Prop :=
  c.elim (fun _ => Int.fract t ≤ 1 / 2 ∧ s = 2 * Int.fract t) fun _ =>
    s ∈ Icc (0 : ℝ) 1 ∧ ∃ k : ℤ, s = t + k

variable {G}

lemma IsUpperParam.mem {c : T.Component} {t s : ℝ} (h : IsUpperParam c t s) :
    s ∈ Icc (0 : ℝ) 1 := by
  rcases c with i | i
  · obtain ⟨h₁, rfl⟩ := h
    exact ⟨by linarith [Int.fract_nonneg t], by linarith⟩
  · exact h.1

/-- Equal points in the disc come from parameters that differ by whole turns. -/
lemma IsUpperParam.exists_eq_add {c : T.Component} {t t' s s' : ℝ} {k : ℤ}
    (h : IsUpperParam c t s) (h' : IsUpperParam c t' s') (hk : T.IsPeriod c k)
    (hs : s' = s + k) : ∃ l : ℤ, t' = t + l := by
  rcases c with i | i
  · obtain ⟨-, rfl⟩ := h
    obtain ⟨-, rfl⟩ := h'
    obtain rfl : k = 0 := hk
    refine ⟨⌊t'⌋ - ⌊t⌋, ?_⟩
    push_cast at hs ⊢
    linarith [Int.fract_add_floor t, Int.fract_add_floor t']
  · obtain ⟨-, a, rfl⟩ := h
    obtain ⟨-, b, rfl⟩ := h'
    refine ⟨a - b + k, ?_⟩
    push_cast
    linarith

/-- A point of a closed-up component lies in the disc as a point of the motion, or outside as a
mirrored point of its initial position. -/
theorem closure_cases (c : T.Component) (τ t : ℝ) :
    (∃ s, IsUpperParam c t s ∧
      G.closurePlane (some c) (τ, t) =
        slabChart G.closureRange (G.plane c (squeezeTime τ, s)) ∧
      G.closureHeight (some c) (τ, t) = -G.curve c (squeezeTime τ, s) 1) ∨
    ∃ i, c = .inl i ∧ 1 / 2 < Int.fract t ∧
      G.closurePlane (some c) (τ, t) =
        slabChart G.closureRange (reflectFace (G.plane c (0, 2 - 2 * Int.fract t))) ∧
      G.closureHeight (some c) (τ, t) = -G.curve c (0, 2 - 2 * Int.fract t) 1 := by
  rcases c with i | i
  · by_cases h : Int.fract t ≤ 1 / 2
    · exact .inl ⟨_, ⟨h, rfl⟩, if_pos h, if_pos h⟩
    · exact .inr ⟨i, rfl, not_le.1 h, if_neg h, if_neg h⟩
  · have e : G.curve (.inr i) (squeezeTime τ, t) =
        G.curve (.inr i) (squeezeTime τ, Int.fract t) := by
      conv_lhs => rw [← Int.fract_add_floor t, circle_add_int (squeezeTime_mem τ)]
    refine .inl ⟨_, ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, -⌊t⌋, by
      rw [Int.fract, Int.cast_neg, sub_eq_add_neg]⟩, ?_, ?_⟩
    · show slabChart _ (frontProjection _) = _
      rw [e]
      rfl
    · show -G.curve _ _ 1 = _
      rw [e]

/-- The slab height of a point of the motion. -/
lemma plane_snd_mem {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (c : T.Component) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : (G.plane c (u, s)).2 ∈ Icc (0 : ℝ) 1 ∧
      (((G.plane c (u, s)).2 = 0 ∨ (G.plane c (u, s)).2 = 1) →
        ∃ i, c = .inl i ∧ (s = 0 ∨ s = 1)) := by
  rcases c with i | i
  · rcases hs.1.eq_or_lt with rfl | h₀
    · refine ⟨?_, fun _ => ⟨i, rfl, .inl rfl⟩⟩
      show G.curve (.inl i) (u, 0) 2 ∈ _
      have := (G.admits u hu).arc_endpoint i 0
      simp only [Fin.val_zero, Nat.cast_zero] at this
      rw [this]
      cases T.endpoint (i, 0) <;> simp [tangleBoundaryPoint]
    · rcases hs.2.eq_or_lt with rfl | h₁
      · refine ⟨?_, fun _ => ⟨i, rfl, .inr rfl⟩⟩
        show G.curve (.inl i) (u, 1) 2 ∈ _
        have := (G.admits u hu).arc_endpoint i 1
        simp only [Fin.val_one, Nat.cast_one] at this
        rw [this]
        cases T.endpoint (i, 1) <;> simp [tangleBoundaryPoint]
      · have h := (G.admits u hu).arc_mem_slab i s ⟨h₀, h₁⟩
        exact ⟨Ioo_subset_Icc_self h,
          fun e => e.elim (fun e => absurd e h.1.ne') (fun e => absurd e h.2.ne)⟩
  · have h := (G.admits u hu).circle_mem_slab i s
    exact ⟨Ioo_subset_Icc_self h,
      fun e => e.elim (fun e => absurd e h.1.ne') (fun e => absurd e h.2.ne)⟩

lemma lower_snd_mem (i : Fin T.numArcs) {t : ℝ} (ht : 1 / 2 < Int.fract t) :
    (G.plane (.inl i) (0, 2 - 2 * Int.fract t)).2 ∈ Ioo (0 : ℝ) 1 :=
  (G.admits 0 ⟨le_rfl, zero_le_one⟩).arc_mem_slab i _
    ⟨by linarith [Int.fract_lt_one t], by linarith⟩

/-- Where two closed-up components meet, off the rim: over a meeting of the motion in the disc,
or over one of its initial position outside. -/
theorem closure_meet {c d : T.Component} {τ t t' : ℝ}
    (he : G.closurePlane (some c) (τ, t) = G.closurePlane (some d) (τ, t')) :
    (∃ s s', IsUpperParam c t s ∧ IsUpperParam d t' s' ∧
      G.plane c (squeezeTime τ, s) = G.plane d (squeezeTime τ, s') ∧
      G.closureHeight (some c) (τ, t) = -G.curve c (squeezeTime τ, s) 1 ∧
      G.closureHeight (some d) (τ, t') = -G.curve d (squeezeTime τ, s') 1) ∨
    ∃ i j, c = .inl i ∧ d = .inl j ∧ 1 / 2 < Int.fract t ∧ 1 / 2 < Int.fract t' ∧
      G.plane c (0, 2 - 2 * Int.fract t) = G.plane d (0, 2 - 2 * Int.fract t') ∧
      G.closureHeight (some c) (τ, t) = -G.curve c (0, 2 - 2 * Int.fract t) 1 ∧
      G.closureHeight (some d) (τ, t') = -G.curve d (0, 2 - 2 * Int.fract t') 1 := by
  have hu := squeezeTime_mem τ
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hup : ∀ {c : T.Component} {t s : ℝ}, IsUpperParam c t s →
      -G.closureRange < (G.plane c (squeezeTime τ, s)).1 ∧
        (G.plane c (squeezeTime τ, s)).2 ∈ Icc (0 : ℝ) 1 := fun h =>
    ⟨G.neg_closureRange_lt hu _ (T.Icc_subset_paramSet _ h.mem), (plane_snd_mem hu _ h.mem).1⟩
  have hlow : ∀ (i : Fin T.numArcs) {t : ℝ}, 1 / 2 < Int.fract t →
      -G.closureRange < (reflectFace (G.plane (.inl i) (0, 2 - 2 * Int.fract t))).1 ∧
        (reflectFace (G.plane (.inl i) (0, 2 - 2 * Int.fract t))).2 ∈ Ioo (-1 : ℝ) 0 :=
    fun i t ht => ⟨G.neg_closureRange_lt h0 (.inl i)
      ⟨by linarith [Int.fract_lt_one t], by linarith⟩, by
      have := lower_snd_mem (G := G) i ht
      simp only [reflectFace_apply, mem_Ioo] at this ⊢
      constructor <;> linarith⟩
  rcases closure_cases (G := G) c τ t with ⟨s, hs, p₁, z₁⟩ | ⟨i, rfl, hi, p₁, z₁⟩ <;>
    rcases closure_cases (G := G) d τ t' with ⟨s', hs', p₂, z₂⟩ | ⟨j, rfl, hj, p₂, z₂⟩ <;>
    rw [p₁, p₂] at he
  · obtain ⟨hx, k, hk⟩ := slabChart_eq_imp (hup hs).1 (hup hs').1 he
    obtain rfl := eq_zero_of_abs_lt_two (k := k) (by
      rw [abs_lt]
      constructor <;> linarith [(hup hs).2.1, (hup hs).2.2, (hup hs').2.1, (hup hs').2.2])
    exact .inl ⟨s, s', hs, hs', (Prod.ext hx (by simpa using hk)).symm, z₁, z₂⟩
  · obtain ⟨-, k, hk⟩ := slabChart_eq_imp (hup hs).1 (hlow j hj).1 he
    obtain rfl := eq_zero_of_abs_lt_two (k := k) (by
      rw [abs_lt]
      constructor <;> linarith [(hup hs).2.1, (hup hs).2.2, (hlow j hj).2.1, (hlow j hj).2.2])
    exfalso
    simp only [Int.cast_zero, mul_zero, add_zero] at hk
    linarith [(hup hs).2.1, (hlow j hj).2.2]
  · obtain ⟨-, k, hk⟩ := slabChart_eq_imp (hlow i hi).1 (hup hs').1 he
    obtain rfl := eq_zero_of_abs_lt_two (k := k) (by
      rw [abs_lt]
      constructor <;> linarith [(hup hs').2.1, (hup hs').2.2, (hlow i hi).2.1, (hlow i hi).2.2])
    exfalso
    simp only [Int.cast_zero, mul_zero, add_zero] at hk
    linarith [(hup hs').2.1, (hlow i hi).2.2]
  · obtain ⟨hx, k, hk⟩ := slabChart_eq_imp (hlow i hi).1 (hlow j hj).1 he
    obtain rfl := eq_zero_of_abs_lt_two (k := k) (by
      rw [abs_lt]
      constructor <;> linarith [(hlow i hi).2.1, (hlow i hi).2.2, (hlow j hj).2.1, (hlow j hj).2.2])
    simp only [reflectFace_apply, Int.cast_zero, mul_zero, add_zero] at hx hk
    exact .inr ⟨i, j, rfl, rfl, hi, hj, (Prod.ext hx (by linarith)).symm, z₁, z₂⟩

/-- A component meets the rim at the ends of an arc only, where it lies below it. -/
theorem closure_meet_rim {c : T.Component} {τ t t' : ℝ}
    (he : G.closurePlane (some c) (τ, t) = G.closurePlane none (τ, t')) :
    ∃ i, c = .inl i ∧ (Int.fract t = 0 ∨ Int.fract t = 1 / 2) := by
  have hu := squeezeTime_mem τ
  have hc :
      (G.closurePlane (some c) (τ, t)).1 ^ 2 + (G.closurePlane (some c) (τ, t)).2 ^ 2 = 1 := by
    rw [he]
    show sin _ ^ 2 + (-cos _) ^ 2 = 1
    rw [neg_sq, sin_sq_add_cos_sq]
  rcases closure_cases (G := G) c τ t with ⟨s, hs, p₁, -⟩ | ⟨i, rfl, hi, p₁, -⟩ <;> rw [p₁] at hc
  · rw [slabChart_mem_circle_iff
      (G.neg_closureRange_lt hu _ (T.Icc_subset_paramSet _ hs.mem))] at hc
    obtain ⟨hz, hends⟩ := plane_snd_mem (G := G) hu c hs.mem
    have hend : (G.plane c (squeezeTime τ, s)).2 = 0 ∨ (G.plane c (squeezeTime τ, s)).2 = 1 := by
      by_contra hn
      rw [not_or] at hn
      exact (sin_pos_of_pos_of_lt_pi (mul_pos pi_pos (hz.1.lt_of_ne (Ne.symm hn.1)))
        (mul_lt_of_lt_one_right pi_pos (hz.2.lt_of_ne hn.2))).ne' hc
    obtain ⟨i, rfl, h⟩ := hends hend
    obtain ⟨-, rfl⟩ := hs
    exact ⟨i, rfl, h.imp (fun h => by linarith) fun h => by linarith⟩
  · have ht : 2 - 2 * Int.fract t ∈ T.paramSet (.inl i) :=
      show _ ∈ Icc (0 : ℝ) 1 from ⟨by linarith [Int.fract_lt_one t], by linarith⟩
    rw [slabChart_mem_circle_iff (p := reflectFace _)
      (G.neg_closureRange_lt (u := 0) ⟨le_rfl, zero_le_one⟩ (.inl i) ht), reflectFace_apply] at hc
    have hz := lower_snd_mem (G := G) i hi
    simp only [mul_neg, sin_neg, neg_eq_zero] at hc
    exact absurd hc (sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hz.1)
      (mul_lt_of_lt_one_right pi_pos hz.2)).ne'

lemma closureHeight_lt_rim (c : T.Component) (τ t : ℝ) :
    G.closureHeight (some c) (τ, t) < G.closureRange := by
  rcases closure_cases (G := G) c τ t with ⟨s, hs, -, z⟩ | ⟨i, rfl, hi, -, z⟩ <;> rw [z]
  · linarith [(abs_lt.1 (G.abs_lt_closureRange (squeezeTime_mem τ) c
      (T.Icc_subset_paramSet _ hs.mem)).2).1]
  · linarith [(abs_lt.1 (G.abs_lt_closureRange (u := 0) ⟨le_rfl, zero_le_one⟩ (.inl i)
      (show 2 - 2 * Int.fract t ∈ T.paramSet (.inl i) from
        ⟨by linarith [Int.fract_lt_one t], by linarith⟩)).2).1]

/-- Two parameters with one point and one height agree up to whole turns. -/
theorem closure_injective (q q' : Option T.Component) (τ t t' : ℝ)
    (hp : G.closurePlane q (τ, t) = G.closurePlane q' (τ, t'))
    (hz : G.closureHeight q (τ, t) = G.closureHeight q' (τ, t')) :
    q = q' ∧ ∃ k : ℤ, t' = t + k := by
  rcases q with _ | c <;> rcases q' with _ | d
  · refine ⟨rfl, ?_⟩
    obtain ⟨hc, hs⟩ := Prod.ext_iff.1 hp
    simp only [closurePlane] at hc hs
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Real.Angle.cos_sin_inj (neg_inj.1 hs).symm hc.symm)
    exact ⟨k, mul_left_cancel₀ (show (2 * π : ℝ) ≠ 0 by positivity) (by linarith)⟩
  · exact absurd hz.symm (closureHeight_lt_rim d τ t').ne
  · exact absurd hz (closureHeight_lt_rim c τ t).ne
  · have hcurve : ∀ {c d : T.Component} {u s s' : ℝ}, G.plane c (u, s) = G.plane d (u, s') →
        G.curve c (u, s) 1 = G.curve d (u, s') 1 → G.curve c (u, s) = G.curve d (u, s') := by
      intro c d u s s' hp hy
      obtain ⟨h₀, h₂⟩ := Prod.ext_iff.1 hp
      ext l
      fin_cases l
      exacts [h₀, hy, h₂]
    rcases closure_meet hp with ⟨s, s', hs, hs', he, z₁, z₂⟩ |
      ⟨i, j, rfl, rfl, hi, hj, he, z₁, z₂⟩ <;> rw [z₁, z₂, neg_inj] at hz
    · obtain ⟨rfl, k, hk, hss⟩ := (G.admits _ (squeezeTime_mem τ)).eq_imp c d s hs.mem s' hs'.mem
        (hcurve he hz)
      exact ⟨rfl, hs.exists_eq_add hs' hk hss⟩
    · obtain ⟨h, k, hk, hss⟩ := (G.admits 0 ⟨le_rfl, zero_le_one⟩).eq_imp (.inl i) (.inl j)
        (2 - 2 * Int.fract t) ⟨by linarith [Int.fract_lt_one t], by linarith⟩
        (2 - 2 * Int.fract t') ⟨by linarith [Int.fract_lt_one t'], by linarith⟩ (hcurve he hz)
      obtain rfl : k = 0 := hk
      refine ⟨by rw [h], ⌊t'⌋ - ⌊t⌋, ?_⟩
      push_cast at hss ⊢
      linarith [Int.fract_add_floor t, Int.fract_add_floor t']

/-- The closed-up components are periodic. -/
lemma closure_add_one (q : Option T.Component) (τ t : ℝ) :
    G.closurePlane q (τ, t + 1) = G.closurePlane q (τ, t) ∧
      G.closureHeight q (τ, t + 1) = G.closureHeight q (τ, t) := by
  rcases q with _ | i | i
  · simp [closurePlane, closureHeight, mul_add]
  · simp [closurePlane, closureHeight, Int.fract_add_one]
  · have := circle_add_int (G := G) (squeezeTime_mem τ) i t 1
    push_cast at this
    simp [closurePlane, closureHeight, plane, this]

/-! ### Local forms -/

/-- In the disc, away from the ends, a closed-up arc is the chart after the motion. -/
lemma closure_eventuallyEq_upper (i : Fin T.numArcs) (τ t : ℝ)
    (h₀ : 0 < Int.fract t) (h₁ : Int.fract t < 1 / 2) :
    ∀ᶠ w in 𝓝 (τ, t),
      G.closurePlane (some (.inl i)) w = slabChart G.closureRange
          (G.plane (.inl i) (squeezeTime w.1, 2 * (w.2 - ⌊t⌋))) ∧
        G.closureHeight (some (.inl i)) w =
          -G.curve (.inl i) (squeezeTime w.1, 2 * (w.2 - ⌊t⌋)) 1 := by
  have ht : t - ⌊t⌋ ∈ Ioo (0 : ℝ) (1 / 2) := ⟨h₀, h₁⟩
  filter_upwards [((by fun_prop : Continuous fun w : ℝ × ℝ => w.2 - (⌊t⌋ : ℝ)).continuousAt
    (x := (τ, t))).eventually_mem (Ioo_mem_nhds ht.1 ht.2)] with w hw
  have e : Int.fract w.2 = w.2 - ⌊t⌋ :=
    Int.fract_eq_iff.2 ⟨hw.1.le, by linarith [hw.2], ⌊t⌋, by ring⟩
  constructor <;> simp only [closurePlane, closureHeight, e] <;> rw [if_pos hw.2.le]

/-- Outside the disc a closed-up arc is the chart after the mirrored initial position. -/
lemma closure_eventuallyEq_lower (i : Fin T.numArcs) (τ t : ℝ) (h₀ : 1 / 2 < Int.fract t) :
    ∀ᶠ w in 𝓝 (τ, t),
      G.closurePlane (some (.inl i)) w = slabChart G.closureRange
          (reflectFace (G.plane (.inl i) (0, 2 - 2 * (w.2 - ⌊t⌋)))) ∧
        G.closureHeight (some (.inl i)) w = -G.curve (.inl i) (0, 2 - 2 * (w.2 - ⌊t⌋)) 1 := by
  have ht : t - ⌊t⌋ ∈ Ioo (1 / 2 : ℝ) 1 := ⟨h₀, Int.fract_lt_one t⟩
  filter_upwards [((by fun_prop : Continuous fun w : ℝ × ℝ => w.2 - (⌊t⌋ : ℝ)).continuousAt
    (x := (τ, t))).eventually_mem (Ioo_mem_nhds ht.1 ht.2)] with w hw
  have e : Int.fract w.2 = w.2 - ⌊t⌋ :=
    Int.fract_eq_iff.2 ⟨by linarith [hw.1], hw.2, ⌊t⌋, by ring⟩
  constructor <;> simp only [closurePlane, closureHeight, e] <;> rw [if_neg (not_le.2 hw.1)]

/-- The straight piece through an end, as a curve in the plane of projection. -/
def seamLine (v : Fin T.numArcs × Fin 2 → ℝ) (i : Fin T.numArcs) (b : Fin 2) (t : ℝ) : ℝ × ℝ :=
  (tangleBoundaryPoint (T.endpoint (i, b)) 0,
    tangleBoundaryPoint (T.endpoint (i, b)) 2 + v (i, b) * (t - ((b : ℕ) : ℝ)))

variable {η : ℝ} {v : Fin T.numArcs × Fin 2 → ℝ}

/-- Round an end a closed-up arc is the chart after one straight piece, at height zero. -/
lemma IsStraight.closure_eq_seam (hG : G.IsStraight η v) (i : Fin T.numArcs) (b : Fin 2)
    (k : ℤ) (w : ℝ × ℝ) (hw : |2 * (w.2 - k) - ((b : ℕ) : ℝ)| < η) :
    G.closurePlane (some (.inl i)) w =
        slabChart G.closureRange (seamLine v i b (2 * (w.2 - k))) ∧
      G.closureHeight (some (.inl i)) w = 0 := by
  have hη := hG.lt
  have hη₀ := hG.pos
  set d := w.2 - (k : ℝ)
  rw [abs_lt] at hw
  obtain ⟨z, hz⟩ : ∃ z : ℤ, tangleBoundaryPoint (T.endpoint (i, b)) 2 = z := by
    cases T.endpoint (i, b)
    exacts [⟨0, by simp [tangleBoundaryPoint]⟩, ⟨1, by simp [tangleBoundaryPoint]⟩]
  have hy : ∀ r : ℝ, (tangleBoundaryPoint (T.endpoint (i, b)) +
      EuclideanSpace.single (2 : Fin 3) r) 1 = 0 := fun r => by
    cases T.endpoint (i, b) <;> simp [tangleBoundaryPoint]
  -- the mirrored piece is the straight one moved by a period
  have hmir : ∀ s, |s - ((b : ℕ) : ℝ)| < η → ∀ u,
      slabChart G.closureRange (reflectFace (G.plane (.inl i) (u, s))) =
        slabChart G.closureRange (seamLine v i b (2 * ((b : ℕ) : ℝ) - s)) := fun s hs u => by
    rw [plane, hG.curve_eq i b u s hs, ← slabChart_add_two_mul _ _ z]
    congr 1
    simp [seamLine, frontProjection_apply, hz]
    ring_nf
  have hline : ∀ s, |s - ((b : ℕ) : ℝ)| < η → ∀ u,
      G.plane (.inl i) (u, s) = seamLine v i b s ∧ G.curve (.inl i) (u, s) 1 = 0 := fun s hs u => by
    rw [plane, hG.curve_eq i b u s hs]
    exact ⟨by simp [seamLine, frontProjection_apply], hy _⟩
  obtain ⟨hlow, hhigh⟩ : -1 < d ∧ d < 1 := by
    fin_cases b <;> simp at hw <;> constructor <;> linarith [hw.1, hw.2]
  rcases le_or_gt 0 d with hd | hd
  · have e : Int.fract w.2 = d := Int.fract_eq_iff.2 ⟨hd, hhigh, k, by ring⟩
    simp only [closurePlane, closureHeight, e]
    by_cases h2 : d ≤ 1 / 2
    · rw [if_pos h2, if_pos h2]
      obtain ⟨h, h'⟩ := hline (2 * d) (abs_lt.2 hw) (squeezeTime w.1)
      rw [h, h']
      exact ⟨rfl, neg_zero⟩
    · rw [if_neg h2, if_neg h2]
      obtain rfl : b = 1 := by
        fin_cases b
        · simp at hw; linarith [hw.2]
        · rfl
      simp at hw
      rw [hmir (2 - 2 * d) (by
          rw [abs_lt]
          simp only [Fin.val_one, Nat.cast_one]
          constructor <;> linarith [hw.1, hw.2]),
        (hline (2 - 2 * d) (by
          rw [abs_lt]
          simp only [Fin.val_one, Nat.cast_one]
          constructor <;> linarith [hw.1, hw.2]) 0).2]
      norm_num
  · obtain rfl : b = 0 := by
      fin_cases b
      · rfl
      · simp at hw; linarith [hw.1]
    simp at hw
    have e : Int.fract w.2 = d + 1 :=
      Int.fract_eq_iff.2 ⟨by linarith, by linarith, k - 1, by push_cast; ring⟩
    simp only [closurePlane, closureHeight, e]
    rw [if_neg (by linarith), if_neg (by linarith),
      hmir (2 - 2 * (d + 1)) (by
        rw [abs_lt]
        simp only [Fin.val_zero, Nat.cast_zero]
        constructor <;> linarith [hw.1, hw.2]),
      (hline (2 - 2 * (d + 1)) (by
        rw [abs_lt]
        simp only [Fin.val_zero, Nat.cast_zero]
        constructor <;> linarith [hw.1, hw.2])
        0).2]
    norm_num
    ring_nf

lemma IsStraight.closure_eventuallyEq_seam (hG : G.IsStraight η v) (i : Fin T.numArcs)
    (b : Fin 2) (τ t : ℝ) (ht : Int.fract t = ((b : ℕ) : ℝ) / 2) :
    ∀ᶠ w in 𝓝 (τ, t),
      G.closurePlane (some (.inl i)) w =
          slabChart G.closureRange (seamLine v i b (2 * (w.2 - ⌊t⌋))) ∧
        G.closureHeight (some (.inl i)) w = 0 := by
  have h0 : 2 * (t - ⌊t⌋) - ((b : ℕ) : ℝ) = 0 := by
    rw [Int.self_sub_floor, ht]; ring
  filter_upwards [((((continuous_snd.sub continuous_const).const_mul 2).sub
    continuous_const).abs.continuousAt (x := ((τ, t) : ℝ × ℝ))).eventually_lt continuousAt_const
      (show |2 * (t - ⌊t⌋) - ((b : ℕ) : ℝ)| < η by rw [h0]; simpa using hG.pos)] with w hw
  exact hG.closure_eq_seam i b ⌊t⌋ w hw

/-- The three kinds of parameters on an arc. -/
lemma fract_cases (t : ℝ) : (∃ b : Fin 2, Int.fract t = ((b : ℕ) : ℝ) / 2) ∨
    (0 < Int.fract t ∧ Int.fract t < 1 / 2) ∨ 1 / 2 < Int.fract t := by
  rcases (Int.fract_nonneg t).eq_or_lt with h | h
  · exact .inl ⟨0, by simp [← h]⟩
  · rcases lt_trichotomy (Int.fract t) (1 / 2) with h' | h' | h'
    exacts [.inr (.inl ⟨h, h'⟩), .inl ⟨1, by simp [h']⟩, .inr (.inr h')]

lemma contDiff_seamLine (v : Fin T.numArcs × Fin 2 → ℝ) (i : Fin T.numArcs) (b : Fin 2) :
    ContDiff ℝ ∞ (seamLine v i b) :=
  contDiff_const.prodMk (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const)))

lemma seamLine_range (v : Fin T.numArcs × Fin 2 → ℝ) (i : Fin T.numArcs) (b : Fin 2) (t : ℝ) :
    -G.closureRange < (seamLine v i b t).1 := by
  have hb : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
  have h := G.neg_closureRange_lt (u := 0) ⟨le_rfl, zero_le_one⟩ (.inl i) hb
  rw [plane, (G.admits 0 ⟨le_rfl, zero_le_one⟩).arc_endpoint i b] at h
  exact h

/-- The closed-up components are smooth. -/
theorem IsStraight.contDiff_closure (hG : G.IsStraight η v) (q : Option T.Component) :
    ContDiff ℝ ∞ (G.closurePlane q) ∧ ContDiff ℝ ∞ (G.closureHeight q) := by
  have hy : ∀ c, ContDiff ℝ ∞ fun z => G.curve c z 1 := fun c =>
    (contDiff_euclidean.1 (G.contDiff c) 1)
  rcases q with _ | i | i
  · exact ⟨(contDiff_sin.comp (contDiff_const.mul contDiff_snd)).prodMk
      (contDiff_cos.comp (contDiff_const.mul contDiff_snd)).neg, contDiff_const⟩
  · constructor <;> refine contDiff_iff_contDiffAt.2 fun ⟨τ, t⟩ => ?_
    · rcases fract_cases t with ⟨b, hb⟩ | ⟨h₀, h₁⟩ | h
      · refine ContDiffAt.congr_of_eventuallyEq ?_
          ((hG.closure_eventuallyEq_seam i b τ t hb).mono fun w h => h.1)
        exact (contDiffAt_slabChart (seamLine_range v i b (2 * (t - ⌊t⌋)))).comp (τ, t)
          ((contDiff_seamLine v i b).comp
            (contDiff_const.mul (contDiff_snd.sub contDiff_const))).contDiffAt
      · refine ContDiffAt.congr_of_eventuallyEq ?_
          ((closure_eventuallyEq_upper i τ t h₀ h₁).mono fun w h => h.1)
        refine (contDiffAt_slabChart (G.neg_closureRange_lt (squeezeTime_mem τ) (.inl i)
          (show 2 * (t - ⌊t⌋) ∈ Icc (0 : ℝ) 1 from
            ⟨by rw [Int.self_sub_floor]; linarith, by rw [Int.self_sub_floor]; linarith⟩))).comp
              (τ, t)
          ((G.contDiff_plane _).comp ((contDiff_squeezeTime.comp contDiff_fst).prodMk
            (contDiff_const.mul (contDiff_snd.sub contDiff_const)))).contDiffAt
      · refine ContDiffAt.congr_of_eventuallyEq ?_
          ((closure_eventuallyEq_lower i τ t h).mono fun w h => h.1)
        refine (contDiffAt_slabChart (p := reflectFace (G.plane (.inl i) (0, 2 - 2 * (t - ⌊t⌋))))
          ?_).comp (τ, t) (reflectFace.contDiff.comp
          ((G.contDiff_plane _).comp (contDiff_const.prodMk
            (contDiff_const.sub
              (contDiff_const.mul (contDiff_snd.sub contDiff_const)))))).contDiffAt
        exact G.neg_closureRange_lt ⟨le_rfl, zero_le_one⟩ (.inl i)
          ⟨by rw [Int.self_sub_floor]; linarith [Int.fract_lt_one t],
            by rw [Int.self_sub_floor]; linarith⟩
    · rcases fract_cases t with ⟨b, hb⟩ | ⟨h₀, h₁⟩ | h
      · exact contDiffAt_const.congr_of_eventuallyEq
          ((hG.closure_eventuallyEq_seam i b τ t hb).mono fun w h => h.2)
      · exact (((hy _).comp ((contDiff_squeezeTime.comp contDiff_fst).prodMk
          (contDiff_const.mul (contDiff_snd.sub contDiff_const)))).neg.contDiffAt
          ).congr_of_eventuallyEq ((closure_eventuallyEq_upper i τ t h₀ h₁).mono fun w h => h.2)
      · exact (((hy _).comp (contDiff_const.prodMk
          (contDiff_const.sub (contDiff_const.mul (contDiff_snd.sub contDiff_const))))
          ).neg.contDiffAt).congr_of_eventuallyEq
          ((closure_eventuallyEq_lower i τ t h).mono fun w h => h.2)
  · refine ⟨contDiff_iff_contDiffAt.2 fun ⟨τ, t⟩ => ?_,
      ((hy _).comp ((contDiff_squeezeTime.comp contDiff_fst).prodMk contDiff_snd)).neg⟩
    exact (contDiffAt_slabChart (G.neg_closureRange_lt (squeezeTime_mem τ) (.inr i)
      (mem_univ t))).comp (τ, t) ((G.contDiff_plane _).comp
        ((contDiff_squeezeTime.comp contDiff_fst).prodMk contDiff_snd)).contDiffAt

/-! ### The family -/

lemma partial_comp_prodMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} (hf : Differentiable ℝ f) {α β : ℝ → ℝ} (hα : Differentiable ℝ α)
    (hβ : Differentiable ℝ β) (w : ℝ × ℝ) :
    partialTime (fun z => f (α z.1, β z.2)) w = deriv α w.1 • partialTime f (α w.1, β w.2) ∧
      partialParam (fun z => f (α z.1, β z.2)) w = deriv β w.2 • partialParam f (α w.1, β w.2) := by
  have h := ((hf (α w.1, β w.2)).hasFDerivAt.comp w
    (((hα w.1).hasDerivAt.hasFDerivAt.comp w hasFDerivAt_fst).prodMk
      ((hβ w.2).hasDerivAt.hasFDerivAt.comp w hasFDerivAt_snd))).fderiv
  constructor
  · rw [partialTime]
    refine (congrArg (· (1, 0)) h).trans ?_
    simp [fderiv_apply_eq]
  · rw [partialParam]
    refine (congrArg (· (0, 1)) h).trans ?_
    simp [fderiv_apply_eq]

/-- How fast a closed-up component runs through its part in the disc. -/
def upperSpeed (c : T.Component) : ℝ := c.elim (fun _ => 2) fun _ => 1

lemma upperSpeed_pos (c : T.Component) : 0 < upperSpeed c := by
  cases c <;> norm_num [upperSpeed]

/-- In the disc, away from the ends, the closed-up motion is the chart after the motion. -/
lemma IsUpperParam.eventuallyEq {c : T.Component} {t s : ℝ} (h : IsUpperParam c t s)
    (hint : ∀ i, c = .inl i → s ∈ Ioo (0 : ℝ) 1) (τ : ℝ) :
    ∃ k : ℤ, s = upperSpeed c * (t - k) ∧ ∀ᶠ w in 𝓝 (τ, t),
      G.closurePlane (some c) w = slabChart G.closureRange
          (G.plane c (squeezeTime w.1, upperSpeed c * (w.2 - k))) ∧
        G.closureHeight (some c) w =
          -G.curve c (squeezeTime w.1, upperSpeed c * (w.2 - k)) 1 := by
  rcases c with i | i
  · obtain ⟨-, rfl⟩ := h
    have hs := hint i rfl
    exact ⟨⌊t⌋, rfl, closure_eventuallyEq_upper i τ t (by linarith [hs.1]) (by linarith [hs.2])⟩
  · obtain ⟨-, k, rfl⟩ := h
    refine ⟨-k, by simp [upperSpeed], Eventually.of_forall fun w => ?_⟩
    have e : G.curve (.inr i) (squeezeTime w.1, w.2 - (-k : ℤ)) =
        G.curve (.inr i) (squeezeTime w.1, w.2) := by
      rw [Int.cast_neg, sub_neg_eq_add, circle_add_int (squeezeTime_mem w.1) i w.2 k]
    simp only [upperSpeed, Sum.elim_inr, one_mul, closurePlane, closureHeight, plane, e, and_self]

variable (G)

/-- The derivatives of the closed-up motion that the events use, in terms of the motion. -/
theorem closure_jet {c : T.Component} {τ t s : ℝ} (h : IsUpperParam c t s)
    (hint : ∀ i, c = .inl i → s ∈ Ioo (0 : ℝ) 1) :
    let a := upperSpeed c
    let r := deriv squeezeTime τ
    let f := G.plane c
    let z := (squeezeTime τ, s)
    let J := fderiv ℝ (slabChart G.closureRange) (f z)
    let g := G.closurePlane (some c)
    partialParam g (τ, t) = J (a • partialParam f z) ∧
      partialTime g (τ, t) = J (r • partialTime f z) ∧
      partialParam (partialParam g) (τ, t) = J (a ^ 2 • partialParam (partialParam f) z) +
          fderiv ℝ (fderiv ℝ (slabChart G.closureRange)) (f z) (a • partialParam f z)
            (a • partialParam f z) ∧
      (partialParam f z = 0 →
        partialTime (partialParam g) (τ, t) = J ((a * r) • partialTime (partialParam f) z) ∧
        partialParam (partialParam (partialParam g)) (τ, t) =
          J (a ^ 3 • partialParam (partialParam (partialParam f)) z)) := by
  intro a r f z J g
  obtain ⟨k, hs, hev⟩ := h.eventuallyEq (G := G) hint τ
  set β : ℝ → ℝ := fun x => a * (x - k)
  have hβ : Differentiable ℝ β := (differentiable_id.sub_const _).const_mul _
  have hdβ : ∀ x, deriv β x = a := fun x => by
    exact (((hasDerivAt_id x).sub_const (k : ℝ)).const_mul a).deriv.trans (mul_one a)
  have hα : Differentiable ℝ squeezeTime := contDiff_squeezeTime.differentiable (by simp)
  have hz : z = (squeezeTime τ, β t) := by rw [show β t = s from hs.symm]
  have hf := G.contDiff_plane c
  set φ : ℝ × ℝ → ℝ × ℝ := fun w => f (squeezeTime w.1, β w.2) with hφdef
  have hφ : ContDiff ℝ ∞ φ := hf.comp ((contDiff_squeezeTime.comp contDiff_fst).prodMk
    (contDiff_const.mul (contDiff_snd.sub contDiff_const)))
  have hd := fun {g : ℝ × ℝ → ℝ × ℝ} (hg : ContDiff ℝ ∞ g) (w : ℝ × ℝ) =>
    partial_comp_prodMap (hg.differentiable (by simp)) hα hβ w
  have h₁ := contDiff_partialParam hf
  have h₂ := contDiff_partialParam h₁
  have e₁ : partialParam φ = fun w => a • partialParam f (squeezeTime w.1, β w.2) :=
    funext fun w => by rw [hφdef, (hd hf w).2, hdβ]
  have hsm : ∀ {g : ℝ × ℝ → ℝ × ℝ}, ContDiff ℝ ∞ g → ∀ (q : ℝ) w,
      partialParam (fun w => q • g (squeezeTime w.1, β w.2)) w =
          (q * a) • partialParam g (squeezeTime w.1, β w.2) ∧
        partialTime (fun w => q • g (squeezeTime w.1, β w.2)) w =
          (q * deriv squeezeTime w.1) • partialTime g (squeezeTime w.1, β w.2) :=
      fun {g} hg q w => by
    have hdiff : DifferentiableAt ℝ (fun w : ℝ × ℝ => g (squeezeTime w.1, β w.2)) w :=
      (hg.differentiable (by simp) _).comp w
        (((hα _).comp w differentiableAt_fst).prodMk ((hβ _).comp w differentiableAt_snd))
    constructor
    · rw [partialParam, fderiv_fun_const_smul hdiff, smul_apply, ← hdβ w.2, mul_smul,
        ← (hd hg w).2]
      rfl
    · rw [partialTime, fderiv_fun_const_smul hdiff, smul_apply, mul_smul, ← (hd hg w).1]
      rfl
  have e₂ : partialParam (partialParam φ) =
      fun w => a ^ 2 • partialParam (partialParam f) (squeezeTime w.1, β w.2) := funext fun w => by
    rw [e₁, (hsm h₁ a w).1, sq]
  have e₃ : partialParam (partialParam (partialParam φ)) (τ, t) =
      a ^ 3 • partialParam (partialParam (partialParam f)) z := by
    rw [e₂, (hsm h₂ (a ^ 2) (τ, t)).1, hz, ← pow_succ]
  have et : partialTime (partialParam φ) (τ, t) = (a * r) • partialTime (partialParam f) z := by
    rw [e₁, (hsm h₁ a (τ, t)).2, hz]
  have hval : φ (τ, t) = f z := by rw [hz]
  have hchart : ContDiffAt ℝ ∞ (slabChart G.closureRange) (φ (τ, t)) := hval ▸
    contDiffAt_slabChart (G.neg_closureRange_lt (squeezeTime_mem τ) c
      (T.Icc_subset_paramSet _ h.mem))
  obtain ⟨d₁, d₂, d₃, d₄⟩ := derivatives_comp hchart hφ
    (G := g) (hev.mono fun w hw => hw.1)
  rw [hval] at d₁ d₂ d₃ d₄
  have p₁ : partialParam φ (τ, t) = a • partialParam f z := by rw [e₁, hz]
  refine ⟨by rw [d₁, p₁], ?_, ?_, fun h0 => ?_⟩
  · rw [d₂, hφdef, (hd hf (τ, t)).1]
    simp only [J, hz]
    rfl
  · rw [d₃, p₁, congrFun e₂ (τ, t)]
    simp only [J, hz]
  · obtain ⟨q₁, q₂⟩ := d₄ (by rw [p₁, h0, smul_zero])
    exact ⟨by rw [q₁, et], by rw [q₂, e₃]⟩

variable {G}

/-- The velocity of a closed-up arc at an end: that of its straight piece under the chart. -/
lemma IsStraight.partialParam_closure_seam (hG : G.IsStraight η v) (i : Fin T.numArcs) (b : Fin 2)
    (τ t : ℝ) (ht : Int.fract t = ((b : ℕ) : ℝ) / 2) :
    partialParam (G.closurePlane (some (.inl i))) (τ, t) =
      fderiv ℝ (slabChart G.closureRange) (tangleBoundaryPoint (T.endpoint (i, b)) 0,
        tangleBoundaryPoint (T.endpoint (i, b)) 2) (0, 2 * v (i, b)) := by
  have hline : seamLine v i b (2 * (t - ⌊t⌋)) = (tangleBoundaryPoint (T.endpoint (i, b)) 0,
      tangleBoundaryPoint (T.endpoint (i, b)) 2) := by
    simp only [seamLine, Int.self_sub_floor, ht,
      mul_div_cancel₀ _ (two_ne_zero (α := ℝ)), sub_self, mul_zero, add_zero]
  have hd : HasDerivAt (fun x => seamLine v i b (2 * (x - ⌊t⌋))) ((0 : ℝ), 2 * v (i, b)) t := by
    refine (hasDerivAt_const t _).prodMk ((((((hasDerivAt_id t).sub_const (⌊t⌋ : ℝ)).const_mul
      2).sub_const ((b : ℕ) : ℝ)).const_mul (v (i, b))).const_add
        (tangleBoundaryPoint (T.endpoint (i, b)) 2) |>.congr_deriv ?_)
    ring
  have hch := ((contDiffAt_slabChart (seamLine_range (G := G) v i b (2 * (t - ⌊t⌋))))
    |>.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hd
  rw [hline] at hch
  refine ((hasDerivAt_param ((hG.contDiff_closure _).1.differentiable (by simp) (τ, t))).unique
    (hch.congr_of_eventuallyEq ?_))
  filter_upwards [((continuous_const.prodMk continuous_id).tendsto t).eventually
    (hG.closure_eventuallyEq_seam i b τ t ht)] with x hx
  exact hx.1

variable (G)

/-- The velocity of a closed-up arc outside the disc. -/
lemma partialParam_closure_lower (i : Fin T.numArcs) (τ t : ℝ) (ht : 1 / 2 < Int.fract t) :
    let p := G.plane (.inl i) (0, 2 - 2 * Int.fract t)
    partialParam (G.closurePlane (some (.inl i))) (τ, t) =
      fderiv ℝ (slabChart G.closureRange) (reflectFace p)
        (reflectFace ((-2 : ℝ) • partialParam (G.plane (.inl i)) (0, 2 - 2 * Int.fract t))) ∧
      partialParam (G.closureHeight (some (.inl i))) (τ, t) =
        2 * (partialParam (G.curve (.inl i)) (0, 2 - 2 * Int.fract t)) 1 := by
  intro p
  have hs : 2 - 2 * (t - ⌊t⌋) = 2 - 2 * Int.fract t := by rw [Int.self_sub_floor]
  have hin : HasDerivAt (fun x : ℝ => 2 - 2 * (x - ⌊t⌋)) (-2) t := by
    simpa using ((((hasDerivAt_id t).sub_const (⌊t⌋ : ℝ)).const_mul 2).const_sub 2)
  have hpl := (hasDerivAt_param ((G.contDiff_plane (.inl i)).differentiable (by simp)
    (0, 2 - 2 * (t - ⌊t⌋)))).scomp t hin
  rw [hs] at hpl
  have hev := (((continuous_const.prodMk continuous_id).tendsto t).eventually
    (closure_eventuallyEq_lower (G := G) i τ t ht))
  have hch : -G.closureRange < (reflectFace p).1 := G.neg_closureRange_lt ⟨le_rfl, zero_le_one⟩
    (.inl i) ⟨by linarith [Int.fract_lt_one t], by linarith⟩
  have hc := ((contDiffAt_slabChart hch).differentiableAt (by simp)).hasFDerivAt
    |>.comp_hasDerivAt_of_eq t (reflectFace.hasFDerivAt.comp_hasDerivAt t hpl)
      (by simp [p, Function.comp_def])
  have hd₁ : DifferentiableAt ℝ (G.closurePlane (some (.inl i))) (τ, t) := by
    refine DifferentiableAt.congr_of_eventuallyEq ?_
      ((closure_eventuallyEq_lower i τ t ht).mono fun w h => h.1)
    refine ((contDiffAt_slabChart (p := reflectFace (G.plane (.inl i) (0, 2 - 2 * (t - ⌊t⌋))))
      (by rw [hs]; exact hch)).comp (τ, t) (reflectFace.contDiff.comp
        ((G.contDiff_plane _).comp (contDiff_const.prodMk (contDiff_const.sub
          (contDiff_const.mul (contDiff_snd.sub contDiff_const)))))).contDiffAt).differentiableAt
      (by simp)
  refine ⟨(hasDerivAt_param hd₁).unique (hc.congr_of_eventuallyEq (hev.mono fun x h => h.1)), ?_⟩
  have hcd : DifferentiableAt ℝ (G.curve (.inl i)) (0, 2 - 2 * (t - ⌊t⌋)) :=
    (G.contDiff _).differentiable (by simp) _
  have hy := (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_param hcd).scomp t hin)).neg)
  rw [hs] at hy
  have hd₂ : DifferentiableAt ℝ (G.closureHeight (some (.inl i))) (τ, t) := by
    refine DifferentiableAt.congr_of_eventuallyEq ?_
      ((closure_eventuallyEq_lower i τ t ht).mono fun w h => h.2)
    exact ((contDiff_euclidean.1 (G.contDiff (.inl i)) 1).comp (contDiff_const.prodMk
      (contDiff_const.sub
        (contDiff_const.mul (contDiff_snd.sub contDiff_const))))).neg.differentiable
        (by simp) _
  refine (hasDerivAt_param hd₂).unique ((hy.congr_deriv ?_).congr_of_eventuallyEq
    (hev.mono fun x h => h.2))
  simp

variable {G}

/-- The closed-up components have nonzero velocity, in the plane or in height. -/
theorem IsStraight.immersed_closure (hG : G.IsStraight η v) (q : Option T.Component) (τ t : ℝ) :
    partialParam (G.closurePlane q) (τ, t) ≠ 0 ∨ partialParam (G.closureHeight q) (τ, t) ≠ 0 := by
  have hzero : ∀ {c : T.Component} {u s : ℝ}, u ∈ Icc (0 : ℝ) 1 → s ∈ Icc (0 : ℝ) 1 →
      partialParam (G.plane c) (u, s) = 0 → partialParam (G.curve c) (u, s) 1 ≠ 0 := by
    intro c u s hu hs hp hy
    refine (G.admits u hu).deriv_ne_zero c s hs ?_
    rw [(hasDerivAt_param ((G.contDiff c).differentiable (by simp) (u, s))).deriv]
    have hp' : frontProjection (partialParam (G.curve c) (u, s)) = 0 := by
      rw [← hp]; exact (partialParam_clm frontProjection
        ((G.contDiff c).differentiable (by simp) _)).symm
    rw [frontProjection_apply, Prod.mk_eq_zero] at hp'
    ext l
    fin_cases l
    exacts [hp'.1, hy, hp'.2]
  rcases q with _ | c
  · refine .inl fun h0 => ?_
    have hd : HasDerivAt (fun x => G.closurePlane none (τ, x))
        (cos (2 * π * t) * (2 * π), -(-sin (2 * π * t) * (2 * π))) t := by
      have hu : HasDerivAt (fun x => 2 * π * x) (2 * π) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * π)
      exact hu.sin.prodMk hu.cos.neg
    have := (hasDerivAt_param
      ((hG.contDiff_closure none).1.differentiable (by simp) (τ, t))).unique hd
    rw [h0] at this
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj this
    have := sin_sq_add_cos_sq (2 * π * t)
    simp [pi_ne_zero] at e₁ e₂
    rw [e₁, e₂] at this
    norm_num at this
  rcases closure_cases (G := G) c τ t with ⟨s, hs, -, -⟩ | ⟨i, rfl, hi, -, -⟩
  · by_cases hint : ∀ i, c = .inl i → s ∈ Ioo (0 : ℝ) 1
    · by_cases h1 : partialParam (G.plane c) (squeezeTime τ, s) = 0
      · refine .inr ?_
        obtain ⟨k, hsk, hev⟩ := hs.eventuallyEq (G := G) hint τ
        have hin : HasDerivAt (fun x : ℝ => upperSpeed c * (x - k)) (upperSpeed c) t := by
          simpa using ((hasDerivAt_id t).sub_const (k : ℝ)).const_mul (upperSpeed c)
        have hcd : DifferentiableAt ℝ (G.curve c) (squeezeTime τ, upperSpeed c * (t - k)) :=
          (G.contDiff _).differentiable (by simp) _
        have hy := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_param hcd).scomp t hin)).neg
        rw [(hasDerivAt_param ((hG.contDiff_closure _).2.differentiable (by simp) (τ, t))).unique
          (hy.congr_of_eventuallyEq ((((continuous_const.prodMk continuous_id).tendsto t).eventually
            hev).mono fun x h => h.2))]
        have := hzero (squeezeTime_mem τ) hs.mem h1
        simp [← hsk, (upperSpeed_pos c).ne', this]
      · refine .inl fun h0 => h1 ?_
        rw [(G.closure_jet hs hint (τ := τ)).1] at h0
        have := injective_fderiv_slabChart (G.neg_closureRange_lt (squeezeTime_mem τ) c
          (T.Icc_subset_paramSet _ hs.mem)) (h0.trans (map_zero _).symm)
        exact (smul_eq_zero.1 this).resolve_left (upperSpeed_pos c).ne'
    · simp only [not_forall] at hint
      obtain ⟨i, rfl, hni⟩ := hint
      obtain ⟨hle, rfl⟩ := hs
      obtain ⟨b, hb⟩ : ∃ b : Fin 2, Int.fract t = ((b : ℕ) : ℝ) / 2 := by
        rcases fract_cases t with h | ⟨h₀, h₁⟩ | h
        · exact h
        · exact absurd ⟨by linarith, by linarith⟩ hni
        · linarith
      refine .inl fun h0 => ?_
      rw [hG.partialParam_closure_seam i b τ t hb] at h0
      have hrange := seamLine_range (G := G) v i b 0
      have := injective_fderiv_slabChart (p := (tangleBoundaryPoint (T.endpoint (i, b)) 0,
        tangleBoundaryPoint (T.endpoint (i, b)) 2)) hrange (h0.trans (map_zero _).symm)
      simp [hG.velocity_ne] at this
  · obtain ⟨e₁, e₂⟩ := G.partialParam_closure_lower i τ t hi
    have hmem : 2 - 2 * Int.fract t ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [Int.fract_lt_one t], by linarith⟩
    by_cases h1 : partialParam (G.plane (.inl i)) (0, 2 - 2 * Int.fract t) = 0
    · exact .inr (e₂ ▸ mul_ne_zero two_ne_zero (hzero ⟨le_rfl, zero_le_one⟩ hmem h1))
    · refine .inl fun h0 => h1 ?_
      rw [e₁] at h0
      have := injective_fderiv_slabChart
        (p := reflectFace (G.plane (.inl i) (0, 2 - 2 * Int.fract t)))
        (G.neg_closureRange_lt ⟨le_rfl, zero_le_one⟩ (.inl i) hmem) (h0.trans (map_zero _).symm)
      simp [Prod.ext_iff] at this
      exact Prod.ext this.1 this.2

/-- The moving link that closes up a straight motion. -/
abbrev closureFamily (hG : G.IsStraight η v) : CurveFamily where
  numComponents := T.numArcs + T.numCircles + 1
  plane j := G.closurePlane (T.closureIndex.symm j)
  height j := G.closureHeight (T.closureIndex.symm j)
  contDiff_plane _ := (hG.contDiff_closure _).1
  contDiff_height _ := (hG.contDiff_closure _).2
  periodic_plane _ τ t := (closure_add_one _ τ t).1
  periodic_height _ τ t := (closure_add_one _ τ t).2
  injective τ _ _ _ s t hp hz :=
    (closure_injective _ _ τ s t hp hz).imp (fun h => T.closureIndex.symm.injective h) id
  immersed τ _ _ t := hG.immersed_closure _ τ t

end Motion

end Tangle

end Canon
