/-
An embedded arc of the half-plane with monotone ends is isotopic to the trivial arc.
-/
import Canon.Lemmas.Skein.SLnTriangle.ArcDrawing
import Canon.Lemmas.Skein.SLnTriangle.ArcSlope

/-!
# Straightening an arc of the thickened half-plane

An arc with vertical framing and injective projection, whose end that is higher on the wall is
also higher in height, is isotopic to the trivial arc.  First the height becomes linear in the
time.  Then the velocity is, at every time, transversal to the framing `velocity - F` for any
horizontal field `F` without zeros; so the field is moved from the projected velocity to the
secants through the ends, along secants of the arc, and these secants are moved linearly to the
velocity of the parabola while the projection is moved linearly to the parabola.

## Main definitions

* `Skein.SLnTriangle.capPosition ε`: the trivial arc, run upward for `ε = 1`, downward for `-1`.

## Main results

* `Skein.SLnTriangle.IsArcDrawing.isotopic_capPosition`: the straightening.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.SLnTriangle

open WebPicture

/-- The upward vertical vector. -/
def upVec : ModelVec :=
  (0, 1)

/-- The velocity `(v, D)` and the vector `ε • (v - F, D)` are independent for a horizontal
`F ≠ 0`. -/
theorem linearIndependent_sub_framing {v F : EuclideanSpace ℝ (Fin 2)} {D ε : ℝ} (hD : D ≠ 0)
    (hε : ε ≠ 0) (hF : F ≠ 0) :
    LinearIndependent ℝ ![((v, D) : ModelVec), ε • ((v - F, D) : ModelVec)] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have h1 : a • v + b • ε • (v - F) = 0 := congrArg Prod.fst hab
  have h2 : a * D + b * (ε * D) = 0 := congrArg Prod.snd hab
  have h3 : a + b * ε = 0 := by
    have : (a + b * ε) * D = 0 := by linear_combination h2
    exact (mul_eq_zero.1 this).resolve_right hD
  have h4 : (b * ε) • F = 0 := by
    have : (a + b * ε) • v - (b * ε) • F = 0 := by rw [← h1]; module
    rwa [h3, zero_smul, zero_sub, neg_eq_zero] at this
  have hb : b = 0 := by
    have := (smul_eq_zero.1 h4).resolve_right hF
    exact (mul_eq_zero.1 this).resolve_right hε
  subst hb
  simpa using h3

/-- A vector of the plane with a nonzero horizontal part is independent of the vertical. -/
theorem linearIndependent_upVec {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) (D : ℝ) :
    LinearIndependent ℝ ![((v, D) : ModelVec), upVec] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have h1 : a • v + b • (0 : EuclideanSpace ℝ (Fin 2)) = 0 := congrArg Prod.fst hab
  have h2 : a * D + b * 1 = 0 := congrArg Prod.snd hab
  rw [smul_zero, add_zero] at h1
  have ha := (smul_eq_zero.1 h1).resolve_right hv
  subst ha
  simpa using h2

/-- The trivial arc, run from the lower end for `ε = 1` and from the higher one for `ε = -1`. -/
def capPosition (ε t : ℝ) : ModelVec :=
  (!₂[t - t ^ 2, ε * (t - 1 / 2)], ε * (t - 1 / 2))

/-- The trivial arc is smooth. -/
theorem contDiff_capPosition (ε : ℝ) : ContDiff ℝ ∞ (capPosition ε) := by
  refine ContDiff.prodMk (contDiff_euclidean.2 fun i => ?_) (by fun_prop)
  fin_cases i <;> simp <;> fun_prop

/-- The velocity of the projection of the trivial arc. -/
def capSlope (ε t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[1 - 2 * t, ε]

/-- The derivative of the trivial arc. -/
theorem hasDerivAt_capPosition (ε t : ℝ) :
    HasDerivAt (capPosition ε) ((capSlope ε t, ε) : ModelVec) t := by
  have hy : HasDerivAt (fun t : ℝ => ε * (t - 1 / 2)) ε t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).sub_const (1 / 2 : ℝ)).const_mul ε
  have hx : HasDerivAt (fun t : ℝ => t - t ^ 2) (1 - 2 * t) t := by
    simpa using (hasDerivAt_id' t).fun_sub (hasDerivAt_pow 2 t)
  refine HasDerivAt.prodMk ?_ hy
  rw [hasDerivAt_iff_hasFDerivAt, ← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  intro i
  fin_cases i
  · simpa [capSlope] using hx.hasFDerivAt.congr_fderiv (by ext; simp)
  · simpa [capSlope] using hy.hasFDerivAt.congr_fderiv (by ext; simp)

/-- The derivative of the trivial arc within `[0, 1]`. -/
theorem derivWithin_capPosition (ε : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    derivWithin (capPosition ε) (Icc 0 1) t = (capSlope ε t, ε) :=
  (hasDerivAt_capPosition ε t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)

/-- The trivial arc is an arc drawing. -/
theorem isArcDrawing_capPosition {ε : ℝ} (hε : ε ≠ 0) :
    IsArcDrawing (capPosition ε) fun _ => upVec where
  smooth := (contDiff_capPosition ε).contDiffOn
  continuous_framing := continuousOn_const
  ends b := by cases b <;> simp [capPosition, endTime]
  interior t ht := by
    simp [capPosition]
    nlinarith [ht.1, ht.2]
  height_ne h := by
    simp only [capPosition] at h
    exact hε (by linarith)
  injOn t _ t' _ h := by
    have h2 : ε * (t - 1 / 2) = ε * (t' - 1 / 2) := congrArg Prod.snd h
    linarith [mul_left_cancel₀ hε h2]
  independent t ht := by
    rw [derivWithin_capPosition ε ht]
    refine linearIndependent_upVec (fun h => hε ?_) ε
    simpa [capSlope] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  upward _ := ⟨1, one_pos, rfl⟩

/-- The vector of the mean slopes of the two coordinates of a plane curve. -/
def secantVec (P : ℝ → EuclideanSpace ℝ (Fin 2)) (s t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[meanSlope (fun r => P r 0) s t, meanSlope (fun r => P r 1) s t]

section Secant

variable {P : ℝ → EuclideanSpace ℝ (Fin 2)}

/-- The coordinates of a smooth plane curve are smooth. -/
theorem contDiffOn_coord (hP : ContDiffOn ℝ ∞ P (Icc 0 1)) (k : Fin 2) :
    ContDiffOn ℝ ∞ (fun r => P r k) (Icc 0 1) :=
  contDiffOn_euclidean.1 hP k

/-- The secants are continuous in the two times. -/
theorem continuous_secantVec (hP : ContDiffOn ℝ ∞ P (Icc 0 1)) :
    Continuous fun p : ℝ × ℝ => secantVec P p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · simpa using continuous_meanSlope (contDiffOn_coord hP 0)
  · simpa using continuous_meanSlope (contDiffOn_coord hP 1)

/-- The secant between a time and itself is the velocity. -/
theorem secantVec_self (hP : ContDiffOn ℝ ∞ P (Icc 0 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    secantVec P t t = derivWithin P (Icc 0 1) t := by
  have h := ((hP t ht).differentiableWithinAt (by simp)).hasDerivWithinAt
  have hk : ∀ k : Fin 2, derivWithin (fun r => P r k) (Icc 0 1) t =
      derivWithin P (Icc 0 1) t k := fun k =>
    ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivWithinAt t h).derivWithin
      (uniqueDiffOn_Icc zero_lt_one t ht)
  ext k
  fin_cases k
  · simpa [secantVec, meanSlope_self ht] using hk 0
  · simpa [secantVec, meanSlope_self ht] using hk 1

/-- The secants of an injective plane curve with nowhere vanishing velocity do not vanish. -/
theorem secantVec_ne_zero (hP : ContDiffOn ℝ ∞ P (Icc 0 1)) (hinj : InjOn P (Icc 0 1))
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin P (Icc 0 1) t ≠ 0) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s ≤ t) : secantVec P s t ≠ 0 := by
  rcases eq_or_lt_of_le hst with rfl | hlt
  · rw [secantVec_self hP hs]
    exact hreg s hs
  intro h
  refine hlt.ne (hinj hs ht ?_)
  ext k
  have hk : meanSlope (fun r => P r k) s t = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v k) h
    fin_cases k <;> simpa [secantVec] using this
  have := sub_mul_meanSlope (contDiffOn_coord hP k) hs ht hst
  rw [hk, mul_zero] at this
  linarith

end Secant

/-- The earlier time of the secant that moves from the velocity to the secants through the
ends. -/
def slideLo (u t : ℝ) : ℝ :=
  (1 - u) * t + u * max 0 (2 * t - 1)

/-- The later time of that secant. -/
def slideHi (u t : ℝ) : ℝ :=
  (1 - u) * t + u * min 1 (2 * t)

/-- The two times lie in `[0, 1]` in this order. -/
theorem slide_mem {u t : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    slideLo u t ∈ Icc (0 : ℝ) 1 ∧ slideHi u t ∈ Icc (0 : ℝ) 1 ∧
      slideLo u t ≤ slideHi u t := by
  obtain ⟨hu0, hu1⟩ := hu
  obtain ⟨ht0, ht1⟩ := ht
  have a0 : 0 ≤ max 0 (2 * t - 1) := le_max_left _ _
  have a1 : max 0 (2 * t - 1) ≤ t := max_le ht0 (by linarith)
  have b0 : t ≤ min 1 (2 * t) := le_min ht1 (by linarith)
  have b1 : min 1 (2 * t) ≤ 1 := min_le_left _ _
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> simp only [slideLo, slideHi] <;> nlinarith

/-- The secants from the tail in the first half of the time and to the head in the second half,
moved linearly to the velocity of the parabola, do not vanish. -/
theorem straightened_ne_zero {P : ℝ → EuclideanSpace ℝ (Fin 2)} (hP : ContDiffOn ℝ ∞ P (Icc 0 1))
    (hinj : InjOn P (Icc 0 1)) (hreg : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin P (Icc 0 1) t ≠ 0)
    (h0 : P 0 0 = 0) (h1 : P 1 0 = 0) (hpos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < P t 0) {ε : ℝ}
    (hε : ε * ε = 1) (hy : 0 < ε * (P 1 1 - P 0 1)) {u t : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - u) • secantVec P (slideLo 1 t) (slideHi 1 t) + u • capSlope ε t ≠ 0 := by
  have hX := contDiffOn_coord hP 0
  have hm := slide_mem (u := 1) ⟨zero_le_one, le_rfl⟩ ht
  rcases eq_or_lt_of_le hu.1 with hu0 | hu0
  · rw [← hu0, sub_zero, one_smul, zero_smul, add_zero]
    exact secantVec_ne_zero hP hinj hreg hm.1 hm.2.1 hm.2.2
  intro h
  have hx : (1 - u) * meanSlope (fun r => P r 0) (slideLo 1 t) (slideHi 1 t) +
      u * (1 - 2 * t) = 0 := by
    simpa [secantVec, capSlope] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  rcases lt_trichotomy t (1 / 2) with hlt | heq | hgt
  · have e0 : slideLo 1 t = 0 := by
      simp [slideLo, max_eq_left (show 2 * t - 1 ≤ 0 by linarith)]
    have e1 : slideHi 1 t = 2 * t := by
      simp [slideHi, min_eq_right (show 2 * t ≤ 1 by linarith)]
    rw [e0, e1] at hx
    have hS : 0 ≤ meanSlope (fun r => P r 0) 0 (2 * t) := by
      rcases eq_or_lt_of_le ht.1 with ht0 | ht0
      · rw [← ht0, mul_zero, meanSlope_self ⟨le_rfl, zero_le_one⟩]
        exact derivWithin_zero_nonneg hX fun r hr => by rw [h0]; exact hpos r hr
      · exact (meanSlope_pos hX ⟨le_rfl, zero_le_one⟩ ⟨by linarith, by linarith⟩ (by linarith)
          (by rw [h0]; exact hpos _ ⟨by linarith, by linarith⟩)).le
    nlinarith [mul_nonneg (sub_nonneg.2 hu.2) hS, mul_pos hu0 (show 0 < 1 - 2 * t by linarith)]
  · subst heq
    have e0 : slideLo 1 (1 / 2 : ℝ) = 0 := by norm_num [slideLo]
    have e1 : slideHi 1 (1 / 2 : ℝ) = 1 := by norm_num [slideHi]
    rw [e0, e1] at h
    have hyy : (1 - u) * meanSlope (fun r => P r 1) 0 1 + u * ε = 0 := by
      simpa [secantVec, capSlope] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    have hS := sub_mul_meanSlope (contDiffOn_coord hP 1) (s := 0) (t := 1) ⟨le_rfl, zero_le_one⟩
      ⟨zero_le_one, le_rfl⟩ zero_le_one
    rw [sub_zero, one_mul] at hS
    rw [hS] at hyy
    have h' : (1 - u) * (ε * (P 1 1 - P 0 1)) + u = 0 := by
      linear_combination ε * hyy - u * hε
    nlinarith [mul_nonneg (sub_nonneg.2 hu.2) hy.le]
  · have e0 : slideLo 1 t = 2 * t - 1 := by
      simp [slideLo, max_eq_right (show 0 ≤ 2 * t - 1 by linarith)]
    have e1 : slideHi 1 t = 1 := by
      simp [slideHi, min_eq_left (show 1 ≤ 2 * t by linarith)]
    rw [e0, e1] at hx
    have hS : meanSlope (fun r => P r 0) (2 * t - 1) 1 ≤ 0 := by
      rcases eq_or_lt_of_le ht.2 with ht1 | ht1
      · rw [ht1, show (2 : ℝ) * 1 - 1 = 1 by norm_num, meanSlope_self ⟨zero_le_one, le_rfl⟩]
        exact derivWithin_one_nonpos hX fun r hr => by rw [h1]; exact hpos r hr
      · exact (meanSlope_neg hX ⟨by linarith, by linarith⟩ ⟨zero_le_one, le_rfl⟩ (by linarith)
          (by rw [h1]; exact hpos _ ⟨by linarith, by linarith⟩)).le
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hu.2) hS,
      mul_pos hu0 (show 0 < 2 * t - 1 by linarith)]

/-- A plane curve that is an embedded regular arc of the half-plane between two boundary
points. -/
structure IsPlaneArc (P : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop where
  /-- The curve is smooth. -/
  smooth : ContDiffOn ℝ ∞ P (Icc 0 1)
  /-- The curve is injective. -/
  injOn : InjOn P (Icc 0 1)
  /-- The velocity does not vanish. -/
  regular : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin P (Icc 0 1) t ≠ 0
  /-- The ends lie on the boundary line. -/
  ends : ∀ b, P (endTime b) 0 = 0
  /-- The other points lie in the interior. -/
  interior : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < P t 0

/-- The curve `P` lifted to heights affine in the time. -/
def linearLift (P : ℝ → EuclideanSpace ℝ (Fin 2)) (a D r : ℝ) : ModelVec :=
  (P r, a + r * D)

/-- The framing that is transversal by the secants at the stage `u`. -/
def slideFraming (P : ℝ → EuclideanSpace ℝ (Fin 2)) (D ε u r : ℝ) : ModelVec :=
  ε • ((derivWithin P (Icc 0 1) r - secantVec P (slideLo u r) (slideHi u r), D) : ModelVec)

namespace IsPlaneArc

variable {P : ℝ → EuclideanSpace ℝ (Fin 2)}

/-- The derivative of the curve. -/
theorem hasDerivWithinAt (hP : IsPlaneArc P) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt P (derivWithin P (Icc 0 1) t) (Icc 0 1) t :=
  ((hP.smooth t ht).differentiableWithinAt (by simp)).hasDerivWithinAt

/-- The velocity of the curve is continuous. -/
theorem continuousOn_velocity (hP : IsPlaneArc P) :
    ContinuousOn (derivWithin P (Icc 0 1)) (Icc 0 1) :=
  hP.smooth.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) (by simp)

/-- At the ends the secant of every stage is the velocity. -/
theorem secant_endTime (hP : IsPlaneArc P) (u : ℝ) (b : Bool) :
    secantVec P (slideLo u (endTime b)) (slideHi u (endTime b)) =
      derivWithin P (Icc 0 1) (endTime b) := by
  have e : slideLo u (endTime b) = endTime b ∧ slideHi u (endTime b) = endTime b := by
    cases b <;> norm_num [slideLo, slideHi, endTime]
  rw [e.1, e.2, secantVec_self hP.smooth (endTime_mem b)]

/-- The derivative of a lift. -/
theorem hasDerivWithinAt_linearLift (hP : IsPlaneArc P) (a D : ℝ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (linearLift P a D) ((derivWithin P (Icc 0 1) t, D) : ModelVec)
      (Icc 0 1) t :=
  (hP.hasDerivWithinAt ht).prodMk <| by
    simpa using (((hasDerivAt_id' t).mul_const D).const_add a).hasDerivWithinAt

/-- A lift is smooth. -/
theorem contDiffOn_linearLift (hP : IsPlaneArc P) (a D : ℝ) :
    ContDiffOn ℝ ∞ (linearLift P a D) (Icc 0 1) :=
  hP.smooth.prodMk (contDiff_const.add (contDiff_id.mul contDiff_const)).contDiffOn

/-- A lift with different end heights and with a transversal framing that is upward at the ends
is an arc drawing. -/
theorem isArcDrawing_linearLift (hP : IsPlaneArc P) (a : ℝ) {D : ℝ} (hD : D ≠ 0)
    {φ : ℝ → ModelVec} (hφc : ContinuousOn φ (Icc 0 1))
    (hind : ∀ t ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![((derivWithin P (Icc 0 1) t, D) : ModelVec), φ t])
    (hup : ∀ b, ∃ r : ℝ, 0 < r ∧ φ (endTime b) = (0, r)) :
    IsArcDrawing (linearLift P a D) φ where
  smooth := hP.contDiffOn_linearLift a D
  continuous_framing := hφc
  ends := hP.ends
  interior := hP.interior
  height_ne h := hD (by simpa [linearLift] using h)
  injOn r hr r' hr' h := hP.injOn hr hr' (congrArg Prod.fst h : _)
  independent t ht := by
    rw [(hP.hasDerivWithinAt_linearLift a D ht).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
    exact hind t ht
  upward := hup

/-- The vertical framing over a lift. -/
theorem isArcDrawing_upVec (hP : IsPlaneArc P) (a : ℝ) {D : ℝ} (hD : D ≠ 0) :
    IsArcDrawing (linearLift P a D) fun _ => upVec :=
  hP.isArcDrawing_linearLift a hD continuousOn_const
    (fun t ht => linearIndependent_upVec (hP.regular t ht) D) fun _ => ⟨1, one_pos, rfl⟩

/-- The secant framings are continuous in the stage and the time. -/
theorem continuousOn_slideFraming (hP : IsPlaneArc P) (D ε : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => slideFraming P D ε p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1) := by
  have hs : Continuous fun p : ℝ × ℝ => (slideLo p.1 p.2, slideHi p.1 p.2) := by
    unfold slideLo slideHi
    fun_prop
  exact ((((hP.continuousOn_velocity).comp continuousOn_snd fun p hp => hp.2).sub
    ((continuous_secantVec hP.smooth).comp hs).continuousOn).prodMk
      continuousOn_const).const_smul ε

/-- The secant framings draw arcs. -/
theorem isArcDrawing_slideFraming (hP : IsPlaneArc P) (a : ℝ) {D ε : ℝ} (hh : 0 < ε * D)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsArcDrawing (linearLift P a D) (slideFraming P D ε u) := by
  have hD : D ≠ 0 := fun h => by simp [h] at hh
  have hε : ε ≠ 0 := fun h => by simp [h] at hh
  refine hP.isArcDrawing_linearLift a hD
    ((hP.continuousOn_slideFraming D ε).comp (f := fun r => (u, r))
      (continuousOn_const.prodMk continuousOn_id) fun r hr => ⟨hu, hr⟩)
    (fun t ht => ?_) fun b => ⟨ε * D, hh, by simp [slideFraming, hP.secant_endTime]⟩
  obtain ⟨h1, h2, h3⟩ := slide_mem hu ht
  exact linearIndependent_sub_framing hD hε
    (secantVec_ne_zero hP.smooth hP.injOn hP.regular h1 h2 h3)

/-- The vertical framing becomes the framing by the secants through the ends. -/
theorem isotopic_slideFraming (hP : IsPlaneArc P) (a : ℝ) {D ε : ℝ} (hD : D ≠ 0)
    (hh : 0 < ε * D) {n : ℕ} (s t : Fin n) :
    ((hP.isArcDrawing_upVec a hD).arcWeb s t).Isotopic
      ((hP.isArcDrawing_slideFraming a hh (u := 1) ⟨zero_le_one, le_rfl⟩).arcWeb s t) := by
  have i := isotopic_arcWeb (G := fun _ => linearLift P a D) (Φ := slideFraming P D ε) (n := n)
    ((hP.contDiffOn_linearLift a D).comp contDiffOn_snd fun p hp => hp.2)
    (hP.continuousOn_slideFraming D ε) (fun u hu => hP.isArcDrawing_slideFraming a hh hu) s t
  rwa [arcWeb_eq_of_framing (hP.isArcDrawing_upVec a hD) _ (fun r _ => rfl)
    (b := fun _ => ε * D) (fun _ _ => hh) (fun r hr => ?_) s t] at i
  simp [slideFraming, upVec, slideLo, slideHi, secantVec_self hP.smooth hr]

/-- The lift with the secant framing becomes the trivial arc. -/
theorem isotopic_parabola (hP : IsPlaneArc P) (a : ℝ) {D ε : ℝ} (hε : ε * ε = 1)
    (hy : 0 < ε * (P 1 1 - P 0 1)) (hh : 0 < ε * D) {n : ℕ} (s t : Fin n) :
    ((hP.isArcDrawing_slideFraming a hh (u := 1) ⟨zero_le_one, le_rfl⟩).arcWeb s t).Isotopic
      ((isArcDrawing_capPosition (ε := ε) fun h => by simp [h] at hh).arcWeb s t) := by
  have hε0 : ε ≠ 0 := fun h => by simp [h] at hh
  let d : ℝ → ℝ := fun u => (1 - u) * D + u * ε
  have hd : ∀ u ∈ Icc (0 : ℝ) 1, 0 < ε * d u := fun u hu => by
    have e : ε * d u = (1 - u) * (ε * D) + u := by
      simp only [d]
      linear_combination u * hε
    rw [e]
    rcases eq_or_lt_of_le hu.1 with h | h
    · rw [← h]
      linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 hu.2) hh.le]
  have hd0 : ∀ u ∈ Icc (0 : ℝ) 1, d u ≠ 0 := fun u hu h => by
    have := hd u hu
    simp [h] at this
  let G : ℝ → ℝ → ModelVec := fun u r => (1 - u) • linearLift P a D r + u • capPosition ε r
  let F : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun u r =>
    (1 - u) • secantVec P (slideLo 1 r) (slideHi 1 r) + u • capSlope ε r
  let Φ : ℝ → ℝ → ModelVec := fun u r =>
    ε • (((1 - u) • derivWithin P (Icc 0 1) r + u • capSlope ε r - F u r, d u) : ModelVec)
  have hC : Continuous fun r => capSlope ε r := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  have hΦ : ContinuousOn (fun p : ℝ × ℝ => Φ p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1) := by
    have hs : Continuous fun p : ℝ × ℝ => (slideLo 1 p.2, slideHi 1 p.2) := by
      unfold slideLo slideHi
      fun_prop
    have hF : Continuous fun p : ℝ × ℝ => F p.1 p.2 :=
      ((continuous_const.sub continuous_fst).smul
        ((continuous_secantVec hP.smooth).comp hs)).add
        (continuous_fst.smul (hC.comp continuous_snd))
    have hV : ContinuousOn
        (fun p : ℝ × ℝ => (1 - p.1) • derivWithin P (Icc 0 1) p.2 + p.1 • capSlope ε p.2)
        (Icc 0 1 ×ˢ Icc 0 1) :=
      ((continuous_const.sub continuous_fst).continuousOn.smul
        (hP.continuousOn_velocity.comp continuousOn_snd fun p hp => hp.2)).add
        (continuous_fst.smul (hC.comp continuous_snd)).continuousOn
    exact ((hV.sub hF.continuousOn).prodMk
      (by simp only [d]; fun_prop : Continuous fun p : ℝ × ℝ => d p.1).continuousOn).const_smul ε
  have hder : ∀ u, ∀ r ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (G u)
      (((1 - u) • derivWithin P (Icc 0 1) r + u • capSlope ε r, d u) : ModelVec)
      (Icc 0 1) r := fun u r hr => by
    have := ((hP.hasDerivWithinAt_linearLift a D hr).const_smul (1 - u)).add
      ((hasDerivAt_capPosition ε r).hasDerivWithinAt.const_smul u)
    refine HasDerivWithinAt.congr_deriv (f' := (1 - u) • (derivWithin P (Icc 0 1) r, D) +
      u • (capSlope ε r, ε)) this ?_
    simp [d]
  have hG : ∀ u ∈ Icc (0 : ℝ) 1, IsArcDrawing (G u) (Φ u) := fun u hu =>
    { smooth := ((hP.contDiffOn_linearLift a D).const_smul (1 - u)).add
        ((contDiff_capPosition ε).contDiffOn.const_smul u)
      continuous_framing :=
        hΦ.comp (f := fun r => (u, r)) (continuousOn_const.prodMk continuousOn_id)
          fun r hr => ⟨hu, hr⟩
      ends := fun b => by
        have h := hP.ends b
        cases b <;> simp [G, linearLift, capPosition, endTime] at h ⊢ <;> simp [h]
      interior := fun r hr => by
        have h : 0 < P r 0 := hP.interior r hr
        have h' : 0 < r - r ^ 2 := by nlinarith [hr.1, hr.2]
        simp [G, linearLift, capPosition]
        rcases eq_or_lt_of_le hu.1 with h0 | h0
        · rw [← h0]
          linarith
        · nlinarith [mul_nonneg (sub_nonneg.2 hu.2) h.le, mul_pos h0 h']
      height_ne := fun h => by
        simp [G, linearLift, capPosition] at h
        exact hd0 u hu (by simp only [d]; linarith)
      injOn := fun r _ r' _ h => by
        have h' := congrArg Prod.snd h
        simp [G, linearLift, capPosition] at h'
        refine mul_right_cancel₀ (hd0 u hu) ?_
        simp only [d]
        linarith
      independent := fun r hr => by
        rw [(hder u r hr).derivWithin (uniqueDiffOn_Icc zero_lt_one r hr)]
        exact linearIndependent_sub_framing (hd0 u hu) hε0 (straightened_ne_zero hP.smooth
          hP.injOn hP.regular (hP.ends false) (hP.ends true) hP.interior hε hy hu hr)
      upward := fun b => ⟨ε * d u, hd u hu, by simp [Φ, F, hP.secant_endTime]⟩ }
  have i := isotopic_arcWeb (G := G) (Φ := Φ) (n := n)
    (((contDiffOn_const.sub contDiffOn_fst).smul
      ((hP.contDiffOn_linearLift a D).comp contDiffOn_snd fun p hp => hp.2)).add
      (contDiffOn_fst.smul ((contDiff_capPosition ε).comp contDiff_snd).contDiffOn)) hΦ hG s t
  rw [arcWeb_eq_of_framing (hP.isArcDrawing_slideFraming a hh (u := 1) ⟨zero_le_one, le_rfl⟩)
      (hG 0 ⟨le_rfl, zero_le_one⟩) (fun r _ => by simp [G]) (b := fun _ => 1) (fun _ _ => one_pos)
      (fun r _ => by simp [slideFraming, Φ, F, d]) s t,
    arcWeb_eq_of_framing (isArcDrawing_capPosition hε0) (hG 1 ⟨zero_le_one, le_rfl⟩)
      (fun r _ => by simp [G]) (b := fun _ => 1) (fun _ _ => one_pos)
      (fun r _ => by simp [Φ, F, d, upVec, hε]) s t] at i
  exact i

end IsPlaneArc

namespace IsArcDrawing

variable {g : ℝ → ModelVec}

/-- The derivative of the position. -/
theorem hasDerivWithinAt (hA : IsArcDrawing g fun _ => upVec) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt g (derivWithin g (Icc 0 1) t) (Icc 0 1) t :=
  ((hA.smooth t ht).differentiableWithinAt (by simp)).hasDerivWithinAt

/-- An arc with vertical framing and injective projection projects to a plane arc. -/
theorem isPlaneArc (hA : IsArcDrawing g fun _ => upVec)
    (hinj : InjOn (fun r => (g r).1) (Icc 0 1)) : IsPlaneArc fun r => (g r).1 where
  smooth := contDiff_fst.comp_contDiffOn hA.smooth
  injOn := hinj
  regular t ht h := by
    have e : derivWithin (fun r => (g r).1) (Icc 0 1) t = (derivWithin g (Icc 0 1) t).1 :=
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).hasFDerivAt.comp_hasDerivWithinAt t
        (hA.hasDerivWithinAt ht)).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
    rw [e] at h
    have hli := LinearIndependent.pair_iff.1 (hA.independent t ht) 1
      (-(derivWithin g (Icc 0 1) t).2) (Prod.ext (by simp [upVec, h]) (by simp [upVec]))
    exact one_ne_zero hli.1
  ends := hA.ends
  interior := hA.interior

/-- The height of an arc with injective projection is moved to one affine in the time. -/
theorem isotopic_linearLift (hA : IsArcDrawing g fun _ => upVec)
    (hinj : InjOn (fun r => (g r).1) (Icc 0 1)) {n : ℕ} (s t : Fin n) :
    (hA.arcWeb s t).Isotopic (((hA.isPlaneArc hinj).isArcDrawing_upVec (g 0).2
      (sub_ne_zero.2 hA.height_ne.symm)).arcWeb s t) := by
  have hP := hA.isPlaneArc hinj
  set D := (g 1).2 - (g 0).2
  let G : ℝ → ℝ → ModelVec := fun u r =>
    ((g r).1, (1 - u) * (g r).2 + u * ((g 0).2 + r * D))
  have hh : ContDiffOn ℝ ∞ (fun r => (g r).2) (Icc 0 1) := contDiff_snd.comp_contDiffOn hA.smooth
  have hsnd : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun r => (g r).2)
      (derivWithin g (Icc 0 1) r).2 (Icc 0 1) r := fun r hr =>
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).hasFDerivAt.comp_hasDerivWithinAt r
      (hA.hasDerivWithinAt hr)
  have hG : ∀ u ∈ Icc (0 : ℝ) 1, IsArcDrawing (G u) fun _ => upVec := fun u _ =>
    { smooth := hP.smooth.prodMk ((contDiffOn_const.mul hh).add
        (contDiffOn_const.mul (contDiff_const.add (contDiff_id.mul contDiff_const)).contDiffOn))
      continuous_framing := continuousOn_const
      ends := hA.ends
      interior := hA.interior
      height_ne := fun h => by
        have h' : (1 - u) * (g 0).2 + u * ((g 0).2 + 0 * D) =
            (1 - u) * (g 1).2 + u * ((g 0).2 + 1 * D) := h
        exact hA.height_ne (by simp only [D] at h'; linear_combination h')
      injOn := fun r hr r' hr' h => hinj hr hr' (congrArg Prod.fst h : _)
      independent := fun r hr => by
        have hd : HasDerivWithinAt (G u) ((derivWithin (fun r => (g r).1) (Icc 0 1) r,
            (1 - u) * (derivWithin g (Icc 0 1) r).2 + u * D) : ModelVec) (Icc 0 1) r :=
          (hP.hasDerivWithinAt hr).prodMk
            (((hsnd r hr).const_mul (1 - u)).add
              ((by simpa using ((hasDerivAt_id' r).mul_const D).const_add (g 0).2 :
                HasDerivAt (fun r => (g 0).2 + r * D) D r).hasDerivWithinAt.const_mul u))
        rw [hd.derivWithin (uniqueDiffOn_Icc zero_lt_one r hr)]
        exact linearIndependent_upVec (hP.regular r hr) _
      upward := fun _ => ⟨1, one_pos, rfl⟩ }
  have i := isotopic_arcWeb (G := G) (Φ := fun _ _ => upVec) (n := n)
    ((hP.smooth.comp contDiffOn_snd fun p hp => hp.2).prodMk
      (((contDiffOn_const.sub contDiffOn_fst).mul
        (hh.comp contDiffOn_snd fun p hp => hp.2)).add
        (contDiff_fst.mul (contDiff_const.add (contDiff_snd.mul contDiff_const))).contDiffOn))
    continuousOn_const hG s t
  rw [arcWeb_eq_of_framing hA (hG 0 ⟨le_rfl, zero_le_one⟩) (fun r _ => by simp [G])
      (b := fun _ => 1) (fun _ _ => one_pos) (fun _ _ => (one_smul ℝ _).symm) s t,
    arcWeb_eq_of_framing (hP.isArcDrawing_upVec (g 0).2 (sub_ne_zero.2 hA.height_ne.symm))
      (hG 1 ⟨zero_le_one, le_rfl⟩) (fun r _ => by simp [G, linearLift, D])
      (b := fun _ => 1) (fun _ _ => one_pos) (fun _ _ => (one_smul ℝ _).symm) s t] at i
  exact i

/-- **An arc with injective projection and with monotone ends is isotopic to the trivial arc.** -/
theorem isotopic_capPosition (hA : IsArcDrawing g fun _ => upVec)
    (hinj : InjOn (fun r => (g r).1) (Icc 0 1)) {ε : ℝ} (hε : ε * ε = 1)
    (hy : 0 < ε * ((g 1).1 1 - (g 0).1 1)) (hh : 0 < ε * ((g 1).2 - (g 0).2)) {n : ℕ}
    (s t : Fin n) :
    (hA.arcWeb s t).Isotopic
      ((isArcDrawing_capPosition (ε := ε) fun h => by simp [h] at hh).arcWeb s t) :=
  have hP := hA.isPlaneArc hinj
  .trans _ _ _ (hA.isotopic_linearLift hinj s t)
    (.trans _ _ _ (hP.isotopic_slideFraming (g 0).2 (sub_ne_zero.2 hA.height_ne.symm) hh s t)
      (hP.isotopic_parabola (g 0).2 hε hy hh s t))

end IsArcDrawing

end Skein.SLnTriangle

end
