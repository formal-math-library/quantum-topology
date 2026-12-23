import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.Swing
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.LineLoops

/-!
# The swing of a far arc and the turn about the line under its top

Seen from infinity a far arc is a short strand beside the axis. Let its projection to the axis be
regular and injective there. Then its whole turn about the axis is unwound by shrinking the
circles on which its points move, as the pole sweeps round the line under the top of the arc. So
where the swings of the arc agree, that line is forgotten.

## Main definitions

* `SphereTurn.poleFlip`, `SphereTurn.twist`;
* `Link.FarArc.HasRegularAxisPart`.

## Main results

* `ClarkMorrisonWalker.SwingsAgree.isForgotten_lineLoop`.
-/

noncomputable section

open Set Function Filter CategoryTheory
open scoped ContDiff Topology Real
open Real (smoothTransition sin cos)

namespace Canon

open SphereTurn SphereIsotopy

namespace SphereTurn

/-- The reflection of the sphere that exchanges the origin of space with the pole. -/
def poleFlip (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) := !₂[x 0, x 1, x 2, -x 3]

theorem norm_poleFlip (x : EuclideanSpace ℝ (Fin 4)) : ‖poleFlip x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [sq_norm, sq_norm]
  simp [poleFlip]

theorem poleFlip_injective : Injective poleFlip := fun x y h => by
  ext j
  have := congrArg (fun z => z j) h
  fin_cases j <;> simp [poleFlip] at this ⊢ <;> exact this

theorem contDiff_poleFlip : ContDiff ℝ ∞ poleFlip := by
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j <;> simp [poleFlip] <;> fun_prop

/-- The vector `x` with its offset from the first axis multiplied by the complex number `c`. -/
def axisScale (c : ℝ × ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x 0, c.1 * x 1 - c.2 * x 2, c.2 * x 1 + c.1 * x 2]

theorem sqLength_axisScale_le {c : ℝ × ℝ} (hc : c.1 ^ 2 + c.2 ^ 2 ≤ 1)
    (x : EuclideanSpace ℝ (Fin 3)) : sqLength (axisScale c x) ≤ sqLength x := by
  simp [axisScale, sqLength]
  nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]

/-- Seen in the chart at infinity, the offset of a point from the axis multiplied by `c`. -/
def twist (c : ℝ × ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  poleFlip (homPoint (axisScale c x) (sqLength x))

theorem sqLength_pos {x : EuclideanSpace ℝ (Fin 3)} (h : x ≠ 0) : 0 < sqLength x := by
  rw [sqLength_eq_norm_sq]
  exact pow_pos (norm_pos_iff.2 h) 2

theorem norm_twist {c : ℝ × ℝ} {x : EuclideanSpace ℝ (Fin 3)} (h : x ≠ 0) : ‖twist c x‖ = 1 := by
  rw [twist, norm_poleFlip, norm_homPoint (.inr (sqLength_pos h).ne')]

theorem twist_eq_toSphereThree {c : ℝ × ℝ} {x : EuclideanSpace ℝ (Fin 3)} (h : x ≠ 0)
    (hc : sqLength (axisScale c x) = sqLength x) :
    twist c x = (toSphereThree (axisScale c x)).1 := by
  have h0 := (sqLength_pos h).ne'
  have h1 := (sqLength_add_one_pos x).ne'
  have h1' : 1 + sqLength x ≠ 0 := by rwa [add_comm]
  have h2 : sqLength x + sqLength x ^ 2 ≠ 0 := by
    have := sqLength_pos h
    positivity
  ext j
  fin_cases j <;> simp [twist, poleFlip, homPoint, toSphereThree, SphereThree.mk', hc] <;>
    rw [eq_div_iff h1, inv_mul_eq_div] <;> field_simp <;> ring

theorem contDiffAt_twist {z : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3)} (h : z.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) => twist z.1 z.2) z := by
  have hY : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) => axisScale z.1 z.2 := by
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j <;> simp [axisScale] <;> fun_prop
  have hs : ∀ {f : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)},
      ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun z => sqLength (f z) := fun hf => by
    have hj := contDiff_euclidean.1 hf
    exact (((hj 0).pow 2).add ((hj 1).pow 2)).add ((hj 2).pow 2)
  have hc := contDiff_euclidean.1 hY
  have hw := hs contDiff_snd
  refine contDiff_poleFlip.contDiffAt.comp z ?_
  refine (((hs hY).add (hw.pow 2)).contDiffAt.inv
    (sqLength_add_sq_pos (.inr (sqLength_pos h).ne')).ne').smul
      (contDiffAt_euclidean.2 fun j => ?_)
  fin_cases j
  exacts [((contDiff_const.mul hw).mul (hc 0)).contDiffAt,
    ((contDiff_const.mul hw).mul (hc 1)).contDiffAt,
    ((contDiff_const.mul hw).mul (hc 2)).contDiffAt, ((hs hY).sub (hw.pow 2)).contDiffAt]

/-- The first coordinate in the chart at infinity. -/
theorem twist_apply_zero_div {c : ℝ × ℝ} {x : EuclideanSpace ℝ (Fin 3)} (h : x ≠ 0) :
    twist c x 0 / (1 + twist c x 3) = x 0 / sqLength x ∧ 1 + twist c x 3 ≠ 0 := by
  have h0 := sqLength_pos h
  have h1 := sqLength_add_sq_pos (Y := axisScale c x) (.inr h0.ne')
  have e : 1 + twist c x 3 = 2 * sqLength x ^ 2 / (sqLength (axisScale c x) + sqLength x ^ 2) := by
    simp [twist, poleFlip, homPoint]
    field_simp
    ring
  refine ⟨?_, by rw [e]; positivity⟩
  rw [e]
  simp [twist, poleFlip, homPoint]
  field_simp
  simp [axisScale]

/-- Shrunk offsets leave a point at least as high in the sphere. -/
theorem le_twist_apply_three {c : ℝ × ℝ} (hc : c.1 ^ 2 + c.2 ^ 2 ≤ 1)
    {x : EuclideanSpace ℝ (Fin 3)} (h : x ≠ 0) :
    (toSphereThree x).1 3 ≤ twist c x 3 := by
  have h0 := sqLength_pos h
  have h1 := sqLength_add_sq_pos (Y := axisScale c x) (.inr h0.ne')
  have h2 := sqLength_axisScale_le hc x
  simp [twist, poleFlip, homPoint, toSphereThree, SphereThree.mk']
  rw [← mul_neg, neg_sub, inv_mul_eq_div,
    div_le_div_iff₀ (sqLength_add_one_pos x) h1]
  nlinarith

theorem toSphereThree_apply_three_lt {p q : EuclideanSpace ℝ (Fin 3)} (h : ‖p‖ < ‖q‖) :
    (toSphereThree p).1 3 < (toSphereThree q).1 3 := by
  have hlt : sqLength p < sqLength q := by
    rw [sqLength_eq_norm_sq, sqLength_eq_norm_sq]
    exact pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
  simp [toSphereThree, SphereThree.mk']
  rw [div_lt_div_iff₀ (sqLength_add_one_pos p) (sqLength_add_one_pos q)]
  nlinarith

/-- The angle of the whole turn, under the link and back over it. -/
def turnAngle (s : ℝ) : ℝ :=
  π * smoothTransition (2 * s) + π * (1 - smoothTransition (2 - 2 * s))

theorem contDiff_turnAngle : ContDiff ℝ ∞ turnAngle :=
  (contDiff_const.mul (smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))).add
    (contDiff_const.mul (contDiff_const.sub (smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul contDiff_id)))))

theorem turnAngle_of_nonpos {s : ℝ} (h : s ≤ 0) : turnAngle s = 0 := by
  simp [turnAngle, smoothTransition.zero_of_nonpos (show 2 * s ≤ 0 by linarith),
    smoothTransition.one_of_one_le (show 1 ≤ 2 - 2 * s by linarith)]

theorem turnAngle_of_one_le {s : ℝ} (h : 1 ≤ s) : turnAngle s = 2 * π := by
  simp [turnAngle, smoothTransition.one_of_one_le (show 1 ≤ 2 * s by linarith),
    smoothTransition.zero_of_nonpos (show 2 - 2 * s ≤ 0 by linarith)]
  ring

/-- The factor of the offsets of the arc, a circle through `1` of radius `1 - a`. -/
def shrinkFactor (a φ : ℝ) : ℝ × ℝ := ((1 - a) * cos φ + a, -((1 - a) * sin φ))

theorem shrinkFactor_le {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (φ : ℝ) :
    (shrinkFactor a φ).1 ^ 2 + (shrinkFactor a φ).2 ^ 2 ≤ 1 := by
  simp only [shrinkFactor]
  nlinarith [congrArg ((1 - a) ^ 2 * ·) (Real.sin_sq_add_cos_sq φ),
    mul_le_mul_of_nonneg_left (Real.cos_le_one φ) (mul_nonneg ha.1 (sub_nonneg.2 ha.2))]

/-- The pole on its way round the point of the chart at infinity at the height `1 / H`. -/
def poleCircle (H a φ : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  poleFlip (homPoint !₂[0, a / H * (1 - cos φ), a / H * sin φ] 1)

end SphereTurn

namespace Link.FarArc

variable {L : Link} (F : L.FarArc)

/-- Seen from infinity, the projection of the arc to the axis is regular and injective, and the
ball is less than half as high as the arc. -/
structure HasRegularAxisPart : Prop where
  two_radius_lt : 2 * F.radius < F.height
  injOn : InjOn (fun t => L.curve F.component t 0 / sqLength (L.curve F.component t))
    (Ioo F.first F.last)
  deriv_ne_zero : ∀ t ∈ Ioo F.first F.last,
    deriv (fun t => L.curve F.component t 0 / sqLength (L.curve F.component t)) t ≠ 0

variable {F}

theorem ne_zero_of_onArc {i : Fin L.numComponents} {t : ℝ} (h : F.OnArc i t) : L.curve i t ≠ 0 :=
  norm_pos_iff.1 (F.radius_pos.trans (F.lt_norm_of_onArc h))

theorem exists_mem_of_onArc {i : Fin L.numComponents} {t : ℝ} (h : F.OnArc i t) :
    ∃ k : ℤ, t + k ∈ Ioo F.first F.last ∧ i = F.component ∧
      L.curve i t = L.curve F.component (t + k) := by
  obtain ⟨rfl, k, hk⟩ := h
  exact ⟨k, hk, rfl, (L.curve_add_int _ _ _).symm⟩

open Classical in
/-- The arc with its offsets from the axis, seen from infinity, multiplied by `c`. -/
def twistedCurve (F : L.FarArc) (c : ℝ × ℝ) (i : Fin L.numComponents) (t : ℝ) :
    EuclideanSpace ℝ (Fin 4) :=
  if F.OnArc i t then twist c (L.curve i t) else (toSphereThree (L.curve i t)).1

theorem eventually_twistedCurve (F : L.FarArc) (i : Fin L.numComponents) (t : ℝ) :
    (∀ᶠ t' in 𝓝 t, ∀ c, F.twistedCurve c i t' = (toSphereThree (L.curve i t')).1) ∨
      ∀ᶠ t' in 𝓝 t, F.OnArc i t' := by
  classical
  refine (F.eventually_ite_onArc (K := fun x (_ : ℝ × ℝ) => (toSphereThree x).1)
    (K' := fun x c => twist c x) (i := i) t fun x h₁ h₂ hx => funext fun c => ?_).imp
      (fun h => h.mono fun t' ht' c => ?_) id
  · have hx0 : x ≠ 0 := norm_pos_iff.1 (F.radius_pos.trans_le hx)
    have he : axisScale c x = x := by
      ext j
      fin_cases j <;> simp [axisScale, h₁, h₂]
    rw [twist_eq_toSphereThree hx0 (by rw [he]), he]
  · rw [twistedCurve]
    exact (ite_apply _ _ _ c).symm.trans (congrFun ht' c)

theorem contDiff_twistedCurve (F : L.FarArc) (i : Fin L.numComponents) :
    ContDiff ℝ ∞ fun z : (ℝ × ℝ) × ℝ => F.twistedCurve z.1 i z.2 := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  rcases F.eventually_twistedCurve i z.2 with h | h
  · refine (contDiff_coe_toSphereThree.comp ((L.smooth i).comp contDiff_snd)
      ).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually h] with w hw
    exact hw w.1
  · refine ((contDiffAt_twist (z := (z.1, L.curve i z.2))
      (ne_zero_of_onArc h.self_of_nhds)).comp z (contDiff_fst.prodMk
        ((L.smooth i).comp contDiff_snd)).contDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually h] with w hw
    exact if_pos hw

theorem twistedCurve_of_eq_one (F : L.FarArc) {c : ℝ × ℝ} (hc : c = (1, 0))
    (i : Fin L.numComponents) (t : ℝ) :
    F.twistedCurve c i t = (toSphereThree (L.curve i t)).1 := by
  classical
  simp only [twistedCurve]
  split_ifs with h
  · have he : axisScale c (L.curve i t) = L.curve i t := by
      ext j
      fin_cases j <;> simp [axisScale, hc]
    rw [twist_eq_toSphereThree (ne_zero_of_onArc h) (by rw [he]), he]
  · rfl

variable (hF : F.HasRegularAxisPart) {c : ℝ × ℝ} (hc : c.1 ^ 2 + c.2 ^ 2 ≤ 1)

include hF in
theorem deriv_twistedCurve_ne_zero (i : Fin L.numComponents) (t : ℝ) :
    deriv (F.twistedCurve c i) t ≠ 0 := by
  rcases F.eventually_twistedCurve i t with h | h
  · rw [EventuallyEq.deriv_eq (show F.twistedCurve c i =ᶠ[𝓝 t]
      fun t' => (toSphereThree (L.curve i t')).1 from h.mono fun t' ht' => ht' c)]
    exact deriv_coe_toSphereThree_comp_ne_zero ((L.smooth i).differentiable (by simp) t)
      (L.deriv_ne_zero i t)
  obtain ⟨k, hk, rfl, -⟩ := exists_mem_of_onArc h.self_of_nhds
  intro h0
  have hd : HasDerivAt (F.twistedCurve c F.component) 0 t := h0 ▸
    (((F.contDiff_twistedCurve F.component).comp ((contDiff_const (c := c)).prodMk contDiff_id)
      ).differentiable (by simp) t).hasDerivAt
  have hne := (twist_apply_zero_div (c := c) (ne_zero_of_onArc h.self_of_nhds)).2
  have hg : DifferentiableAt ℝ (fun E : EuclideanSpace ℝ (Fin 4) => E 0 / (1 + E 3))
      (F.twistedCurve c F.component t) := by
    have h₀ : DifferentiableAt ℝ (fun E : EuclideanSpace ℝ (Fin 4) => E 0)
        (F.twistedCurve c F.component t) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).differentiableAt
    have h₃ : DifferentiableAt ℝ (fun E : EuclideanSpace ℝ (Fin 4) => 1 + E 3)
        (F.twistedCurve c F.component t) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).differentiableAt).const_add (1 : ℝ)
    exact (h₀.mul (h₃.inv (by rwa [show F.twistedCurve c F.component t = twist c _ from
      if_pos h.self_of_nhds]))).congr_of_eventuallyEq (.of_forall fun E => div_eq_mul_inv _ _)
  have hcomp := hg.hasFDerivAt.comp_hasDerivAt t hd
  rw [map_zero] at hcomp
  have hev : ((fun E : EuclideanSpace ℝ (Fin 4) => E 0 / (1 + E 3)) ∘ F.twistedCurve c F.component)
      =ᶠ[𝓝 t] fun t' => L.curve F.component (t' + k) 0 /
        sqLength (L.curve F.component (t' + k)) := h.mono fun t' ht' => by
    simp only [Function.comp_apply]
    rw [show F.twistedCurve c F.component t' = twist c _ from if_pos ht', L.curve_add_int,
      (twist_apply_zero_div (c := c) (ne_zero_of_onArc ht')).1]
  have hz := (hcomp.congr_of_eventuallyEq hev.symm).deriv
  rw [deriv_comp_add_const (f := fun t => L.curve F.component t 0 /
    sqLength (L.curve F.component t))] at hz
  exact hF.deriv_ne_zero _ hk hz

include hF hc in
theorem twistedCurve_eq_imp (i j : Fin L.numComponents) (s t : ℝ)
    (h : F.twistedCurve c i s = F.twistedCurve c j t) : i = j ∧ ∃ k : ℤ, t = s + k := by
  have high : ∀ {i j : Fin L.numComponents} {s t : ℝ}, F.OnArc i s → ¬F.OnArc j t →
      twist c (L.curve i s) ≠ (toSphereThree (L.curve j t)).1 := fun h₁ h₂ e =>
    ((toSphereThree_apply_three_lt ((F.norm_le_of_not_onArc h₂).trans_lt
      (F.lt_norm_of_onArc h₁))).trans_le
        (le_twist_apply_three hc (ne_zero_of_onArc h₁))).ne' (congrArg (fun E => E 3) e)
  unfold twistedCurve at h
  split_ifs at h with h₁ h₂ h₂
  · obtain ⟨k, hk, rfl, e₁⟩ := exists_mem_of_onArc h₁
    obtain ⟨m, hm, rfl, e₂⟩ := exists_mem_of_onArc h₂
    have e := (twist_apply_zero_div (c := c) (ne_zero_of_onArc h₁)).1
    rw [h, (twist_apply_zero_div (c := c) (ne_zero_of_onArc h₂)).1, e₁, e₂] at e
    have := hF.injOn hm hk e
    exact ⟨rfl, k - m, by push_cast; linarith⟩
  · exact absurd h (high h₁ h₂)
  · exact absurd h.symm (high h₂ h₁)
  · exact L.eq_imp i j s t (toSphereThree_injective (Subtype.ext h))

include hF in
/-- The whole turn of the arc with the circles shrunk by `a`. -/
def shrunkTurn (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) :
    SphereIsotopy L.toSphereLink L.toSphereLink where
  curve i s t := F.twistedCurve (shrinkFactor a (turnAngle s)) i t
  norm_curve i s t := by
    classical
    simp only [twistedCurve]
    split_ifs with h
    exacts [norm_twist (ne_zero_of_onArc h), mem_sphere_zero_iff_norm.1 (toSphereThree _).2]
  smooth i := (F.contDiff_twistedCurve i).comp (((((contDiff_const (c := 1 - a)).mul
      (Real.contDiff_cos.comp (contDiff_turnAngle.comp contDiff_fst))).add
        (contDiff_const (c := a))).prodMk ((contDiff_const (c := 1 - a)).mul
          (Real.contDiff_sin.comp (contDiff_turnAngle.comp contDiff_fst))).neg).prodMk contDiff_snd)
  periodic i s t := by
    classical
    simp only [twistedCurve]
    exact if_congr (F.onArc_add_one i t) (by rw [L.periodic i t]) (by rw [L.periodic i t])
  deriv_ne_zero i s t := deriv_twistedCurve_ne_zero hF i t
  eq_imp i j s := twistedCurve_eq_imp hF (shrinkFactor_le ha _) i j
  start_eq i s hs := funext fun t => by
    rw [turnAngle_of_nonpos hs]
    exact twistedCurve_of_eq_one F (by simp [shrinkFactor]) i t
  component := Equiv.refl _
  reparam _ := .id
  final_eq i s t hs := by
    rw [turnAngle_of_one_le hs]
    exact twistedCurve_of_eq_one F (by simp [shrinkFactor]) i t

theorem shrunkTurn_component (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) :
    (shrunkTurn hF a ha).component = Equiv.refl _ :=
  rfl

include hF in
/-- The pole on its circle misses the arc shrunk onto circles about the same centres. -/
theorem isPolePath_poleCircle (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) :
    (shrunkTurn hF a ha).IsPolePath fun s => poleCircle F.height a (turnAngle s) := by
  have hH : 0 < F.height := F.radius_pos.trans F.radius_lt_height
  have hrest : ∀ {φ}, cos φ = 1 → sin φ = 0 → poleCircle F.height a φ = pole := fun h h' => by
    ext j
    fin_cases j <;> simp [poleCircle, poleFlip, homPoint, sqLength, pole, h, h']
  refine ⟨⟨?_, fun s => ?_, fun s hs => hrest ?_ ?_, fun s hs => hrest ?_ ?_⟩, fun i s t e => ?_⟩
  · refine contDiff_poleFlip.comp (contDiff_homPoint ?_ contDiff_const fun _ => .inr one_ne_zero)
    refine contDiff_euclidean.2 fun j => ?_
    have := contDiff_turnAngle
    fin_cases j <;> simp <;> fun_prop
  · rw [poleCircle, norm_poleFlip, norm_homPoint (.inr one_ne_zero)]
  · rw [turnAngle_of_nonpos hs, Real.cos_zero]
  · rw [turnAngle_of_nonpos hs, Real.sin_zero]
  · rw [turnAngle_of_one_le hs, Real.cos_two_pi]
  · rw [turnAngle_of_one_le hs, Real.sin_two_pi]
  set φ := turnAngle s
  set V : EuclideanSpace ℝ (Fin 3) := !₂[0, a / F.height * (1 - cos φ), a / F.height * sin φ]
  have hV : sqLength V ≤ 4 / F.height ^ 2 := by
    have ha2 : a ^ 2 ≤ 1 := pow_le_one₀ ha.1 ha.2
    simp [V, sqLength, mul_pow, div_pow]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    gcongr
    nlinarith [Real.sin_sq_add_cos_sq φ, Real.neg_one_le_cos φ, Real.cos_le_one φ]
  classical
  simp only [shrunkTurn, twistedCurve] at e
  split_ifs at e with h
  · -- the centres agree only at the top
    obtain ⟨k, hk, rfl, hq⟩ := exists_mem_of_onArc h
    have hne := ne_zero_of_onArc h
    have e' := poleFlip_injective e
    rw [homPoint_eq_toSphereThree (sqLength_pos hne).ne',
      homPoint_eq_toSphereThree (w := (1 : ℝ)) one_ne_zero, inv_one, one_smul] at e'
    have e'' := toSphereThree_injective (Subtype.ext e')
    have h0 : L.curve F.component t 0 = 0 := by
      have := congrArg (fun v => v 0) e''
      simpa [axisScale, V, (sqLength_pos hne).ne'] using this
    have h1 : L.curve F.component t 1 = F.height ∧ L.curve F.component t 2 = 0 := by
      rw [hq] at h0 ⊢
      exact ⟨(F.straight _ hk (by rw [h0, abs_zero]; exact F.radius_pos.le)).1, F.apply_two _ hk⟩
    have hy := congrArg (fun v => v 1) e''
    have hz := congrArg (fun v => v 2) e''
    simp [axisScale, sqLength, h0, h1.1, h1.2, shrinkFactor] at hy hz
    field_simp at hy hz
    nlinarith [Real.sin_sq_add_cos_sq φ]
  · -- inside the ball everything is lower
    have h3 := congrArg (fun E => E 3) e
    have hp := F.norm_le_of_not_onArc h
    have hN : 0 < sqLength V + 1 := sqLength_add_one_pos V
    simp [poleCircle, poleFlip, homPoint, toSphereThree, SphereThree.mk'] at h3
    rw [← mul_neg, neg_sub, inv_mul_eq_div,
      div_eq_div_iff (sqLength_add_one_pos _).ne' hN.ne'] at h3
    have hlt : sqLength (L.curve i t) * sqLength V < 1 := by
      have h₁ : sqLength (L.curve i t) ≤ F.radius ^ 2 := by
        rw [sqLength_eq_norm_sq]
        exact pow_le_pow_left₀ (norm_nonneg _) hp 2
      have h₂ : 4 * F.radius ^ 2 < F.height ^ 2 := by
        nlinarith [hF.two_radius_lt, F.radius_pos]
      calc sqLength (L.curve i t) * sqLength V ≤ F.radius ^ 2 * (4 / F.height ^ 2) :=
            mul_le_mul h₁ hV (by rw [sqLength_eq_norm_sq]; positivity) (by positivity)
        _ < 1 := by rw [mul_div_assoc', div_lt_one (by positivity)]; linarith
    nlinarith

theorem shadow_ne_under_top (hF : F.HasRegularAxisPart) (i : Fin L.numComponents) (t : ℝ) :
    L.shadow i t ≠ (0, F.height / 2) := fun e => by
  have h0 : L.curve i t 0 = 0 := congrArg Prod.fst e
  have h1 : L.curve i t 1 = F.height / 2 := congrArg Prod.snd e
  by_cases h : F.OnArc i t
  · obtain ⟨k, hk, -, hq⟩ := exists_mem_of_onArc h
    rw [hq] at h0 h1
    have := (F.straight _ hk (by rw [h0, abs_zero]; exact F.radius_pos.le)).1
    linarith [F.radius_pos, F.radius_lt_height]
  · have h2 := (abs_le.1 (((PiLp.norm_apply_le (L.curve i t) 1).trans
      (F.norm_le_of_not_onArc h)))).2
    linarith [hF.two_radius_lt]

end Link.FarArc

namespace ClarkMorrisonWalker

variable {R : Type} [CommRing R] {u : Rˣ}
  {hsq : ∀ X : DrawnDiagram, IsSquareZero R u X.diagram}
  {cls : ∀ X Y : DrawnDiagram, (X.link ⟶ Y.link) →
    (X.disorientedKh (hsq X) ⟶ Y.disorientedKh (hsq Y))}

/-- Where the swings of a far arc agree, the line under its top is forgotten. -/
theorem SwingsAgree.isForgotten_lineLoop (hF : IsMovieFunctor hsq cls) (hS : SwingsAgree cls)
    {L : Link} {F : L.FarArc} (hreg : F.HasRegularAxisPart) (htwo : F.HasTwoTurns)
    (hL : L.IsGeneric)
    (hL' : (F.swung π).IsGeneric) : IsForgotten cls L (lineLoop (0, F.height / 2)) := by
  classical
  obtain ⟨D, hD⟩ := hL.exists_isProjectionOf
  obtain ⟨V⟩ := hD.nonempty_drawing
  obtain ⟨D', hD'⟩ := hL'.exists_isProjectionOf
  obtain ⟨V'⟩ := hD'.nonempty_drawing
  let X : DrawnDiagram := ⟨L, D, V⟩
  have hH : 0 < F.height := F.radius_pos.trans F.radius_lt_height
  -- shrink the circles
  have hp := fun v : ℝ => Link.FarArc.isPolePath_poleCircle hreg (smoothTransition v)
    ⟨smoothTransition.nonneg v, smoothTransition.le_one v⟩
  have hoff := isIsotopicOff_turn hp ?_ (fun _ => (Link.FarArc.shrunkTurn_component ..).trans
    (Link.FarArc.shrunkTurn_component ..).symm) fun i => ?_
  rotate_left
  · have ha : ContDiff ℝ ∞ fun z : ℝ × ℝ => smoothTransition z.1 :=
      smoothTransition.contDiff.comp contDiff_fst
    have hφ : ContDiff ℝ ∞ fun z : ℝ × ℝ => turnAngle z.2 := contDiff_turnAngle.comp contDiff_snd
    refine contDiff_poleFlip.comp (contDiff_homPoint ?_ contDiff_const fun _ => .inr one_ne_zero)
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j <;> simp <;> fun_prop
  · have ha : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => smoothTransition z.1 :=
      smoothTransition.contDiff.comp contDiff_fst
    have hφ : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => turnAngle z.2.1 :=
      contDiff_turnAngle.comp (contDiff_fst.comp contDiff_snd)
    have hc : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ =>
        (shrinkFactor (smoothTransition z.1) (turnAngle z.2.1), z.2.2) :=
      ((((contDiff_const (c := (1 : ℝ))).sub ha).mul (Real.contDiff_cos.comp hφ)).add ha).prodMk
        ((((contDiff_const (c := (1 : ℝ))).sub ha).mul (Real.contDiff_sin.comp hφ)).neg)
          |>.prodMk (contDiff_snd.comp contDiff_snd)
    exact ((F.contDiff_twistedCurve i).comp hc :)
  -- the whole turn is under and back over
  have hw : (F.swingUnder.trans F.swingOver.reverse).curve =
      ((Link.FarArc.shrunkTurn hreg (smoothTransition 0)
        ⟨smoothTransition.nonneg 0,
          smoothTransition.le_one 0⟩).turn (hp 0).toIsRestingPath).curve := by
    funext i s t
    simp only [SphereIsotopy.turn, Link.FarArc.shrunkTurn, smoothTransition.zero]
    rw [show poleCircle F.height 0 (turnAngle s) = pole by
      ext j
      fin_cases j <;> simp [poleCircle, poleFlip, homPoint, sqLength, pole], turnPoint_pole_left]
    have key : ∀ θ, cos θ = cos (turnAngle s) → sin θ = -sin (turnAngle s) →
        (toSphereThree (F.swungCurve i θ t)).1 =
          F.twistedCurve (shrinkFactor 0 (turnAngle s)) i t := fun θ hc hsn => by
      have hv : shrinkFactor 0 (turnAngle s) = (cos θ, sin θ) := by simp [shrinkFactor, hc, hsn]
      simp only [Link.FarArc.swungCurve, Link.FarArc.twistedCurve, hv]
      split_ifs with h
      · have he : axisScale (cos θ, sin θ) (L.curve i t) = Link.roll θ (L.curve i t) := rfl
        rw [twist_eq_toSphereThree (Link.FarArc.ne_zero_of_onArc h), he]
        rw [he, sqLength_eq_norm_sq, sqLength_eq_norm_sq, Link.norm_roll]
      · rfl
    simp only [SphereIsotopy.trans, Link.FarArc.swingUnder, Link.FarArc.swingOver,
      Link.FarArc.swing, SphereIsotopy.reverse]
    split_ifs with hs
    · refine key _ ?_ ?_ <;>
        simp [turnAngle, smoothTransition.one_of_one_le (show 1 ≤ 2 - 2 * s by linarith)]
    · rw [show CircleReparam.id.symm.toFun (CircleReparam.id.toFun t) = t from
        CircleReparam.id.toFun_symm t]
      refine key _ ?_ ?_ <;>
        simp only [turnAngle, smoothTransition.one_of_one_le (show 1 ≤ 2 * s by linarith),
          show 1 - (2 * s - 1) = 2 - 2 * s by ring]
      · rw [show π * 1 + π * (1 - smoothTransition (2 - 2 * s)) =
          2 * π - π * smoothTransition (2 - 2 * s) by ring, Real.cos_two_pi_sub]
      · rw [show π * 1 + π * (1 - smoothTransition (2 - 2 * s)) =
          2 * π - π * smoothTransition (2 - 2 * s) by ring, Real.sin_two_pi_sub, neg_neg]
  have hU := F.avoidsPole_swing (-π) π (Real.cos_neg _) (by simp)
  have hO := F.avoidsPole_swing π π rfl rfl
  have hO' : F.swingOver.reverse.AvoidsPole := StaysIn.reverse (U := {pole}ᶜ) hO
  let q : ℝ → EuclideanSpace ℝ (Fin 4) := fun s => poleCircle F.height 1 (turnAngle s)
  have hsh : ∀ s t i, F.twistedCurve (shrinkFactor 1 (turnAngle s)) i t =
      (toSphereThree (L.curve i t)).1 :=
    fun s t i => F.twistedCurve_of_eq_one (by simp [shrinkFactor]) i t
  have hq : (SphereIsotopy.refl X.link.toSphereLink).IsPolePath q := by
    have h1 := hp 1
    simp only [smoothTransition.one] at h1
    exact ⟨h1.toIsRestingPath, fun i s t e => h1.ne_curve i s t ((hsh s t i).trans e)⟩
  have hx := avoidsPole_refl X.link.avoidsPole_toSphereLink
  have htriv : IsTrivialNear cls X (SphereIsotopy.refl _) q := by
    refine (isTrivialNear_iff_isTrivialLoop hx hq).2 fun _ hav => ?_
    have ht := avoidsPole_turn _ hq
    have hxr : (SphereIsotopy.refl X.link.toSphereLink).reverse.AvoidsPole :=
      StaysIn.reverse (U := {pole}ᶜ) hx
    have e : (((SphereIsotopy.refl X.link.toSphereLink).trans ((SphereIsotopy.refl
        X.link.toSphereLink).turn hq.toIsRestingPath)).trans (SphereIsotopy.refl
          X.link.toSphereLink).reverse).IsIsotopicIn {pole}ᶜ
            (F.swingUnder.trans F.swingOver.reverse) := by
      refine (((IsIsotopicIn.congr_left (U := {pole}ᶜ) (hx.trans ht)
        (IsIsotopicIn.of_curve_eq (g := SphereIsotopy.refl X.link.toSphereLink) ?_ hxr)).trans
          (isIsotopicIn_trans_refl (hx.trans ht))).trans (isIsotopicIn_refl_trans ht)).trans ?_
      · funext i s t
        exact congrArg (L.toSphereLink.curve i) (CircleReparam.id.toFun_symm t)
      · refine ((IsIsotopicIn.of_curve_eq (U := {pole}ᶜ) ?_ ht).trans hoff.symm).trans
          (.of_curve_eq hw.symm hoff.staysIn_left)
        funext i s t
        simp only [SphereIsotopy.turn, SphereIsotopy.refl, Link.FarArc.shrunkTurn, q,
          smoothTransition.one]
        exact congrArg (turnPoint _) (hsh s t i).symm
    rw [trackHom_eq_of_isIsotopicOff hav e.staysIn_right e]
    let Y : DrawnDiagram := ⟨F.swung π, D', V'⟩
    rw [hF.cls_trans (Y := Y) hU hO', show cls X Y (trackHom F.swingUnder hU) =
      cls X Y (trackHom F.swingOver hO) from (hS X F htwo D' V').symm, ← hF.cls_trans hO hO']
    exact (IsMovieFunctor.cls_eq_of_isIsotopicOff
      (isIsotopicIn_trans_reverse (f := F.swingOver) (U := {pole}ᶜ) hO)).trans
      (hF.cls_refl X hx)
  have hforg := IsForgotten.of_drawn hF X (Link.isLoopOff_of_isPolePath hq) htriv
  -- the circle of the pole is the line, at another speed
  let θ : ℝ → ℝ → ℝ := fun v s => (1 - v) * (turnAngle s / 2) + v * (π * smoothTransition s)
  let Y : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun v s =>
    !₂[0, F.height / 2 * sin (θ v s), ((1 - v) * (F.height / 2) + v) * cos (θ v s)]
  have hθc : Continuous fun z : ℝ × ℝ => θ z.1 z.2 :=
    (((continuous_const.sub continuous_fst).mul
      ((contDiff_turnAngle.continuous.comp continuous_snd).div_const 2))).add
        (continuous_fst.mul (continuous_const.mul
          (smoothTransition.continuous.comp continuous_snd)))
  have hYc : Continuous fun z : ℝ × ℝ => Y z.1 z.2 := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
    fin_cases j <;> simp <;> fun_prop
  have key := isForgotten_iff_of_pairs (cls := cls) (A := L) (Y := Y)
    (w := fun v s => sin (θ v s)) hYc (Real.continuous_sin.comp hθc) fun v hv => by
    have hk : 0 < (1 - v) * (F.height / 2) + v := by
      rcases hv.1.lt_or_eq with h | rfl
      · nlinarith [hv.2, hH]
      · linarith
    refine ⟨fun s => or_iff_not_imp_right.2 fun h e => ?_, fun s hs => ?_, fun s hs i t e => ?_⟩
    · rw [not_not] at h
      have hc2 := congrArg (fun V => V 2) e
      simp [Y, hk.ne'] at hc2
      simpa [h, hc2] using Real.sin_sq_add_cos_sq (θ v s)
    · rcases hs with hs | hs
      · simp [θ, turnAngle_of_nonpos hs, smoothTransition.zero_of_nonpos hs]
      · rw [show θ v s = π by
          simp only [θ, turnAngle_of_one_le hs, smoothTransition.one_of_one_le hs]; ring,
          Real.sin_pi]
    · refine Link.FarArc.shadow_ne_under_top hreg i t ?_
      rw [Link.shadow, e]
      ext <;> simp [Y]
      field_simp
  convert key.1 ?_ using 1
  · funext s
    simp [Y, θ, lineLoop, vertPoint, vertVector, mul_comm]
  convert hforg using 1
  funext s
  have h2 := Real.sin_sq_add_cos_sq (turnAngle s / 2)
  have hc2 : cos (turnAngle s) = 1 - 2 * sin (turnAngle s / 2) ^ 2 := by
    have := Real.cos_two_mul (turnAngle s / 2)
    rw [show 2 * (turnAngle s / 2) = turnAngle s by ring] at this
    linarith
  have hs2 : sin (turnAngle s) = 2 * sin (turnAngle s / 2) * cos (turnAngle s / 2) := by
    rw [← Real.sin_two_mul, show 2 * (turnAngle s / 2) = turnAngle s by ring]
  ext j
  fin_cases j <;>
    simp [q, Y, θ, poleCircle, poleFlip, homPoint, sqLength, hc2, hs2, mul_pow, div_pow] <;>
    field_simp
  all_goals grobner

end ClarkMorrisonWalker

end Canon

end
