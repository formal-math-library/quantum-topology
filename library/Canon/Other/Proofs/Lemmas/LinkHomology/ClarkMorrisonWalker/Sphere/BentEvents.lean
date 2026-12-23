import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.BentFamily
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.BentMeetings
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.SweepLevels

/-!
# The events of a moving bent arc

At rest at a right angle, with the top on the line `y = H (c - e x)` near a point of the rest and
moving there, the moving projection has a tangency if the point is a critical point of the level
and a triple point if it is a double point of the rest, provided that the bend is clear elsewhere.

## Main results

* `Link.FarArc.IsTurnPair.exists_top`;
* `Link.FarArc.IsClearAway.isTangencyAt`, `Link.FarArc.IsClearAway.isTripleAt`.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology
open Real (sin cos)

namespace Canon

namespace Link.FarArc

variable {L : Link} {F : L.FarArc} {a b : ℝ}

/-- The top is over every place of the axis in the ball. -/
theorem IsTurnPair.exists_top (hT : F.IsTurnPair a b) {x₀ : ℝ} (hx : |x₀| ≤ F.radius) :
    ∃ u, F.OnArc F.component u ∧ L.curve F.component u 0 = x₀ := by
  obtain ⟨hla, hsa⟩ := hT.radius_lt_abs_left ⟨hT.first_lt, le_rfl⟩
  obtain ⟨hlb, hsb⟩ := hT.radius_lt_abs_right ⟨le_rfl, hT.lt_last⟩
  rw [F.apply_zero_last] at hsb
  obtain ⟨hlo, hhi⟩ := abs_le.1 hx
  obtain ⟨u, hu, hux⟩ : ∃ u ∈ uIcc a b, L.curve F.component u 0 = x₀ := by
    refine intermediate_value_uIcc F.contDiff_axisCoord.continuous.continuousOn ?_
    rcases lt_or_ge (L.curve F.component F.first 0) 0 with h | h
    · have ha : L.curve F.component a 0 < 0 := by nlinarith
      have hb : 0 < L.curve F.component b 0 := by nlinarith
      rw [abs_of_neg ha] at hla
      rw [abs_of_pos hb] at hlb
      rw [uIcc_of_le (by linarith)]
      exact ⟨by linarith, by linarith⟩
    · have ha : 0 < L.curve F.component a 0 := by nlinarith
      have hb : L.curve F.component b 0 < 0 := by nlinarith
      rw [abs_of_pos ha] at hla
      rw [abs_of_neg hb] at hlb
      rw [uIcc_of_ge (by linarith)]
      exact ⟨by linarith, by linarith⟩
  rw [uIcc_of_le hT.lt.le] at hu
  exact ⟨u, ⟨rfl, 0, by simpa using ⟨hT.first_lt.trans_le hu.1, hu.2.trans_lt hT.lt_last⟩⟩, hux⟩

/-- The top is straight, wherever it is in the period. -/
theorem straight_of_onArc {u : ℝ} (hu : F.OnArc F.component u)
    (hx : |L.curve F.component u 0| ≤ F.radius) :
    L.curve F.component u 1 = F.height ∧ deriv (fun s => L.curve F.component s 0) u ≠ 0 := by
  obtain ⟨-, k, hk, he⟩ := F.exists_eq_of_onArc hu
  obtain ⟨hy, hne⟩ := F.straight _ hk (he ▸ hx)
  rw [← deriv_comp_add_const (f := fun s => L.curve F.component s 0) (a := (k : ℝ))] at hne
  exact ⟨he ▸ hy, by simpa only [F.apply_zero_eq_of_add_int] using hne⟩

variable {θ : ℝ → ℝ} {d : ℝ → ℝ → ℝ} {hθ : ContDiff ℝ ∞ θ} {hd : ContDiff ℝ ∞ (uncurry d)}
  {hf : ∀ s, F.Fits (θ s) (d s)} {τ c e : ℝ} {q : ℝ × ℝ}

theorem contDiff_bend (hd : ContDiff ℝ ∞ (uncurry d)) (τ : ℝ) : ContDiff ℝ ∞ (d τ) :=
  hd.comp (contDiff_const.prodMk contDiff_id)

theorem partialParam_bentFamily (i : Fin L.numComponents) (t : ℝ) :
    partialParam ((F.bentFamily hθ hd hf).plane i) (τ, t) =
      deriv ((F.bentLink (θ τ) (d τ) (contDiff_bend hd τ) (hf τ)).shadow i) t :=
  ((F.bentFamily hθ hd hf).hasDerivAt_plane i τ t).deriv.symm

theorem partialParam_partialParam_bentFamily (i : Fin L.numComponents) (t : ℝ) :
    partialParam (partialParam ((F.bentFamily hθ hd hf).plane i)) (τ, t) =
      deriv (deriv ((F.bentLink (θ τ) (d τ) (contDiff_bend hd τ) (hf τ)).shadow i)) t := by
  have h := hasDerivAt_param ((contDiff_partialParam
    ((F.bentFamily hθ hd hf).contDiff_plane i)).differentiable (by simp) (τ, t))
  rw [show deriv ((F.bentLink (θ τ) (d τ) (contDiff_bend hd τ) (hf τ)).shadow i) =
    fun s => partialParam ((F.bentFamily hθ hd hf).plane i) (τ, s) from
      funext fun s => (partialParam_bentFamily i s).symm]
  exact h.deriv.symm

theorem hasDerivAt_time (i : Fin L.numComponents) (t : ℝ) :
    HasDerivAt (fun s => (F.bentFamily hθ hd hf).plane i (s, t))
      (partialTime ((F.bentFamily hθ hd hf).plane i) (τ, t)) τ := by
  have h := hasDerivAt_along (hasDerivAt_const τ t)
    (((F.bentFamily hθ hd hf).contDiff_plane i).differentiable (by simp) (τ, t))
  simpa using h

/-- The rest does not move. -/
theorem partialTime_bentFamily_of_not_onArc {i : Fin L.numComponents} {t : ℝ}
    (h : ¬F.OnArc i t) : partialTime ((F.bentFamily hθ hd hf).plane i) (τ, t) = 0 :=
  (hasDerivAt_time i t).unique ((hasDerivAt_const τ (L.shadow i t)).congr_of_eventuallyEq
    (.of_forall fun s => by
      show (F.bentLink (θ s) (d s) (contDiff_bend hd s) (hf s)).shadow i t = _
      exact F.shadow_bentLink_of_not_onArc h))

/-- At rest at a right angle the arc moves upright, as the bend changes. -/
theorem partialTime_bentFamily_of_onArc (hcos : ∀ᶠ s in 𝓝 τ, cos (θ s) = 0)
    {i : Fin L.numComponents} {t : ℝ} (h : F.OnArc i t) :
    partialTime ((F.bentFamily hθ hd hf).plane i) (τ, t) =
      (0, deriv (fun s => d s (L.curve i t 0)) τ * L.curve i t 1) := by
  refine (hasDerivAt_time i t).unique (((hasDerivAt_const τ (L.curve i t 0)).prodMk
    ((((hd.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
      τ).hasDerivAt).mul_const
      (L.curve i t 1))).congr_of_eventuallyEq (hcos.mono fun s hs => ?_))
  show (F.bentLink (θ s) (d s) (contDiff_bend hd s) (hf s)).shadow i t = _
  rw [F.shadow_bentLink_of_onArc h, hs, zero_add]
  rfl

/-- The velocity and the acceleration of the top over a line. -/
theorem deriv_shadow_top (hcos : cos (θ τ) = 0) {u : ℝ} (hu : F.OnArc F.component u)
    (hux : |L.curve F.component u 0| < F.radius)
    (hline : ∀ᶠ x in 𝓝 (L.curve F.component u 0), d τ x = c - e * x) :
    deriv ((F.bentLink (θ τ) (d τ) (contDiff_bend hd τ) (hf τ)).shadow F.component) u =
        (deriv (fun s => L.curve F.component s 0) u,
          -(F.height * e * deriv (fun s => L.curve F.component s 0) u)) ∧
      deriv (deriv ((F.bentLink (θ τ) (d τ) (contDiff_bend hd τ) (hf τ)).shadow F.component)) u =
        (deriv (deriv fun s => L.curve F.component s 0) u,
          -(F.height * e * deriv (deriv fun s => L.curve F.component s 0) u)) := by
  have hx := F.contDiff_axisCoord
  set x := fun s => L.curve F.component s 0 with hxdef
  have hev : (F.bentLink (θ τ) (d τ) (contDiff_bend hd τ) (hf τ)).shadow F.component =ᶠ[𝓝 u]
      fun s => (x s, F.height * (c - e * x s)) := by
    filter_upwards [F.eventually_onArc hu, hx.continuous.continuousAt.eventually hline,
      hx.continuous.abs.continuousAt.eventually (eventually_lt_nhds hux)] with s hs hsl hsR
    rw [F.shadow_bentLink_of_onArc hs]
    have hy := (straight_of_onArc hs hsR.le).1
    rw [hcos, zero_add, hy, hsl, mul_comm]
  have h₁ : deriv (fun s => (x s, F.height * (c - e * x s))) =
      fun s => (deriv x s, -(F.height * e * deriv x s)) := funext fun s => by
    have := (hx.differentiable (by simp) s).hasDerivAt
    exact (this.prodMk ((((this.const_mul e).const_sub c).const_mul F.height).congr_deriv
      (by ring))).deriv
  refine ⟨hev.deriv_eq.trans (congrFun h₁ u), hev.deriv.deriv_eq.trans ?_⟩
  rw [h₁]
  have := ((contDiff_infty_iff_deriv.1 hx).2.differentiable (by simp) u).hasDerivAt
  exact (this.prodMk (this.const_mul (F.height * e)).neg).deriv

theorem levelCoord_eq_of_shadow {i : Fin L.numComponents} {t : ℝ} (hq : L.shadow i t = q)
    (hc : F.levelCoord e i t = c) : q.2 = F.height * (c - e * q.1) := by
  rw [levelCoord_eq, hq] at hc
  rw [← hc]
  field_simp [F.height_ne_zero]
  ring

/-- The top meets the rest at a point of the line. -/
theorem shadow_top_eq (hcos : cos (θ τ) = 0) (hqR : |q.1| < F.radius)
    (hline : ∀ᶠ x in 𝓝 q.1, d τ x = c - e * x) {i : Fin L.numComponents} {t : ℝ}
    (hq : L.shadow i t = q) (hc : F.levelCoord e i t = c) {u : ℝ}
    (hu : F.OnArc F.component u) (hux : L.curve F.component u 0 = q.1) :
    (F.bentLink (θ τ) (d τ) (contDiff_bend hd τ) (hf τ)).shadow F.component u = q := by
  have hy := (straight_of_onArc hu (hux ▸ hqR.le)).1
  rw [F.shadow_bentLink_of_onArc hu, hy, hux, hcos, zero_add, hline.self_of_nhds]
  exact Prod.ext rfl ((mul_comm _ _).trans (levelCoord_eq_of_shadow hq hc).symm)

theorem not_sameParam_of_onArc {p r : Fin L.numComponents × ℝ} (hp : F.OnArc p.1 p.2)
    (hr : ¬F.OnArc r.1 r.2) : ¬SameParam p r := by
  rintro ⟨e, k, hk⟩
  rw [← e, hk, F.onArc_add_int] at hr
  exact hr hp

namespace IsClearAway

variable (hC : F.IsClearAway (fun x => cos (θ τ) + d τ x) q) (hT : F.IsTurnPair a b)
  (hL : L.IsGeneric) (hcos : ∀ᶠ s in 𝓝 τ, cos (θ s) = 0) (hqR : |q.1| < F.radius)
  (hline : ∀ᶠ x in 𝓝 q.1, d τ x = c - e * x) (hspeed : deriv (fun s => d s q.1) τ ≠ 0)
  {u : ℝ} (hu : F.OnArc F.component u) (hux : L.curve F.component u 0 = q.1)

include hC hT hL hcos hqR hline hspeed hu hux

/-- The top passing a critical point of the level makes a tangency. -/
theorem isTangencyAt {i : Fin L.numComponents} {t : ℝ} (ht : ¬F.OnArc i t)
    (hq : L.shadow i t = q) (hc : F.levelCoord e i t = c)
    (h₁ : deriv (F.levelCoord e i) t = 0) (h₂ : deriv (deriv (F.levelCoord e i)) t ≠ 0)
    (huniq : ∀ j t', ¬F.OnArc j t' → L.shadow j t' = q → SameParam (i, t) (j, t')) :
    (F.bentFamily hθ hd hf).IsTangencyAt τ (F.component, u) (i, t) := by
  set G := F.bentFamily hθ hd hf
  set B := F.bentLink (θ τ) (d τ) (contDiff_bend hd τ) (hf τ)
  have hc₀ := hcos.self_of_nhds
  obtain ⟨hv, hv₂⟩ := deriv_shadow_top (hd := hd) (hf := hf) hc₀ hu (by rwa [hux])
    (by rwa [hux])
  have hva := (partialParam_bentFamily (hθ := hθ) (hd := hd) (hf := hf) (τ := τ)
    F.component u).trans hv
  set p := deriv (fun s => L.curve i s 0) t with hp
  have hp0 : p ≠ 0 := F.deriv_apply_zero_ne_zero hL h₁
  have hy' : deriv (fun s => L.curve i s 1) t = -(F.height * e * p) := by
    rw [(F.hasDerivAt_levelCoord i t).deriv] at h₁
    field_simp [F.height_ne_zero] at h₁
    linarith
  have hvb : partialParam (G.plane i) (τ, t) = (p, -(F.height * e * p)) := by
    rw [show partialParam (G.plane i) (τ, t) = _ from partialParam_bentFamily i t,
      F.deriv_shadow_bentLink_of_not_onArc ht, deriv_shadow, hy']
  have hsame : ∀ {p r : Fin L.numComponents × ℝ}, F.OnArc p.1 p.2 → ¬F.OnArc r.1 r.2 →
      B.shadow p.1 p.2 = B.shadow r.1 r.2 → L.shadow r.1 r.2 = q →
      SameParam (F.component, u) p ∧ SameParam (i, t) r := fun {p r} hp hr he hr' => by
    refine ⟨hT.sameParam_of_top hu hp (by rw [hux]; exact hqR.le) ?_, huniq _ _ hr hr'⟩
    rw [hux, (F.top_of_meets hp hr he).1, ← hr']
    rfl
  refine
    { immersed := fun j s => ?_
      isMeeting := ⟨?_, not_sameParam_of_onArc (p := (F.component, u)) (r := (i, t)) hu ht⟩
      cross_eq_zero := ?_
      sameParam := fun p r hm h0 => ?_
      curvature_ne := fun k hk => ?_
      speed_ne := ?_
      noTriple := fun p r₁ r₂ h₁' h₂' => ?_ }
  · exact (partialParam_bentFamily (hθ := hθ) (hd := hd) (hf := hf) (τ := τ) j s).trans_ne
      (hT.deriv_shadow_bentLink_ne_zero hL hC.zero j s)
  · show B.shadow F.component u = B.shadow i t
    rw [shadow_top_eq (hd := hd) (hf := hf) hc₀ hqR hline hq hc hu hux,
      F.shadow_bentLink_of_not_onArc ht, hq]
  · show planeCross (partialParam (G.plane F.component) (τ, u)) (partialParam (G.plane i) (τ, t)) =
      0
    rw [hva, hvb]
    simp only [planeCross]
    ring
  · have h0' : planeCross (deriv (B.shadow p.1) p.2) (deriv (B.shadow r.1) r.2) = 0 :=
      (congrArg₂ planeCross
        (partialParam_bentFamily (hθ := hθ) (hd := hd) (hf := hf) (τ := τ) p.1 p.2)
        (partialParam_bentFamily (hθ := hθ) (hd := hd) (hf := hf) (τ := τ) r.1 r.2)).symm.trans h0
    rcases hC.meets_of_planeCross_eq_zero (hd := contDiff_bend hd τ) (hf := hf τ) hT hL hm.2 hm.1
      h0' with ⟨hp, hr, hr'⟩ | ⟨hr, hp, hp'⟩
    · exact .inl (hsame hp hr hm.1 hr')
    · exact .inr (hsame hr hp hm.1.symm hp').symm
  · rw [hva, hvb, Prod.smul_mk, Prod.mk.injEq, smul_eq_mul] at hk
    have hk0 : k ≠ 0 := fun h0 =>
      (straight_of_onArc hu (hux ▸ hqR.le)).2 (by simpa [h0] using hk.1)
    have hvb₂ : partialParam (partialParam (G.plane i)) (τ, t) =
        deriv (deriv (L.shadow i)) t := by
      rw [partialParam_partialParam_bentFamily]
      refine EventuallyEq.deriv_eq (EventuallyEq.deriv ?_)
      rcases F.eventually_bentCurve_eq i t with h | h
      · exact h.mono fun s hs => by
          show (F.bentCurve _ _ i s 0, F.bentCurve _ _ i s 1) = _
          rw [hs]
          rfl
      · exact absurd h.self_of_nhds ht
    have hd' : ∀ j, HasDerivAt (deriv fun s => L.curve i s j)
        (deriv (deriv fun s => L.curve i s j) t) t := fun j =>
      ((contDiff_infty_iff_deriv.1 (contDiff_euclidean.1 (L.smooth i) j)).2.differentiable
        (by simp) t).hasDerivAt
    rw [hvb, partialParam_partialParam_bentFamily, hv₂, hvb₂,
      funext (fun s => deriv_shadow i s), ((hd' 0).prodMk (hd' 1)).deriv]
    simp only [planeCross, Prod.smul_mk, Prod.mk_sub_mk, smul_eq_mul]
    intro h
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hk0) hp0) (mul_ne_zero F.height_ne_zero h₂) ?_
    rw [(F.hasDerivAt_deriv_levelCoord i t).deriv]
    field_simp [F.height_ne_zero]
    linear_combination -h
  · rw [hvb, partialTime_bentFamily_of_onArc hcos hu, partialTime_bentFamily_of_not_onArc ht,
      sub_zero]
    have hy := (straight_of_onArc hu (hux ▸ hqR.le)).1
    rw [hux, hy]
    simp only [planeCross]
    intro h
    exact mul_ne_zero (mul_ne_zero hp0 hspeed) F.height_ne_zero (by linear_combination h)
  · by_contra hne
    obtain ⟨-, v, w, hv', hw', hvw, hvq, hwq⟩ :=
      hC.meets_of_three (hd := contDiff_bend hd τ) (hf := hf τ) hT hL h₁'.2 h₂'.2 hne h₁'.1 h₂'.1
    exact hvw ((huniq _ _ hv' hvq).symm.trans (huniq _ _ hw' hwq))

/-- The top passing a double point of the rest makes a triple point, in which it is the top or
the bottom branch as the angle says. -/
theorem isTripleAt {v w : Fin L.numComponents × ℝ} (hv : ¬F.OnArc v.1 v.2)
    (hw : ¬F.OnArc w.1 w.2) (hvq : L.shadow v.1 v.2 = q) (hwq : L.shadow w.1 w.2 = q)
    (hc : F.levelCoord e v.1 v.2 = c) (hwv : L.curve w.1 w.2 2 < L.curve v.1 v.2 2)
    (hv₁ : deriv (F.levelCoord e v.1) v.2 ≠ 0) (hw₁ : deriv (F.levelCoord e w.1) w.2 ≠ 0) :
    (sin (θ τ) = 1 → (F.bentFamily hθ hd hf).IsTripleAt τ (F.component, u) v w) ∧
      (sin (θ τ) = -1 → (F.bentFamily hθ hd hf).IsTripleAt τ v w (F.component, u)) := by
  set G := F.bentFamily hθ hd hf
  set B := F.bentLink (θ τ) (d τ) (contDiff_bend hd τ) (hf τ)
  set z : Fin L.numComponents × ℝ := (F.component, u)
  have hc₀ := hcos.self_of_nhds
  have hne : ¬SameParam v w := fun h => hwv.ne (by rw [← h.1, h.2.choose_spec, L.curve_add_int])
  have hzv : ¬SameParam z v := not_sameParam_of_onArc hu hv
  have hzw : ¬SameParam z w := not_sameParam_of_onArc hu hw
  have sz : B.shadow z.1 z.2 = q := shadow_top_eq (hd := hd) (hf := hf) hc₀ hqR hline hvq hc hu hux
  have sv : B.shadow v.1 v.2 = q := (F.shadow_bentLink_of_not_onArc hv).trans hvq
  have sw : B.shadow w.1 w.2 = q := (F.shadow_bentLink_of_not_onArc hw).trans hwq
  have mzv : G.IsMeeting τ z v := ⟨sz.trans sv.symm, hzv⟩
  have mzw : G.IsMeeting τ z w := ⟨sz.trans sw.symm, hzw⟩
  have mvw : G.IsMeeting τ v w := ⟨sv.trans sw.symm, hne⟩
  -- the three parameters over the point
  have hat : ∀ r : Fin L.numComponents × ℝ, B.shadow r.1 r.2 = q →
      SameParam z r ∨ SameParam v r ∨ SameParam w r := fun r hr => by
    by_cases hra : F.OnArc (L := L) r.1 r.2
    · refine .inl (hT.sameParam_of_top hu hra (by rw [hux]; exact hqR.le) ?_)
      rw [hux, ← hr, F.shadow_bentLink_of_onArc hra]
    · rw [F.shadow_bentLink_of_not_onArc hra] at hr
      rcases hL.sameParam_or (hvq.trans hwq.symm) (hvq.trans hr.symm) with h | h | h
      exacts [absurd h hne, .inr (.inl h), .inr (.inr h)]
  have hthree : ∀ p r₁ r₂, G.IsMeeting τ p r₁ → G.IsMeeting τ p r₂ → ¬SameParam r₁ r₂ →
      SameParam z p ∨ SameParam v p ∨ SameParam w p := fun p r₁ r₂ h₁ h₂ h₃ =>
    hat p (hC.meets_of_three (hd := contDiff_bend hd τ) (hf := hf τ) hT hL h₁.2 h₂.2 h₃ h₁.1 h₂.1).1
  have himm : ∀ j s, partialParam (G.plane j) (τ, s) ≠ 0 := fun j s =>
    (partialParam_bentFamily (hθ := hθ) (hd := hd) (hf := hf) (τ := τ) j s).trans_ne
      (hT.deriv_shadow_bentLink_ne_zero hL hC.zero j s)
  have hA : deriv (fun x => cos (θ τ) + d τ x) q.1 = -e := by
    refine EventuallyEq.deriv_eq (f := fun x => c - e * x)
      (hline.mono fun x hx => by simp [hc₀, hx]) |>.trans ?_
    simp
  have hcross : ∀ p r, G.IsMeeting τ p r → G.cross τ p r ≠ 0 := fun p r hm h0 => by
    have h0' : planeCross (deriv (B.shadow p.1) p.2) (deriv (B.shadow r.1) r.2) = 0 :=
      (congrArg₂ planeCross
        (partialParam_bentFamily (hθ := hθ) (hd := hd) (hf := hf) (τ := τ) p.1 p.2)
        (partialParam_bentFamily (hθ := hθ) (hd := hd) (hf := hf) (τ := τ) r.1 r.2)).symm.trans h0
    have main : ∀ {p r : Fin L.numComponents × ℝ}, F.OnArc p.1 p.2 → ¬F.OnArc r.1 r.2 →
        B.shadow p.1 p.2 = B.shadow r.1 r.2 → L.shadow r.1 r.2 = q →
        planeCross (deriv (B.shadow p.1) p.2) (deriv (B.shadow r.1) r.2) ≠ 0 := by
      intro p r hp hr he hr'
      rw [F.planeCross_top hp hr he, show L.curve r.1 r.2 0 = q.1 from congrArg Prod.fst hr', hA]
      obtain ⟨-, -, -, hx', -⟩ := F.top_of_meets hp hr he
      refine mul_ne_zero hx' fun h => ?_
      have hzero : deriv (F.levelCoord e r.1) r.2 = 0 := by
        rw [(F.hasDerivAt_levelCoord r.1 r.2).deriv]
        field_simp [F.height_ne_zero]
        linear_combination h
      rcases hat r ((F.shadow_bentLink_of_not_onArc hr).trans hr') with h | h | h
      · exact not_sameParam_of_onArc hu hr h
      · obtain ⟨e₁, k, hk⟩ := h
        rw [← e₁, hk, F.deriv_levelCoord_add_int] at hzero
        exact hv₁ hzero
      · obtain ⟨e₁, k, hk⟩ := h
        rw [← e₁, hk, F.deriv_levelCoord_add_int] at hzero
        exact hw₁ hzero
    rcases hC.meets_of_planeCross_eq_zero (hd := contDiff_bend hd τ) (hf := hf τ) hT hL hm.2 hm.1
      h0' with ⟨hp, hr, hr'⟩ | ⟨hr, hp, hp'⟩
    · exact main hp hr hm.1 hr' h0'
    · refine main hr hp hm.1.symm hp' ?_
      simp only [planeCross] at h0' ⊢
      linarith
  have hspeed' : ¬∃ α β γ : ℝ,
      partialTime (G.plane z.1) (τ, z.2) + α • partialParam (G.plane z.1) (τ, z.2) =
          partialTime (G.plane v.1) (τ, v.2) + β • partialParam (G.plane v.1) (τ, v.2) ∧
        partialTime (G.plane z.1) (τ, z.2) + α • partialParam (G.plane z.1) (τ, z.2) =
          partialTime (G.plane w.1) (τ, w.2) + γ • partialParam (G.plane w.1) (τ, w.2) := by
    rintro ⟨α, β, γ, e₁, e₂⟩
    rw [partialTime_bentFamily_of_not_onArc hv, zero_add] at e₁
    rw [partialTime_bentFamily_of_not_onArc hw, zero_add] at e₂
    have hvw := hcross v w mvw
    change planeCross (partialParam (G.plane v.1) (τ, v.2))
      (partialParam (G.plane w.1) (τ, w.2)) ≠ 0 at hvw
    have hβ : β = 0 := by
      have h : β • partialParam (G.plane v.1) (τ, v.2) = γ • partialParam (G.plane w.1) (τ, w.2) :=
        e₁.symm.trans e₂
      by_contra hβ
      refine hvw ?_
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h₁ h₂
      simp only [planeCross]
      refine (mul_eq_zero.1 ?_).resolve_left hβ
      linear_combination (partialParam (G.plane w.1) (τ, w.2)).2 * h₁ -
        (partialParam (G.plane w.1) (τ, w.2)).1 * h₂
    obtain ⟨hv', -⟩ := deriv_shadow_top (hd := hd) (hf := hf) hc₀ hu (by rwa [hux]) (by rwa [hux])
    have hz := (partialParam_bentFamily (hθ := hθ) (hd := hd) (hf := hf) (τ := τ) z.1 z.2).trans hv'
    have hy := (straight_of_onArc hu (hux ▸ hqR.le)).1
    rw [partialTime_bentFamily_of_onArc hcos hu, hux, hy, hz, hβ, zero_smul] at e₁
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 e₁
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_zero, Prod.snd_zero, zero_add] at h₁ h₂
    rw [mul_neg, mul_left_comm, h₁, mul_zero, neg_zero, add_zero] at h₂
    exact mul_ne_zero hspeed F.height_ne_zero h₂
  have hz2 : ∀ r : Fin L.numComponents × ℝ, ¬F.OnArc r.1 r.2 →
      G.height r.1 (τ, r.2) = L.curve r.1 r.2 2 ∧ |L.curve r.1 r.2 2| ≤ F.radius := fun r hr => by
    classical
    exact ⟨by simp [G, bentFamily, bentCurve, hr],
      (PiLp.norm_apply_le (L.curve r.1 r.2) 2).trans (F.norm_le_of_not_onArc hr)⟩
  have hhz : G.height z.1 (τ, z.2) = sin (θ τ) * F.height := by
    classical
    have hy := (straight_of_onArc hu (hux ▸ hqR.le)).1
    simp [G, z, bentFamily, bentCurve, hu, bendPoint, hy]
  have hR := F.radius_lt_height
  obtain ⟨hv2, hvR⟩ := hz2 v hv
  obtain ⟨hw2, hwR⟩ := hz2 w hw
  rw [abs_le] at hvR hwR
  constructor <;> intro hs <;> rw [hs] at hhz
  · exact
      { immersed := himm
        cross_ne := hcross
        isMeeting_top_middle := mzv
        isMeeting_top_bottom := mzw
        isMeeting_middle_bottom := mvw
        middle_lt_top := by rw [hv2, hhz]; linarith
        bottom_lt_middle := by rwa [hv2, hw2]
        sameParam := hthree
        sameParam_of_isMeeting := fun r hr =>
          (hat r (hr.1.symm.trans sz)).resolve_left hr.2
        speed_ne := hspeed' }
  · refine
      { immersed := himm
        cross_ne := hcross
        isMeeting_top_middle := mvw
        isMeeting_top_bottom := mzv.symm
        isMeeting_middle_bottom := mzw.symm
        middle_lt_top := by rwa [hv2, hw2]
        bottom_lt_middle := by rw [hw2, hhz]; linarith
        sameParam := fun p r₁ r₂ h₁ h₂ h₃ => ?_
        sameParam_of_isMeeting := fun r hr => ?_
        speed_ne := ?_ }
    · rcases hthree p r₁ r₂ h₁ h₂ h₃ with h | h | h
      exacts [.inr (.inr h), .inl h, .inr (.inl h)]
    · rcases hat r (hr.1.symm.trans sv) with h | h | h
      exacts [.inr h, absurd h hr.2, .inl h]
    · rintro ⟨α, β, γ, e₁, e₂⟩
      exact hspeed' ⟨γ, α, β, e₂.symm, e₂.symm.trans e₁⟩

end IsClearAway

end Link.FarArc

end Canon

end
