import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Reparam
import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.TurnedComponent

/-!
# A link with a component turned at one of its crossings

The link with one component turned at a crossing of that component with itself is in general
position, and its crossings are the other crossings of the link, on the same branches.
-/

noncomputable section

open scoped Topology
open Set Function Filter

namespace Canon

namespace Link.CornerData

variable {L : Link} {p : Bool → Fin L.numComponents × ℝ} (K : CornerData L p)
  (hk : (p true).1 = (p false).1)

lemma isAway_of_sameParam {q q' : Fin L.numComponents × ℝ} (h : SameParam q q')
    (hq : K.IsAway q) : K.IsAway q' := by
  obtain ⟨h₁, k, hk'⟩ := h
  intro e
  have := hq (h₁.trans e)
  rwa [hk', circleGap_add_int_right]

include hk in
/-- The two branches of the crossing are in its square. -/
lemma not_isAway_branch (b : Bool) : ¬ K.IsAway (p b) := by
  obtain ⟨h₁, h₂⟩ := K.turn_bounds hk
  have := K.radius_pos
  intro h
  cases b
  · rcases h hk.symm with ⟨a, b⟩ | ⟨a, b⟩ <;> linarith
  · have h := h rfl
    rw [circleGap_self] at h
    rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> linarith

include hk in
/-- A parameter that is not outside the square is near one of the branches. -/
lemma exists_window_of_not_isAway {q : Fin L.numComponents × ℝ} (hq : ¬ K.IsAway q) :
    ∃ (c : Bool) (y : ℝ), |y| ≤ K.radius ∧ SameParam q ((p c).1, (p c).2 + y) := by
  simp only [IsAway, Classical.not_imp] at hq
  obtain ⟨hq, hm⟩ := hq
  obtain ⟨h₁, h₂⟩ := K.turn_bounds hk
  have hr₀ := K.radius_pos
  obtain ⟨n, hn⟩ := exists_add_circleGap (p true).2 q.2
  obtain ⟨m, hm'⟩ := exists_add_circleGap (p true).2 (p false).2
  have := circleGap_pos (p true).2 q.2
  have := circleGap_le_one (p true).2 q.2
  unfold IsTurnMiddle at hm
  simp only [not_or, not_and, not_lt] at hm
  rcases le_or_gt (circleGap (p true).2 q.2) K.radius with hc₁ | hc₁
  · exact ⟨true, _, abs_le.2 ⟨by linarith, hc₁⟩, hq, n, by simpa using hn⟩
  have hc₂ := hm.1 hc₁
  rcases le_or_gt (circleGap (p true).2 q.2) (circleGap (p true).2 (p false).2 + K.radius)
    with hc₃ | hc₃
  · exact ⟨false, circleGap (p true).2 q.2 - circleGap (p true).2 (p false).2,
      abs_le.2 ⟨by linarith, by linarith⟩, hq.trans hk, n - m, by push_cast; linarith⟩
  have hc₄ := hm.2 hc₃
  exact ⟨true, circleGap (p true).2 q.2 - 1, abs_le.2 ⟨by linarith, by linarith⟩, hq, n - 1,
    by push_cast; linarith⟩

include hk in
/-- A parameter that meets another one, not at the crossing, is outside the square. -/
lemma isAway_of_meet {q r : Fin L.numComponents × ℝ} (hr : ¬ SameParam r q)
    (hmeet : L.shadow r.1 r.2 = L.shadow q.1 q.2) (hp : ∀ b, ¬ SameParam q (p b)) :
    K.IsAway q := by
  by_contra hm
  obtain ⟨c, y, hy, hsame⟩ := K.exists_window_of_not_isAway hk hm
  have hr₀ := K.radius_pos
  have hy₀ : y ≠ 0 := fun e => hp c (by simpa [e] using hsame)
  obtain ⟨hy₁, hy₂⟩ := abs_le.1 hy
  rw [← L.shadow_eq_of_sameParam hsame] at hmeet
  cases c
  · have h := K.axes (0, y) ⟨⟨by simp [hr₀.le], by simp [hr₀.le]⟩, hy₁, hy₂⟩ r
      (by rw [crossingChart_snd K.meet]; exact hmeet)
    simp [hy₀] at h
    exact hr (h.trans hsame.symm)
  · have h := K.axes (y, 0) ⟨⟨hy₁, hy₂⟩, by simp [hr₀.le], by simp [hr₀.le]⟩ r
      (by rw [crossingChart_fst]; exact hmeet)
    simp [hy₀] at h
    exact hr (h.trans hsame.symm)

lemma turnedCurve_eq_of_sameParam {r r' : Fin L.numComponents × ℝ} (h : SameParam r r') :
    K.turnedCurve r'.1 r'.2 = K.turnedCurve r.1 r.2 := by
  obtain ⟨h₁, k, hk'⟩ := h
  rw [← h₁, hk']
  simpa using (K.periodic_turnedCurve r.1).int_mul k r.2

include hk in
/-- Parameters with one shadow on the turned curves are equal or come from two such parameters of
the link outside the square. -/
lemma exists_of_shadow_eq {r r' : Fin L.numComponents × ℝ}
    (h : (K.turnedCurve r.1 r.2 0, K.turnedCurve r.1 r.2 1) =
      (K.turnedCurve r'.1 r'.2 0, K.turnedCurve r'.1 r'.2 1)) :
    SameParam r r' ∨ ∃ q q', K.IsAway q ∧ K.IsAway q' ∧ SameParam (turnParam p q) r ∧
      SameParam (turnParam p q') r' ∧ L.shadow q.1 q.2 = L.shadow q'.1 q'.2 := by
  have hsquare : ∀ u : Fin L.numComponents × ℝ,
      u.1 = (p true).1 → ¬ K.IsTurnMiddle (Int.fract u.2) → ∃ back x, |x| ≤ K.radius ∧
        K.turnedCurve u.1 u.2 = K.turnCorner back x ∧ Int.fract u.2 =
          Int.fract (if back then circleGap (p true).2 (p false).2 + x else x) := by
    intro u hu hm
    obtain ⟨back, x, hx, hev, hf⟩ := K.exists_turnCorner hk hm
    refine ⟨back, x, hx, ?_, hf⟩
    rw [← K.turnedCurve_eq_of_sameParam (L.sameParam_fract' u).symm]
    simpa [turnedCurve, hu] using hev.self_of_nhds
  have haway : ∀ u q : Fin L.numComponents × ℝ, K.IsAway q → SameParam (turnParam p q) u →
      (K.turnedCurve u.1 u.2 0, K.turnedCurve u.1 u.2 1) = L.shadow q.1 q.2 := by
    intro u q hq hu
    rw [K.turnedCurve_eq_of_sameParam hu, turnParam_fst, (K.turnedCurve_turnParam hk hq).1]
    rfl
  rcases K.turnedCurve_cases hk r with ⟨hr, hm⟩ | ⟨q, hq, hs⟩ <;>
    rcases K.turnedCurve_cases hk r' with ⟨hr', hm'⟩ | ⟨q', hq', hs'⟩
  · obtain ⟨b, x, hx, e, hf⟩ := hsquare r hr hm
    obtain ⟨b', x', hx', e', hf'⟩ := hsquare r' hr' hm'
    rw [e, e'] at h
    obtain ⟨rfl, rfl⟩ := K.turnCorner_injective hx hx' h
    obtain ⟨k, hk'⟩ := Int.fract_eq_fract.1 (hf'.trans hf.symm)
    exact Or.inl ⟨hr.trans hr'.symm, k, by linarith⟩
  · obtain ⟨b, x, hx, e, -⟩ := hsquare r hr hm
    rw [e, haway r' q' hq' hs'] at h
    exact absurd hq' (K.not_isAway_of_chart hk (K.turnCoord_mem hx)
      (h.symm.trans (K.turnCorner_shadow b x)))
  · obtain ⟨b, x, hx, e, -⟩ := hsquare r' hr' hm'
    rw [e, haway r q hq hs] at h
    exact absurd hq (K.not_isAway_of_chart hk (K.turnCoord_mem hx)
      (h.trans (K.turnCorner_shadow b x)))
  · rw [haway r q hq hs, haway r' q' hq' hs'] at h
    exact Or.inr ⟨q, q', hq, hq', hs, hs', h⟩

/-- The link with the component of the crossing turned. -/
abbrev turnedLink (hL : L.IsGeneric) : Link where
  numComponents := L.numComponents
  curve := K.turnedCurve
  smooth i := by
    by_cases h : i = (p true).1
    · rw [turnedCurve, if_pos h]
      exact K.contDiff_turnCurve hk
    · rw [turnedCurve, if_neg h]
      exact L.smooth i
  periodic := K.periodic_turnedCurve
  deriv_ne_zero i t h := K.deriv_turnedShadow_ne_zero hk hL i t (by
    have hd : DifferentiableAt ℝ (K.turnedCurve i) t := by
      by_cases hi : i = (p true).1
      · rw [turnedCurve, if_pos hi]
        exact (K.contDiff_turnCurve hk).differentiable (by simp) t
      · rw [turnedCurve, if_neg hi]
        exact (L.smooth i).differentiable (by simp) t
    have h0 := fun j : Fin 3 =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
    have := ((h0 0).prodMk (h0 1)).deriv
    simpa [h, Function.comp_def, ← Prod.zero_eq_mk] using this)
  eq_imp i j s t h := by
    rcases K.exists_of_shadow_eq hk (r := (i, s)) (r' := (j, t)) (by rw [h]) with
      e | ⟨q, q', hq, hq', hs, hs', -⟩
    · exact e
    · have e := K.turnedCurve_eq_of_sameParam hs
      have e' := K.turnedCurve_eq_of_sameParam hs'
      rw [turnParam_fst, (K.turnedCurve_turnParam hk hq).1] at e
      rw [turnParam_fst, (K.turnedCurve_turnParam hk hq').1] at e'
      exact hs.symm.trans ((sameParam_turnParam
        (L.eq_imp _ _ _ _ (e.symm.trans (h.trans e')))).trans hs')

/-- The sign by which the direction at a parameter is changed. -/
def turnFactor (p : Bool → Fin L.numComponents × ℝ) (q : Fin L.numComponents × ℝ) : Bool :=
  decide (q.1 = (p true).1 ∧ circleGap (p true).2 (p false).2 ≤ circleGap (p true).2 q.2)

lemma turnedLink_curve (hL : L.IsGeneric) {q : Fin L.numComponents × ℝ} (hq : K.IsAway q) :
    (K.turnedLink hk hL).curve (turnParam p q).1 (turnParam p q).2 = L.curve q.1 q.2 := by
  show K.turnedCurve (turnParam p q).1 (turnParam p q).2 = _
  rw [turnParam_fst, (K.turnedCurve_turnParam hk hq).1]

lemma turnedLink_deriv (hL : L.IsGeneric) {q : Fin L.numComponents × ℝ} (hq : K.IsAway q) :
    deriv ((K.turnedLink hk hL).shadow (turnParam p q).1) (turnParam p q).2 =
      (if turnFactor p q then (-1 : ℝ) else 1) • deriv (L.shadow q.1) q.2 := by
  show deriv (fun z => (K.turnedCurve (turnParam p q).1 z 0,
    K.turnedCurve (turnParam p q).1 z 1)) (turnParam p q).2 = _
  rw [turnParam_fst, (K.turnedCurve_turnParam hk hq).2]
  simp [turnFactor]

variable {C : Type*} {P : C × Bool → Fin L.numComponents × ℝ} {c : C}

include hk in
/-- The visits of the other crossings are outside the square. -/
lemma isAway_crossing (hP : L.IsCrossingList P) (hpc : ∀ b, SameParam (P (c, b)) (p b))
    {x : C × Bool} (hx : x.1 ≠ c) : K.IsAway (P x) := by
  refine K.isAway_of_meet hk (r := P (x.1, !x.2)) (fun h => ?_) ?_ fun b h => hx ?_
  · exact Bool.not_ne_self x.2 (congrArg Prod.snd (hP.eq_of_sameParam _ _ h))
  · obtain ⟨d, o⟩ := x
    cases o
    exacts [hP.shadow_eq d, (hP.shadow_eq d).symm]
  · exact congrArg Prod.fst (hP.eq_of_sameParam x (c, b) (h.trans (hpc b).symm))

include hk in
/-- The crossings of the turned link. -/
theorem isCrossingList_turned (hL : L.IsGeneric) (hP : L.IsCrossingList P)
    (hpc : ∀ b, SameParam (P (c, b)) (p b)) :
    (K.turnedLink hk hL).IsCrossingList
      fun x : {d // d ≠ c} × Bool => turnParam p (P (x.1.1, x.2)) := by
  have hcur : ∀ x : {d // d ≠ c} × Bool, (K.turnedLink hk hL).curve
      (turnParam p (P (x.1.1, x.2))).1 (turnParam p (P (x.1.1, x.2))).2 =
        L.curve (P (x.1.1, x.2)).1 (P (x.1.1, x.2)).2 := fun x =>
    K.turnedLink_curve hk hL (K.isAway_crossing hk hP hpc x.1.2)
  refine ⟨fun d => ?_, fun d => ?_, fun x y h => ?_, fun r r' h hz => ?_⟩
  · have := hP.shadow_eq d.1
    exact (congrArg (fun u : EuclideanSpace ℝ (Fin 3) => (u 0, u 1)) (hcur (d, true))).trans
      (this.trans (congrArg (fun u : EuclideanSpace ℝ (Fin 3) => (u 0, u 1))
        (hcur (d, false))).symm)
  · erw [hcur (d, true), hcur (d, false)]
    exact hP.height_lt d.1
  · have e := (K.turnedLink hk hL).curve_eq_of_sameParam h
    have := hP.eq_of_sameParam _ _
      (L.eq_imp _ _ _ _ ((hcur x).symm.trans (e.symm.trans (hcur y))))
    exact Prod.ext (Subtype.ext (congrArg Prod.fst this)) (congrArg Prod.snd this :)
  · rcases K.exists_of_shadow_eq hk h with e | ⟨q, q', hq, hq', hs, hs', hqq⟩
    · exact absurd hz (by rw [(K.turnedLink hk hL).curve_eq_of_sameParam e]; exact lt_irrefl _)
    · rw [(K.turnedLink hk hL).curve_eq_of_sameParam hs,
        (K.turnedLink hk hL).curve_eq_of_sameParam hs', K.turnedLink_curve hk hL hq,
        K.turnedLink_curve hk hL hq'] at hz
      obtain ⟨d, hd, hd'⟩ := hP.exists_of_meet q q' hqq hz
      have hdc : d ≠ c := by
        rintro rfl
        exact K.not_isAway_branch hk true
          (K.isAway_of_sameParam (hd.symm.trans (hpc true)) hq)
      exact ⟨⟨d, hdc⟩, (sameParam_turnParam hd).trans hs, (sameParam_turnParam hd').trans hs'⟩

include hk in
theorem isGeneric_turnedLink (hL : L.IsGeneric) (hP : L.IsCrossingList P)
    (hpc : ∀ b, SameParam (P (c, b)) (p b)) : (K.turnedLink hk hL).IsGeneric := by
  refine (K.isCrossingList_turned hk hL hP hpc).isGeneric
    (fun i t => K.deriv_turnedShadow_ne_zero hk hL i t) fun d => ?_
  erw [K.turnedLink_deriv hk hL (K.isAway_crossing hk hP hpc (x := (d.1, true)) d.2),
    K.turnedLink_deriv hk hL (K.isAway_crossing hk hP hpc (x := (d.1, false)) d.2),
    Link.planeCross_smul]
  exact mul_ne_zero (mul_ne_zero (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
    (hP.planeCross_ne_zero hL d.1)

end Link.CornerData

end Canon
