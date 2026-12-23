import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.Birth
import Mathlib.Analysis.ODE.Gronwall

/-!
# The bowl of a cancelling pair

The orbits of `Canon.DottedBirth.field` from the zero of index two form a bowl in `z = 0`, swept
out by turning one profile about the axis `v = 0`: the profile runs along `y = -1` out to `|v| = R`
and from there rises, both coordinates monotone, to a vertical line short of `√(R² + 1)`.

## Main definitions

* `Canon.DottedBirth.bowl R`: the orbits from the zero of index two;
* `Canon.DottedBirth.profileHeight R`, `Canon.DottedBirth.profileRadius R`: the profile.

## Main results

* `Canon.DottedBirth.mem_bowl_iff_profile`: the bowl is the turned profile.
-/

noncomputable section

open Set Filter Real
open scoped ContDiff Topology

namespace Canon.DottedBirth

variable (R : ℝ)

/-- The orbits from the zero of index two. -/
def bowl : Set Space := {p | Tendsto (fun t => flow R t p) atBot (𝓝 (-1, 0, 0))}

theorem flow_mem_bowl_iff (p : Space) (t : ℝ) : flow R t p ∈ bowl R ↔ p ∈ bowl R := by
  have key : ∀ q s, q ∈ bowl R → flow R s q ∈ bowl R := fun q s hq => by
    refine (hq.comp (tendsto_atBot_add_const_right atBot s tendsto_id)).congr fun u => ?_
    simp [flow_add]
  refine ⟨fun h => ?_, key p t⟩
  simpa [← flow_add, flow_zero] using key _ (-t) h

/-- Along `y = -1` the orbits grow exponentially. -/
theorem flow_plateau {v : ℂ} (hv : ‖v‖ ≤ R) {t : ℝ} (ht : t ≤ 0) :
    flow R t (-1, 0, v) = (-1, 0, exp t • v) := by
  obtain ⟨K, hK⟩ := (((contDiff_field R).sub (contDiff_const (c := ((1, 0, 0) : Space)))).of_le
    (by simp : (1 : ℕ∞ω) ≤ ∞)).lipschitzWith_of_hasCompactSupport
      (hasCompactSupport_sub_vertical R) one_ne_zero
  have hV : LipschitzWith K (field R) := LipschitzWith.of_dist_le_mul fun a b => by
    simpa [dist_sub_right] using hK.dist_le_mul a b
  have hg : ∀ u, HasDerivAt (fun u => ((-1, 0, exp u • v) : Space)) (0, 0, exp u • v) u := fun u =>
    (hasDerivAt_const u (-1 : ℝ)).prodMk ((hasDerivAt_const u (0 : ℝ)).prodMk
      ((hasDerivAt_exp u).smul_const v))
  refine ODE_solution_unique_of_mem_Icc_left (v := fun _ => field R) (s := fun _ => univ)
    (fun u _ => hV.lipschitzOnWith)
        (fun u _ => (hasDerivAt_flow R _ u).continuousAt.continuousWithinAt)
    (fun u _ => (hasDerivAt_flow R _ u).hasDerivWithinAt) (fun _ _ => mem_univ _)
    (fun u _ => (hg u).continuousAt.continuousWithinAt) (fun u hu => ?_) (fun _ _ => mem_univ _)
    (by simp [flow_zero]) (left_mem_Icc.2 ht)
  refine ((hg u).congr_deriv ?_).hasDerivWithinAt
  have hn : ‖exp u • v‖ ≤ R := by
    rw [norm_smul, Real.norm_of_nonneg (exp_pos u).le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.2 hu.2)).trans hv
  rw [field_eq_of_cut_eq_one (cut_eq_one (by norm_num) (by norm_num) hn)]
  norm_num

theorem plateau_mem_bowl {v : ℂ} (hv : ‖v‖ ≤ R) : ((-1, 0, v) : Space) ∈ bowl R := by
  refine Tendsto.congr' ((eventually_le_atBot 0).mono fun t ht => (flow_plateau R hv ht).symm) ?_
  refine tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds ?_)
  simpa using tendsto_exp_atBot.smul_const v

/-- The bowl is swept out by the plateau. -/
theorem mem_bowl_iff (hR : 0 < R) (p : Space) :
    p ∈ bowl R ↔ ∃ t v, ‖v‖ ≤ R ∧ flow R t (-1, 0, v) = p := by
  refine ⟨fun h => ?_, ?_⟩
  · have hy : Tendsto (fun t => (flow R t p).1) atBot (𝓝 (-1)) :=
      (continuous_fst.tendsto _).comp h
    rcases tendsto_atBot_trichotomy R hR p with h' | h' | ⟨-, hz, h'⟩
    · exact absurd hy (not_tendsto_nhds_of_tendsto_atBot h' _)
    · exact absurd (tendsto_nhds_unique h h') (by simp [Prod.ext_iff]; norm_num)
    · obtain ⟨t, ht⟩ := h'.exists
      refine ⟨-t, (flow R t p).2.2, ht.2, ?_⟩
      have e : ((-1, 0, (flow R t p).2.2) : Space) = flow R t p :=
        Prod.ext ht.1.symm (Prod.ext (flow_normal_eq_zero R hz t).symm rfl)
      rw [e, ← flow_add, neg_add_cancel, flow_zero]
  · rintro ⟨t, v, hv, rfl⟩
    exact (flow_mem_bowl_iff R _ t).2 (plateau_mem_bowl R hv)

/-- The height along the profile. -/
def profileHeight (t : ℝ) : ℝ := (flow R t (-1, 0, (R : ℂ))).1

/-- The radius along the profile. -/
def profileRadius (t : ℝ) : ℝ := ‖(flow R t (-1, 0, (R : ℂ))).2.2‖

theorem profile_of_nonpos (hR : 0 ≤ R) {t : ℝ} (ht : t ≤ 0) :
    profileHeight R t = -1 ∧ profileRadius R t = exp t * R := by
  have h := flow_plateau R (v := (R : ℂ)) (by simp [abs_of_nonneg hR]) ht
  simp [profileHeight, profileRadius, h, abs_of_nonneg hR]

/-- A point of the profile, turned by a unit. -/
theorem flow_turned {c : ℂ} (hc : ‖c‖ = 1) (t : ℝ) : flow R t (-1, 0, c * R) =
    (profileHeight R t, 0, c * (flow R t (-1, 0, (R : ℂ))).2.2) := by
  have h := flow_symmetry R (s := 1) (c := c) (by norm_num) hc t (-1, 0, (R : ℂ))
  simp only [symmetry_apply, mul_zero] at h
  rw [h, flow_normal_eq_zero R (p := (-1, 0, (R : ℂ))) rfl t, mul_zero]
  rfl

/-- The bowl is the turned profile. -/
theorem mem_bowl_iff_profile (hR : 0 < R) (p : Space) : p ∈ bowl R ↔ p = (-1, 0, 0) ∨
    p.2.1 = 0 ∧ ∃ t, p.1 = profileHeight R t ∧ ‖p.2.2‖ = profileRadius R t := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨t, v, hv, rfl⟩ := (mem_bowl_iff R hR p).1 h
    rcases eq_or_ne v 0 with rfl | hv0
    · refine .inl ?_
      have : field R (-1, 0, 0) = 0 := (field_eq_zero_iff hR.le).2 (.inr rfl)
      exact (eq_flow_of_hasDerivAt R (γ := fun _ => ((-1, 0, 0) : Space))
        (fun u => by rw [this]; exact hasDerivAt_const u _) t).symm
    refine .inr ⟨flow_normal_eq_zero R (p := (-1, 0, v)) rfl t, t + log (‖v‖ / R), ?_⟩
    set c : ℂ := v * ((‖v‖ : ℂ))⁻¹ with hc'
    have hn : (‖v‖ : ℂ) ≠ 0 := by simpa using hv0
    have hc : ‖c‖ = 1 := by simp [hc', hv0]
    have hs : log (‖v‖ / R) ≤ 0 := log_nonpos (by positivity) ((div_le_one hR).2 hv)
    have e : ((-1, 0, v) : Space) = flow R (log (‖v‖ / R)) (-1, 0, c * R) := by
      rw [flow_plateau R (by simp [hc, abs_of_pos hR]) hs, exp_log (by positivity)]
      simp [hc', Complex.real_smul]
      field_simp
      rw [div_self (by simpa using hR.ne')]
    rw [e, ← flow_add, flow_turned R hc]
    exact ⟨rfl, by simp [hc, profileRadius]⟩
  · rintro (rfl | ⟨hz, t, hy, hv⟩)
    · exact plateau_mem_bowl R (by simpa using hR.le)
    · set w := (flow R t (-1, 0, (R : ℂ))).2.2 with hw
      have hw0 : w ≠ 0 := mt (flow_plane_eq_zero_iff R _ t).1 (by simpa using hR.ne')
      have hc : ‖p.2.2 / w‖ = 1 := by
        rw [norm_div, hv, profileRadius, ← hw, div_self (norm_ne_zero_iff.2 hw0)]
      refine (mem_bowl_iff R hR p).2 ⟨t, p.2.2 / w * R,
        by rw [norm_mul, hc]; simp [abs_of_pos hR], ?_⟩
      rw [flow_turned R hc, ← hw, div_mul_cancel₀ _ hw0]
      exact Prod.ext hy.symm (Prod.ext hz.symm rfl)

theorem contDiff_profileHeight : ContDiff ℝ ∞ (profileHeight R) :=
  contDiff_fst.comp ((contDiff_flow R).comp (contDiff_id.prodMk contDiff_const))

theorem profileRadius_pos (hR : 0 < R) (t : ℝ) : 0 < profileRadius R t :=
  norm_pos_iff.2 (mt (flow_plane_eq_zero_iff R _ t).1 (by simpa using hR.ne'))

theorem contDiff_profileRadius (hR : 0 < R) : ContDiff ℝ ∞ (profileRadius R) := by
  refine (contDiff_snd.snd.comp ((contDiff_flow R).comp
    (contDiff_id.prodMk contDiff_const))).norm ℝ fun t => ?_
  exact norm_pos_iff.1 (profileRadius_pos R hR t)

/-- The cut along the profile. -/
def profileCut (t : ℝ) : ℝ := cut R (flow R t (-1, 0, (R : ℂ)))

theorem hasDerivAt_profileHeight (t : ℝ) : HasDerivAt (profileHeight R)
    (1 + profileCut R t * ((profileHeight R t ^ 2 - 3) / 2)) t :=
  hasDerivAt_height R _ t

theorem hasDerivAt_profileRadius (hR : 0 < R) (t : ℝ) :
    HasDerivAt (profileRadius R) (profileCut R t * profileRadius R t) t := by
  have h := profileRadius_pos R hR t
  have h2 : HasDerivAt (fun u => profileRadius R u ^ 2)
      (2 * profileCut R t * profileRadius R t ^ 2) t := hasDerivAt_planeSq R _ t
  refine HasDerivAt.congr_of_eventuallyEq ((h2.sqrt (pow_ne_zero 2 h.ne')).congr_deriv ?_)
    (Eventually.of_forall fun u => (sqrt_sq (norm_nonneg _)).symm)
  rw [sqrt_sq h.le]
  field_simp

theorem monotone_profileRadius (hR : 0 < R) : Monotone (profileRadius R) :=
  monotone_of_deriv_nonneg (fun t => (hasDerivAt_profileRadius R hR t).differentiableAt) fun t => by
    rw [(hasDerivAt_profileRadius R hR t).deriv]
    exact mul_nonneg (cut_nonneg _) (profileRadius_pos R hR t).le

theorem profileRadius_sq_le (hR : 0 < R) (t : ℝ) : profileRadius R t ^ 2 ≤ R ^ 2 + 1 := by
  by_contra! h
  have h0 := profileRadius_pos R hR t
  have hd : ∀ u, HasDerivAt (fun u => profileRadius R u ^ 2)
      (2 * profileCut R u * profileRadius R u ^ 2) u := hasDerivAt_planeSq R _
  have hp : ∀ u ≤ 0, profileRadius R u ≤ R := fun u hu => by
    rw [(profile_of_nonpos R hR.le hu).2]
    exact mul_le_of_le_one_left hR.le (exp_le_one_iff.2 hu)
  have ht : 0 ≤ t := by
    by_contra! ht
    nlinarith [hp t ht.le]
  obtain ⟨m, hm, hm'⟩ : ∃ m ∈ Icc 0 t, profileRadius R m ^ 2 = R ^ 2 + 1 :=
    intermediate_value_Icc ht (fun u _ => (hd u).continuousAt.continuousWithinAt)
      ⟨by nlinarith [hp 0 le_rfl, profileRadius_pos R hR 0], h.le⟩
  have := constant_of_has_deriv_right_zero (f := fun u => profileRadius R u ^ 2)
    (fun u _ => (hd u).continuousAt.continuousWithinAt)
    (fun u hu => ((hd u).congr_deriv (by
      have hge : R ^ 2 + 1 ≤ profileRadius R u ^ 2 := hm'.symm.le.trans
        (pow_le_pow_left₀ (profileRadius_pos R hR m).le (monotone_profileRadius R hR hu.1) 2)
      rw [show profileCut R u = 0 from cut_eq_zero (.inr (.inr hge))]
      ring)).hasDerivWithinAt) t (right_mem_Icc.2 hm.2)
  linarith

theorem tendsto_profileHeight (hR : 0 < R) : Tendsto (profileHeight R) atTop atTop :=
  (tendsto_atTop_trichotomy R hR _).resolve_right fun h => by simpa [hR.ne'] using h.1

/-- The profile never descends. -/
theorem monotone_profileHeight (hR : 0 < R) : Monotone (profileHeight R) := by
  refine monotone_of_deriv_nonneg (fun t => (hasDerivAt_profileHeight R t).differentiableAt)
    fun t => ?_
  rw [(hasDerivAt_profileHeight R t).deriv]
  set D : ℝ → ℝ := fun t => 1 + profileCut R t * ((profileHeight R t ^ 2 - 3) / 2) with hD
  change 0 ≤ D t
  by_contra! hlt
  have hcont : Continuous D :=
    continuous_const.add (((contDiff_cut R).continuous.comp ((contDiff_flow R).comp
      (contDiff_id.prodMk contDiff_const)).continuous).mul
      ((((contDiff_profileHeight R).continuous.pow 2).sub continuous_const).div_const _))
  have hbd : ∀ u, D u < 0 → profileHeight R u ^ 2 < 3 := fun u hu => by
    by_contra! h
    have := mul_nonneg (cut_nonneg (R := R) (flow R u (-1, 0, (R : ℂ))))
      (show 0 ≤ (profileHeight R u ^ 2 - 3) / 2 by linarith)
    simp only [hD, profileCut] at hu
    linarith
  -- the last time the profile did not descend
  have h0 : D 0 = 0 := by
    simp only [hD, (profile_of_nonpos R hR.le le_rfl).1, profileCut, flow_zero]
    rw [cut_eq_one (by norm_num) (by norm_num) (by simp [abs_of_pos hR])]
    norm_num
  have ht : 0 < t := by
    by_contra! ht
    have hy := (profile_of_nonpos R hR.le ht).1
    have hc : profileCut R t = 1 := by
      rw [profileCut, flow_plateau R (by simp [abs_of_pos hR]) ht]
      refine cut_eq_one (by norm_num) (by norm_num) ?_
      rw [norm_smul, norm_of_nonneg (exp_pos t).le, Complex.norm_real, norm_of_nonneg hR.le]
      exact mul_le_of_le_one_left hR.le (exp_le_one_iff.2 ht)
    simp only [hD, hy, hc] at hlt
    norm_num at hlt
  set s := sSup {u | u ≤ t ∧ 0 ≤ D u} with hs'
  have hne : {u | u ≤ t ∧ 0 ≤ D u}.Nonempty := ⟨0, ht.le, h0.ge⟩
  have hbdd : BddAbove {u | u ≤ t ∧ 0 ≤ D u} := ⟨t, fun u hu => hu.1⟩
  have hs : s ≤ t ∧ 0 ≤ D s :=
    ((isClosed_le continuous_id continuous_const).inter
      (isClosed_le continuous_const hcont)).csSup_mem hne hbdd
  have hst : s < t := hs.1.lt_of_ne fun h => by rw [h] at hs; exact hlt.not_ge hs.2
  have hneg : ∀ u ∈ Ioc s t, D u < 0 := fun u hu => by
    by_contra! h
    exact hu.1.not_ge (le_csSup hbdd ⟨hu.2, h⟩)
  have hbd' : ∀ u ∈ Icc s t, profileHeight R u ^ 2 ≤ 3 := fun u hu => by
    refine le_on_closure (f := fun u => profileHeight R u ^ 2) (g := fun _ => 3)
      (fun v hv => (hbd v (hneg v hv)).le)
          ((contDiff_profileHeight R).continuous.pow 2).continuousOn
      continuousOn_const ?_
    rwa [closure_Ioc hst.ne]
  have hs0 : 0 ≤ s := le_csSup hbdd ⟨ht.le, h0.ge⟩
  have hanti : StrictAntiOn (profileHeight R) (Icc s t) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc s t)
      (contDiff_profileHeight R).continuous.continuousOn fun u hu => ?_
    rw [interior_Icc] at hu
    rw [(hasDerivAt_profileHeight R u).deriv]
    exact hneg u (Ioo_subset_Ioc_self hu)
  -- the height stays above its value there, by comparison with the equation at that cut
  have hc : ∀ u ∈ Icc s t, profileCut R u ≤ profileCut R s := fun u hu => by
    have hz : ∀ w, (flow R w (-1, 0, (R : ℂ))).2.1 = 0 := flow_normal_eq_zero R rfl
    have e : ∀ w ∈ Icc s t, profileCut R w =
        smoothTransition (R ^ 2 + 1 - profileRadius R w ^ 2) := fun w hw => by
      rw [profileCut, cut, hz, smoothTransition.one_of_one_le (x := 5 - _)
        (by have := hbd' w hw; rw [profileHeight] at this; linarith)]
      norm_num [Complex.normSq_eq_norm_sq, profileRadius,
        smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 5 by norm_num)]
    rw [e u hu, e s (left_mem_Icc.2 hst.le)]
    exact smoothTransition.monotone (sub_le_sub_left
      (pow_le_pow_left₀ (profileRadius_pos R hR s).le (monotone_profileRadius R hR hu.1) 2) _)
  set E : ℝ → ℝ := fun u => (profileHeight R u - profileHeight R s) * exp (-2 * u)
  have hE : MonotoneOn E (Icc s t) := by
    have hd : ∀ u, HasDerivAt E ((D u - 2 * (profileHeight R u - profileHeight R s)) *
        exp (-2 * u)) u := fun u =>
      (((hasDerivAt_profileHeight R u).sub_const _).mul
        (((hasDerivAt_id u).const_mul (-2)).exp)).congr_deriv (by simp [hD]; ring)
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s t)
      (fun u _ => (hd u).continuousAt.continuousWithinAt) (fun u _ => (hd u).hasDerivWithinAt)
      fun u hu => mul_nonneg ?_ (exp_pos _).le
    have hu := interior_subset hu
    set Y := profileHeight R u with hY
    set Z := profileHeight R s with hZ
    have hYZ : Y ≤ Z := hanti.antitoneOn (left_mem_Icc.2 hst.le) hu hu.1
    have h1 : (0 : ℝ) ≤ (3 - Y ^ 2) / 2 := by linarith [hbd' u hu]
    have h2 := mul_le_mul_of_nonneg_right (hc u hu) h1
    have h3 : profileCut R s * (Y + Z) ≤ 4 := by
      nlinarith [cut_nonneg (R := R) (flow R s (-1, 0, (R : ℂ))),
        cut_le_one (R := R) (flow R s (-1, 0, (R : ℂ))), hbd' u hu,
        hbd' s (left_mem_Icc.2 hst.le), sq_nonneg (Y - 2), sq_nonneg (Z - 2),
        show profileCut R s = cut R (flow R s (-1, 0, (R : ℂ))) from rfl]
    have hs2 := hs.2
    simp only [hD, ← hY, ← hZ] at hs2 ⊢
    nlinarith
  have hEt := hE (left_mem_Icc.2 hst.le) (right_mem_Icc.2 hst.le) hst.le
  simp only [E, sub_self, zero_mul] at hEt
  exact (hanti (left_mem_Icc.2 hst.le) (right_mem_Icc.2 hst.le) hst).not_ge
    (sub_nonneg.1 (nonneg_of_mul_nonneg_left hEt (exp_pos _)))

/-- Height and radius together increase strictly along the profile. -/
theorem deriv_profileHeight_add_profileRadius_pos (hR : 0 < R) (t : ℝ) :
    0 < 1 + profileCut R t * ((profileHeight R t ^ 2 - 3) / 2) +
      profileCut R t * profileRadius R t := by
  have h1 : 0 ≤ 1 + profileCut R t * ((profileHeight R t ^ 2 - 3) / 2) :=
    (hasDerivAt_profileHeight R t).deriv ▸ (monotone_profileHeight R hR).deriv_nonneg
  rcases (cut_nonneg (R := R) (flow R t (-1, 0, (R : ℂ)))).eq_or_lt with h | h
  · simp [show profileCut R t = 0 from h.symm]
  · linarith [mul_pos (show 0 < profileCut R t from h) (profileRadius_pos R hR t)]

/-- Where the profile is high it is vertical. -/
theorem profileRadius_eq (hR : 0 < R) {s t : ℝ} (hs : 0 ≤ profileHeight R s)
    (hs5 : 5 ≤ profileHeight R s ^ 2) (hst : s ≤ t) : profileRadius R t = profileRadius R s :=
  constant_of_has_deriv_right_zero (contDiff_profileRadius R hR).continuous.continuousOn
    (fun u hu => ((hasDerivAt_profileRadius R hR u).congr_deriv (by
      rw [show profileCut R u = 0 from cut_eq_zero (.inl (hs5.trans
        (pow_le_pow_left₀ hs (monotone_profileHeight R hR hu.1) 2))), zero_mul])).hasDerivWithinAt)
    t (right_mem_Icc.2 hst)

/-- The radius of the cylinder in which the bowl ends. -/
def rimRadius : ℝ := ⨆ t, profileRadius R t

theorem profileRadius_le_rimRadius (hR : 0 < R) (t : ℝ) : profileRadius R t ≤ rimRadius R := by
  refine le_ciSup (f := profileRadius R) ⟨R + 1, ?_⟩ t
  rintro _ ⟨u, rfl⟩
  nlinarith [profileRadius_sq_le R hR u, profileRadius_pos R hR u]

theorem le_rimRadius (hR : 0 < R) : R ≤ rimRadius R := by
  simpa [(profile_of_nonpos R hR.le le_rfl).2] using profileRadius_le_rimRadius R hR 0

theorem rimRadius_sq_le (hR : 0 < R) : rimRadius R ^ 2 ≤ R ^ 2 + 1 := by
  have h : rimRadius R ≤ √(R ^ 2 + 1) := ciSup_le fun t =>
    (le_sqrt (profileRadius_pos R hR t).le (by positivity)).2 (profileRadius_sq_le R hR t)
  exact (le_sqrt (hR.le.trans (le_rimRadius R hR)) (by positivity)).1 h

theorem profileRadius_eq_rimRadius (hR : 0 < R) {s : ℝ} (hs : 0 ≤ profileHeight R s)
    (hs5 : 5 ≤ profileHeight R s ^ 2) : profileRadius R s = rimRadius R :=
  le_antisymm (profileRadius_le_rimRadius R hR s) (ciSup_le fun t =>
    (monotone_profileRadius R hR (le_max_left t s)).trans
      (profileRadius_eq R hR hs hs5 (le_max_right t s)).le)

end Canon.DottedBirth

end
