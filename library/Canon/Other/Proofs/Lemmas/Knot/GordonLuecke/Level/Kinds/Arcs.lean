import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.Crossing.Strands
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.DualBlowup
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.Kinds.Sheet
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.PlaneChart

/-!
# Kinds from trivial arcs

At a regular pair of a window a trivial arc on the level of the dual knot, pushed out along the
rims of the blown-up level, is a side disc there with its upper half in the level of the knot. It
holds a side disc on one side of that level, which gives a low or high disc in the trace and,
pushed in again, a trivial arc with ends over the ends of that disc.

## Main results

* `Canon.GordonLuecke.LevelWindow.HasKnotArc.exists_disc_with_ends`
* `Canon.GordonLuecke.LevelWindow.hasLowDisc_or_hasHighDisc`
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff Real

attribute [local instance] finrank_real_complex_fact'

namespace Canon.GordonLuecke.SurgeryPair.DualBlowup

open ThinPosition

variable {S : SurgeryPair} {L : SphereLevel S.dualTube}

/-- Along a rim the map goes to the meridian disc of the dual knot. -/
theorem map_toSphere_rim (B : S.DualBlowup L) {u : Circle} (hu : u ∈ L.points) (z : Circle)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    S.map (B.toSphere (B.rim u (z, r))) =
      S.dualTube (u, ((r / √(1 + r ^ 2) : ℝ) : ℂ) * z) := by
  have hpos : 0 < r / √(1 + r ^ 2) := div_pos hr.1 (Real.sqrt_pos.2 (by positivity))
  rw [B.toSphere_rim hu z ⟨hr.1.le, hr.2⟩,
    S.map_tube _ _ (mul_ne_zero (mod_cast hpos.ne') (Circle.coe_ne_zero z)),
    Complex.arg_real_mul _ hpos, Circle.exp_arg, mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero,
    mul_one]

private theorem rimRadius_sq (r : ℝ) : (r / √(1 + r ^ 2)) ^ 2 = 1 - 1 / (1 + r ^ 2) := by
  rw [div_pow, Real.sq_sqrt (by positivity)]
  field_simp
  ring

private theorem rimRadius_lt {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s) :
    r / √(1 + r ^ 2) < s / √(1 + s ^ 2) := by
  refine (sq_lt_sq₀ (by positivity) (div_nonneg (hr.trans hrs.le) (Real.sqrt_nonneg _))).1 ?_
  rw [rimRadius_sq, rimRadius_sq]
  have : (1 : ℝ) / (1 + s ^ 2) < 1 / (1 + r ^ 2) :=
    one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  linarith

private theorem rimRadius_le_one {r : ℝ} (hr : 0 ≤ r) :
    ‖((r / √(1 + r ^ 2) : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- Two points of the closed rims are equal only with equal coordinates. -/
theorem rim_eq_rim (B : S.DualBlowup L) {u v : Circle} (hu : u ∈ L.points) (hv : v ∈ L.points)
    {z y : Circle} {r s : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) (hs : s ∈ Ico (0 : ℝ) 1)
    (h : B.rim u (z, r) = B.rim v (y, s)) : u = v ∧ z = y ∧ r = s := by
  suffices huv : u = v by
    subst huv
    have e := congrArg Subtype.val ((B.rim_isOpenEmbedding u hu).injective
      (a₁ := ⟨(z, r), mem_univ _, by linarith [hr.1], hr.2⟩)
      (a₂ := ⟨(y, s), mem_univ _, by linarith [hs.1], hs.2⟩) h)
    exact ⟨rfl, congrArg Prod.fst e, congrArg Prod.snd e⟩
  have hi : 0 < r ↔ 0 < s := by
    rw [← B.rim_mem_interior_iff u hu z r ⟨by linarith [hr.1], hr.2⟩,
      ← B.rim_mem_interior_iff v hv y s ⟨by linarith [hs.1], hs.2⟩, h]
  rcases hr.1.eq_or_lt with rfl | hr0
  · obtain rfl : s = 0 := le_antisymm (not_lt.1 fun h => lt_irrefl 0 (hi.2 h)) hs.1
    exact B.rim_inj u hu v hv z y h
  · have e := congrArg (fun w => S.map (B.toSphere w)) h
    simp only [B.map_toSphere_rim hu z ⟨hr0, hr.2⟩, B.map_toSphere_rim hv y ⟨hi.1 hr0, hs.2⟩] at e
    exact congrArg Prod.fst (S.dual_seifert.1.isOpenEmbedding.injective e)

/-- At a regular pair of a window the height of the knot has a regular level on the blown-up
domain. -/
theorem isRegularLevel {W : LevelWindow S} {p : ℝ × ℝ} (hp : p ∈ W.pairs)
    (hR : S.IsRegularPair p)
    (B : S.DualBlowup (W.dual_interval.level (Ioo_subset_Icc_self hp.2))) :
    IsRegularLevel B.domain fun z => (B.toSphere z).1 3 - p.1 := by
  refine isRegularLevel_of_levelCoordinate B.isCompact_domain
    (((PiLp.continuous_apply 2 _ 3).comp continuous_subtype_val).comp_continuousOn
      B.continuousOn_toSphere |>.sub continuousOn_const) fun z hz h0 => ?_
  obtain ⟨U, f, hU, hdU, hf, hfs, hfi⟩ := B.exists_immersion
  by_cases hzi : z ∈ interior B.domain
  · have he : (fun w => (f w).1 3) =ᶠ[𝓝 z] fun w => (B.toSphere w).1 3 := by
      filter_upwards [isOpen_interior.mem_nhds hzi] with w hw
      rw [hf (interior_subset hw)]
    refine isLevelCoordinateAt_of_fderiv_ne_zero hzi ?_ ?_
    · refine (ContMDiffAt.contDiffAt ?_).sub contDiffAt_const
      exact ((PropertyR.SurgerySphere.contMDiff_sphereHeight _).comp z
        (hfs.contMDiffAt (hU.mem_nhds (hdU hz)))).congr_of_eventuallyEq he.symm
    · rw [fderiv_sub_const, ← he.fderiv_eq]
      refine fderiv_height_comp_ne_zero (a := p.1) (b := p.2) hR hU hfs hfi (hdU hz) ?_ ?_
      · filter_upwards [isOpen_interior.mem_nhds hzi] with w hw
        rw [hf (interior_subset hw)]
        obtain ⟨h1, h2⟩ := B.mapsTo_trace hw
        exact ⟨h1, sub_eq_zero.1 h2⟩
      · rw [hf hz]
        exact sub_eq_zero.1 h0
  · have hzf : z ∈ frontier B.domain := ⟨subset_closure hz, hzi⟩
    rw [B.frontier_eq, mem_iUnion₂] at hzf
    obtain ⟨u, hu, c, rfl⟩ := hzf
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective c
    obtain ⟨φ, rfl⟩ := Circle.exp_surjective u
    -- along the rim the height is that of the core
    set k : ℝ → ℝ := fun s => tubeHeight S.tube (φ + S.framing * s, 0)
    have hk : ContDiff ℝ ∞ k :=
      (contDiff_tubeHeight S.seifert.1.isLocalDiffeomorph.contMDiff).comp
        ((contDiff_const.add (contDiff_const.mul contDiff_id)).prodMk contDiff_const)
    have hexp : ∀ s, Circle.exp φ * Circle.exp s ^ S.framing =
        Circle.exp (φ + S.framing * s) := fun s => by
      rw [Circle.exp_add, ← Circle.exp_zsmul, zsmul_eq_mul]
    have hk0 : k θ = p.1 := by
      rw [B.toSphere_rim hu _ (left_mem_Ico.2 one_pos), hexp] at h0
      simpa [k, tubeHeight] using sub_eq_zero.1 h0
    have hkd : deriv k θ ≠ 0 := by
      have hc := W.knot_interval.deriv_tubeHeight_ne_zero (s := φ + S.framing * θ)
        (show k θ ∈ Icc W.lo W.hi from hk0.symm ▸ Ioo_subset_Icc_self hp.1)
      have hdk : HasDerivAt k (deriv (fun x => tubeHeight S.tube (x, 0)) (φ + S.framing * θ) *
          S.framing) θ :=
        HasDerivAt.comp (h₂ := fun x => tubeHeight S.tube (x, 0)) θ
          (((contDiff_tubeHeight S.seifert.1.isLocalDiffeomorph.contMDiff).comp
            (contDiff_id.prodMk contDiff_const)).differentiable (by simp) _).hasDerivAt
          (by simpa using ((hasDerivAt_id θ).const_mul (S.framing : ℝ)).const_add φ)
      rw [hdk.deriv]
      exact mul_ne_zero hc (Int.cast_ne_zero.2 S.framing_ne_zero)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
      (hk.continuous.continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds (show k θ ∈ Ioo W.lo W.hi from hk0.symm ▸ hp.1)))
    set J : Set ℂ := Ioo (θ - min δ 1) (θ + min δ 1) ×ℂ Ioo (-1 : ℝ) 1
    have hmem : ∀ w ∈ J, (Circle.exp w.re, w.im) ∈ (univ : Set Circle) ×ˢ Ioo (-1 : ℝ) 1 :=
      fun w hw => ⟨mem_univ _, hw.2⟩
    have hc : ContinuousOn (fun w : ℂ => B.rim (Circle.exp φ) (Circle.exp w.re, w.im)) J := by
      have h : ContinuousOn (B.rim (Circle.exp φ)) (univ ×ˢ Ioo (-1 : ℝ) 1) :=
        continuousOn_iff_continuous_domRestrict.2 (B.rim_isOpenEmbedding _ hu).continuous
      exact h.comp (f := fun w : ℂ => (Circle.exp w.re, w.im)) (by fun_prop) hmem
    have hi : InjOn (fun w : ℂ => B.rim (Circle.exp φ) (Circle.exp w.re, w.im)) J :=
      fun a ha b hb e => by
        have e' := congrArg Subtype.val ((B.rim_isOpenEmbedding _ hu).injective
          (a₁ := ⟨_, hmem a ha⟩) (a₂ := ⟨_, hmem b hb⟩) e)
        exact Complex.ext (eq_of_exp_eq_exp (by
          have := Real.pi_gt_three
          have := min_le_right δ 1
          rw [abs_lt]
          constructor <;> linarith [ha.1.1, ha.1.2, hb.1.1, hb.1.2]) (congrArg Prod.fst e'))
          (congrArg Prod.snd e' :)
    simpa using isLevelCoordinateAt_of_stripChart (G := fun z => (B.toSphere z).1 3 - p.1)
      (g := fun w => k w.re - p.1) (θ := θ) (isOpen_Ioo.reProdIm isOpen_Ioo) hc hi
      (fun w hw => B.rim_mem_iff _ hu _ _ hw.2)
      (fun w hw hw0 => by
        have hcore : k w.re ∈ Icc W.lo W.hi := Ioo_subset_Icc_self (hball (by
          rw [mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith [hw.1.1, hw.1.2, min_le_left δ 1]))
        show (B.toSphere (B.rim _ (Circle.exp w.re, w.im))).1 3 - p.1 = k w.re - p.1
        rw [B.toSphere_rim hu _ ⟨hw0, hw.2.2⟩, hexp,
          W.knot_interval.straight _ _ (by
            simpa [norm_mul] using rimRadius_le_one hw0) (Or.inr hcore)]
        rfl)
      (by simp [Complex.mem_reProdIm, hδ])
      (((hk.comp Complex.reCLM.contDiff).sub contDiff_const).contDiffAt) (by
        have h : HasFDerivAt (fun w : ℂ => k w.re - p.1)
            ((ContinuousLinearMap.toSpanSingleton ℝ (deriv k θ)).comp Complex.reCLM) (θ : ℂ) := by
          exact (HasFDerivAt.comp (θ : ℂ) (g := k)
            (by simpa using (hk.differentiable (by simp) θ).hasDerivAt.hasFDerivAt)
            Complex.reCLM.hasFDerivAt).sub_const p.1
        rw [h.fderiv]
        simpa using hkd)

/-- The radius one half of the tube is reached on each rim. -/
private theorem exists_rimRadius {c : ℝ} (h0 : 0 < c) (hc : c ≤ 1 / 2) :
    ∃ s ∈ Ioc (0 : ℝ) (√3)⁻¹, s / √(1 + s ^ 2) = c := by
  have h1 : 0 < 1 - c ^ 2 := by nlinarith
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  refine ⟨c / √(1 - c ^ 2), ⟨div_pos h0 (Real.sqrt_pos.2 h1), ?_⟩, ?_⟩
  · rw [div_le_iff₀ (Real.sqrt_pos.2 h1), inv_mul_eq_div, le_div_iff₀ h3,
      ← sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt h1.le, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    nlinarith
  · refine (sq_eq_sq₀ (by positivity) h0.le).1 ?_
    rw [rimRadius_sq, div_pow, Real.sq_sqrt h1.le]
    field_simp
    ring

/-- The part of the domain over the outside of the open tube of radius one half is pushed out
along the rims onto the whole domain, the level being kept. -/
private theorem exists_push {W : LevelWindow S} {a : ℝ} (ha : a ∈ Icc W.lo W.hi)
    (B : S.DualBlowup L) :
    ∃ (Ω₀ : Set ℂ) (Φ : ℂ → ℂ), IsCompact Ω₀ ∧ Ω₀ ⊆ interior B.domain ∧ ContinuousOn Φ Ω₀ ∧
      BijOn Φ Ω₀ B.domain ∧
      (∀ x ∈ S.dualTrace L, S.map x ∉ S.dualTube '' (univ ×ˢ ball (0 : ℂ) (1 / 2)) →
        ∃ v ∈ Ω₀, B.toSphere v = x) ∧
      ∀ v ∈ Ω₀, ((B.toSphere (Φ v)).1 3 = a ↔ (B.toSphere v).1 3 = a) ∧
        (S.map (B.toSphere v) ∈ S.dualTube '' (univ ×ˢ closedBall (0 : ℂ) (1 / 2)) ↔
          Φ v ∈ frontier B.domain) ∧
        (Φ v ∈ frontier B.domain → S.coreOf (B.toSphere v) = B.toSphere (Φ v)) := by
  classical
  have hT := S.dual_seifert.1.isOpenEmbedding
  set r₀ : ℝ := (√3)⁻¹
  have hr₀ : 0 < r₀ := inv_pos.2 (Real.sqrt_pos.2 (by norm_num))
  have hρ₀ : r₀ / √(1 + r₀ ^ 2) = 1 / 2 := by
    have h : (r₀ / √(1 + r₀ ^ 2)) ^ 2 = (1 / 2) ^ 2 := by
      rw [rimRadius_sq r₀]
      simp only [r₀, inv_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
      norm_num
    exact (sq_eq_sq₀ (by positivity) (by norm_num)).1 h
  set r₁ : ℝ := 4 / 5
  have h01 : r₀ < r₁ := by
    by_contra! hle
    have : r₁ ^ 2 ≤ r₀ ^ 2 := pow_le_pow_left₀ (by norm_num) hle 2
    simp only [r₀, r₁, inv_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)] at this
    norm_num at this
  have hr1 : r₁ < 1 := by norm_num [r₁]
  -- the domain outside the open rims
  set Ω₀ : Set ℂ := B.domain \ ⋃ u ∈ L.points, B.rim u '' (univ ×ˢ Ioo (-1 : ℝ) r₀)
  have hstrip : ∀ u ∈ L.points, ∀ r : ℝ, r ≤ 1 →
      IsOpen (B.rim u '' (univ ×ˢ Ioo (-1 : ℝ) r)) := fun u hu r hr => by
    have h := (B.rim_isOpenEmbedding u hu).isOpenMap _
      ((isOpen_univ.prod (isOpen_Ioo (a := (-1 : ℝ)) (b := r))).preimage continuous_subtype_val)
    convert h using 1
    ext w
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q, hq.1, hq.2.1, hq.2.2.trans_le hr⟩, hq, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.1, hq, rfl⟩
  have hΩ₀c : IsCompact Ω₀ :=
    B.isCompact_domain.diff (isOpen_biUnion fun u hu => hstrip u hu r₀ (h01.trans hr1).le)
  have hΩ₀i : Ω₀ ⊆ interior B.domain := fun w hw => by_contra fun hi => by
    have hwf : w ∈ frontier B.domain := ⟨subset_closure hw.1, hi⟩
    rw [B.frontier_eq, mem_iUnion₂] at hwf
    obtain ⟨u, hu, z, rfl⟩ := hwf
    exact hw.2 (mem_iUnion₂.2 ⟨u, hu, (z, 0), ⟨mem_univ _, by norm_num, hr₀⟩, rfl⟩)
  have hrimΩ₀ : ∀ u ∈ L.points, ∀ z, ∀ r ∈ Ico r₀ 1, B.rim u (z, r) ∈ Ω₀ := by
    intro u hu z r hr
    refine ⟨(B.rim_mem_iff u hu z r ⟨by linarith [hr.1], hr.2⟩).2 (hr₀.le.trans hr.1), fun h => ?_⟩
    obtain ⟨v, hv, ⟨y, s⟩, ⟨-, hs⟩, e⟩ := mem_iUnion₂.1 h
    have hs0 : 0 ≤ s := (B.rim_mem_iff v hv y s ⟨hs.1, hs.2.trans (h01.trans hr1)⟩).1
      (e ▸ (B.rim_mem_iff u hu z r ⟨by linarith [hr.1], hr.2⟩).2 (hr₀.le.trans hr.1))
    exact hs.2.not_ge ((B.rim_eq_rim hu hv ⟨hr₀.le.trans hr.1, hr.2⟩
      ⟨hs0, hs.2.trans (h01.trans hr1)⟩ e.symm).2.2 ▸ hr.1)
  set ℓ : ℝ → ℝ := fun r => r₁ * (r - r₀) / (r₁ - r₀)
  have hℓ : ∀ r ∈ Icc r₀ r₁, ℓ r ∈ Icc 0 r₁ := fun r hr => by
    have hd : (0 : ℝ) < r₁ - r₀ := sub_pos.2 h01
    refine ⟨div_nonneg (mul_nonneg (by norm_num [r₁]) (sub_nonneg.2 hr.1)) hd.le, ?_⟩
    rw [div_le_iff₀ hd]
    exact mul_le_mul_of_nonneg_left (by linarith [hr.2]) (by norm_num [r₁])
  have hℓ₁ : ℓ r₁ = r₁ := by
    simp only [ℓ]
    rw [mul_div_assoc, div_self (sub_pos.2 h01).ne', mul_one]
  let Φ : ℂ → ℂ := fun w =>
    if h : ∃ u ∈ L.points, ∃ z : Circle, ∃ r ∈ Icc r₀ r₁, B.rim u (z, r) = w then
      B.rim h.choose (h.choose_spec.2.choose, ℓ h.choose_spec.2.choose_spec.choose) else w
  have hΦrim : ∀ u ∈ L.points, ∀ z, ∀ r ∈ Icc r₀ r₁, Φ (B.rim u (z, r)) = B.rim u (z, ℓ r) := by
    intro u hu z r hr
    have h : ∃ v ∈ L.points, ∃ y : Circle, ∃ s ∈ Icc r₀ r₁, B.rim v (y, s) = B.rim u (z, r) :=
      ⟨u, hu, z, r, hr, rfl⟩
    obtain ⟨hs, e⟩ := h.choose_spec.2.choose_spec.choose_spec
    obtain ⟨e1, e2, e3⟩ := B.rim_eq_rim h.choose_spec.1 hu
      ⟨hr₀.le.trans hs.1, hs.2.trans_lt hr1⟩ ⟨hr₀.le.trans hr.1, hr.2.trans_lt hr1⟩ e
    simp only [Φ, dif_pos h]
    rw [e3, e2, e1]
  set R : Set ℂ := B.domain \ ⋃ u ∈ L.points, B.rim u '' (univ ×ˢ Ioo (-1 : ℝ) r₁)
  have hΦR : ∀ w ∈ R, Φ w = w := fun w hw => by
    by_cases h : ∃ u ∈ L.points, ∃ z : Circle, ∃ r ∈ Icc r₀ r₁, B.rim u (z, r) = w
    · obtain ⟨u, hu, z, r, hr, rfl⟩ := h
      obtain rfl : r = r₁ := hr.2.antisymm (not_lt.1 fun hlt =>
        hw.2 (mem_iUnion₂.2 ⟨u, hu, (z, r), ⟨mem_univ _, by linarith [hr.1], hlt⟩, rfl⟩))
      rw [hΦrim u hu z r₁ hr, hℓ₁]
    · simp only [Φ, dif_neg h]
  have hcase : ∀ w ∈ Ω₀, w ∈ R ∨ ∃ u ∈ L.points, ∃ z : Circle, ∃ r ∈ Ico r₀ r₁,
      B.rim u (z, r) = w := fun w hw => by
    by_cases h : w ∈ ⋃ u ∈ L.points, B.rim u '' (univ ×ˢ Ioo (-1 : ℝ) r₁)
    · obtain ⟨u, hu, ⟨z, r⟩, ⟨-, hr⟩, rfl⟩ := mem_iUnion₂.1 h
      exact Or.inr ⟨u, hu, z, r, ⟨not_lt.1 fun hlt =>
        hw.2 (mem_iUnion₂.2 ⟨u, hu, (z, r), ⟨mem_univ _, hr.1, hlt⟩, rfl⟩), hr.2⟩, rfl⟩
    · exact Or.inl ⟨hw.1, h⟩
  have hΦc : ContinuousOn Φ Ω₀ := by
    set K : Set (Circle × ℝ) := univ ×ˢ Icc r₀ r₁
    have hK : K ⊆ univ ×ˢ Ioo (-1 : ℝ) 1 := fun q hq =>
      ⟨mem_univ _, by linarith [hq.2.1], hq.2.2.trans_lt hr1⟩
    have hrc : ∀ u ∈ L.points, ContinuousOn (B.rim u) (univ ×ˢ Ioo (-1 : ℝ) 1) := fun u hu =>
      continuousOn_iff_continuous_domRestrict.2 (B.rim_isOpenEmbedding u hu).continuous
    let part : Option L.points → Set ℂ := fun i => i.elim R fun u => B.rim u '' K
    refine (LocallyFinite.continuousOn_iUnion (f := part) (locallyFinite_of_finite _)
      (fun i => ?_) fun i => ?_).mono fun w hw => ?_
    · cases i with
      | none => exact (B.isCompact_domain.diff
          (isOpen_biUnion fun u hu => hstrip u hu r₁ hr1.le)).isClosed
      | some u => exact ((isCompact_univ.prod isCompact_Icc).image_of_continuousOn
          ((hrc u u.2).mono hK)).isClosed
    · cases i with
      | none => exact continuousOn_id.congr hΦR
      | some u =>
        have hinj : InjOn (B.rim u) K := fun q hq q' hq' e =>
          congrArg Subtype.val ((B.rim_isOpenEmbedding u u.2).injective
            (a₁ := ⟨q, hK hq⟩) (a₂ := ⟨q', hK hq'⟩) e)
        have hmap : MapsTo (fun q : Circle × ℝ => (q.1, ℓ q.2)) K (univ ×ˢ Ioo (-1 : ℝ) 1) :=
          fun q hq => ⟨mem_univ _, by linarith [(hℓ _ hq.2).1], (hℓ _ hq.2).2.trans_lt hr1⟩
        have h := ((hrc u u.2).comp (f := fun q : Circle × ℝ => (q.1, ℓ q.2))
          (by fun_prop) hmap).comp (continuousOn_invFunOn_of_isCompact
            (isCompact_univ.prod isCompact_Icc) ((hrc u u.2).mono hK) hinj)
            (fun w hw => invFunOn_mem hw)
        refine h.congr fun w hw => ?_
        obtain ⟨⟨z, r⟩, hq, rfl⟩ := hw
        rw [hΦrim u u.2 z r hq.2]
        simp only [comp_apply, show invFunOn (B.rim u) (univ ×ˢ Icc r₀ r₁) (B.rim u (z, r)) = (z, r)
          from hinj.leftInvOn_invFunOn hq]
    · rcases hcase w hw with h | ⟨u, hu, z, r, hr, rfl⟩
      · exact mem_iUnion.2 ⟨none, h⟩
      · exact mem_iUnion.2 ⟨some ⟨u, hu⟩, (z, r), ⟨mem_univ _, hr.1, hr.2.le⟩, rfl⟩
  have hΦi : InjOn Φ Ω₀ := by
    have hmix : ∀ a ∈ R, ∀ u ∈ L.points, ∀ z, ∀ r ∈ Ico r₀ r₁,
        Φ a ≠ Φ (B.rim u (z, r)) := fun a ha u hu z r hr e => by
      rw [hΦR a ha, hΦrim u hu z r (Ico_subset_Icc_self hr)] at e
      refine ha.2 (mem_iUnion₂.2 ⟨u, hu, (z, ℓ r), ⟨mem_univ _, ?_, ?_⟩, e.symm⟩)
      · linarith [(hℓ r (Ico_subset_Icc_self hr)).1]
      · show ℓ r < r₁
        simp only [ℓ]
        rw [div_lt_iff₀ (sub_pos.2 h01)]
        exact mul_lt_mul_of_pos_left (by linarith [hr.2]) (by norm_num [r₁])
    intro a ha b hb e
    rcases hcase a ha with h | ⟨u, hu, z, r, hr, rfl⟩ <;>
      rcases hcase b hb with h' | ⟨v, hv, y, s, hs, rfl⟩
    · rwa [hΦR a h, hΦR b h'] at e
    · exact absurd e (hmix a h v hv y s hs)
    · exact absurd e.symm (hmix b h' u hu z r hr)
    · rw [hΦrim u hu z r (Ico_subset_Icc_self hr), hΦrim v hv y s (Ico_subset_Icc_self hs)] at e
      obtain ⟨rfl, rfl, h3⟩ := B.rim_eq_rim hu hv
        ⟨(hℓ r (Ico_subset_Icc_self hr)).1, (hℓ r (Ico_subset_Icc_self hr)).2.trans_lt hr1⟩
        ⟨(hℓ s (Ico_subset_Icc_self hs)).1, (hℓ s (Ico_subset_Icc_self hs)).2.trans_lt hr1⟩ e
      simp only [ℓ, div_left_inj' (sub_pos.2 h01).ne',
        mul_right_inj' (show r₁ ≠ 0 by norm_num [r₁]), sub_left_inj] at h3
      rw [h3]
  have hstraight : ∀ (y : Circle) (z : Circle) {r : ℝ}, r ∈ Ico (0 : ℝ) 1 →
      ((S.tube (y, ((r / √(1 + r ^ 2) : ℝ) : ℂ) * z)).1 3 = a ↔ (S.tube (y, 0)).1 3 = a) :=
    fun y z r hr => by
      have hn : ‖((r / √(1 + r ^ 2) : ℝ) : ℂ) * z‖ ≤ 1 := by
        rw [norm_mul, Circle.norm_coe, mul_one]; exact rimRadius_le_one hr.1
      constructor <;> intro h
      · rw [← W.knot_interval.straight _ _ hn (Or.inl (h.symm ▸ ha)), h]
      · rw [W.knot_interval.straight _ _ hn (Or.inr (h.symm ▸ ha)), h]
  refine ⟨Ω₀, Φ, hΩ₀c, hΩ₀i, hΦc, ⟨fun v hv => ?_, hΦi, fun w hw => ?_⟩, fun x hx hxt => ?_,
    fun v hv => ?_⟩
  · rcases hcase v hv with h | ⟨u, hu, z, r, hr, rfl⟩
    · rw [hΦR v h]; exact h.1
    · obtain ⟨h0, h1⟩ := hℓ r (Ico_subset_Icc_self hr)
      rw [hΦrim u hu z r (Ico_subset_Icc_self hr)]
      exact (B.rim_mem_iff u hu z _ ⟨by linarith, h1.trans_lt hr1⟩).2 h0
  · -- every point of the domain is reached
    by_cases h : w ∈ ⋃ u ∈ L.points, B.rim u '' (univ ×ˢ Ioo (-1 : ℝ) r₁)
    · obtain ⟨u, hu, ⟨z, s⟩, ⟨-, hs⟩, rfl⟩ := mem_iUnion₂.1 h
      have hs0 : 0 ≤ s := (B.rim_mem_iff u hu z s ⟨hs.1, hs.2.trans hr1⟩).1 hw
      have hd : (0 : ℝ) < r₁ - r₀ := sub_pos.2 h01
      have hs' : s * (r₁ - r₀) / r₁ < r₁ - r₀ := by
        rw [div_lt_iff₀ (by norm_num [r₁]), mul_comm s]
        exact mul_lt_mul_of_pos_left hs.2 hd
      have hr : r₀ + s * (r₁ - r₀) / r₁ ∈ Ico r₀ r₁ :=
        ⟨le_add_of_nonneg_right (div_nonneg (mul_nonneg hs0 hd.le) (by norm_num [r₁])),
          by linarith⟩
      refine ⟨_, hrimΩ₀ u hu z _ ⟨hr.1, hr.2.trans hr1⟩, ?_⟩
      rw [hΦrim u hu z _ (Ico_subset_Icc_self hr)]
      congr 2
      have hr₁0 : r₁ ≠ 0 := by norm_num [r₁]
      simp only [ℓ]
      field_simp
      ring
    · exact ⟨w, ⟨hw, fun h' => h (biUnion_mono subset_rfl (fun u _ => image_mono
        (prod_mono subset_rfl (Ioo_subset_Ioo_right h01.le))) h')⟩, hΦR w ⟨hw, h⟩⟩
  · obtain ⟨v, hv, rfl⟩ := B.surjOn_trace hx
    refine ⟨v, ⟨interior_subset hv, fun h => ?_⟩, rfl⟩
    obtain ⟨u, hu, ⟨z, r⟩, ⟨-, hr⟩, e⟩ := mem_iUnion₂.1 h
    have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨hr.1, hr.2.trans (h01.trans hr1)⟩
    have hrpos : 0 < r := (B.rim_mem_interior_iff u hu z r hr').1 (e.symm ▸ hv)
    refine hxt ⟨(u, ((r / √(1 + r ^ 2) : ℝ) : ℂ) * z), ⟨mem_univ _, mem_ball_zero_iff.2 ?_⟩,
      e ▸ (B.map_toSphere_rim hu z ⟨hrpos, hr'.2⟩).symm⟩
    rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg (by positivity), ← hρ₀]
    exact rimRadius_lt hrpos.le hr.2
  rcases hcase v hv with h | ⟨u, hu, z, r, hr, rfl⟩
  · rw [hΦR v h]
    have hvf : v ∉ frontier B.domain := fun hf => hf.2 (hΩ₀i hv)
    refine ⟨Iff.rfl, iff_of_false (fun ht => ?_) hvf, fun hf => absurd hf hvf⟩
    -- a point in the tube is on the rims
    obtain ⟨⟨y, x⟩, ⟨-, hx⟩, e⟩ := ht
    rw [mem_closedBall_zero_iff] at hx
    obtain ⟨hc, hside⟩ := B.mapsTo_trace (hΩ₀i hv)
    have hx0 : x ≠ 0 := fun h0 => S.image_map.subset (mem_image_of_mem S.map hc)
      ⟨y, by rw [← e, h0]⟩
    have hy : y ∈ L.points := (L.tube_mem_iff y x (hx.trans (by norm_num))).1 (e.symm ▸ hside)
    obtain ⟨s, hs, hse⟩ := exists_rimRadius (norm_pos_iff.2 hx0) hx
    have hxe : ((s / √(1 + s ^ 2) : ℝ) : ℂ) * Circle.exp x.arg = x := by
      rw [hse, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
    have hs1 : s < 1 := hs.2.trans_lt (h01.trans hr1)
    have hsi := (B.rim_mem_interior_iff y hy (Circle.exp x.arg) s ⟨by linarith [hs.1], hs1⟩).2 hs.1
    have hv' : v = B.rim y (Circle.exp x.arg, s) := congrArg Subtype.val
      (B.isEmbedding_interior.injective (a₁ := ⟨v, hΩ₀i hv⟩) (a₂ := ⟨_, hsi⟩)
        (S.injOn_map hc (B.mapsTo_trace hsi).1
          (show S.map (B.toSphere v) = S.map (B.toSphere (B.rim y (Circle.exp x.arg, s))) by
            rw [B.map_toSphere_rim hy _ ⟨hs.1, hs1⟩, hxe, e])))
    exact h.2 (mem_iUnion₂.2 ⟨y, hy, (_, s), ⟨mem_univ _, by linarith [hs.1],
      hs.2.trans_lt h01⟩, hv'.symm⟩)
  · have hr' : r ∈ Ico (0 : ℝ) 1 := ⟨hr₀.le.trans hr.1, hr.2.trans hr1⟩
    obtain ⟨h0, h1⟩ := hℓ r (Ico_subset_Icc_self hr)
    rw [hΦrim u hu z r (Ico_subset_Icc_self hr)]
    have hrz : B.rim u (z, ℓ r) ∈ frontier B.domain ↔ r = r₀ := by
      have hl : ℓ r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, h1.trans_lt hr1⟩
      rw [B.isCompact_domain.isClosed.frontier_eq, Set.mem_sdiff, B.rim_mem_iff u hu z _ hl,
        B.rim_mem_interior_iff u hu z _ hl]
      simp only [h0, true_and, not_lt]
      rw [le_antisymm_iff, and_iff_left hr.1]
      simp only [ℓ]
      rw [div_le_iff₀ (sub_pos.2 h01), zero_mul, mul_nonpos_iff]
      simp [r₁, show ¬(4 / 5 : ℝ) ≤ 0 by norm_num, show (0 : ℝ) ≤ 4 / 5 by norm_num]
    refine ⟨?_, ?_, fun hf => ?_⟩
    · rw [B.toSphere_rim hu z hr', B.toSphere_rim hu z ⟨h0, h1.trans_lt hr1⟩,
        hstraight _ _ hr', hstraight _ _ ⟨h0, h1.trans_lt hr1⟩]
    · rw [hrz, B.map_toSphere_rim hu z ⟨hr₀.trans_le hr.1, hr'.2⟩, hT.injective.mem_set_image]
      simp only [mem_prod, mem_univ, true_and, mem_closedBall_zero_iff, norm_mul,
        Complex.norm_real, Circle.norm_coe, mul_one]
      rw [Real.norm_of_nonneg (div_nonneg hr'.1 (Real.sqrt_nonneg _)), ← hρ₀]
      exact ⟨fun hle => hr.1.antisymm' (not_lt.1 fun hlt => (rimRadius_lt hr₀.le hlt).not_ge hle),
        fun e => by rw [e]⟩
    · rw [hrz] at hf
      rw [B.toSphere_rim hu z hr', coreOf_tube,
        show ℓ r = 0 by simp [ℓ, hf], B.toSphere_rim hu z (left_mem_Ico.2 one_pos)]
      simp

/-- The open upper half circle lies above the real line. -/
private theorem exp_pi_im_pos {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    0 < (Circle.exp (π * s) : ℂ).im := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  exact Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hs.1)
    (by nlinarith [hs.2, Real.pi_pos])

/-- The closed lower half circle lies below the real line. -/
private theorem exp_pi_im_nonpos {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (Circle.exp (π * (1 + s)) : ℂ).im ≤ 0 := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, mul_add, mul_one, add_comm, Real.sin_add_pi,
    neg_nonpos]
  exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hs.1)
    (by nlinarith [hs.2, Real.pi_pos])

/-- A trivial arc on the dual level, pushed out along the rims, is a side disc of the blown-up
domain with its upper half in the level of the knot. -/
theorem exists_isSideDisc {W : LevelWindow S} {a : ℝ} (ha : a ∈ Icc W.lo W.hi)
    (B : S.DualBlowup L) {D : ℂ → SphereThree}
    (hD : L.IsTrivialArc (S.map '' ((coreCircle S.tube)ᶜ ∩ {x | x.1 3 = a})) D) :
    ∃ P, IsSideDisc B.domain P ∧
      ∀ s ∈ Icc (0 : ℝ) 1, (B.toSphere (upperRim P s)).1 3 - a = 0 := by
  obtain ⟨Ω₀, Φ, hΩ₀c, hΩ₀i, hΦc, hΦ, hsurj, hprop⟩ := exists_push ha B
  have hT := S.dual_seifert.1.isOpenEmbedding
  set μ : ℂ → SphereThree := fun w => S.map (B.toSphere w)
  have hωc : ContinuousOn μ Ω₀ :=
    S.contMDiffOn_map.continuousOn.comp (B.continuousOn_toSphere.mono (hΩ₀i.trans interior_subset))
      fun w hw => (B.mapsTo_trace (hΩ₀i hw)).1
  have hωi : InjOn μ Ω₀ := fun a ha b hb e =>
    congrArg Subtype.val (B.isEmbedding_interior.injective (a₁ := ⟨a, hΩ₀i ha⟩)
      (a₂ := ⟨b, hΩ₀i hb⟩)
      (S.injOn_map (B.mapsTo_trace (hΩ₀i ha)).1 (B.mapsTo_trace (hΩ₀i hb)).1 e))
  -- the disc lies outside the open tube
  have hDt : ∀ w ∈ closedBall (0 : ℂ) 1, D w ∉ S.dualTube '' (univ ×ˢ ball 0 (1 / 2)) := by
    have hcl : IsClosed (S.dualTube '' (univ ×ˢ ball (0 : ℂ) (1 / 2)))ᶜ :=
      (hT.isOpenMap _ (isOpen_univ.prod isOpen_ball)).isClosed_compl
    have hball : MapsTo D (ball 0 1) (S.dualTube '' (univ ×ˢ ball (0 : ℂ) (1 / 2)))ᶜ :=
      fun v hv h => (mem_ball_zero_iff.1 hv).ne ((hD.mem_tube_iff v (ball_subset_closedBall hv)).1
        (image_mono (Set.prod_mono le_rfl ball_subset_closedBall) h)).1
    intro w hw
    refine hcl.closure_subset (hball.closure_of_continuousOn
      (hD.continuousOn.mono (closure_ball (0 : ℂ) one_ne_zero).le) ?_)
    rwa [closure_ball (0 : ℂ) one_ne_zero]
  have hDω : MapsTo D (closedBall 0 1) (μ '' Ω₀) := by
    intro w hw
    have hcore : D w ∉ coreCircle S.dualTube := fun ⟨z, hz⟩ =>
      hDt w hw ⟨(z, 0), ⟨mem_univ _, mem_ball_self (by norm_num)⟩, hz⟩
    obtain ⟨v, hv, hve⟩ := hsurj (S.invMap (D w))
      ⟨S.invMap_notMem hcore, by rw [mem_ofPred_eq, S.map_invMap hcore]; exact hD.side_eq_zero w hw⟩
      (by rw [S.map_invMap hcore]; exact hDt w hw)
    exact ⟨v, hv, by simp only [μ, hve, S.map_invMap hcore]⟩
  set E : ℂ → ℂ := fun w => invFunOn μ Ω₀ (D w)
  have hE : ∀ w ∈ closedBall (0 : ℂ) 1, E w ∈ Ω₀ ∧ μ (E w) = D w := fun w hw =>
    ⟨invFunOn_mem (hDω hw), invFunOn_eq (hDω hw)⟩
  have hEc : ContinuousOn E (closedBall 0 1) :=
    (continuousOn_invFunOn_of_isCompact hΩ₀c hωc hωi).comp hD.continuousOn hDω
  have hEi : InjOn E (closedBall 0 1) := fun a ha b hb e =>
    hD.injOn ha hb (by rw [← (hE a ha).2, ← (hE b hb).2, e])
  have hmem : ∀ w ∈ closedBall (0 : ℂ) 1,
      Φ (E w) ∈ frontier B.domain ↔ ‖w‖ = 1 ∧ w.im ≤ 0 := fun w hw =>
    (hprop _ (hE w hw).1).2.1.symm.trans (by
      rw [show S.map (B.toSphere (E w)) = D w from (hE w hw).2]
      exact hD.mem_tube_iff w hw)
  have hin : ∀ w ∈ closedBall (0 : ℂ) 1, ¬(‖w‖ = 1 ∧ w.im ≤ 0) →
      Φ (E w) ∈ interior B.domain := fun w hw hn => by_contra fun hi =>
    hn ((hmem w hw).1 ⟨subset_closure (hΦ.mapsTo (hE w hw).1), hi⟩)
  have hP : IsSideDisc B.domain (Φ ∘ E) :=
    ⟨hΦc.comp hEc fun w hw => (hE w hw).1, hΦ.injOn.comp hEi fun w hw => (hE w hw).1,
      fun w hw => hin w (ball_subset_closedBall hw) fun h => (mem_ball_zero_iff.1 hw).ne h.1,
      fun s hs => hin _ (exp_mem_closedBall _) fun h => (exp_pi_im_pos hs).not_ge h.2,
      fun s hs => (hmem _ (exp_mem_closedBall _)).2
        ⟨Circle.norm_coe _, exp_pi_im_nonpos hs⟩⟩
  refine ⟨Φ ∘ E, hP, ?_⟩
  have hup : EqOn (fun s => (B.toSphere (upperRim (Φ ∘ E) s)).1 3 - a) (fun _ => 0)
      (Ioo 0 1) := by
    intro s hs
    have hw : (Circle.exp (π * s) : ℂ) ∈ closedBall (0 : ℂ) 1 := exp_mem_closedBall _
    obtain ⟨x, ⟨hx, hxa⟩, hxe⟩ := hD.upper _ (Circle.norm_coe _) (exp_pi_im_pos hs)
    obtain rfl : x = B.toSphere (E (Circle.exp (π * s))) :=
      S.injOn_map hx (B.mapsTo_trace (hΩ₀i (hE _ hw).1)).1 (hxe.trans (hE _ hw).2.symm)
    exact sub_eq_zero.2 ((hprop _ (hE _ hw).1).1.2 hxa)
  exact hup.of_subset_closure ((((PiLp.continuous_apply 2 _ 3).comp
    continuous_subtype_val).comp_continuousOn B.continuousOn_toSphere |>.sub
      continuousOn_const).comp hP.continuousOn_upperRim fun s hs => by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs
    · exact B.isCompact_domain.isClosed.frontier_subset
        (IsSideDisc.upperRim_zero (Φ ∘ E) ▸ hP.lower 1 (right_mem_Icc.2 zero_le_one))
    · exact B.isCompact_domain.isClosed.frontier_subset
        (IsSideDisc.upperRim_one (Φ ∘ E) ▸ hP.lower 0 (left_mem_Icc.2 zero_le_one))
    · exact interior_subset (hP.upper s hs)) continuousOn_const Ioo_subset_Icc_self
    (closure_Ioo zero_ne_one).ge

/-- A side disc of the blown-up domain with its upper half in the level of the knot, pushed in
along the rims, is a trivial arc on the dual level with ends over the ends of its upper half. -/
theorem exists_isTrivialArc {W : LevelWindow S} {a : ℝ} (ha : a ∈ Icc W.lo W.hi)
    (B : S.DualBlowup L) {P : ℂ → ℂ} (hP : IsSideDisc B.domain P)
    (hup : ∀ s ∈ Icc (0 : ℝ) 1, (B.toSphere (upperRim P s)).1 3 = a) :
    ∃ (D : ℂ → SphereThree) (x x' : SphereThree), x ∉ coreCircle S.tube ∧
      x' ∉ coreCircle S.tube ∧
      L.IsTrivialArc (S.map '' ((coreCircle S.tube)ᶜ ∩ {x | x.1 3 = a})) D ∧
      S.map x = D 1 ∧ S.map x' = D (-1) ∧ S.coreOf x = B.toSphere (upperRim P 0) ∧
      S.coreOf x' = B.toSphere (upperRim P 1) := by
  obtain ⟨Ω₀, Φ, hΩ₀c, hΩ₀i, hΦc, hΦ, -, hprop⟩ := exists_push ha B
  have hdom : MapsTo P (closedBall 0 1) B.domain := fun w hw => by
    rcases IsSideDisc.mem_image_cases P (mem_image_of_mem P hw) with ⟨v, hv, e⟩ | ⟨s, hs, e⟩ |
      ⟨s, hs, e⟩
    · exact e ▸ interior_subset (hP.mapsTo hv)
    · exact e ▸ interior_subset (hP.upper s hs)
    · exact e ▸ B.isCompact_domain.isClosed.frontier_subset (hP.lower s hs)
  set E : ℂ → ℂ := fun w => invFunOn Φ Ω₀ (P w)
  have hE : ∀ w ∈ closedBall (0 : ℂ) 1, E w ∈ Ω₀ ∧ Φ (E w) = P w := fun w hw =>
    ⟨invFunOn_mem (hΦ.surjOn (hdom hw)), invFunOn_eq (hΦ.surjOn (hdom hw))⟩
  have hEc : ContinuousOn E (closedBall 0 1) :=
    (continuousOn_invFunOn_of_isCompact hΩ₀c hΦc hΦ.injOn).comp hP.continuousOn
      fun w hw => hΦ.surjOn (hdom hw)
  have hcore : ∀ w ∈ closedBall (0 : ℂ) 1, B.toSphere (E w) ∈ S.dualTrace L := fun w hw =>
    B.mapsTo_trace (hΩ₀i (hE w hw).1)
  have hfr : ∀ w ∈ closedBall (0 : ℂ) 1, P w ∈ frontier B.domain ↔ ‖w‖ = 1 ∧ w.im ≤ 0 := by
    intro w hw
    rcases IsSideDisc.mem_image_cases P (mem_image_of_mem P hw) with ⟨v, hv, e⟩ | ⟨s, hs, e⟩ |
      ⟨s, hs, e⟩
    · obtain rfl := hP.injOn (ball_subset_closedBall hv) hw e
      exact iff_of_false (fun h => h.2 (hP.mapsTo hv))
        fun h => (mem_ball_zero_iff.1 hv).ne h.1
    · obtain rfl := hP.injOn hw (exp_mem_closedBall _) e
      exact iff_of_false (fun h => h.2 (hP.upper s hs)) fun h => h.2.not_gt (exp_pi_im_pos hs)
    · obtain rfl := hP.injOn hw (exp_mem_closedBall _) e
      exact iff_of_true (hP.lower s hs) ⟨Circle.norm_coe _, exp_pi_im_nonpos hs⟩
  have hone : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hneg : (-1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hc : ∀ w ∈ closedBall (0 : ℂ) 1, P w ∈ frontier B.domain →
      S.coreOf (B.toSphere (E w)) = B.toSphere (P w) := fun w hw hf =>
    (hE w hw).2 ▸ (hprop _ (hE w hw).1).2.2 ((hE w hw).2.symm ▸ hf)
  refine ⟨fun w => S.map (B.toSphere (E w)), B.toSphere (E 1), B.toSphere (E (-1)),
    (hcore 1 hone).1, (hcore _ hneg).1, ⟨?_, ?_, fun w hw => (hcore w hw).2, fun w hw => ?_,
      fun w hn hi => ?_⟩, rfl, rfl, ?_, ?_⟩
  · exact S.contMDiffOn_map.continuousOn.comp (B.continuousOn_toSphere.comp hEc
      fun w hw => interior_subset (hΩ₀i (hE w hw).1)) fun w hw => (hcore w hw).1
  · intro v hv w hw e
    have e' : E v = E w := congrArg Subtype.val (B.isEmbedding_interior.injective
      (a₁ := ⟨_, hΩ₀i (hE v hv).1⟩) (a₂ := ⟨_, hΩ₀i (hE w hw).1⟩)
      (S.injOn_map (hcore v hv).1 (hcore w hw).1 e))
    exact hP.injOn hv hw (by rw [← (hE v hv).2, ← (hE w hw).2, e'])
  · rw [(hprop _ (hE w hw).1).2.1, (hE w hw).2, hfr w hw]
  · have hw : w ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hn.le
    obtain ⟨s, hs, rfl⟩ : ∃ s ∈ Icc (0 : ℝ) 1, (Circle.exp (π * s) : ℂ) = w := by
      rcases IsSideDisc.mem_image_cases P (mem_image_of_mem P hw) with ⟨v, hv, e⟩ |
        ⟨s, hs, e⟩ | ⟨s, hs, e⟩
      · exact absurd (hP.injOn (ball_subset_closedBall hv) hw e ▸ hv)
          fun h => (mem_ball_zero_iff.1 h).ne hn
      · exact ⟨s, Ioo_subset_Icc_self hs, (hP.injOn hw (exp_mem_closedBall _) e).symm⟩
      · exact absurd ((hfr w hw).1 (e ▸ hP.lower s hs)).2 hi.not_ge
    exact ⟨_, ⟨(hcore _ hw).1,
      (hprop _ (hE _ hw).1).1.1 ((hE _ hw).2.symm ▸ hup s hs)⟩, rfl⟩
  · rw [hc 1 hone ((hfr 1 hone).2 (by simp))]
    simp [upperRim]
  · rw [hc (-1) hneg ((hfr _ hneg).2 (by simp))]
    simp [upperRim]

end Canon.GordonLuecke.SurgeryPair.DualBlowup

namespace Canon.GordonLuecke.LevelWindow

open ThinPosition

variable {S : SurgeryPair} {W : LevelWindow S} {p : ℝ × ℝ}

/-- At a regular pair of a window a trivial arc on the level of the dual knot gives a low or high
disc in the trace, with ends under the ends of such an arc. -/
theorem HasKnotArc.exists_disc_with_ends (h : W.HasKnotArc p) (hp : p ∈ W.pairs)
    (hR : S.IsRegularPair p) :
    ∃ x x', W.IsKnotArcEnds p x x' ∧ ∃ D : LevelDisc S.knot p.1, (D.IsLow ∨ D.IsHigh) ∧
      D.disc ⊆ S.knot.1.sphereImage ∪ {z | (S.map z).1 3 = p.2} ∧
      D.ends = {S.coreOf x, S.coreOf x'} := by
  obtain ⟨ha, hb, D, hD⟩ := h
  obtain ⟨B⟩ := S.exists_dualBlowup (W.dual_interval.level (Ioo_subset_Icc_self hp.2))
  obtain ⟨P, hP, hup⟩ := B.exists_isSideDisc (W := W) ha (D := D) (by
    simpa only [IsLevelInterval.level_side, sub_eq_zero] using hD)
  obtain ⟨Q, hQ⟩ := (B.isRegularLevel hp hR).exists_low_or_high hP hup
  obtain ⟨U, f, hU, hdU, hf, hfs, hfi⟩ := B.exists_immersion
  have hΩ := B.isCompact_domain.isClosed
  have hupd : ∀ {Q : ℂ → ℂ}, IsSideDisc B.domain Q → ∀ s ∈ Icc (0 : ℝ) 1,
      upperRim Q s ∈ B.domain := fun {Q} hQ s hs => by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs
    · exact IsSideDisc.upperRim_zero Q ▸
        hΩ.frontier_subset (hQ.lower 1 (right_mem_Icc.2 zero_le_one))
    · exact IsSideDisc.upperRim_one Q ▸
        hΩ.frontier_subset (hQ.lower 0 (left_mem_Icc.2 zero_le_one))
    · exact interior_subset (hQ.upper s hs)
  have hmaps : MapsTo f (interior B.domain)
      {x | x ∉ coreCircle S.tube ∧ (S.map x).1 3 = p.2} := fun w hw => by
    rw [hf (interior_subset hw)]
    obtain ⟨h1, h2⟩ := B.mapsTo_trace hw
    exact ⟨h1, sub_eq_zero.1 h2⟩
  have hinj : InjOn f (interior B.domain) := fun a ha b hb e => by
    rw [hf (interior_subset ha), hf (interior_subset hb)] at e
    exact congrArg Subtype.val (B.isEmbedding_interior.injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) e)
  have hfr : MapsTo f (frontier B.domain) S.knot.1.sphereImage := fun w hw => by
    rw [hf (hΩ.frontier_subset hw)]
    rw [B.frontier_eq, mem_iUnion₂] at hw
    obtain ⟨u, hu, z, rfl⟩ := hw
    rw [B.toSphere_rim hu z (left_mem_Ico.2 one_pos), ← S.coreCircle_tube]
    exact ⟨u * z ^ S.framing, by simp⟩
  have key : ∀ σ : ℝ, σ ≠ 0 → ∀ {Q : ℂ → ℂ},
      IsLowDisc B.domain (fun z => σ * ((B.toSphere z).1 3 - p.1)) Q →
      ∃ x x', W.IsKnotArcEnds p x x' ∧ ∃ D : LevelDisc S.knot p.1,
        (∀ z ∈ halfCircle, 0 < z.im → σ * ((D.thick (z, 0)).1 3 - p.1) < 0) ∧
        D.disc ⊆ S.knot.1.sphereImage ∪ {z | (S.map z).1 3 = p.2} ∧
        D.ends = {S.coreOf x, S.coreOf x'} := fun σ hσ {Q} hQ => by
    have hup : ∀ s ∈ Icc (0 : ℝ) 1, (B.toSphere (upperRim Q s)).1 3 = p.1 := fun s hs =>
      sub_eq_zero.1 ((mul_eq_zero.1 (hQ.upper_eq s hs)).resolve_left hσ)
    obtain ⟨E, x, x', hx, hx', hE, e, e', hc, hc'⟩ :=
      B.exists_isTrivialArc (W := W) ha hQ.toIsSideDisc hup
    obtain ⟨D, hD, hsub, hends⟩ := SurgeryPair.exists_levelDisc_of_sheet (S := S)
      (fun t ht => W.deriv_height_ne_zero (ht.symm ▸ ha)) hR hσ hΩ ⟨U, hU, hdU, hfs, hfi⟩
      hmaps hinj hfr (P := Q)
      ⟨hQ.toIsSideDisc,
        fun s hs => by simpa [hf (hupd hQ.toIsSideDisc s hs)] using hQ.upper_eq s hs,
        fun s hs => by
          simpa [hf (hΩ.frontier_subset (hQ.lower s (Ioo_subset_Icc_self hs)))]
            using hQ.lower_neg s hs⟩
    refine ⟨x, x', ⟨hx, hx', ha, hb, E, ?_, e, e'⟩, D, hD, hsub, ?_⟩
    · simpa only [IsLevelInterval.level_side, sub_eq_zero] using hE
    · rw [hends, hf (hupd hQ.toIsSideDisc 0 (left_mem_Icc.2 zero_le_one)),
        hf (hupd hQ.toIsSideDisc 1 (right_mem_Icc.2 zero_le_one)), hc, hc']
  rcases hQ with hQ | hQ
  · obtain ⟨x, x', hx, D, hD, hsub, he⟩ := key 1 one_ne_zero (Q := Q) (by simpa using hQ)
    exact ⟨x, x', hx, D, Or.inl fun z hz him => by simpa using hD z hz him, hsub, he⟩
  · obtain ⟨x, x', hx, D, hD, hsub, he⟩ := key (-1) (by norm_num) (Q := Q) (by simpa using hQ)
    exact ⟨x, x', hx, D, Or.inr fun z hz him => by simpa using hD z hz him, hsub, he⟩

/-- At a regular pair of a window a trivial arc on the level of the dual knot gives the low kind or
the high one. -/
theorem hasLowDisc_or_hasHighDisc (hp : p ∈ W.pairs) (hR : S.IsRegularPair p)
    (h : W.HasKnotArc p) : S.HasLowDisc p.1 p.2 ∨ S.HasHighDisc p.1 p.2 := by
  obtain ⟨-, -, -, D, hD, hsub, -⟩ := h.exists_disc_with_ends hp hR
  exact hD.imp (fun h => ⟨D, h, hsub⟩) fun h => ⟨D, h, hsub⟩

end Canon.GordonLuecke.LevelWindow

end
