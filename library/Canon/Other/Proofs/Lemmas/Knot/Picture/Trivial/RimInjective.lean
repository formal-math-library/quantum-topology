import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Branch
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.RegularFibre

/-!
# Rims free of crossings about places of regular points

Over a place of regular points, where stopping projected slices turn back and two projected
branches have contact of finite order, arbitrarily small circles about the place carry no crossing
of the slice, also at the nearby times: each point over the place has a short branch.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} (T : LinkCobordism L₀ L₁) {x : ℝ × ℝ} {t : ℝ} {p : SpaceTime}

/-- Every regular point of the surface where a stopping projected slice turns
back has a branch, as short as desired. -/
theorem exists_branch (hp : p ∈ T.carrier)
    (hreg : ¬ T.IsCriticalPoint p)
    (hcusp : ∀ c, T.IsLevelCurveAt p 2 c → shadowPoint (deriv c 0) = 0 →
      shadowPoint (iteratedDeriv 2 c 0) ≠ 0) (hpt : p.2 = t) (hpx : shadowPoint p = x) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ b : T.Branch x t, (∀ s ∈ Icc (-b.width) b.width, |b.curve s 2 - p.1 2| < ε) ∧
      ∀ᶠ y in 𝓝[T.carrier] p, y.2 = t → ∃ s ∈ Icc (-b.width) b.width, b.curve s = y.1 := by
  subst hpt
  obtain ⟨f, hf, hf0, hne, hmem, hcov, hnc⟩ := T.exists_levelParam hp hreg
  set c : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => f (p.2, s)
  have hlim : Tendsto (fun s : ℝ => (p.2, s)) (𝓝 0) (𝓝 (p.2, 0)) :=
    Continuous.tendsto' (by fun_prop) 0 (p.2, 0) rfl
  have hd : ∀ {s : ℝ}, ContDiffAt ℝ ∞ f (p.2, s) →
      HasDerivAt c (partialParam f (p.2, s)) s := fun hs =>
    (hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
  have hc : ∀ᶠ s in 𝓝 0, ContDiffAt ℝ ∞ c s := (hlim.eventually hf).mono fun s hs =>
    hs.comp s (contDiff_const.prodMk contDiff_id).contDiffAt
  have hc0 : c 0 = p.1 := hf0
  have hd0 : deriv c 0 ≠ 0 := by rw [(hd hf.self_of_nhds).deriv]; exact hne
  have hdcont : ContinuousAt (deriv c) 0 :=
    (((hc.self_of_nhds.of_le (m := 1) (by simp)).fderiv_right (m := 0) le_rfl).continuousAt
      |>.clm_apply continuousAt_const)
  -- the distance from the place changes monotonically on either side
  set P : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3))
  have hdiff : ∀ᶠ s in 𝓝 0, HasDerivAt c (deriv c s) s :=
    hc.mono fun s hs => (hs.differentiableAt (by simp)).hasDerivAt
  have hsecond : HasDerivAt (fun s => P (deriv c s)) (P (iteratedDeriv 2 c 0)) 0 := by
    have h2 : HasDerivAt (deriv c) (iteratedDeriv 2 c 0) 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact ((((hc.self_of_nhds.of_le (m := 2) (by
        simpa using WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞))))).fderiv_right (m := 1)
          (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by simp)).hasDerivAt
    exact P.hasFDerivAt.comp_hasDerivAt 0 h2
  have hor : P (deriv c 0) ≠ 0 ∨ P (iteratedDeriv 2 c 0) ≠ 0 := by
    refine or_iff_not_imp_left.2 fun h => ?_
    have hcd : ContDiffAt ℝ ∞ (fun s => (c s, p.2)) 0 := hc.self_of_nhds.prodMk contDiffAt_const
    have hlev := T.isLevelCurveAt_of_slice (t := p.2) hc.self_of_nhds hd0
      ((hlim.eventually hmem).mono fun s hs => hs (T.mem_slab p hp)) 2
    rw [show (c 0, p.2) = p from Prod.ext hc0 rfl] at hlev
    have h' := hcusp _ hlev (by
      rw [((hd hf.self_of_nhds).prodMk (hasDerivAt_const (0 : ℝ) p.2)).deriv,
        ← (hd hf.self_of_nhds).deriv]
      exact not_not.1 h)
    intro h0
    refine h' ?_
    show P (ContinuousLinearMap.fst ℝ _ ℝ (iteratedDeriv 2 (fun s => (c s, p.2)) 0)) = 0
    rw [← map_iteratedDeriv _ hcd]
    exact h0
  have hsign : ∀ᶠ s in 𝓝 0, s ≠ 0 → 0 < s * deriv (fun u => distSq x (c u)) s := by
    have h := eventually_mul_radialDeriv_pos (γ := fun s => P (c s) - x)
      (γ' := fun s => P (deriv c s))
      (hdiff.mono fun s hs => (P.hasFDerivAt.comp_hasDerivAt s hs).sub_const x) hsecond
      (sub_eq_zero.2 (by rw [hc0]; exact hpx)) hor
    rw [eventually_nhdsWithin_iff] at h
    filter_upwards [h, hdiff] with s hs hsd hs0
    have h₁ := (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt s
      hsd).sub_const x.1).pow 2
    have h₂ := (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt s
      hsd).sub_const x.2).pow 2
    have h₃ : deriv (fun u => distSq x (c u)) s = _ := (h₁.fun_add h₂).deriv
    rw [h₃]
    have := hs hs0
    simp [P] at this ⊢
    linarith
  have hheight : ∀ᶠ s in 𝓝 0, |c s 2 - p.1 2| < ε := by
    have : ContinuousAt (fun s => |c s 2 - p.1 2|) 0 :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousAt.comp
        hc.self_of_nhds.continuousAt).sub continuousAt_const).abs
    exact this.eventually (gt_mem_nhds (by simpa [hc0] using hε))
  -- an injective stretch
  obtain ⟨i, hi⟩ : ∃ i, deriv c 0 i ≠ 0 := not_forall.1 fun h => hd0 (by ext i; simpa using h i)
  have hne' : ∀ᶠ s in 𝓝 0, deriv c s i ≠ 0 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.comp hdcont).eventually_ne hi
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hc.and ((hlim.eventually
    (hmem.eventually_nhds.and hnc)).and (hsign.and (hheight.and hne'))))
  have hin : ∀ s ∈ Icc (-(δ / 2)) (δ / 2), _ := fun s hs => hball (show s ∈ Metric.ball 0 δ by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  refine ⟨⟨c, δ / 2, half_pos hδ, by rw [hc0]; exact hpx, fun s hs => (hin s hs).1,
    fun s hs h => (hin s hs).2.2.2.2 (by rw [h]; rfl), fun s hs => ?_, fun a ha b hb hab => ?_,
    fun s hs => (hin s hs).2.2.1, fun s hs _ => ((hin s hs).2.1.2 (T.mem_slab p hp)).1⟩,
    fun s hs => (hin s hs).2.2.2.1, ?_⟩
  · exact ((Continuous.tendsto' (f := fun u : ℝ => (p.2, u)) (by fun_prop) s _ rfl).eventually
      (hin s hs).2.1.1).mono fun u hu => hu (T.mem_slab p hp)
  · by_contra hne
    wlog hlt : a < b generalizing a b
    · exact this b hb a ha hab.symm (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
    have hdi : ∀ s ∈ Icc a b, HasDerivAt (fun u => c u i) (deriv c s i) s := fun s hs =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt s
        (((hin s ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩).1.differentiableAt (by simp)).hasDerivAt)
    obtain ⟨s, hs, h0⟩ := exists_hasDerivAt_eq_zero hlt
      (fun s hs => (hdi s hs).continuousAt.continuousWithinAt) (by rw [hab])
      fun s hs => hdi s (Ioo_subset_Icc_self hs)
    exact (hin s ⟨ha.1.trans hs.1.le, hs.2.le.trans hb.2⟩).2.2.2.2 h0
  · filter_upwards [hcov (δ / 2) (half_pos hδ)] with y ⟨s, hs, hsy⟩ hyt
    exact ⟨s, ⟨(abs_lt.1 hs).1.le, (abs_lt.1 hs).2.le⟩, by rw [← hsy, hyt]⟩

/-- Over a place of regular points, where stopping projected slices turn back and branches have
contact of finite order, arbitrarily small circles carry no crossing of the slices at any nearby
time. -/
theorem frequently_rim_injective
    (hcontact : ∀ p q c d, T.IsLevelCurveAt p 3 c → T.IsLevelCurveAt q 3 d → p ≠ q →
      p.2 = q.2 → shadowPoint p = shadowPoint q →
        ∃ j, 1 ≤ j ∧ j ≤ 3 ∧
          shadowPoint (iteratedDeriv j c 0) ≠ shadowPoint (iteratedDeriv j d 0))
    (hreg : ∀ p ∈ T.carrier, p.2 = t → shadowPoint p = x → ¬ T.IsCriticalPoint p)
    (hcusp : ∀ p ∈ T.carrier, p.2 = t → shadowPoint p = x → ∀ c, T.IsLevelCurveAt p 2 c →
      shadowPoint (deriv c 0) = 0 → shadowPoint (iteratedDeriv 2 c 0) ≠ 0) :
    ∃ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ τ in 𝓝 t, ∀ p ∈ T.carrier, ∀ q ∈ T.carrier, p.2 = τ →
      (p.1 0 - x.1) ^ 2 + (p.1 1 - x.2) ^ 2 = r ^ 2 → p.2 = q.2 → shadowPoint p = shadowPoint q →
        p = q := by
  have hfin := T.finite_fibre hreg hcusp
  obtain ⟨ε, hε, hgap⟩ := T.exists_gap hfin
  have := hfin.fintype
  choose B hB hBcov using fun p : T.fibre x t => T.exists_branch p.2.1
    (hreg p.1 p.2.1 p.2.2.1 p.2.2.2) (hcusp p.1 p.2.1 p.2.2.1 p.2.2.2) p.2.2.1 p.2.2.2 hε
  have hnear := T.eventually_near_fibre _ fun p => eventually_nhdsWithin_iff.1 (hBcov p)
  refine (T.frequently_rim_clean hcontact B ?_ fun i j s hs u hu e => .inl ?_).mono
    fun r hr => hr.mono fun τ hτ => hτ.2
  · filter_upwards [hnear] with r hr y hy hyt hd
    obtain ⟨i, hi⟩ := hr.self_of_nhds y hy hyt (le_of_eq hd)
    exact ⟨i, hi hy hyt⟩
  · by_contra hne
    have h₁ := abs_lt.1 (hB i s hs)
    have h₂ := abs_lt.1 (hB j u hu)
    have h₃ := hgap i.1 i.2 j.1 j.2 fun h => hne (Subtype.ext h)
    rw [e] at h₁
    rcases lt_abs.1 h₃ with h | h <;> linarith

end Canon.LinkCobordism
