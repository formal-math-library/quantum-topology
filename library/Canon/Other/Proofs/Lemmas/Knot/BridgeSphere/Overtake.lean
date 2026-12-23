import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.OvertakeProfile
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.StrandPush

/-!
# The puncture overtakes the maximum

Where the knot rises from the puncture of an outer leaf into its clean near side, a finger of the
sphere is pushed along the strand to just past the first maximum. The knot keeps its maxima, the
sphere gains a saddle and a maximum, which cut the old summit off on a free leaf, and afterwards
the knot crosses the other way.

## Main statements

* `Canon.BridgeSphere.exists_overtake`: the overtaking.
-/

noncomputable section

open scoped ContDiff Topology RealInnerProductSpace
open Set Filter Function

namespace Canon.BridgeSphere

private abbrev E := EuclideanSpace ℝ (Fin 3)

private abbrev pr (i : Fin 3) : E →L[ℝ] ℝ := EuclideanSpace.proj i

variable {M : Knot} {φ φ' : AmbientIsotopy} {σ m : E} {D : Set E} {t : ℝ}

/-- The punctures are finitely many. -/
private lemma finite_punctures
    (ht : ∀ t, ‖M.curve t‖ = 1 → ⟪M.curve t, deriv M.curve t⟫ ≠ 0) :
    {x ∈ range M.curve | ‖x‖ = 1}.Finite := by
  have hc : IsCompact {u ∈ Icc (0 : ℝ) 1 | ‖M.curve u‖ = 1} :=
    isCompact_Icc.inter_right (isClosed_eq M.contDiff_curve.continuous.norm continuous_const)
  have hfin : {u ∈ Icc (0 : ℝ) 1 | ‖M.curve u‖ = 1}.Finite := by
    refine hc.finite (isDiscrete_iff_nhdsNE.2 fun z hz => ?_)
    have hd := (M.contDiff_curve.differentiable (by simp) z).hasDerivAt.norm_sq
    have := hd.eventually_ne (mul_ne_zero two_ne_zero (ht z hz.2)) (c := 1)
    exact inf_principal_eq_bot.2 (mem_of_superset this fun y hy h => hy (by simp [h.2]))
  refine (hfin.image M.curve).subset ?_
  rintro x ⟨⟨u, rfl⟩, hu⟩
  obtain ⟨s, hs, he⟩ := M.periodic_curve.exists_mem_Ico₀ one_pos u
  exact ⟨s, ⟨Ico_subset_Icc_self hs, by rwa [← he]⟩, he.symm⟩

/-- A small number keeps two values, the first outside a finite set, away from the rest of it. -/
private lemma eventually_gap {V : Set ℝ} (hV : V.Finite) {a : ℝ} (ha : a ∉ V) (b : ℝ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ v ∈ V, v ∉ Ioo (a - η) (a + η) ∧ v ∉ Ioo b (b + η) ∧
      v ∉ Ioo (b - η) b := by
  refine hV.eventually_all.2 fun v hv => ?_
  have h0 : Tendsto (fun η : ℝ => η) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id'.2 nhdsWithin_le_nhds
  have hva : 0 < |v - a| := abs_pos.2 (sub_ne_zero.2 fun e => ha (e ▸ hv))
  filter_upwards [h0.eventually (gt_mem_nhds hva),
    (if e : v = b then Eventually.of_forall fun η => Or.inl e else
      (h0.eventually (gt_mem_nhds (abs_pos.2 (sub_ne_zero.2 e)))).mono fun η hη => Or.inr hη :
      ∀ᶠ η in 𝓝[>] (0 : ℝ), v = b ∨ η < |v - b|)] with η h1 h2
  refine ⟨fun h => h1.not_gt (abs_lt.2 ⟨by linarith [h.1], by linarith [h.2]⟩), fun h => ?_,
    fun h => ?_⟩
  · rcases h2 with rfl | h2
    · exact lt_irrefl v h.1
    · exact h2.not_gt (abs_lt.2 ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩)
  · rcases h2 with rfl | h2
    · exact lt_irrefl v h.2
    · exact h2.not_gt (abs_lt.2 ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩)

/-- The lobe that a finger cuts off a leaf leaves a free leaf with the old summit. -/
private lemma exists_freeLeaf {c ε τ δ ρ r μ α : ℝ} {Φ : E → E} {W : Set E} {P d : ℝ × ℝ → ℝ}
    {Λ : ℝ → ℝ} (hs : IsStrandChart M φ c t ε τ δ ρ μ α Φ W P)
    (hf : IsStrandPush M φ t ε τ δ ρ r Φ P d φ' Λ)
    (hl : IsLeaf (directedHeight true φ) σ m D) (hσc : directedHeight true φ σ < c)
    (htD : M.curve t ∈ D) (hp : (range M.curve ∩ closure D).Subsingleton) {y₀ y₁ : ℝ × ℝ}
    (hy₀ : ‖y₀‖ < r) (hy₁ : ‖y₁‖ < r)
    (hcrit : sphereCritical (radialHeight φ') =
      sphereCritical (radialHeight φ) ∪ {strandPatch φ Φ P y₁, strandPatch φ Φ P y₀})
    (hc₁ : c < fingerFun M φ t ε μ P d y₁)
    (hm₁ : fingerFun M φ t ε μ P d y₁ < directedHeight true φ m) {O : Set (ℝ × ℝ)}
    (hO : IsOpen O) (hO0 : (0 : ℝ × ℝ) ∈ O) (hOy₀ : y₀ ∈ O) (hOr : closure O ⊆ Metric.ball 0 r)
    (hOfr : ∀ y ∈ closure O, y ∉ O →
      fingerFun M φ t ε μ P d y ≤ fingerFun M φ t ε μ P d y₁)
    (hOin : y₁ ∈ closure {y ∈ O | fingerFun M φ t ε μ P d y₁ < fingerFun M φ t ε μ P d y})
    (hOout : y₁ ∈ closure
      {y | y ∉ closure O ∧ fingerFun M φ t ε μ P d y₁ < fingerFun M φ t ε μ P d y}) :
    ∃ D₁, IsLeaf (directedHeight true φ') (strandPatch φ Φ P y₁) m D₁ ∧
      (∀ u, M.curve u ∉ closure D₁) ∧
      ((sphereCritical (radialHeight φ') ∩ D) \ {strandPatch φ Φ P y₁, m}).Subsingleton := by
  have hδ := hs.margin
  have hτ := hs.pos
  set j := strandPatch φ Φ P
  set S := strandColumn (-(2 * δ)) (τ + 2 * δ) r
  have hSW : S ⊆ W := fun p hpS => hs.column_subset (hf.column_subset hpS)
  have hrρ := hf.radius_lt
  set O' : Set E :=
    φ.toFun 1 ⁻¹' (Φ '' (W ∩ {p | foot p ∈ O ∧ p 2 ∈ Ioo (-(2 * δ)) (τ + 2 * δ)}))
  set Q : Set E := {p ∈ S | foot p ∈ closure O}
  have hO' : IsOpen O' := by
    refine IsOpen.preimage (φ.smooth_at 1).continuous (isOpen_iff_mem_nhds.2 ?_)
    rintro _ ⟨p, ⟨hpW, hpO⟩, rfl⟩
    have hd : ContDiffAt ℝ ∞ Φ p := hs.smooth.contDiffAt (hs.isOpen.mem_nhds hpW)
    set e : E ≃L[ℝ] E := ((fderiv ℝ Φ p).toLinearMap.linearEquivOfInjective
      (hs.injective_fderiv p hpW) rfl).toContinuousLinearEquiv
    have he : HasStrictFDerivAt Φ (e : E →L[ℝ] E) p :=
      (hd.hasStrictFDerivAt (by simp)).congr_fderiv (by ext v; rfl)
    rw [← he.map_nhds_eq_of_equiv]
    exact image_mem_map ((hs.isOpen.inter ((hO.preimage foot.continuous).inter
      (isOpen_Ioo.preimage (pr 2).continuous))).mem_nhds ⟨hpW, hpO⟩)
  have hQ : closure O' ⊆ φ.toFun 1 ⁻¹' (Φ '' Q) := by
    refine closure_minimal ?_ ((((isCompact_strandColumn _ _ r).inter_right
      (isClosed_closure.preimage foot.continuous)).image_of_continuousOn
        (hs.smooth.continuousOn.mono (inter_subset_left.trans hSW))).isClosed.preimage
          (φ.smooth_at 1).continuous)
    rintro x ⟨p, ⟨-, hpO, hp2⟩, e⟩
    exact ⟨p, ⟨⟨(mem_ball_zero_iff.1 (hOr (subset_closure hpO))).le, Ioo_subset_Icc_self hp2⟩,
      subset_closure hpO⟩, e⟩
  have hjO : ∀ y : ℝ × ℝ, ‖y‖ ≤ ρ → (j y ∈ O' ↔ y ∈ O) := fun y hy => by
    constructor
    · rintro ⟨p, ⟨hpW, hpO, -⟩, e⟩
      rwa [hs.foot_eq hy hpW e] at hpO
    · intro hyO
      refine ⟨graphLift P y, ⟨hs.column_subset (hs.graphLift_mem hy),
        (foot_graphLift P y).symm ▸ hyO, ?_⟩, (toFun_strandPatch y).symm⟩
      have := abs_lt.1 (hs.graph_lt y hy)
      rw [graphLift_apply_two]
      constructor <;> linarith
  have hjQ : ∀ y : ℝ × ℝ, ‖y‖ ≤ ρ → j y ∈ closure O' → y ∈ closure O := fun y hy h => by
    obtain ⟨p, ⟨hpS, hpO⟩, e⟩ := hQ h
    rwa [hs.foot_eq hy (hSW hpS) e] at hpO
  have hρ₀ : ‖y₀‖ ≤ ρ := hy₀.le.trans hrρ.le
  have hρ₁ : ‖y₁‖ ≤ ρ := hy₁.le.trans hrρ.le
  have hval : ∀ y : ℝ × ℝ, ‖y‖ ≤ ρ →
      directedHeight true φ' (j y) = fingerFun M φ t ε μ P d y :=
    fun y hy => hf.directedHeight_patch hs hy
  have hmC : m ∈ sphereCritical (radialHeight φ) := by
    have := (Set.ext_iff.1 hl.critical m).2 rfl
    rw [sphereCritical_directedHeight] at this
    exact this.1
  have hgm : directedHeight true φ' m = directedHeight true φ m := by
    rw [directedHeight, directedHeight,
      (hf.eventually_eq hs (hf.notMem_column_of_critical hs hmC)).eq_of_nhds]
  have hcont : ContinuousWithinAt j univ y₁ :=
    (hs.strandPatch_immersion hρ₁).1.continuousAt.continuousWithinAt
  have hin : j y₁ ∈ closure {x | ‖x‖ = 1 ∧ x ∈ O' ∧
      directedHeight true φ' (j y₁) < directedHeight true φ' x} := by
    refine closure_mono ?_ ((hcont.mono (subset_univ _)).mem_closure_image hOin)
    rintro _ ⟨y, ⟨hyO, hyF⟩, rfl⟩
    have hy : ‖y‖ ≤ ρ := (mem_ball_zero_iff.1 (hOr (subset_closure hyO))).le.trans hrρ.le
    exact ⟨hs.norm_strandPatch hy, (hjO y hy).2 hyO, by rwa [hval y hy, hval y₁ hρ₁]⟩
  have hout : j y₁ ∈ closure {x | ‖x‖ = 1 ∧ x ∉ closure O' ∧
      directedHeight true φ' (j y₁) < directedHeight true φ' x} := by
    refine closure_mono ?_ ((hcont.mono (subset_univ _)).mem_closure_image
      ((Metric.isOpen_ball (x := (0 : ℝ × ℝ)) (ε := ρ)).inter_closure
        ⟨mem_ball_zero_iff.2 (hy₁.trans hrρ), hOout⟩))
    rintro _ ⟨y, ⟨hyb, hyO, hyF⟩, rfl⟩
    have hy : ‖y‖ ≤ ρ := (mem_ball_zero_iff.1 hyb).le
    exact ⟨hs.norm_strandPatch hy, fun h => hyO (hjQ y hy h),
      by rwa [hval y hy, hval y₁ hρ₁]⟩
  have hcritD : sphereCritical (directedHeight true φ') ∩ D ⊆ {m, j y₁, j y₀} := by
    rintro x ⟨hx, hxD⟩
    rw [sphereCritical_directedHeight, hcrit] at hx
    rcases hx with hx | hx
    · left
      exact (Set.ext_iff.1 hl.critical x).1 ⟨by rwa [sphereCritical_directedHeight], hxD⟩
    · exact Or.inr hx
  obtain ⟨D₁, hD₁, hD₁D, hdisj⟩ := hl.exists_isLeaf_of_finger (contDiff_directedHeight true φ)
    (contDiff_directedHeight true φ') hσc (fun x hx => hf.eq_below hs hx) hO'
    (show c < directedHeight true φ' (j y₁) by rwa [hval y₁ hρ₁])
    (hs.mem_leaf hl hσc htD hρ₁)
    (by rw [sphereCritical_directedHeight, hcrit]; exact Or.inr (Or.inl rfl))
    ((hjO y₀ hρ₀).2 hOy₀)
    (show directedHeight true φ' (j y₁) < directedHeight true φ' m by rwa [hgm, hval y₁ hρ₁])
    (by rw [sphereCritical_directedHeight, hcrit]; exact Or.inl hmC)
    (fun h => by
      obtain ⟨p, ⟨hpS, -⟩, e⟩ := hQ h
      exact hf.notMem_column_of_critical hs hmC ⟨p, hpS, e⟩)
    hcritD (fun x hx hxc hxO => by
      obtain ⟨p, ⟨hpS, hpO⟩, e⟩ := hQ hxc
      obtain ⟨y, hy, rfl⟩ := hs.exists_strandPatch_eq hrρ.le hx ⟨p, hpS, e⟩
      rw [hval y (hy.trans hrρ.le), hval y₁ hρ₁]
      exact hOfr y (hs.foot_eq (hy.trans hrρ.le) (hSW hpS) e ▸ hpO)
        fun hyO => hxO ((hjO y (hy.trans hrρ.le)).2 hyO)) hin hout
  refine ⟨D₁, hD₁, fun u hu => ?_, (subsingleton_singleton (a := j y₀)).anti ?_⟩
  · have e : M.curve u = M.curve t :=
      hp ⟨mem_range_self u, closure_mono hD₁D hu⟩ ⟨mem_range_self t, subset_closure htD⟩
    refine disjoint_left.1 hdisj hu ?_
    rw [e, ← hs.strandPatch_zero]
    exact (hjO 0 (by simpa using hs.radius.le)).2 hO0
  · rintro x ⟨hx, hxn⟩
    rw [← sphereCritical_directedHeight true φ'] at hx
    rcases hcritD hx with e | e | e
    exacts [absurd (Or.inr e) hxn, absurd (Or.inl e) hxn, e]

/-- When the only puncture of an outer leaf does not cross alike and the near side is clean, a
finger along the rising strand makes the puncture overtake the maximum: nothing changes at or
below a level `c` over the saddle, no maximum of the knot and at most two critical points are
gained, the old summit lies on a free leaf, and the knot now crosses alike. -/
theorem exists_overtake (h : IsPosition M φ)
    (ht : ∀ u, ‖M.curve u‖ = 1 → ⟪M.curve u, deriv M.curve u⟫ ≠ 0)
    (hl : IsLeaf (directedHeight true φ) σ m D) (ho : IsOuter true φ σ D)
    (hcl : IsCleanInside true φ σ D) (hp : (range M.curve ∩ closure D).Subsingleton)
    (htD : M.curve t ∈ closure D) (hbad : ¬ CrossesAlike M φ σ t) :
    ∃ φ' σ₁ m₁ D₁ c, IsPosition M φ' ∧
      (sphereCritical (radialHeight φ')).ncard ≤ (sphereCritical (radialHeight φ)).ncard + 2 ∧
      maxima φ' M ≤ maxima φ M ∧
      directedHeight true φ σ < c ∧ c < directedHeight true φ' σ₁ ∧
      (∀ x, directedHeight true φ x ≤ c → directedHeight true φ' x = directedHeight true φ x) ∧
      (∀ x, c < directedHeight true φ x → c < directedHeight true φ' x) ∧
      IsLeaf (directedHeight true φ') σ₁ m₁ D₁ ∧ (∀ u, M.curve u ∉ closure D₁) ∧
      ((sphereCritical (radialHeight φ') ∩ D) \ {σ₁, m₁}).Subsingleton ∧
      CrossesAlike M φ' σ t := by
  have htD' : M.curve t ∈ D := h.curve_mem_of_mem_closure hl htD
  obtain ⟨hn, hσt⟩ := hl.of_mem htD'
  set g := directedHeight true φ with hg_def
  set c := (g σ + g (M.curve t)) / 2
  have hσc : g σ < c := by simp only [c]; linarith
  have hct : c < g (M.curve t) := by simp only [c]; linarith
  obtain ⟨ε, τ, δ, ρ, μ, α, Φ, W, P, hs⟩ := exists_strandChart h ht hl ho hcl hp htD hbad hct
  set Z := strandHeight M φ t ε with hZ_def
  have hε := hs.sign_sq
  have hτ := hs.pos
  have hZ0 : Z 0 = g (M.curve t) := by simp [hZ_def, strandHeight, hg_def]
  have hZ0τ : Z 0 < Z τ :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 τ) (contDiff_strandHeight M φ t ε).continuous.continuousOn
      (fun s hs' => by rw [interior_Icc] at hs'; exact hs.rises s ⟨hs'.1.le, hs'.2⟩)
      (left_mem_Icc.2 hτ.le) (right_mem_Icc.2 hτ.le) hτ
  -- the values to be avoided
  set V := g '' (sphereCritical (radialHeight φ) ∪
    ({x ∈ range M.curve | ‖x‖ = 1} \ {M.curve t}))
  have hV : V.Finite := ((h.morse.finite_sphereCritical (contDiff_radialHeight φ)).union
    ((finite_punctures ht).subset sdiff_subset)).image g
  have hto : ∀ {x y : E}, g x = g y → radialHeight φ x = radialHeight φ y := fun {x y} e => by
    simpa [hg_def, directedHeight, sign] using e
  have hVne : Z 0 ∉ V := by
    rintro ⟨x, hx | hx, e⟩
    · exact h.regular t hn x hx (hto (e.trans hZ0))
    · exact hx.2 (h.injOn_punctures hx.1 ⟨mem_range_self t, hn⟩ (hto (e.trans hZ0)))
  have hVC : ∀ x ∈ sphereCritical (radialHeight φ), g x ∈ V :=
    fun x hx => mem_image_of_mem g (Or.inl hx)
  have hmC : m ∈ sphereCritical (radialHeight φ) := by
    have := (Set.ext_iff.1 hl.critical m).2 rfl
    rw [sphereCritical_directedHeight] at this
    exact this.1
  have hgm : Z 0 < g m := by
    rw [hZ0]
    exact (hl.le_summit (contDiff_directedHeight true φ) htD).lt_of_ne fun e =>
      h.regular t hn m hmC (hto e.symm)
  obtain ⟨η, hηV, hη0, hηb⟩ := ((eventually_gap hV hVne (Z τ)).and (Ioo_mem_nhdsGT
    (lt_min (lt_min hs.margin hs.radius) (lt_min (lt_min (show 0 < Z 0 - c by linarith)
      (show 0 < g m - Z 0 by linarith)) (show 0 < (Z τ - Z 0) / 2 by linarith))))).exists
  simp only [lt_min_iff] at hηb
  obtain ⟨⟨hηδ, hηρ⟩, ⟨hηc, hηm⟩, hηZ⟩ := hηb
  obtain ⟨d, r, y₀, y₁, O, F, hr0, hrη, hds, hdr, hF, hd0, hd0', hF0, hwin, hFcrit, -, hy₀, hy₁,
    hnd, hFy₀, hFy₁, hO, hO0, hOy₀, -, hOr, hOfr, hOin, hOout⟩ :=
    exists_overtakeProfile (contDiff_strandHeight M φ t ε) hτ hs.rises hs.top hs.top_neg hs.tilt
      hs.smooth_graph hs.graph_zero hs.fderiv_graph hs.slope_pos hη0
  simp only [zero_add] at hd0 hd0' hwin hF
  change F = fingerFun M φ t ε μ P d at hF
  subst hF
  obtain ⟨φ', Λ, hf⟩ := hs.exists_push hr0 (hrη.trans hηρ) hds hdr
    fun y hy => Icc_subset_Icc (by linarith) (by linarith) (hwin y hy)
  -- the slope of the height of the knot
  set f := fun u => radialHeight φ (M.curve u)
  have hZd : ∀ v, deriv Z v = -ε * deriv f (t + ε * v) := fun v => by
    rw [show Z = fun v => -f (t + ε * v) from funext fun v => by
      simp [hZ_def, strandHeight, directedHeight, sign, f]]
    exact (((((contDiff_radialHeight φ).comp M.contDiff_curve).differentiable (by simp)
      _).hasDerivAt.comp v (((hasDerivAt_id' v).const_mul ε).const_add t)).fun_neg.congr_deriv
        (by simp [f, Function.comp_def]; ring)).deriv
  have hB : deriv f t * deriv f (t + ε * d 0) < 0 := by
    have h1 := hs.rises 0 ⟨le_rfl, hτ⟩
    rw [hZd, mul_zero, add_zero] at h1
    rw [hZd] at hd0'
    have h2 := mul_neg_of_pos_of_neg h1 hd0'
    rwa [show -ε * deriv f t * (-ε * deriv f (t + ε * d 0)) =
      (ε * ε) * (deriv f t * deriv f (t + ε * d 0)) by ring, hε, one_mul] at h2
  have hslope : deriv f (t + ε * d 0) ≠ 0 := fun e => by
    rw [e, mul_zero] at hB; exact lt_irrefl _ hB
  obtain ⟨hpos, hmax⟩ := hf.isPosition hs h hy₀.le hy₁.le hFcrit hnd hslope hVC
    (fun x hxr hx hne => mem_image_of_mem g (Or.inr ⟨⟨hxr, hx⟩, hne⟩))
    (fun hv => (hηV _ hv).2.1 hFy₀) (fun hv => (hηV _ hv).1 hFy₁)
    (fun hv => (hηV _ hv).2.2 hF0)
    (fun e => by linarith [hFy₀.1, hFy₁.2]) (fun e => by linarith [hFy₀.1, hF0.2])
    (fun e => by linarith [hF0.1, hFy₁.2])
  have hcrit := hf.sphereCritical_eq hs hy₀.le hy₁.le hFcrit
  obtain ⟨D₁, hD₁, hfree, hsub⟩ := exists_freeLeaf hs hf hl hσc htD' hp hy₀ hy₁ hcrit
    (show c < fingerFun M φ t ε μ P d y₁ by linarith [hFy₁.1])
    (show fingerFun M φ t ε μ P d y₁ < g m by linarith [hFy₁.2]) hO hO0 hOy₀ hOr hOfr hOin hOout
  refine ⟨φ', strandPatch φ Φ P y₁, m, D₁, c, hpos, ?_, hmax, hσc, ?_,
    fun x hx => hf.eq_below hs hx, fun x hx => hf.lt_above hs hx, hD₁, hfree, hsub, ?_⟩
  · rw [hcrit]
    exact (ncard_union_le _ _).trans (add_le_add le_rfl
      ((ncard_insert_le _ _).trans (by simp)))
  · rw [hf.directedHeight_patch hs (hy₁.le.trans (hrη.trans hηρ).le)]
    linarith [hFy₁.1]
  · -- the knot crosses the other way
    have hev : radialHeight φ' =ᶠ[𝓝 σ] radialHeight φ := by
      filter_upwards [(contDiff_directedHeight true φ).continuous.continuousAt.eventually
        (gt_mem_nhds hσc)] with x hx
      simpa [directedHeight, sign] using hf.eq_below hs hx.le
    have hA : deriv (fun u => ‖M.curve u‖ ^ 2) t ≠ 0 := by
      rw [((M.contDiff_curve.differentiable (by simp) t).hasDerivAt.norm_sq).deriv]
      exact mul_ne_zero two_ne_zero (ht t hn)
    have hne0 : deriv f t ≠ 0 := h.deriv_ne_zero t hn
    unfold CrossesAlike at hbad ⊢
    rw [hf.deriv_puncture hs, RisesOutward, hev.fderiv_eq, ← RisesOutward]
    set A := deriv (fun u => ‖M.curve u‖ ^ 2) t
    have hpr : A * deriv f t * (A * (deriv f (t + ε * d 0) * deriv Λ 0)) < 0 := by
      rw [show A * deriv f t * (A * (deriv f (t + ε * d 0) * deriv Λ 0)) =
        A * A * deriv Λ 0 * (deriv f t * deriv f (t + ε * d 0)) by ring]
      exact mul_neg_of_pos_of_neg (mul_pos (mul_self_pos.2 hA) (hf.deriv_pos 0)) hB
    rcases mul_neg_iff.1 hpr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact iff_of_false h2.not_gt fun hR => hbad (iff_of_true h1 hR)
    · exact iff_of_true h2 (by_contra fun hR => hbad (iff_of_false h1.not_gt hR))

end Canon.BridgeSphere

end
