import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.ShiftLimits

/-!
# General position survives small shifts

Where the picture of a slice is in general position over a closed set of the plane, so are those
of the slices at nearby times of every surface got by a small shift.

## Main results

* `LinkCobordism.IsGenericOver.exists_stable`.
-/

noncomputable section

open Set Filter Function Metric
open scoped Topology

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {t : ℝ} {U : Set (ℝ × ℝ)}

/-- General position over a closed set is kept at nearby times under small shifts. -/
theorem IsGenericOver.exists_stable (hU : IsClosed U) (h : T.IsGenericOver t U) :
    ∃ ε > 0, ∀ w, IsSmallShift ε w → ∀ T' : LinkCobordism L₀ L₁,
      T'.carrier = (fun q => q + w q) '' T.carrier → ∀ τ, |τ - t| ≤ ε → T'.IsGenericOver τ U := by
  by_contra hne
  push Not at hne
  choose w hw T' hT' τ hτ hbad using fun m : ℕ => hne ((m : ℝ) + 1)⁻¹ (by positivity)
  set δ : ℕ → ℝ := fun m => ((m : ℝ) + 1)⁻¹
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa [δ, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨h1, h2, h3⟩ := h
  -- limits of moved points over the set
  have hlimit : ∀ {φ : ℕ → ℕ}, StrictMono φ → ∀ {x : ℕ → SpaceTime} {p : SpaceTime},
      (∀ m, x m ∈ T.carrier) → Tendsto x atTop (𝓝 p) →
      (∀ m, (x m + w (φ m) (x m)).2 = τ (φ m)) →
      (∀ m, shadowPoint (x m + w (φ m) (x m)) ∈ U) →
      p ∈ {p ∈ T.carrier | p.2 = t ∧ shadowPoint p ∈ U} ∧
        ∀ v ∈ tangentSpan T.carrier p, shadowTime v = 0 → v = 0 := by
    intro φ hφ x p hx hxp hxt hxU
    have hy := tendsto_add_shift (fun m => hw (φ m)) (hδ.comp hφ.tendsto_atTop) hxp
    have hp : p ∈ {p ∈ T.carrier | p.2 = t ∧ shadowPoint p ∈ U} := by
      refine ⟨T.isCompact.isClosed.mem_of_tendsto hxp (Eventually.of_forall hx),
        tendsto_nhds_unique (((continuous_snd.tendsto p).comp hy).congr fun m => hxt m) ?_,
        hU.mem_of_tendsto (((shadowTime.continuous.fst).tendsto p).comp hy)
          (Eventually.of_forall fun m => by simpa using hxU m)⟩
      exact tendsto_iff_norm_sub_tendsto_zero.2
        (squeeze_zero (fun _ => norm_nonneg _) (fun m => by simpa using hτ (φ m))
          (hδ.comp hφ.tendsto_atTop))
    exact ⟨hp, (hasNoVerticalTangent_iff T).1 (h1 p hp).2⟩
  -- near a point over the set the moved surface meets each vertical line once
  have hinj : ∀ {φ : ℕ → ℕ}, StrictMono φ → ∀ {x y : ℕ → SpaceTime} {p : SpaceTime},
      (∀ m, x m ∈ T.carrier) → (∀ m, y m ∈ T.carrier) → Tendsto x atTop (𝓝 p) →
      Tendsto y atTop (𝓝 p) → (∀ v ∈ tangentSpan T.carrier p, shadowTime v = 0 → v = 0) →
      (∀ m, shadowTime (x m + w (φ m) (x m)) = shadowTime (y m + w (φ m) (y m))) →
      ∃ m, x m = y m := by
    intro φ hφ x y p hx hy hxp hyp hv heq
    obtain ⟨r, hr, hev⟩ := T.eventually_injOn shadowTime (fun m => hw (φ m))
      (hδ.comp hφ.tendsto_atTop) (T.isCompact.isClosed.mem_of_tendsto hxp (Eventually.of_forall hx))
      hv
    obtain ⟨m, hm, hxm, hym⟩ := (hev.and ((hxp.eventually (ball_mem_nhds p hr)).and
      (hyp.eventually (ball_mem_nhds p hr)))).exists
    exact ⟨m, hm ⟨hx m, hxm⟩ ⟨hy m, hym⟩ (heq m)⟩
  have key : ∀ m, ¬ (_ ∧ _ ∧ _) := hbad
  simp only [not_and_or] at key
  rcases frequently_or_distrib.1 (Frequently.of_forall (f := atTop) key) with hfr | hfr
  · obtain ⟨φ, hφ, hb⟩ := extraction_of_frequently_atTop hfr
    simp only [not_forall, exists_prop] at hb
    choose y hy hyb using hb
    choose x hx hxy using fun m => (hT' (φ m)).subset (hy m).1
    replace hxy : ∀ m, x m + w (φ m) (x m) = y m := hxy
    obtain ⟨p, -, ψ, hψ, hlim⟩ := T.isCompact.tendsto_subseq hx
    have hw' := fun m => hw (φ (ψ m))
    have hδ' := hδ.comp (hφ.comp hψ).tendsto_atTop
    obtain ⟨hp, hv⟩ := hlimit (hφ.comp hψ) (fun m => hx (ψ m)) hlim
      (fun m => (congrArg Prod.snd (hxy (ψ m))).trans (hy (ψ m)).2.1)
      (fun m => by
        show shadowPoint (x (ψ m) + w (φ (ψ m)) (x (ψ m))) ∈ U
        rw [hxy (ψ m)]
        exact (hy (ψ m)).2.2)
    obtain ⟨m, ⟨v, hv', hv2⟩, hm⟩ := ((T.eventually_not_horizontal hw' hδ' (fun m => hx (ψ m))
      hlim (h1 p hp).1).and (T.eventually_forall_eq_zero (f := fun _ => shadowTime)
      continuous_const hw' hδ' (fun m => hx (ψ m)) hlim hv)).exists
    simp only [hxy (ψ m), ← hT' (φ (ψ m))] at hv' hm
    exact hyb (ψ m) ⟨fun hc => hv2 (hc.2 v hv'), (hasNoVerticalTangent_iff _).2 hm⟩
  rcases frequently_or_distrib.1 hfr with hfr | hfr
  · obtain ⟨φ, hφ, hb⟩ := extraction_of_frequently_atTop hfr
    simp only [CrossesAt, not_forall, not_or, exists_prop] at hb
    choose a ha b hb' hab hne u hu v hv hu2 hv2 hcr hu0 hv0 using hb
    choose x hx hxy using fun m => (hT' (φ m)).subset (ha m).1
    choose y hy hyy using fun m => (hT' (φ m)).subset (hb' m).1
    replace hxy : ∀ m, x m + w (φ m) (x m) = a m := hxy
    replace hyy : ∀ m, y m + w (φ m) (y m) = b m := hyy
    obtain ⟨⟨p, q, u₀, v₀⟩, hmem, ψ, hψ, hlim⟩ :=
      ((T.isCompact.prod (T.isCompact.prod
        ((isCompact_sphere (0 : SpaceTime) 1).prod (isCompact_sphere (0 : SpaceTime) 1))))
        ).tendsto_subseq (x := fun m => (x m, y m, ‖u m‖⁻¹ • u m, ‖v m‖⁻¹ • v m)) fun m =>
          ⟨hx m, hy m, by simp [norm_smul, norm_ne_zero_iff.2 (hu0 m)],
            by simp [norm_smul, norm_ne_zero_iff.2 (hv0 m)]⟩
    obtain ⟨-, -, hu₁, hv₁⟩ := hmem
    have lx := hlim.fst_nhds
    have ly := hlim.snd_nhds.fst_nhds
    have lu := hlim.snd_nhds.snd_nhds.fst_nhds
    have lv := hlim.snd_nhds.snd_nhds.snd_nhds
    have hw' := fun m => hw (φ (ψ m))
    have hδ' := hδ.comp (hφ.comp hψ).tendsto_atTop
    obtain ⟨hp, hpv⟩ := hlimit (hφ.comp hψ) (fun m => hx (ψ m)) lx
      (fun m => (congrArg Prod.snd (hxy (ψ m))).trans (ha (ψ m)).2.1)
      (fun m => by
        show shadowPoint (x (ψ m) + w (φ (ψ m)) (x (ψ m))) ∈ U
        rw [hxy (ψ m)]
        exact (ha (ψ m)).2.2)
    obtain ⟨hq, -⟩ := hlimit (hφ.comp hψ) (fun m => hy (ψ m)) ly
      (fun m => (congrArg Prod.snd (hyy (ψ m))).trans (hb' (ψ m)).2.1)
      (fun m => by
        show shadowPoint (y (ψ m) + w (φ (ψ m)) (y (ψ m))) ∈ U
        rw [hyy (ψ m)]
        exact (hb' (ψ m)).2.2)
    have hst : ∀ m, shadowTime (x (ψ m) + w (φ (ψ m)) (x (ψ m))) =
        shadowTime (y (ψ m) + w (φ (ψ m)) (y (ψ m))) := fun m => by
      simp only [hxy, hyy, shadowTime_apply, hab (ψ m), (ha (ψ m)).2.1, (hb' (ψ m)).2.1]
    have hpq : p ≠ q := by
      rintro rfl
      obtain ⟨m, hm⟩ := hinj (hφ.comp hψ) (fun m => hx (ψ m)) (fun m => hy (ψ m)) lx ly hpv hst
      exact hne (ψ m) ((hxy (ψ m)).symm.trans
        ((congrArg (fun q => q + w (φ (ψ m)) q) hm).trans (hyy (ψ m))))
    have hshadow : shadowPoint p = shadowPoint q := congrArg Prod.fst (tendsto_nhds_unique
      (((shadowTime.continuous.tendsto p).comp (tendsto_add_shift hw' hδ' lx)).congr hst)
      ((shadowTime.continuous.tendsto q).comp (tendsto_add_shift hw' hδ' ly)))
    have tan : ∀ {z : ℕ → SpaceTime} {c : ℕ → SpaceTime} {d : SpaceTime} {s : SpaceTime},
        (∀ m, z m ∈ T.carrier) → Tendsto (fun m => z (ψ m)) atTop (𝓝 s) →
        (∀ m, c m ∈ tangentSpan (T' (φ m)).carrier (z m + w (φ m) (z m))) →
        (∀ m, (c m).2 = 0) → Tendsto (fun m => ‖c (ψ m)‖⁻¹ • c (ψ m)) atTop (𝓝 d) →
        d ∈ tangentSpan T.carrier s ∧ d.2 = 0 := fun {z c d s} hz hzs hc hc2 hd =>
      ⟨T.mem_tangentSpan_of_tendsto_shift hw' hδ' (fun m => hz (ψ m)) hzs
          (Eventually.of_forall fun m => by
            rw [← hT' (φ (ψ m))]
            exact Submodule.smul_mem _ _ (hc (ψ m))) hd,
        tendsto_nhds_unique ((continuous_snd.tendsto d).comp hd)
          (tendsto_const_nhds.congr fun m => by simp [hc2 (ψ m)])⟩
    obtain ⟨hu', hu₀2⟩ := tan hx lx (fun m => (hxy m).symm ▸ hu m) hu2 lu
    obtain ⟨hv', hv₀2⟩ := tan hy ly (fun m => (hyy m).symm ▸ hv m) hv2 lv
    have hc0 : Link.planeCross (shadowPoint u₀) (shadowPoint v₀) = 0 := by
      refine tendsto_nhds_unique ((Continuous.tendsto (f := fun z : SpaceTime × SpaceTime =>
        Link.planeCross (shadowPoint z.1) (shadowPoint z.2)) (by
          unfold Link.planeCross shadowPoint; fun_prop) (u₀, v₀)).comp (lu.prodMk_nhds lv)) ?_
      refine tendsto_const_nhds.congr fun m => ?_
      have := hcr (ψ m)
      simp only [Link.planeCross, shadowPoint, Function.comp_apply, Prod.smul_fst,
        PiLp.smul_apply, smul_eq_mul] at this ⊢
      linear_combination (-(‖u (ψ m)‖⁻¹ * ‖v (ψ m)‖⁻¹)) * this
    rcases h2 p hp q hq hshadow hpq u₀ hu' v₀ hv' hu₀2 hv₀2 hc0 with e | e
    · simp [e] at hu₁
    · simp [e] at hv₁
  · obtain ⟨φ, hφ, hb⟩ := extraction_of_frequently_atTop hfr
    simp only [not_forall, not_or, exists_prop] at hb
    choose a ha b hb' c hc hab hac hne₁ hne₂ hne₃ using hb
    choose x hx hxy using fun m => (hT' (φ m)).subset (ha m).1
    choose y hy hyy using fun m => (hT' (φ m)).subset (hb' m).1
    replace hxy : ∀ m, x m + w (φ m) (x m) = a m := hxy
    replace hyy : ∀ m, y m + w (φ m) (y m) = b m := hyy
    choose z hz hzy using fun m => (hT' (φ m)).subset (hc m).1
    replace hzy : ∀ m, z m + w (φ m) (z m) = c m := hzy
    obtain ⟨⟨p, q, r⟩, -, ψ, hψ, hlim⟩ :=
      (T.isCompact.prod (T.isCompact.prod T.isCompact)).tendsto_subseq
        (x := fun m => (x m, y m, z m)) fun m => ⟨hx m, hy m, hz m⟩
    have hw' := fun m => hw (φ (ψ m))
    have hδ' := hδ.comp (hφ.comp hψ).tendsto_atTop
    have lim : ∀ {u : ℕ → SpaceTime} {d : ℕ → SpaceTime} {s : SpaceTime},
        (∀ m, u m ∈ T.carrier) → (∀ m, u m + w (φ m) (u m) = d m) →
        (∀ m, d m ∈ {p ∈ (T' (φ m)).carrier | p.2 = τ (φ m) ∧ shadowPoint p ∈ U}) →
        Tendsto (fun m => u (ψ m)) atTop (𝓝 s) →
        s ∈ {p ∈ T.carrier | p.2 = t ∧ shadowPoint p ∈ U} ∧
          ∀ v ∈ tangentSpan T.carrier s, shadowTime v = 0 → v = 0 := fun {u d s} hu hud hd hus =>
      hlimit (hφ.comp hψ) (fun m => hu (ψ m)) hus
        (fun m => (congrArg Prod.snd (hud (ψ m))).trans (hd (ψ m)).2.1)
        (fun m => by
          show shadowPoint (u (ψ m) + w (φ (ψ m)) (u (ψ m))) ∈ U
          rw [hud (ψ m)]
          exact (hd (ψ m)).2.2)
    obtain ⟨hp, hpv⟩ := lim hx hxy ha hlim.fst_nhds
    obtain ⟨hq, hqv⟩ := lim hy hyy hb' hlim.snd_nhds.fst_nhds
    obtain ⟨hr, -⟩ := lim hz hzy hc hlim.snd_nhds.snd_nhds
    have same : ∀ {u u' d d' : ℕ → SpaceTime} {s : SpaceTime},
        (∀ m, u m ∈ T.carrier) → (∀ m, u' m ∈ T.carrier) →
        (∀ m, u m + w (φ m) (u m) = d m) → (∀ m, u' m + w (φ m) (u' m) = d' m) →
        (∀ v ∈ tangentSpan T.carrier s, shadowTime v = 0 → v = 0) →
        Tendsto (fun m => u (ψ m)) atTop (𝓝 s) → Tendsto (fun m => u' (ψ m)) atTop (𝓝 s) →
        (∀ m, shadowTime (d m) = shadowTime (d' m)) → (∀ m, d m ≠ d' m) → False := by
      intro u u' d d' s hu hu' hud hud' hv l l' heq hdne
      obtain ⟨m, hm⟩ := hinj (hφ.comp hψ) (fun m => hu (ψ m)) (fun m => hu' (ψ m)) l l' hv
        fun m => by simpa only [Function.comp_apply, hud, hud'] using heq (ψ m)
      exact hdne (ψ m) (by rw [← hud, ← hud', hm])
    have hab' : ∀ m, shadowTime (a m) = shadowTime (b m) := fun m => by
      simp [hab m, (ha m).2.1, (hb' m).2.1]
    have hac' : ∀ m, shadowTime (a m) = shadowTime (c m) := fun m => by
      simp [hac m, (ha m).2.1, (hc m).2.1]
    have eqlim : ∀ {u d : ℕ → SpaceTime} {s : SpaceTime}, (∀ m, u m + w (φ m) (u m) = d m) →
        Tendsto (fun m => u (ψ m)) atTop (𝓝 s) → (∀ m, shadowTime (a m) = shadowTime (d m)) →
        shadowPoint p = shadowPoint s := fun {u d s} hud hl heq =>
      congrArg Prod.fst (tendsto_nhds_unique
        (((shadowTime.continuous.tendsto p).comp
          (tendsto_add_shift hw' hδ' hlim.fst_nhds)).congr fun m => by
            simp only [Function.comp_apply, hxy, hud]
            exact heq (ψ m))
        ((shadowTime.continuous.tendsto s).comp (tendsto_add_shift hw' hδ' hl)))
    rcases h3 p hp q hq r hr (eqlim hyy hlim.snd_nhds.fst_nhds hab')
        (eqlim hzy hlim.snd_nhds.snd_nhds hac') with e | e | e
    · exact same hx hy hxy hyy hpv hlim.fst_nhds (e ▸ hlim.snd_nhds.fst_nhds) hab' hne₁
    · exact same hx hz hxy hzy hpv hlim.fst_nhds (e ▸ hlim.snd_nhds.snd_nhds) hac' hne₂
    · exact same hy hz hyy hzy hqv hlim.snd_nhds.fst_nhds (e ▸ hlim.snd_nhds.snd_nhds)
        (fun m => (hab' m).symm.trans (hac' m)) hne₃

end Canon.LinkCobordism
