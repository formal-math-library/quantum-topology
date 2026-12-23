import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.MovedCuts

/-!
# Steadily descending tangles stay descending

A steadily descending tangle over a disc, in a regular slice crossed transversally at the rim,
gives one at nearby times after a small shift: the pieces move along, double points come only
near the old ones, and where a piece is vertical it still rises.

## Main statements

* `LinkCobordism.IsSteadyListing.exists_stable`: the pieces move by little, and those seen
  injectively stay so;
* `LinkCobordism.IsSteadilyDescendingOver.exists_stable`.
-/

noncomputable section

open Set Filter Function Metric
open scoped Topology

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {t : ℝ} {centre : ℝ × ℝ} {radius : ℝ} {n N : ℕ}
  {closed : Finset (Fin N)} {γ : Fin N → ℝ → EuclideanSpace ℝ (Fin 3)}

/-- At an end a shift changes neither the slice nor what is seen of it. -/
private lemma IsSteadyListing.of_end (h : T.IsSteadyListing t centre radius closed γ)
    (ht : t ∈ ({0, 1} : Set ℝ)) {w : SpaceTime → SpaceTime} (hw : IsSmallShift (1 / 2) w)
    {S : LinkCobordism L₀ L₁} (hS : S.carrier = (fun q => q + w q) '' T.carrier) :
    S.IsSteadyListing t centre radius closed γ ∧ ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
      T.HasNoVerticalTangent (γ i s, t) → S.HasNoVerticalTangent (γ i s, t) := by
  have hmem : ∀ x, (x, t) ∈ S.carrier ↔ (x, t) ∈ T.carrier := fun x => by
    rw [hS]
    have hx : ((x, t) : SpaceTime) + w (x, t) = (x, t) := by
      rw [hw.apply_eq_zero (p := (x, t)) ht, add_zero]
    refine ⟨fun ⟨q, hq, e⟩ => ?_, fun h' => ⟨_, h', hx⟩⟩
    rwa [← hw.injective le_rfl (e.trans hx.symm)]
  have hvec : ∀ x ∈ {x | (x, t) ∈ T.carrier}, ∀ v ∈ tangentSpan S.carrier (x, t), v.2 = 0 →
      v ∈ tangentSpan T.carrier (x, t) := fun x _ v hv hv2 => by
    have hx : ((x, t) : SpaceTime) + w (x, t) = (x, t) := by
      rw [hw.apply_eq_zero (p := (x, t)) ht, add_zero]
    rw [hS, ← hx, hw.mem_tangentSpan_image_iff le_rfl] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    have hsplit : fderiv ℝ w (x, t) u = fderiv ℝ w (x, t) (0, u.2) := by
      conv_lhs => rw [show u = ((u.1, 0) : SpaceTime) + (0, u.2) by simp]
      rw [map_add, hw.fderiv_apply_eq_zero (p := (x, t)) ht (v := (u.1, 0)) rfl, zero_add]
    have hu2 : u.2 = 0 := by
      have h1 := (fderiv ℝ w (x, t)).le_of_opNorm_le (hw.norm_fderiv_le _) ((0, u.2) : SpaceTime)
      rw [← hsplit] at h1
      simp only [Prod.snd_add] at hv2
      have h2 := (norm_snd_le (fderiv ℝ w (x, t) u)).trans h1
      rw [← neg_eq_of_add_eq_zero_right hv2] at h2
      simp only [Prod.norm_mk, norm_zero, norm_neg, max_eq_right (norm_nonneg u.2)] at h2
      exact norm_le_zero_iff.1 (by linarith [norm_nonneg u.2])
    simpa [hw.fderiv_apply_eq_zero (p := (x, t)) ht hu2] using hu
  obtain ⟨hγ, hsteady⟩ := h
  have hγs : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (γ i s, t) ∈ T.carrier := fun i s hs =>
    (hγ.cover.symm.subset (mem_iUnion.2 ⟨i, s, hs, rfl⟩)).1
  refine ⟨⟨⟨hγ.continuousOn, ?_, hγ.eq_imp, hγ.closed_eq, hγ.rim,
    hγ.later_higher⟩, fun i s hs => ?_⟩, fun i s hs h v hv hv2 =>
      h v (hvec _ (hγs i s hs) v hv hv2) hv2⟩
  · rw [← hγ.cover]
    simp only [hmem]
  exact (hsteady i s hs).imp (fun h v hv hv2 => h v (hvec _ (hγs i s hs) v hv hv2) hv2)
    fun ⟨h1, h2, h3⟩ => ⟨h1, fun v hv hv2 => h2 v (hvec _ (hγs i s hs) v hv hv2) hv2, h3⟩

/-- A steady listing gives one at nearby times under small shifts, the pieces moved by little;
those seen injectively without vertical tangent vectors stay so. -/
theorem IsSteadyListing.exists_stable (h : T.IsSteadyListing t centre radius closed γ)
    (ht : t ∈ Icc (0 : ℝ) 1)
    (hreg : ∀ p ∈ T.carrier, p.2 = t → shadowPoint p ∈ roundDisc centre radius →
      ¬ T.IsCriticalPoint p)
    (hrim : ∀ p ∈ T.carrier, p.2 = t →
      (p.1 0 - centre.1) ^ 2 + (p.1 1 - centre.2) ^ 2 = radius ^ 2 →
      ∀ v ∈ tangentSpan T.carrier p, radialTime centre p v = 0 → v = 0) {μ : ℝ} (hμ : 0 < μ) :
    ∃ ε > 0, ∀ w, IsSmallShift ε w → ∀ S : LinkCobordism L₀ L₁,
      S.carrier = (fun q => q + w q) '' T.carrier → ∀ t', |t' - t| ≤ ε →
        (t ∈ ({0, 1} : Set ℝ) → t' = t) → ∃ γ', S.IsSteadyListing t' centre radius closed γ' ∧
          (∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ‖γ' i s - γ i s‖ ≤ μ) ∧
          ∀ i, InjOn (fun s => (γ i s 0, γ i s 1)) (Icc 0 1) →
            (∀ s ∈ Icc (0 : ℝ) 1, T.HasNoVerticalTangent (γ i s, t)) →
            InjOn (fun s => (γ' i s 0, γ' i s 1)) (Icc 0 1) ∧
              ∀ s ∈ Icc (0 : ℝ) 1, S.HasNoVerticalTangent (γ' i s, t') := by
  by_cases hend : t ∈ ({0, 1} : Set ℝ)
  · refine ⟨1 / 2, by norm_num, fun w hw S hS t' _ ht' => ?_⟩
    obtain ⟨h', hvert⟩ := h.of_end hend hw hS
    obtain rfl := ht' hend
    exact ⟨γ, h', fun i s _ => by simpa using hμ.le, fun i hi hv => ⟨hi, fun s hs =>
      hvert i s hs (hv s hs)⟩⟩
  have hint : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne ht.1 fun e => hend (Or.inl e.symm),
      lt_of_le_of_ne ht.2 fun e => hend (Or.inr e)⟩
  by_contra hne
  choose ε hε hslice using fun k : ℕ =>
    T.exists_moved_slice hint hreg hrim (η := ((k : ℝ) + 1)⁻¹) (by positivity)
  push Not at hne
  choose w hw S hS τ hτ _ hbad using fun k : ℕ =>
    hne (min (ε k) (min (1 / 2) ((k : ℝ) + 1)⁻¹))
      (lt_min (hε k) (lt_min (by norm_num) (by positivity)))
  choose H hHc hHinj hHimage hHnear using fun k =>
    hslice k (w k) ((hw k).mono (min_le_left _ _)) (τ k) ((hτ k).trans (min_le_left _ _))
  obtain ⟨hγ, hsteady⟩ := h
  set δ := fun k : ℕ => min (ε k) (min (1 / 2) ((k : ℝ) + 1)⁻¹)
  have hη : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hδ : Tendsto δ atTop (𝓝 0) :=
    squeeze_zero (fun k => (hw k).nonneg) (fun k => (min_le_right _ _).trans (min_le_right _ _)) hη
  have hhalf : ∀ k, δ k ≤ 1 / 2 := fun k => (min_le_right _ _).trans (min_le_left _ _)
  set P : Fin N → ℝ → SpaceTime := fun i s => (γ i s, t)
  have hP : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
      P i s ∈ {p ∈ T.carrier | p.2 = t ∧ shadowPoint p ∈ roundDisc centre radius} :=
    fun i s hs => by
    obtain ⟨h1, h2⟩ := hγ.cover.symm.subset (mem_iUnion.2 ⟨i, s, hs, rfl⟩)
    exact ⟨h1, rfl, h2⟩
  -- the moved pieces
  set x : ℕ → Fin N → ℝ → SpaceTime := fun k i s => H k (P i s)
  set γ' : ℕ → Fin N → ℝ → EuclideanSpace ℝ (Fin 3) := fun k i s => (x k i s + w k (x k i s)).1
  have hx : ∀ k i, ∀ s ∈ Icc (0 : ℝ) 1, x k i s ∈ T.carrier ∧
      (x k i s + w k (x k i s)).2 = τ k ∧
      shadowPoint (x k i s + w k (x k i s)) ∈ roundDisc centre radius := fun k i s hs =>
    (hHimage k).subset (mem_image_of_mem _ (hP i s hs))
  have hy : ∀ k i, ∀ s ∈ Icc (0 : ℝ) 1, (γ' k i s, τ k) = x k i s + w k (x k i s) :=
    fun k i s hs => Prod.ext rfl (hx k i s hs).2.1.symm
  have hcancel : ∀ k i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, γ' k i s = γ' k j u →
      γ i s = γ j u := fun k i j s hs u hu e => by
    have := (hw k).injective (hhalf k) (show x k i s + w k (x k i s) = x k j u + w k (x k j u) by
      rw [← hy k i s hs, ← hy k j u hu, e])
    exact (Prod.ext_iff.1 (hHinj k (hP i s hs) (hP j u hu) this)).1
  have hlist : ∀ k, (∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, (i < j ∨ i = j ∧ s < u) →
      (γ' k i s 0, γ' k i s 1) = (γ' k j u 0, γ' k j u 1) → γ' k i s ≠ γ' k j u →
        γ' k i s 2 < γ' k j u 2) →
      (S k).IsDescendingListing (τ k) centre radius closed (γ' k) := fun k hlater => by
    refine ⟨fun i => ?_, ?_, fun i j s hs u hu e => hγ.eq_imp i j s hs u hu
      (hcancel k i j s hs u hu e), fun i hi => ?_, fun i hi s hs => ?_, hlater⟩
    · have hc : ContinuousOn (fun s => x k i s) (Icc 0 1) :=
        (hHc k).comp_continuousOn ((hγ.continuousOn i).prodMk continuousOn_const)
      exact continuous_fst.comp_continuousOn
        (hc.add ((hw k).contDiff.continuous.comp_continuousOn hc))
    · ext z
      simp only [mem_ofPred_eq, mem_iUnion, mem_image, hS k]
      constructor
      · rintro ⟨⟨q, hq, e⟩, hz⟩
        have hqX : q ∈ {p ∈ T.carrier | (p + w k p).2 = τ k ∧
            shadowPoint (p + w k p) ∈ roundDisc centre radius} :=
          ⟨hq, congrArg Prod.snd e, by rw [show q + w k q = (z, τ k) from e]; exact hz⟩
        rw [← hHimage k] at hqX
        obtain ⟨⟨z₀, t₀⟩, ⟨hz₀, hz₀t, hz₀d⟩, hH⟩ := hqX
        obtain rfl : t₀ = t := hz₀t
        obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 (hγ.cover.subset ⟨hz₀, hz₀d⟩)
        exact ⟨i, s, hs, by simp only [γ', x, P, hH]; exact congrArg Prod.fst e⟩
      · rintro ⟨i, s, hs, rfl⟩
        exact ⟨⟨_, (hx k i s hs).1, (hy k i s hs).symm⟩, (hx k i s hs).2.2⟩
    · simp only [γ', x, P, hγ.closed_eq i hi]
    · have hs' : s ∈ Icc (0 : ℝ) 1 := by rcases hs with rfl | rfl <;> simp
      obtain ⟨h1, h2, h3⟩ := hP i s hs'
      exact (hHnear k _ h1 h2 h3).2 (hγ.rim i hi s hs)
  -- limits of moved points
  have hlim : ∀ {φ : ℕ → ℕ}, StrictMono φ → ∀ {i} {s : ℕ → ℝ} {s₀ : ℝ},
      (∀ k, s k ∈ Icc (0 : ℝ) 1) → s₀ ∈ Icc (0 : ℝ) 1 → Tendsto s atTop (𝓝 s₀) →
      Tendsto (fun k => x (φ k) i (s k)) atTop (𝓝 (P i s₀)) :=
    fun {φ} hφ {i s s₀} hs hs₀ hlim => by
    have h1 : Tendsto (fun k => P i (s k)) atTop (𝓝 (P i s₀)) :=
      ((((hγ.continuousOn i).prodMk continuousOn_const) s₀ hs₀).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hs⟩))
    have h2 : Tendsto (fun k => x (φ k) i (s k) - P i (s k)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun k => by
        obtain ⟨e1, e2, e3⟩ := hP i (s k) (hs k)
        exact (hHnear (φ k) _ e1 e2 e3).1) (hη.comp hφ.tendsto_atTop)
    simpa using h2.add h1
  -- a vertical stretch still rises
  have hvert : ∀ {φ : ℕ → ℕ}, StrictMono φ → ∀ i, ∀ s₀ ∈ Icc (0 : ℝ) 1,
      (i ∈ closed → s₀ ∈ Ioo (0 : ℝ) 1) → T.HasNoLevelTangent (P i s₀) → ∀ δ₀ > 0,
      StrictMonoOn (fun u => γ i u 2) (Icc 0 1 ∩ Icc (s₀ - δ₀) (s₀ + δ₀)) →
      ∃ δ' > 0, ∀ᶠ k in atTop,
        StrictMonoOn (fun u => γ' (φ k) i u 2) (Icc 0 1 ∩ Icc (s₀ - δ') (s₀ + δ')) := by
    intro φ hφ i s₀ hs₀ hin hlevel δ₀ hδ₀ hmono
    obtain ⟨r, hr, hev⟩ := T.eventually_injOn heightTimeCLM (w := fun k => w (φ k))
      (fun k => hw (φ k)) (hδ.comp hφ.tendsto_atTop) (hP i s₀ hs₀).1
      ((T.hasNoLevelTangent_iff).1 hlevel)
    obtain ⟨ρ, hρ, hρball⟩ := Metric.continuousWithinAt_iff.1
      (((hγ.continuousOn i).prodMk (continuousOn_const (c := t))) s₀ hs₀) (r / 2) (half_pos hr)
    obtain ⟨δ', hδ', hδ'le, hδ'in⟩ : ∃ δ' > 0, δ' ≤ min δ₀ (ρ / 2) ∧
        (i ∈ closed → δ' < s₀ ∧ s₀ + δ' < 1) := by
      by_cases hc : i ∈ closed
      · obtain ⟨h0, h1⟩ := hin hc
        refine ⟨min (min δ₀ (ρ / 2)) (min (s₀ / 2) ((1 - s₀) / 2)),
          lt_min (lt_min hδ₀ (half_pos hρ)) (lt_min (by linarith) (by linarith)), min_le_left _ _,
          fun _ => ⟨?_, ?_⟩⟩ <;>
        linarith [min_le_right (min δ₀ (ρ / 2)) (min (s₀ / 2) ((1 - s₀) / 2)),
          min_le_left (s₀ / 2) ((1 - s₀) / 2), min_le_right (s₀ / 2) ((1 - s₀) / 2)]
      · exact ⟨min δ₀ (ρ / 2), lt_min hδ₀ (half_pos hρ), le_rfl, fun h => absurd h hc⟩
    have hδ₁ := hδ'le.trans (min_le_left _ _)
    have hδ₂ := hδ'le.trans (min_le_right _ _)
    set lo := max 0 (s₀ - δ')
    set hi := min 1 (s₀ + δ')
    have hlh : lo < hi := by
      refine max_lt (lt_min one_pos (by linarith [hs₀.1])) (lt_min ?_ ?_) <;>
        linarith [hs₀.2]
    have hJ : Icc 0 1 ∩ Icc (s₀ - δ') (s₀ + δ') = Icc lo hi := Icc_inter_Icc
    have hJsub : Icc lo hi ⊆ Icc 0 1 ∩ Icc (s₀ - δ₀) (s₀ + δ₀) := by
      rw [← hJ]
      exact inter_subset_inter_right _ (Icc_subset_Icc (by linarith) (by linarith))
    refine ⟨δ', hδ', ?_⟩
    have hends : Tendsto (fun k => γ' (φ k) i hi 2 - γ' (φ k) i lo 2) atTop
        (𝓝 (γ i hi 2 - γ i lo 2)) := by
      have hto : ∀ u ∈ Icc lo hi, Tendsto (fun k => γ' (φ k) i u 2) atTop (𝓝 (γ i u 2)) :=
        fun u hu => by
        have h1 := tendsto_add_shift (fun k => hw (φ k)) (hδ.comp hφ.tendsto_atTop)
          (hlim hφ (i := i) (fun _ => (hJsub hu).1) (hJsub hu).1 tendsto_const_nhds)
        exact ((show Continuous fun p : SpaceTime => p.1 2 by fun_prop).tendsto _).comp h1
      exact (hto hi (right_mem_Icc.2 hlh.le)).sub (hto lo (left_mem_Icc.2 hlh.le))
    have hpos : 0 < γ i hi 2 - γ i lo 2 := sub_pos.2
      (hmono (hJsub (left_mem_Icc.2 hlh.le)) (hJsub (right_mem_Icc.2 hlh.le)) hlh)
    filter_upwards [hev, hends.eventually (lt_mem_nhds hpos),
      (hη.comp hφ.tendsto_atTop).eventually (gt_mem_nhds (half_pos hr))] with k hinj hgt hk
    rw [hJ]
    have hball : ∀ u ∈ Icc lo hi, x (φ k) i u ∈ T.carrier ∩ ball (P i s₀) r := fun u hu => by
      have hu' : u ∈ Icc (0 : ℝ) 1 ∧ u ∈ Icc (s₀ - δ') (s₀ + δ') := hJ.symm.subset hu
      obtain ⟨e1, e2, e3⟩ := hP i u hu'.1
      refine ⟨(hx _ i u hu'.1).1, mem_ball.2 ((dist_triangle _ (P i u) _).trans_lt ?_)⟩
      have h1 : dist (P i u) (P i s₀) < r / 2 := hρball hu'.1 (by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu'.2.1, hu'.2.2])
      have h2 : dist (x (φ k) i u) (P i u) ≤ ((φ k : ℝ) + 1)⁻¹ := by
        rw [dist_eq_norm]; exact (hHnear (φ k) _ e1 e2 e3).1
      linarith [show ((φ k : ℝ) + 1)⁻¹ < r / 2 from hk]
    refine ContinuousOn.strictMonoOn_of_injOn_Icc hlh.le (sub_pos.1 hgt).le ?_ fun u hu v hv e => ?_
    · have hc : ContinuousOn (fun u => x (φ k) i u) (Icc lo hi) := (hHc (φ k)).comp_continuousOn
        (((hγ.continuousOn i).mono fun u hu => (hJsub hu).1).prodMk continuousOn_const)
      exact (show Continuous fun p : SpaceTime => p.1 2 by fun_prop).comp_continuousOn
        (hc.add ((hw (φ k)).contDiff.continuous.comp_continuousOn hc))
    · have hu' := (hJsub hu).1
      have hv' := (hJsub hv).1
      have hxe : x (φ k) i u = x (φ k) i v := hinj (hball u hu) (hball v hv)
        (Prod.ext e ((hx _ i u hu').2.1.trans (hx _ i v hv').2.1.symm))
      rcases (hγ.eq_imp i i u hu' v hv' (hcancel (φ k) i i u hu' v hv'
        (congrArg (fun q => (q + w (φ k) q).1) hxe))).2 with he | ⟨hc, hc'⟩
      · exact he
      · obtain ⟨h1, h2⟩ := hδ'in hc
        rcases hc' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          linarith [(hJ.symm.subset hu).2.1, (hJ.symm.subset hu).2.2,
            (hJ.symm.subset hv).2.1, (hJ.symm.subset hv).2.2]
  -- the order of the double points
  have hlater : ∀ᶠ k in atTop, ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      (i < j ∨ i = j ∧ s < u) → (γ' k i s 0, γ' k i s 1) = (γ' k j u 0, γ' k j u 1) →
        γ' k i s ≠ γ' k j u → γ' k i s 2 < γ' k j u 2 := by
    by_contra hne'
    simp only [not_eventually, not_forall, exists_prop, not_lt] at hne'
    obtain ⟨φ, hφ, hφ'⟩ := extraction_of_frequently_atTop hne'
    choose I J s hs u hu hord hsh hdiff hle using hφ'
    obtain ⟨⟨i, j, s₀, u₀⟩, ⟨-, -, hs₀, hu₀⟩, ψ, hψ, hlim'⟩ :=
      (isCompact_univ.prod (isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc))).tendsto_subseq
        (x := fun k => (I k, J k, s k, u k))
        fun k => ⟨mem_univ _, mem_univ _, hs k, hu k⟩
    simp only [nhds_prod_eq, tendsto_prod_iff', nhds_discrete, tendsto_pure, comp_def] at hlim'
    obtain ⟨hI, hJ, hsl, hul⟩ := hlim'
    have hψφ := hφ.comp hψ
    have hA := hlim hψφ (i := i) (fun k => hs (ψ k)) hs₀ hsl
    have hB := hlim hψφ (i := j) (fun k => hu (ψ k)) hu₀ hul
    have hwψ : ∀ k, IsSmallShift (δ (φ (ψ k))) (w (φ (ψ k))) := fun k => hw _
    have hA' := tendsto_add_shift hwψ (hδ.comp hψφ.tendsto_atTop) hA
    have hB' := tendsto_add_shift hwψ (hδ.comp hψφ.tendsto_atTop) hB
    have hord₀ : i < j ∨ i = j ∧ s₀ ≤ u₀ := by
      rcases eq_or_ne i j with hij | hij
      · refine Or.inr ⟨hij, le_of_tendsto_of_tendsto hsl hul ?_⟩
        filter_upwards [hI, hJ] with k hIk hJk
        rcases hord (ψ k) with h' | ⟨-, h'⟩
        · exact absurd (hIk ▸ hJk ▸ hij : I (ψ k) = J (ψ k)) h'.ne
        · exact h'.le
      · obtain ⟨k, hIk, hJk⟩ := (hI.and hJ).exists
        refine Or.inl ?_
        rcases hord (ψ k) with h' | ⟨h', -⟩
        · rwa [hIk, hJk] at h'
        · exact absurd (hIk ▸ hJk ▸ h') hij
    have hshadow : (γ i s₀ 0, γ i s₀ 1) = (γ j u₀ 0, γ j u₀ 1) := by
      have hsh0 : Continuous shadowPoint := by unfold shadowPoint; fun_prop
      refine tendsto_nhds_unique_of_eventuallyEq ((hsh0.tendsto _).comp hA')
        ((hsh0.tendsto _).comp hB') ?_
      filter_upwards [hI, hJ] with k hIk hJk
      have := hsh (ψ k)
      rw [hIk, hJk] at this
      exact this
    rcases eq_or_ne (γ i s₀) (γ j u₀) with heq | hneq
    · obtain ⟨rfl, hends⟩ := hγ.eq_imp i j s₀ hs₀ u₀ hu₀ heq
      rcases hsteady i s₀ hs₀ with hnv | ⟨hin, hlevel, δ₀, hδ₀, hmono⟩
      · obtain ⟨r, hr, hev⟩ := T.eventually_injOn shadowTime hwψ (hδ.comp hψφ.tendsto_atTop)
          (hP i s₀ hs₀).1 ((T.hasNoVerticalTangent_iff).1 hnv)
        rw [show P i u₀ = P i s₀ by simp [P, heq]] at hB
        obtain ⟨k, hk, hIk, hJk, h1, h2⟩ := (hev.and (hI.and (hJ.and
          ((hA.eventually (ball_mem_nhds _ hr)).and (hB.eventually (ball_mem_nhds _ hr)))))).exists
        refine hdiff (ψ k) ?_
        rw [hIk, hJk]
        have e := hk ⟨(hx _ i _ (hs (ψ k))).1, h1⟩ ⟨(hx _ i _ (hu (ψ k))).1, h2⟩ (by
          have e' := hsh (ψ k)
          rw [hIk, hJk] at e'
          simp only [shadowTime_apply]
          exact Prod.ext e' ((hx _ i _ (hs (ψ k))).2.1.trans (hx _ i _ (hu (ψ k))).2.1.symm))
        exact congrArg (fun q => (q + w (φ (ψ k)) q).1) e
      · obtain rfl : s₀ = u₀ := by
          rcases hends with h' | ⟨hc, h' | h'⟩
          · exact h'
          · exact absurd h'.1 (hin hc).1.ne'
          · exact absurd h'.1 (hin hc).2.ne
        obtain ⟨δ', hδ', hev⟩ := hvert hψφ i s₀ hs₀ hin hlevel δ₀ hδ₀ hmono
        have hnhds : Icc (s₀ - δ') (s₀ + δ') ∈ 𝓝 s₀ :=
          Icc_mem_nhds (by linarith) (by linarith)
        obtain ⟨k, hk, hIk, hJk, h1, h2⟩ := (hev.and (hI.and (hJ.and
          ((hsl.eventually hnhds).and (hul.eventually hnhds))))).exists
        have hlt : s (ψ k) < u (ψ k) := by
          rcases hord (ψ k) with h' | ⟨-, h'⟩
          · rw [hIk, hJk] at h'; exact absurd h' (lt_irrefl _)
          · exact h'
        have h3 := hk ⟨hs (ψ k), h1⟩ ⟨hu (ψ k), h2⟩ hlt
        have h4 := hle (ψ k)
        rw [hIk, hJk] at h4
        exact absurd h3 (not_lt.2 h4)
    · have hlt : γ i s₀ 2 < γ j u₀ 2 := by
        refine hγ.later_higher i j s₀ hs₀ u₀ hu₀ ?_ hshadow hneq
        rcases hord₀ with h' | ⟨rfl, h'⟩
        · exact Or.inl h'
        · exact Or.inr ⟨rfl, lt_of_le_of_ne h' fun e => hneq (by rw [e])⟩
      have hz : Continuous fun p : SpaceTime => p.1 2 := by fun_prop
      refine absurd hlt (not_lt.2 (le_of_tendsto_of_tendsto ((hz.tendsto _).comp hB')
        ((hz.tendsto _).comp hA') ?_))
      filter_upwards [hI, hJ] with k hIk hJk
      have := hle (ψ k)
      rwa [hIk, hJk] at this
  -- the steadiness
  have hsteady' : ∀ᶠ k in atTop, ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
      (S k).HasNoVerticalTangent (γ' k i s, τ k) ∨ (i ∈ closed → s ∈ Ioo (0 : ℝ) 1) ∧
        (S k).HasNoLevelTangent (γ' k i s, τ k) ∧
        ∃ δ' > 0, StrictMonoOn (fun v => γ' k i v 2) (Icc 0 1 ∩ Icc (s - δ') (s + δ')) := by
    by_contra hne'
    simp only [not_eventually, not_forall, exists_prop] at hne'
    obtain ⟨φ, hφ, hφ'⟩ := extraction_of_frequently_atTop hne'
    choose I s hs hnot using hφ'
    obtain ⟨⟨i, s₀⟩, ⟨-, hs₀⟩, ψ, hψ, hlim'⟩ :=
      (isCompact_univ.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).tendsto_subseq
        (x := fun k => (I k, s k)) fun k => ⟨mem_univ _, hs k⟩
    simp only [nhds_prod_eq, tendsto_prod_iff', nhds_discrete, tendsto_pure, comp_def] at hlim'
    obtain ⟨hI, hsl⟩ := hlim'
    have hψφ := hφ.comp hψ
    have hA := hlim hψφ (i := i) (fun k => hs (ψ k)) hs₀ hsl
    have hwψ : ∀ k, IsSmallShift (δ (φ (ψ k))) (w (φ (ψ k))) := fun k => hw _
    have hmemT : ∀ k, x (φ (ψ k)) i (s (ψ k)) ∈ T.carrier := fun k => (hx _ i _ (hs (ψ k))).1
    rcases hsteady i s₀ hs₀ with hnv | ⟨hin, hlevel, δ₀, hδ₀, hmono⟩
    · obtain ⟨k, hIk, hk⟩ := (hI.and (T.eventually_forall_eq_zero (f := fun _ => shadowTime)
        continuous_const hwψ (hδ.comp hψφ.tendsto_atTop) hmemT hA
        ((T.hasNoVerticalTangent_iff).1 hnv))).exists
      refine hnot (ψ k) (Or.inl ?_)
      rw [hIk, hy _ i _ (hs (ψ k)), hasNoVerticalTangent_iff, hS]
      exact hk
    · obtain ⟨δ', hδ', hev⟩ := hvert hψφ i s₀ hs₀ hin hlevel δ₀ hδ₀ hmono
      have hnhds : ∀ᶠ k in atTop, (i ∈ closed → s (ψ k) ∈ Ioo (0 : ℝ) 1) ∧
          s (ψ k) ∈ Icc (s₀ - δ' / 2) (s₀ + δ' / 2) := by
        refine Filter.Eventually.and ?_
          (hsl.eventually (Icc_mem_nhds (by linarith) (by linarith)))
        by_cases hc : i ∈ closed
        · exact (hsl.eventually (isOpen_Ioo.mem_nhds (hin hc))).mono fun k hk _ => hk
        · exact Eventually.of_forall fun k h' => absurd h' hc
      obtain ⟨k, hIk, hk, ⟨hk1, hk2⟩, hmono'⟩ := (hI.and ((T.eventually_forall_eq_zero
        (f := fun _ => heightTimeCLM) continuous_const hwψ (hδ.comp hψφ.tendsto_atTop) hmemT hA
        ((T.hasNoLevelTangent_iff).1 hlevel)).and (hnhds.and hev))).exists
      refine hnot (ψ k) (Or.inr ?_)
      rw [hIk]
      refine ⟨hk1, ?_, δ' / 2, half_pos hδ', hmono'.mono (inter_subset_inter_right _
        (Icc_subset_Icc (by linarith [hk2.1]) (by linarith [hk2.2])))⟩
      rw [hy _ i _ (hs (ψ k)), hasNoLevelTangent_iff, hS]
      exact hk
  -- pieces seen injectively stay so
  have hclose : ∀ᶠ k in atTop, ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ‖γ' k i s - γ i s‖ ≤ μ := by
    filter_upwards [(hη.eventually (gt_mem_nhds (half_pos hμ))),
      hδ.eventually (gt_mem_nhds (half_pos hμ))] with k hk hk' i s hs
    obtain ⟨e1, e2, e3⟩ := hP i s hs
    have h1 := ((norm_fst_le _).trans (hHnear k _ e1 e2 e3).1)
    have h2 := (norm_fst_le _).trans ((hw k).norm_le (x k i s))
    calc ‖γ' k i s - γ i s‖ = ‖(x k i s - P i s).1 + (w k (x k i s)).1‖ := by
          simp only [γ', P, Prod.fst_add, Prod.fst_sub]; congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  have hvert' : ∀ i, (∀ s ∈ Icc (0 : ℝ) 1, T.HasNoVerticalTangent (γ i s, t)) →
      InjOn (fun s => (γ i s 0, γ i s 1)) (Icc 0 1) →
      ∀ᶠ k in atTop, InjOn (fun s => (γ' k i s 0, γ' k i s 1)) (Icc 0 1) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, (S k).HasNoVerticalTangent (γ' k i s, τ k) := fun i hv hi => by
    refine Eventually.and ?_ ?_ <;> by_contra hne'
    · simp only [not_eventually, InjOn, not_forall, exists_prop] at hne'
      obtain ⟨φ, hφ, hφ'⟩ := extraction_of_frequently_atTop hne'
      choose s hs u hu he hne'' using hφ'
      obtain ⟨⟨s₀, u₀⟩, ⟨hs₀, hu₀⟩, ψ, hψ, hlim'⟩ :=
        (isCompact_Icc.prod isCompact_Icc).tendsto_subseq (x := fun k => (s k, u k))
          fun k => ⟨hs k, hu k⟩
      simp only [nhds_prod_eq, tendsto_prod_iff', comp_def] at hlim'
      have hψφ := hφ.comp hψ
      have hA := hlim hψφ (i := i) (fun k => hs (ψ k)) hs₀ hlim'.1
      have hB := hlim hψφ (i := i) (fun k => hu (ψ k)) hu₀ hlim'.2
      have hwψ : ∀ k, IsSmallShift (δ (φ (ψ k))) (w (φ (ψ k))) := fun k => hw _
      have hsh0 : Continuous shadowPoint := by unfold shadowPoint; fun_prop
      obtain rfl : s₀ = u₀ := hi hs₀ hu₀ (tendsto_nhds_unique_of_eventuallyEq
        ((hsh0.tendsto _).comp (tendsto_add_shift hwψ (hδ.comp hψφ.tendsto_atTop) hA))
        ((hsh0.tendsto _).comp (tendsto_add_shift hwψ (hδ.comp hψφ.tendsto_atTop) hB))
        (.of_forall fun k => he (ψ k)))
      obtain ⟨r, hr, hev⟩ := T.eventually_injOn shadowTime hwψ (hδ.comp hψφ.tendsto_atTop)
        (hP i s₀ hs₀).1 ((T.hasNoVerticalTangent_iff).1 (hv s₀ hs₀))
      obtain ⟨k, hk, h1, h2⟩ := (hev.and ((hA.eventually (ball_mem_nhds _ hr)).and
        (hB.eventually (ball_mem_nhds _ hr)))).exists
      have e := hk ⟨(hx _ i _ (hs (ψ k))).1, h1⟩ ⟨(hx _ i _ (hu (ψ k))).1, h2⟩ (by
        simp only [shadowTime_apply]
        exact Prod.ext (he (ψ k))
          ((hx _ i _ (hs (ψ k))).2.1.trans (hx _ i _ (hu (ψ k))).2.1.symm))
      have heq := hcancel _ i i _ (hs (ψ k)) _ (hu (ψ k))
        (congrArg (fun q => (q + w (φ (ψ k)) q).1) e)
      exact hne'' (ψ k) (hi (hs (ψ k)) (hu (ψ k)) (by simp only [heq]))
    · simp only [not_eventually, not_forall, exists_prop] at hne'
      obtain ⟨φ, hφ, hφ'⟩ := extraction_of_frequently_atTop hne'
      choose s hs hnot using hφ'
      obtain ⟨s₀, hs₀, ψ, hψ, hsl⟩ := isCompact_Icc.tendsto_subseq hs
      have hψφ := hφ.comp hψ
      obtain ⟨k, hk⟩ := (T.eventually_forall_eq_zero (f := fun _ => shadowTime) continuous_const
        (fun k => hw (φ (ψ k))) (hδ.comp hψφ.tendsto_atTop) (fun k => (hx _ i _ (hs (ψ k))).1)
        (hlim hψφ (i := i) (fun k => hs (ψ k)) hs₀ hsl)
        ((T.hasNoVerticalTangent_iff).1 (hv s₀ hs₀))).exists
      refine hnot (ψ k) ?_
      rw [hy _ i _ (hs (ψ k)), hasNoVerticalTangent_iff, hS]
      exact hk
  have hall : ∀ᶠ k in atTop, ∀ i, InjOn (fun s => (γ i s 0, γ i s 1)) (Icc 0 1) →
      (∀ s ∈ Icc (0 : ℝ) 1, T.HasNoVerticalTangent (γ i s, t)) →
      InjOn (fun s => (γ' k i s 0, γ' k i s 1)) (Icc 0 1) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, (S k).HasNoVerticalTangent (γ' k i s, τ k) :=
      eventually_all.2 fun i => by
    by_cases hi : InjOn (fun s => (γ i s 0, γ i s 1)) (Icc 0 1)
    · by_cases hv : ∀ s ∈ Icc (0 : ℝ) 1, T.HasNoVerticalTangent (γ i s, t)
      · exact (hvert' i hv hi).mono fun k hk _ _ => hk
      · exact .of_forall fun k _ hv' => absurd hv' hv
    · exact .of_forall fun k hi' => absurd hi' hi
  obtain ⟨k, ⟨hk, hk'⟩, hk₂, hk₃⟩ := ((hlater.and hsteady').and (hclose.and hall)).exists
  obtain ⟨i, hi, hv, hbad'⟩ := hbad k (γ' k) ⟨hlist k hk, hk'⟩ hk₂
  obtain ⟨s, hs, hns⟩ := hbad' (hk₃ i hi hv).1
  exact hns ((hk₃ i hi hv).2 s hs)

/-- A steadily descending tangle stays one at nearby times under small shifts. -/
theorem IsSteadilyDescendingOver.exists_stable (h : T.IsSteadilyDescendingOver t centre radius n)
    (ht : t ∈ Icc (0 : ℝ) 1)
    (hreg : ∀ p ∈ T.carrier, p.2 = t → shadowPoint p ∈ roundDisc centre radius →
      ¬ T.IsCriticalPoint p)
    (hrim : ∀ p ∈ T.carrier, p.2 = t →
      (p.1 0 - centre.1) ^ 2 + (p.1 1 - centre.2) ^ 2 = radius ^ 2 →
      ∀ v ∈ tangentSpan T.carrier p, radialTime centre p v = 0 → v = 0) :
    ∃ ε > 0, ∀ w, IsSmallShift ε w → ∀ S : LinkCobordism L₀ L₁,
      S.carrier = (fun q => q + w q) '' T.carrier → ∀ t', |t' - t| ≤ ε →
        (t ∈ ({0, 1} : Set ℝ) → t' = t) → S.IsSteadilyDescendingOver t' centre radius n := by
  obtain ⟨m, closed, γ, hn, hγ⟩ := h
  obtain ⟨ε, hε, h'⟩ := IsSteadyListing.exists_stable hγ ht hreg hrim one_pos
  exact ⟨ε, hε, fun w hw S hS t' ht' hend =>
    let ⟨γ', hγ', _⟩ := h' w hw S hS t' ht' hend
    ⟨m, closed, γ', hn, hγ'⟩⟩

end Canon.LinkCobordism
