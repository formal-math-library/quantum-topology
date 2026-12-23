import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.ShiftLimits
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Crossings of nearby pictures are apart

Near a slice in general position the crossings of the slices of surfaces got by small shifts are
apart: two that are close enough are one. So each crossing of the slice has at most one crossing
near it.

## Main results

* `LinkCobordism.mem_tangentSpan_of_secant`: limits of secants are tangent;
* `LinkCobordism.IsGenericOver.exists_separated`.
-/

noncomputable section

open Set Filter Function Metric
open scoped Topology

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁}

/-- A limit of rescaled secants of a cobordism at one point is tangent there. -/
theorem mem_tangentSpan_of_secant {x y : ℕ → SpaceTime} {p u : SpaceTime} {c : ℕ → ℝ}
    (hx : ∀ m, x m ∈ T.carrier) (hy : ∀ m, y m ∈ T.carrier) (hxp : Tendsto x atTop (𝓝 p))
    (hyp : Tendsto y atTop (𝓝 p)) (hu : Tendsto (fun m => c m • (x m - y m)) atTop (𝓝 u)) :
    u ∈ tangentSpan T.carrier p := by
  by_contra hne
  set W : Submodule ℝ SpaceTime := Submodule.span ℝ {u}
  obtain ⟨W', hW⟩ := W.exists_isCompl
  let g : SpaceTime →L[ℝ] W' := LinearMap.toContinuousLinearMap (W'.projectionOnto W hW.symm)
  have hker : ∀ v, g v = 0 ↔ v ∈ W := fun v => Submodule.projectionOnto_apply_eq_zero_iff _
  obtain ⟨U, hU, κ, hκ⟩ := T.isExpandedNear_of_tangentSpan
    (T.isCompact.isClosed.mem_of_tendsto hxp (Eventually.of_forall hx)) g.contDiff
    (fun v hv h0 => by
      rw [g.fderiv] at h0
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 ((hker v).1 h0)
      by_contra hau
      have ha : a ≠ 0 := fun h => hau (by simp [h])
      exact hne (by simpa [smul_smul, inv_mul_cancel₀ ha] using Submodule.smul_mem _ a⁻¹ hv))
  have hg : g u = 0 := (hker u).2 (Submodule.mem_span_singleton_self u)
  have hle : ‖u‖ ≤ κ * ‖g u‖ := by
    refine le_of_tendsto_of_tendsto hu.norm (((g.continuous.tendsto u).comp hu).norm.const_mul _) ?_
    filter_upwards [hxp.eventually hU, hyp.eventually hU] with m h h'
    simp only [comp_apply, map_smul, map_sub, norm_smul]
    exact (mul_le_mul_of_nonneg_left (hκ _ ⟨hx m, h⟩ _ ⟨hy m, h'⟩) (norm_nonneg _)).trans_eq
      (by ring)
  rw [hg, norm_zero, mul_zero, norm_le_zero_iff] at hle
  exact hne (hle ▸ Submodule.zero_mem _)

/-- The crossings of the slices near one in general position of surfaces got by small shifts are
apart: two as close as the size of the shift are one. -/
theorem IsGenericOver.exists_separated {t : ℝ} (h : T.IsGenericOver t univ) :
    ∃ ε > 0, ∀ w, IsSmallShift ε w → ∀ S : LinkCobordism L₀ L₁,
      S.carrier = (fun q => q + w q) '' T.carrier → ∀ τ, |τ - t| ≤ ε →
      ∀ a ∈ S.carrier, ∀ b ∈ S.carrier, ∀ a' ∈ S.carrier, ∀ b' ∈ S.carrier,
        a.2 = τ → b.2 = τ → a'.2 = τ → b'.2 = τ → shadowPoint a = shadowPoint b → a ≠ b →
        shadowPoint a' = shadowPoint b' → a' ≠ b' → ‖shadowPoint a - shadowPoint a'‖ ≤ ε →
          shadowPoint a = shadowPoint a' := by
  by_contra hne
  push Not at hne
  choose w hw S hS τ hτ a ha b hb a' ha' b' hb' hat hbt ha't hb't hab hanb ha'b' ha'nb' hclose
    hdiff using fun m : ℕ => hne ((m : ℝ) + 1)⁻¹ (by positivity)
  have hδ : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  choose x hx hxa using fun m => (hS m).subset (ha m)
  choose y hy hyb using fun m => (hS m).subset (hb m)
  choose x' hx' hxa' using fun m => (hS m).subset (ha' m)
  choose y' hy' hyb' using fun m => (hS m).subset (hb' m)
  obtain ⟨⟨p, q, p', q'⟩, ⟨hp, hq, hp', hq'⟩, φ, hφ, hlim⟩ :=
    (T.isCompact.prod (T.isCompact.prod (T.isCompact.prod T.isCompact))).tendsto_subseq
      (x := fun m => (x m, y m, x' m, y' m)) fun m => ⟨hx m, hy m, hx' m, hy' m⟩
  have hδ' := hδ.comp hφ.tendsto_atTop
  have hw' := fun m => hw (φ m)
  -- the moved points tend to the same limits, at the time `t`
  have moved : ∀ {z z' : ℕ → SpaceTime} {s : SpaceTime},
      (∀ m, z m + w m (z m) = z' m) → Tendsto (fun m => z (φ m)) atTop (𝓝 s) →
        Tendsto (fun m => z' (φ m)) atTop (𝓝 s) := fun hzz hzs => by
    simpa only [hzz] using tendsto_add_shift hw' hδ' hzs
  have la := moved hxa hlim.fst_nhds
  have lb := moved hyb hlim.snd_nhds.fst_nhds
  have la' := moved hxa' hlim.snd_nhds.snd_nhds.fst_nhds
  have lb' := moved hyb' hlim.snd_nhds.snd_nhds.snd_nhds
  have hτt : Tendsto (fun m => τ (φ m)) atTop (𝓝 t) := tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ => norm_nonneg _) (fun m => by simpa using hτ (φ m)) hδ')
  have htime : ∀ {z : ℕ → SpaceTime} {s : SpaceTime}, (∀ m, (z m).2 = τ m) →
      Tendsto (fun m => z (φ m)) atTop (𝓝 s) → s.2 = t := fun hz hs =>
    tendsto_nhds_unique (((continuous_snd.tendsto _).comp hs).congr fun m => hz (φ m)) hτt
  have hmem : ∀ {s : SpaceTime}, s ∈ T.carrier → s.2 = t →
      s ∈ {p ∈ T.carrier | p.2 = t ∧ shadowPoint p ∈ univ} := fun h1 h2 => ⟨h1, h2, mem_univ _⟩
  have hvert : ∀ {s : SpaceTime}, s ∈ T.carrier → s.2 = t →
      ∀ v ∈ tangentSpan T.carrier s, shadowTime v = 0 → v = 0 := fun h1 h2 =>
    (hasNoVerticalTangent_iff T).1 (h.1 _ (hmem h1 h2)).2
  have hsh : Continuous shadowPoint := by unfold shadowPoint; fun_prop
  have hshadow : ∀ {z z' : ℕ → SpaceTime} {s s' : SpaceTime},
      (∀ m, shadowPoint (z m) = shadowPoint (z' m)) → Tendsto (fun m => z (φ m)) atTop (𝓝 s) →
        Tendsto (fun m => z' (φ m)) atTop (𝓝 s') → shadowPoint s = shadowPoint s' :=
    fun hzz hs hs' => tendsto_nhds_unique
      (((hsh.tendsto _).comp hs).congr fun m => hzz (φ m)) ((hsh.tendsto _).comp hs')
  -- two different points of the moved slice over one point have different limits
  have hapart : ∀ {z z' u u' : ℕ → SpaceTime} {s : SpaceTime}, (∀ m, z m ∈ T.carrier) →
      (∀ m, z' m ∈ T.carrier) → (∀ m, z m + w m (z m) = u m) →
      (∀ m, z' m + w m (z' m) = u' m) → (∀ m, (u m).2 = τ m) → (∀ m, (u' m).2 = τ m) →
      (∀ m, shadowPoint (u m) = shadowPoint (u' m)) → (∀ m, u m ≠ u' m) →
      Tendsto (fun m => z (φ m)) atTop (𝓝 s) → Tendsto (fun m => z' (φ m)) atTop (𝓝 s) →
        False := by
    intro z z' u u' s hz hz' hu hu' hut hu't hsame huu hzs hz's
    obtain ⟨r, hr, hev⟩ := T.eventually_injOn shadowTime hw' hδ'
      (T.isCompact.isClosed.mem_of_tendsto hzs (Eventually.of_forall fun m => hz (φ m)))
      (hvert (T.isCompact.isClosed.mem_of_tendsto hzs (Eventually.of_forall fun m => hz (φ m)))
        (htime hut (moved hu hzs)))
    obtain ⟨m, hm, h1, h2⟩ := (hev.and ((hzs.eventually (ball_mem_nhds s hr)).and
      (hz's.eventually (ball_mem_nhds s hr)))).exists
    refine huu (φ m) ?_
    have e := hm ⟨hz _, h1⟩ ⟨hz' _, h2⟩ (by
      simp only [hu, hu', shadowTime_apply, hut, hu't, hsame])
    rw [← hu, ← hu', e]
  have hpq : p ≠ q := fun e => hapart hx hy hxa hyb hat hbt hab hanb hlim.fst_nhds
    (e ▸ hlim.snd_nhds.fst_nhds)
  have hp'q' : p' ≠ q' := fun e => hapart hx' hy' hxa' hyb' ha't hb't ha'b' ha'nb'
    hlim.snd_nhds.snd_nhds.fst_nhds (e ▸ hlim.snd_nhds.snd_nhds.snd_nhds)
  have hclose' : shadowPoint p = shadowPoint p' := by
    refine sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_tendsto_of_tendsto
      (((hsh.tendsto _).comp la).sub ((hsh.tendsto _).comp la')).norm hδ'
      (Eventually.of_forall fun m => ?_)))
    exact hclose (φ m)
  -- two pairs of points with the same limits and different shadows give tangents that do not cross
  have core : ∀ {z z' u u' : ℕ → SpaceTime}, (∀ m, z m ∈ T.carrier) → (∀ m, z' m ∈ T.carrier) →
      (∀ m, z m + w m (z m) = u m) → (∀ m, z' m + w m (z' m) = u' m) → (∀ m, (u m).2 = τ m) →
      (∀ m, (u' m).2 = τ m) → (∀ m, shadowPoint (u m) = shadowPoint (u' m)) →
      (∀ m, shadowPoint (a' m) = shadowPoint (u m)) →
      Tendsto (fun m => z (φ m)) atTop (𝓝 p) → Tendsto (fun m => z' (φ m)) atTop (𝓝 q) →
        False := by
    intro z z' u u' hz hz' hu hu' hut hu't huu' ha'u hzp hz'q
    set N : ℕ → ℝ := fun m => ‖a (φ m) - u (φ m)‖ + ‖b (φ m) - u' (φ m)‖
    have hN : ∀ m, 0 < N m := fun m => lt_of_lt_of_le (norm_pos_iff.2 (sub_ne_zero.2 fun e =>
      hdiff (φ m) ((congrArg shadowPoint e).trans (ha'u _).symm)))
      (le_add_of_nonneg_right (norm_nonneg _))
    obtain ⟨⟨v₁, v₂⟩, hv, ψ, hψ, hlim'⟩ :=
      (isCompact_closedBall (0 : SpaceTime × SpaceTime) 1).tendsto_subseq
        (x := fun m => (N m)⁻¹ • (a (φ m) - u (φ m), b (φ m) - u' (φ m))) fun m => by
          rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (hN m).le,
            inv_mul_le_one₀ (hN m), Prod.norm_def]
          exact max_le (le_add_of_nonneg_right (norm_nonneg _))
            (le_add_of_nonneg_left (norm_nonneg _))
    have hone : 1 = ‖v₁‖ + ‖v₂‖ := by
      refine tendsto_nhds_unique ?_ (hlim'.fst_nhds.norm.add hlim'.snd_nhds.norm)
      refine tendsto_const_nhds.congr fun m => ?_
      simp only [comp_apply, Prod.smul_fst, Prod.smul_snd, norm_smul, norm_inv,
        Real.norm_of_nonneg (hN (ψ m)).le, ← mul_add]
      exact (inv_mul_cancel₀ (hN (ψ m)).ne').symm
    have hδ'' := hδ'.comp hψ.tendsto_atTop
    -- the rescaled secants of the moved surface are tangent in the limit
    have tan : ∀ {z z' u u' : ℕ → SpaceTime} {s v : SpaceTime}, (∀ m, z m ∈ T.carrier) →
        (∀ m, z' m ∈ T.carrier) → (∀ m, z m + w m (z m) = u m) →
        (∀ m, z' m + w m (z' m) = u' m) → (∀ m, (u m).2 = τ m) → (∀ m, (u' m).2 = τ m) →
        Tendsto (fun m => z (φ m)) atTop (𝓝 s) → Tendsto (fun m => z' (φ m)) atTop (𝓝 s) →
        Tendsto (fun m => (N (ψ m))⁻¹ • (u (φ (ψ m)) - u' (φ (ψ m)))) atTop (𝓝 v) →
          v ∈ tangentSpan T.carrier s ∧ v.2 = 0 := by
      intro z z' u u' s v hz hz' hu hu' hut hu't hzs hz's hv
      set d : ℕ → SpaceTime := fun m => (N (ψ m))⁻¹ • (z (φ (ψ m)) - z' (φ (ψ m)))
      set e : ℕ → SpaceTime := fun m =>
        (N (ψ m))⁻¹ • (w (φ (ψ m)) (z (φ (ψ m))) - w (φ (ψ m)) (z' (φ (ψ m))))
      have hde : ∀ m, (N (ψ m))⁻¹ • (u (φ (ψ m)) - u' (φ (ψ m))) = d m + e m := fun m => by
        rw [← hu, ← hu', ← smul_add, add_sub_add_comm]
      have hed : ∀ m, ‖e m‖ ≤ ((φ (ψ m) : ℝ) + 1)⁻¹ * ‖d m‖ := fun m => by
        simp only [e, d, norm_smul]
        exact (mul_le_mul_of_nonneg_left ((hw _).norm_sub_le _ _) (norm_nonneg _)).trans_eq
          (by ring)
      have hbound : ∀ᶠ m in atTop, ‖e m‖ ≤ ((φ (ψ m) : ℝ) + 1)⁻¹ * (2 * ‖d m + e m‖) := by
        filter_upwards [hδ''.eventually (eventually_le_nhds (show (0 : ℝ) < 1 / 2 by norm_num))]
          with m hm
        refine (hed m).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        have h1 := norm_sub_le (d m + e m) (e m)
        have h2 := mul_le_mul_of_nonneg_right (show ((φ (ψ m) : ℝ) + 1)⁻¹ ≤ 1 / 2 from hm)
          (norm_nonneg (d m))
        rw [add_sub_cancel_right] at h1
        linarith [hed m]
      have hv' : Tendsto (fun m => d m + e m) atTop (𝓝 v) := hv.congr hde
      have he : Tendsto e atTop (𝓝 0) := squeeze_zero_norm' hbound
        (by simpa using hδ''.mul (hv'.norm.const_mul 2))
      refine ⟨T.mem_tangentSpan_of_secant (fun m => hz (φ (ψ m))) (fun m => hz' (φ (ψ m)))
        (hzs.comp hψ.tendsto_atTop) (hz's.comp hψ.tendsto_atTop)
        (show Tendsto d atTop (𝓝 v) by simpa using hv'.sub he),
        tendsto_nhds_unique ((continuous_snd.tendsto v).comp hv)
          (tendsto_const_nhds.congr fun m => by simp [hut, hu't])⟩
    obtain ⟨h₁, h₁t⟩ := tan hx hz hxa hu hat hut hlim.fst_nhds hzp hlim'.fst_nhds
    obtain ⟨h₂, h₂t⟩ := tan hy hz' hyb hu' hbt hu't hlim.snd_nhds.fst_nhds hz'q hlim'.snd_nhds
    have hsh₁₂ : shadowPoint v₁ = shadowPoint v₂ := by
      refine tendsto_nhds_unique (((hsh.tendsto _).comp hlim'.fst_nhds).congr fun m => ?_)
        ((hsh.tendsto _).comp hlim'.snd_nhds)
      have e1 := hab (φ (ψ m))
      have e2 := huu' (φ (ψ m))
      simp only [shadowPoint, comp_apply, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
        PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Prod.mk.injEq] at e1 e2 ⊢
      exact ⟨by rw [e1.1, e2.1], by rw [e1.2, e2.2]⟩
    have hcr : Link.planeCross (shadowPoint v₁) (shadowPoint v₂) = 0 := by
      rw [hsh₁₂, Link.planeCross]
      ring
    have hzero : ∀ {v v' s : SpaceTime}, s ∈ T.carrier → s.2 = t → v ∈ tangentSpan T.carrier s →
        v.2 = 0 → shadowPoint v' = shadowPoint v → v' = 0 → v = 0 := fun hs hst hv hv2 e e0 =>
      hvert hs hst _ hv (by
        subst e0
        simp only [shadowTime_apply, ← e, hv2]
        simp [shadowPoint])
    rcases h.2.1 p (hmem hp (htime hat la)) q (hmem hq (htime hbt lb)) (hshadow hab la lb) hpq
      v₁ h₁ v₂ h₂ h₁t h₂t hcr with e | e
    · have e' : v₂ = 0 := hzero hq (htime hbt lb) h₂ h₂t hsh₁₂ e
      rw [show v₁ = 0 from e, e'] at hone
      simp at hone
    · have e' : v₁ = 0 := hzero hp (htime hat la) h₁ h₁t hsh₁₂.symm e
      rw [show v₂ = 0 from e, e'] at hone
      simp at hone
  -- of the two points at the limit one is the limit of the first point of the second pair
  rcases h.2.2 p (hmem hp (htime hat la)) q (hmem hq (htime hbt lb)) p'
    (hmem hp' (htime ha't la')) (hshadow hab la lb) hclose' with e | e | e
  · exact hpq e
  · subst e
    rcases h.2.2 p (hmem hp (htime hat la)) q (hmem hq (htime hbt lb)) q'
      (hmem hq' (htime hb't lb')) (hshadow hab la lb) (hshadow ha'b' la' lb') with e | e | e
    · exact hpq e
    · exact hp'q' e
    · exact core hx' hy' hxa' hyb' ha't hb't ha'b' (fun _ => rfl)
        hlim.snd_nhds.snd_nhds.fst_nhds (e ▸ hlim.snd_nhds.snd_nhds.snd_nhds)
  · subst e
    rcases h.2.2 p (hmem hp (htime hat la)) q (hmem hq (htime hbt lb)) q'
      (hmem hq' (htime hb't lb')) (hshadow hab la lb)
      (hclose'.trans (hshadow ha'b' la' lb')) with e | e | e
    · exact hpq e
    · exact core hy' hx' hyb' hxa' hb't ha't (fun m => (ha'b' m).symm) ha'b'
        (e ▸ hlim.snd_nhds.snd_nhds.snd_nhds) hlim.snd_nhds.snd_nhds.fst_nhds
    · exact hp'q' e

end Canon.LinkCobordism

end
