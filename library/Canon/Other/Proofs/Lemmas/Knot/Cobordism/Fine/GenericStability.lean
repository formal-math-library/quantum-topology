import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.Expanded
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.TangentPlanes
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Column
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Orientation
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# General position survives small changes of time

Where the slice at one time is in general position over a closed set of the plane, so are the
slices of every surface got by changing the times slightly, by an amount that depends on the place
in the plane and varies slowly with it.

## Main results

* `LinkCobordism.exists_isGenericOver_of_small`.
-/

noncomputable section

open Set Filter Function Topology Module
open scoped ContDiff

namespace Canon.LinkCobordism

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

variable {L₀ L₁ : Link} (T : LinkCobordism L₀ L₁)

/-- Of unit tangent vectors along a converging sequence a subsequence converges to a unit tangent
vector. -/
theorem exists_tendsto_unit_tangent {z : ℕ → SpaceTime} {p : SpaceTime}
    (hz : ∀ n, z n ∈ T.carrier) (hzp : Tendsto z atTop (𝓝 p)) {v : ℕ → SpaceTime}
    (hv : ∀ n, v n ∈ tangentSpan T.carrier (z n)) (hv1 : ∀ n, ‖v n‖ = 1) :
    ∃ (φ : ℕ → ℕ) (w : SpaceTime), StrictMono φ ∧ Tendsto (v ∘ φ) atTop (𝓝 w) ∧
      w ∈ tangentSpan T.carrier p ∧ ‖w‖ = 1 := by
  obtain ⟨w, -, φ, hφ, hlim⟩ := (isCompact_sphere (0 : SpaceTime) 1).tendsto_subseq
    (x := v) fun n => by simp [hv1 n]
  refine ⟨φ, w, hφ, hlim, T.mem_tangentSpan_of_tendsto (fun n => hz (φ n))
    (hzp.comp hφ.tendsto_atTop) (fun n => hv (φ n)) hlim, ?_⟩
  exact tendsto_nhds_unique hlim.norm (by simp [hv1])

variable {t : ℝ} {U : Set (ℝ × ℝ)}

/-- Near a slice in general position over a closed set the surface is almost so at all times:
tangent vectors of small slope are not vertical and not all tangent vectors are of small slope,
two sheets over one point cross, and no three lie over one. -/
theorem exists_slope_bound (hU : IsClosed U)
    (hgen : T.IsGenericOver t U) : ∃ η > 0,
    (∀ z ∈ T.carrier, |z.2 - t| ≤ η → shadowPoint z ∈ U →
      (∃ v ∈ tangentSpan T.carrier z, η * ‖v‖ < |v.2|) ∧
      ∀ v ∈ tangentSpan T.carrier z, |v.2| ≤ η * ‖v‖ → shadowPoint v = 0 → v = 0) ∧
    (∀ z ∈ T.carrier, ∀ w ∈ T.carrier, |z.2 - t| ≤ η → z.2 = w.2 → shadowPoint z ∈ U →
      shadowPoint z = shadowPoint w → z ≠ w →
      ∀ v ∈ tangentSpan T.carrier z, ∀ u ∈ tangentSpan T.carrier w, |v.2| ≤ η * ‖v‖ →
        |u.2| ≤ η * ‖u‖ → Link.planeCross (shadowPoint v) (shadowPoint u) = 0 → v = 0 ∨ u = 0) ∧
    ∀ z ∈ T.carrier, ∀ w ∈ T.carrier, ∀ r ∈ T.carrier, |z.2 - t| ≤ η → z.2 = w.2 → z.2 = r.2 →
      shadowPoint z ∈ U → shadowPoint z = shadowPoint w → shadowPoint z = shadowPoint r →
      z = w ∨ z = r ∨ w = r := by
  let e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hepos : ∀ n, 0 < e n := fun n => by positivity
  have hc : Continuous shadowPoint :=
    (((EuclideanSpace.proj (0 : Fin 3)).continuous).comp continuous_fst).prodMk
      (((EuclideanSpace.proj (1 : Fin 3)).continuous).comp continuous_fst)
  -- a bad sequence has a limit over the set at the time
  have hlimit : ∀ {z : ℕ → SpaceTime}, (∀ n, z n ∈ T.carrier) → (∀ n, |(z n).2 - t| ≤ e n) →
      (∀ n, shadowPoint (z n) ∈ U) → ∃ (φ : ℕ → ℕ) (p : SpaceTime), StrictMono φ ∧
        Tendsto (z ∘ φ) atTop (𝓝 p) ∧ p ∈ T.carrier ∧ p.2 = t ∧ shadowPoint p ∈ U := by
    intro z hz hzt hzU
    obtain ⟨p, hp, φ, hφ, hlim⟩ := T.isCompact.tendsto_subseq hz
    refine ⟨φ, p, hφ, hlim, hp, ?_,
      hU.mem_of_tendsto ((hc.tendsto p).comp hlim) (Eventually.of_forall fun n => hzU (φ n))⟩
    refine tendsto_nhds_unique ((continuous_snd.tendsto p).comp hlim) ?_
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => ?_) (he.comp hφ.tendsto_atTop))
    simpa [Real.dist_eq] using hzt (φ n)
  -- vectors of small slope have horizontal limits
  have hflat : ∀ {v : ℕ → SpaceTime} {φ : ℕ → ℕ} {w : SpaceTime}, StrictMono φ →
      Tendsto (v ∘ φ) atTop (𝓝 w) → (∀ n, ‖v n‖ = 1) → (∀ n, |(v n).2| ≤ e n * ‖v n‖) →
      w.2 = 0 := fun {v φ w} hφ hlim hv1 hv => by
    refine tendsto_nhds_unique ((continuous_snd.tendsto w).comp hlim) ?_
    refine tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => ?_) (he.comp hφ.tendsto_atTop))
    simpa [hv1] using hv (φ n)
  -- near a point over the set the projection is injective
  have hinj : ∀ p ∈ T.carrier, p.2 = t → shadowPoint p ∈ U →
      ∃ N ∈ 𝓝 p, InjOn (fun q : SpaceTime => (shadowPoint q, q.2)) (T.carrier ∩ N) := by
    intro p hp hpt hpU
    have hg : ContDiff ℝ 1 fun q : SpaceTime => (shadowPoint q, q.2) := by
      unfold shadowPoint; fun_prop
    refine (T.isExpandedNear_of_tangentSpan hp hg fun v hv h0 => ?_).exists_injOn
    let L : SpaceTime →L[ℝ] (ℝ × ℝ) × ℝ :=
      ((((EuclideanSpace.proj (0 : Fin 3)).comp (ContinuousLinearMap.fst ℝ R3 ℝ)).prod
        ((EuclideanSpace.proj (1 : Fin 3)).comp (ContinuousLinearMap.fst ℝ R3 ℝ)))).prod
        (ContinuousLinearMap.snd ℝ R3 ℝ)
    have hL : (fun q : SpaceTime => (shadowPoint q, q.2)) = ⇑L := rfl
    rw [hL, L.fderiv] at h0
    exact (hgen.1 p ⟨hp, hpt, hpU⟩).2 v hv (congrArg Prod.snd h0) (congrArg Prod.fst h0)
  have norm_smul_one : ∀ {v : SpaceTime}, v ≠ 0 → ‖‖v‖⁻¹ • v‖ = 1 := fun h => norm_smul_inv_norm h
  have hscale : ∀ {v : SpaceTime} {η : ℝ}, |v.2| ≤ η * ‖v‖ → v ≠ 0 →
      |(‖v‖⁻¹ • v).2| ≤ η * ‖‖v‖⁻¹ • v‖ := fun {v η} h hne => by
    rw [norm_smul_one hne, mul_one, Prod.smul_snd, smul_eq_mul, abs_mul, abs_inv, abs_norm,
      inv_mul_le_iff₀ (norm_pos_iff.2 hne)]
    linarith
  by_contra hcon
  push Not at hcon
  have hbad : ∀ n, _ := fun n => hcon (e n) (hepos n)
  by_cases h1 : ∃ᶠ n in atTop, ¬ ∀ z ∈ T.carrier, |z.2 - t| ≤ e n → shadowPoint z ∈ U →
      (∃ v ∈ tangentSpan T.carrier z, e n * ‖v‖ < |v.2|) ∧
      ∀ v ∈ tangentSpan T.carrier z, |v.2| ≤ e n * ‖v‖ → shadowPoint v = 0 → v = 0
  · obtain ⟨ψ, hψ, hb⟩ := extraction_of_frequently_atTop h1
    push Not at hb
    choose z hz hzt hzU hzb using hb
    have he' : ∀ n, e (ψ n) ≤ e n := fun n =>
      one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (hψ.id_le n) 1)
    obtain ⟨φ, p, hφ, hlim, hp, hpt, hpU⟩ :=
      hlimit hz (fun n => (hzt n).trans (he' n)) hzU
    obtain ⟨hreg, hvert⟩ := hgen.1 p ⟨hp, hpt, hpU⟩
    simp only [IsCriticalPoint, hp, true_and, not_forall] at hreg
    obtain ⟨u, hu, hu2⟩ := hreg
    obtain ⟨w, hw, hwu⟩ := T.exists_tendsto_tangentSpan hp (fun n => hz (φ n)) hlim hu
    have hsteep : ∀ᶠ n in atTop, e (ψ (φ n)) * ‖w n‖ < |(w n).2| := by
      have h0 : Tendsto (fun n => e (ψ (φ n)) * ‖w n‖) atTop (𝓝 (0 * ‖u‖)) :=
        (he.comp (hψ.comp hφ).tendsto_atTop).mul hwu.norm
      rw [zero_mul] at h0
      exact h0.eventually_lt ((continuous_abs.comp continuous_snd).tendsto u |>.comp hwu)
        (abs_pos.2 hu2)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hsteep
    have hv : ∀ n, ∃ v ∈ tangentSpan T.carrier (z (φ (n + N))),
        |v.2| ≤ e (ψ (φ (n + N))) * ‖v‖ ∧ shadowPoint v = 0 ∧ v ≠ 0 := fun n =>
      hzb _ ⟨w (n + N), hw _, hN _ (Nat.le_add_left N n)⟩
    choose v hv hv2 hv0 hvne using hv
    obtain ⟨φ', v', hφ', hlim', hv', hv'1⟩ := T.exists_tendsto_unit_tangent
      (fun n => hz (φ (n + N))) (hlim.comp (tendsto_add_atTop_nat N))
      (v := fun n => ‖v n‖⁻¹ • v n) (fun n => Submodule.smul_mem _ _ (hv n))
      (fun n => norm_smul_one (hvne n))
    have h2 : v'.2 = 0 := hflat hφ' hlim' (fun n => norm_smul_one (hvne n)) fun n =>
      (hscale (hv2 n) (hvne n)).trans (mul_le_mul_of_nonneg_right
        (((he' _).trans (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right ((Nat.le_add_right n N).trans (hφ.id_le _)) 1))))
        (norm_nonneg _))
    have h0 : shadowPoint v' = 0 := by
      refine tendsto_nhds_unique ((hc.tendsto v').comp hlim') ?_
      refine tendsto_const_nhds.congr fun n => ?_
      have := hv0 (φ' n)
      simp only [shadowPoint, Prod.mk_eq_zero] at this
      simp [shadowPoint, this.1, this.2, Prod.ext_iff]
    rw [hvert v' hv' h2 h0, norm_zero] at hv'1
    exact zero_ne_one hv'1
  rw [not_frequently] at h1
  by_cases h2 : ∃ᶠ n in atTop, ¬ ∀ z ∈ T.carrier, ∀ w ∈ T.carrier, |z.2 - t| ≤ e n → z.2 = w.2 →
      shadowPoint z ∈ U → shadowPoint z = shadowPoint w → z ≠ w →
      ∀ v ∈ tangentSpan T.carrier z, ∀ u ∈ tangentSpan T.carrier w, |v.2| ≤ e n * ‖v‖ →
        |u.2| ≤ e n * ‖u‖ → Link.planeCross (shadowPoint v) (shadowPoint u) = 0 → v = 0 ∨ u = 0
  · obtain ⟨ψ, hψ, hb⟩ := extraction_of_frequently_atTop h2
    push Not at hb
    choose z hz w hw hzt heq hzU hsh hne v hv u hu hv2 hu2 hcr hv0 hu0 using hb
    have he' : ∀ n, e (ψ n) ≤ e n := fun n =>
      one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (hψ.id_le n) 1)
    obtain ⟨φ, p, hφ, hlim, hp, hpt, hpU⟩ :=
      hlimit hz (fun n => (hzt n).trans (he' n)) hzU
    obtain ⟨q, hq, φ', hφ', hlim'⟩ := T.isCompact.tendsto_subseq fun n => hw (φ n)
    have hlimz : Tendsto (z ∘ φ ∘ φ') atTop (𝓝 p) := hlim.comp hφ'.tendsto_atTop
    have hsame : shadowPoint p = shadowPoint q :=
      tendsto_nhds_unique ((hc.tendsto p).comp hlimz)
        (((hc.tendsto q).comp hlim').congr fun n => (hsh _).symm)
    have hqt : q.2 = t := hpt ▸ tendsto_nhds_unique ((continuous_snd.tendsto q).comp hlim')
      (((continuous_snd.tendsto p).comp hlimz).congr fun n => heq _)
    by_cases hpq : p = q
    · subst hpq
      obtain ⟨N, hN, hinjN⟩ := hinj p hp hpt hpU
      obtain ⟨n, hn, hn'⟩ := ((hlimz.eventually hN).and (hlim'.eventually hN)).exists
      exact hne _ (hinjN ⟨hz _, hn⟩ ⟨hw _, hn'⟩ (Prod.ext (hsh _) (heq _)))
    · obtain ⟨φ₁, v', hφ₁, hlim₁, hv', hv'1⟩ := T.exists_tendsto_unit_tangent
        (fun n => hz (φ (φ' n))) hlimz (v := fun n => ‖v (φ (φ' n))‖⁻¹ • v (φ (φ' n)))
        (fun n => Submodule.smul_mem _ _ (hv _)) (fun n => norm_smul_one (hv0 _))
      obtain ⟨φ₂, u', hφ₂, hlim₂, hu', hu'1⟩ := T.exists_tendsto_unit_tangent
        (fun n => hw (φ (φ' (φ₁ n)))) (hlim'.comp hφ₁.tendsto_atTop)
        (v := fun n => ‖u (φ (φ' (φ₁ n)))‖⁻¹ • u (φ (φ' (φ₁ n))))
        (fun n => Submodule.smul_mem _ _ (hu _)) (fun n => norm_smul_one (hu0 _))
      have hmono : ∀ (χ : ℕ → ℕ), StrictMono χ → ∀ n, e (ψ (χ n)) ≤ e n := fun χ hχ n =>
        one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right ((hχ.id_le n).trans (hψ.id_le _)) 1)
      have hv'2 : v'.2 = 0 := hflat hφ₁ hlim₁ (fun n => norm_smul_one (hv0 _)) fun n =>
        (hscale (hv2 _) (hv0 _)).trans (mul_le_mul_of_nonneg_right
          (hmono _ (hφ.comp hφ') n) (norm_nonneg _))
      have hu'2 : u'.2 = 0 := hflat hφ₂ hlim₂ (fun n => norm_smul_one (hu0 _)) fun n =>
        (hscale (hu2 _) (hu0 _)).trans (mul_le_mul_of_nonneg_right
          (hmono _ ((hφ.comp hφ').comp hφ₁) n) (norm_nonneg _))
      have hcr' : Link.planeCross (shadowPoint v') (shadowPoint u') = 0 := by
        have hcont : Continuous fun q : SpaceTime × SpaceTime =>
            Link.planeCross (shadowPoint q.1) (shadowPoint q.2) := by
          unfold Link.planeCross shadowPoint; fun_prop
        refine tendsto_nhds_unique ((hcont.tendsto (v', u')).comp
          ((hlim₁.comp hφ₂.tendsto_atTop).prodMk_nhds hlim₂)) ?_
        refine tendsto_const_nhds.congr fun n => ?_
        have := hcr (φ (φ' (φ₁ (φ₂ n))))
        simp only [Link.planeCross, shadowPoint] at this
        simp [Link.planeCross, shadowPoint]
        linear_combination
          -(‖v (φ (φ' (φ₁ (φ₂ n))))‖⁻¹ * ‖u (φ (φ' (φ₁ (φ₂ n))))‖⁻¹) * this
      rcases hgen.2.1 p ⟨hp, hpt, hpU⟩ q ⟨hq, hqt, hsame ▸ hpU⟩ hsame hpq v' hv' u' hu' hv'2 hu'2
          hcr' with h | h
      · rw [h, norm_zero] at hv'1; exact zero_ne_one hv'1
      · rw [h, norm_zero] at hu'1; exact zero_ne_one hu'1
  rw [not_frequently] at h2
  obtain ⟨M, hM⟩ := eventually_atTop.1 (h1.and h2)
  have h3 : ∀ n, ∃ z ∈ T.carrier, ∃ w ∈ T.carrier, ∃ r ∈ T.carrier, |z.2 - t| ≤ e (n + M) ∧
      z.2 = w.2 ∧ z.2 = r.2 ∧ shadowPoint z ∈ U ∧ shadowPoint z = shadowPoint w ∧
      shadowPoint z = shadowPoint r ∧ z ≠ w ∧ z ≠ r ∧ w ≠ r := fun n =>
    hbad (n + M) (not_not.1 (hM _ (Nat.le_add_left M n)).1)
      (not_not.1 (hM _ (Nat.le_add_left M n)).2)
  choose z hz w hw r hr hzt heq heq' hzU hsh hsh' hzw hzr hwr using h3
  obtain ⟨φ, p, hφ, hlim, hp, hpt, hpU⟩ := hlimit hz (fun n => (hzt n).trans
    (one_div_le_one_div_of_le (by positivity) (by simp : (n : ℝ) + 1 ≤ ((n + M : ℕ) : ℝ) + 1)))
      hzU
  obtain ⟨q, hq, φ', hφ', hlim'⟩ := T.isCompact.tendsto_subseq fun n => hw (φ n)
  obtain ⟨s, hs, φ'', hφ'', hlim''⟩ := T.isCompact.tendsto_subseq fun n => hr (φ (φ' n))
  have lz : Tendsto (z ∘ φ ∘ φ' ∘ φ'') atTop (𝓝 p) :=
    (hlim.comp hφ'.tendsto_atTop).comp hφ''.tendsto_atTop
  have lw : Tendsto (w ∘ φ ∘ φ' ∘ φ'') atTop (𝓝 q) := hlim'.comp hφ''.tendsto_atTop
  have hq' : shadowPoint p = shadowPoint q ∧ q.2 = t :=
    ⟨tendsto_nhds_unique ((hc.tendsto p).comp lz) (((hc.tendsto q).comp lw).congr fun n =>
      (hsh _).symm), hpt ▸ tendsto_nhds_unique ((continuous_snd.tendsto q).comp lw)
      (((continuous_snd.tendsto p).comp lz).congr fun n => heq _)⟩
  have hs' : shadowPoint p = shadowPoint s ∧ s.2 = t :=
    ⟨tendsto_nhds_unique ((hc.tendsto p).comp lz) (((hc.tendsto s).comp hlim'').congr fun n =>
      (hsh' _).symm), hpt ▸ tendsto_nhds_unique ((continuous_snd.tendsto s).comp hlim'')
      (((continuous_snd.tendsto p).comp lz).congr fun n => heq' _)⟩
  rcases hgen.2.2 p ⟨hp, hpt, hpU⟩ q ⟨hq, hq'.2, hq'.1 ▸ hpU⟩ s ⟨hs, hs'.2, hs'.1 ▸ hpU⟩
      hq'.1 hs'.1 with rfl | rfl | rfl
  · obtain ⟨N, hN, hinjN⟩ := hinj p hp hpt hpU
    obtain ⟨n, hn, hn'⟩ := ((lz.eventually hN).and (lw.eventually hN)).exists
    exact hzw _ (hinjN ⟨hz _, hn⟩ ⟨hw _, hn'⟩ (Prod.ext (hsh _) (heq _)))
  · obtain ⟨N, hN, hinjN⟩ := hinj p hp hpt hpU
    obtain ⟨n, hn, hn'⟩ := ((lz.eventually hN).and (hlim''.eventually hN)).exists
    exact hzr _ (hinjN ⟨hz _, hn⟩ ⟨hr _, hn'⟩ (Prod.ext (hsh' _) (heq' _)))
  · obtain ⟨N, hN, hinjN⟩ := hinj q hq hq'.2 (hq'.1 ▸ hpU)
    obtain ⟨n, hn, hn'⟩ := ((lw.eventually hN).and (hlim''.eventually hN)).exists
    exact hwr _ (hinjN ⟨hw _, hn⟩ ⟨hr _, hn'⟩
      (Prod.ext ((hsh _).symm.trans (hsh' _)) ((heq _).symm.trans (heq' _))))

/-- Surfaces got by small slowly varying changes of time that depend on the place in the plane
alone keep general position near a time where the surface has it. -/
theorem exists_isGenericOver_of_small (hU : IsClosed U)
    (hgen : T.IsGenericOver t U) : ∃ η > 0, ∀ (T' : LinkCobordism L₀ L₁) (Θ : (ℝ × ℝ) × ℝ → ℝ),
      Differentiable ℝ Θ →
      T'.carrier = {z : SpaceTime | (z.1, z.2 + Θ (shadowPoint z, z.2)) ∈ T.carrier} →
      ∀ τ, (∀ x ∈ U, |τ + Θ (x, τ) - t| ≤ η ∧
        ∀ v, |fderiv ℝ Θ (x, τ) (v, 0)| ≤ η * ‖v‖) →
        T'.IsGenericOver τ U := by
  obtain ⟨η, hη, hone, htwo, hthree⟩ := T.exists_slope_bound hU hgen
  refine ⟨η, hη, fun T' Θ hΘ hT' τ hsmall => ?_⟩
  let ι : SpaceTime →L[ℝ] (ℝ × ℝ) × ℝ :=
    ((((EuclideanSpace.proj (0 : Fin 3)).comp (ContinuousLinearMap.fst ℝ R3 ℝ)).prod
      ((EuclideanSpace.proj (1 : Fin 3)).comp (ContinuousLinearMap.fst ℝ R3 ℝ)))).prod
      (ContinuousLinearMap.snd ℝ R3 ℝ)
  let χ : SpaceTime → SpaceTime := fun z => (z.1, z.2 + Θ (shadowPoint z, z.2))
  let D : SpaceTime → SpaceTime →L[ℝ] SpaceTime := fun z =>
    (ContinuousLinearMap.fst ℝ R3 ℝ).prod
      (ContinuousLinearMap.snd ℝ R3 ℝ + (fderiv ℝ Θ (shadowPoint z, z.2)).comp ι)
  have hD : ∀ z, HasFDerivAt χ (D z) z := fun z =>
    hasFDerivAt_fst.prodMk
      (hasFDerivAt_snd.add (((hΘ _).hasFDerivAt).comp z (ι.hasFDerivAt (x := z))))
  have hmaps : MapsTo χ T'.carrier T.carrier := fun z hz => by rwa [hT'] at hz
  have himg : ∀ z v, v ∈ tangentSpan T'.carrier z → D z v ∈ tangentSpan T.carrier (χ z) :=
    fun z v hv => tangentSpan_le_comap (hD z).hasFDerivWithinAt hmaps hv
  have hslope : ∀ z, z.2 = τ → shadowPoint z ∈ U → ∀ v : SpaceTime, v.2 = 0 →
      |(D z v).2| ≤ η * ‖D z v‖ := fun z hzτ hzU v hv => by
    have hι : ‖(ι v).1‖ ≤ ‖v.1‖ :=
      max_le (PiLp.norm_apply_le v.1 0) (PiLp.norm_apply_le v.1 1)
    have he : ι v = ((ι v).1, 0) := Prod.ext rfl hv
    have hb := (hsmall _ hzU).2 (ι v).1
    rw [← hzτ, ← he] at hb
    show |v.2 + fderiv ℝ Θ (shadowPoint z, z.2) (ι v)| ≤ _
    rw [hv, zero_add]
    exact hb.trans (mul_le_mul_of_nonneg_left (hι.trans (le_max_left _ _)) hη.le)
  have htime : ∀ z, z.2 = τ → shadowPoint z ∈ U → |(χ z).2 - t| ≤ η := fun z hzτ hzU => by
    show |z.2 + Θ (shadowPoint z, z.2) - t| ≤ η
    rw [hzτ]
    exact (hsmall _ hzU).1
  have hplane : ∀ (S : LinkCobordism L₀ L₁) {z : SpaceTime}, z ∈ S.carrier →
      finrank ℝ (tangentSpan S.carrier z) = 2 := fun S z hz => by
    obtain ⟨v₀, v₁, hli, heq, -⟩ := S.exists_curves hz
    have hr : ({v₀, v₁} : Set SpaceTime) = Set.range ![v₀, v₁] := by
      ext w
      simp [eq_comm, or_comm]
    rw [heq, hr, finrank_span_eq_card hli, Fintype.card_fin]
  have hzero : ∀ z v, D z v = 0 → v.2 = 0 → v = 0 := fun z v h hv =>
    Prod.ext (congrArg Prod.fst h :) hv
  refine ⟨fun p ⟨hp, hpτ, hpU⟩ => ?_, fun p ⟨hp, hpτ, hpU⟩ q ⟨hq, hqτ, _⟩ hsh hne => ?_,
    fun p ⟨hp, hpτ, hpU⟩ q ⟨hq, hqτ, _⟩ r ⟨hr, hrτ, _⟩ hsh hsh' => ?_⟩
  · obtain ⟨⟨u, hu, hu2⟩, hvert⟩ := hone _ (hmaps hp) (htime p hpτ hpU) hpU
    refine ⟨fun hcrit => ?_, fun v hv hv2 hv0 => hzero p v
      (hvert _ (himg p v hv) (hslope p hpτ hpU v hv2) hv0) hv2⟩
    -- the differential carries the horizontal plane onto the tangent plane
    let f : tangentSpan T'.carrier p →ₗ[ℝ] tangentSpan T.carrier (χ p) :=
      ((D p).toLinearMap.comp (tangentSpan T'.carrier p).subtype).codRestrict _
        fun v => himg p v v.2
    have hf : Injective f := (injective_iff_map_eq_zero f).2 fun v hv =>
      Subtype.ext (hzero p v (congrArg Subtype.val hv) (hcrit.2 v v.2))
    have hsurj : Surjective f := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [hplane T' hp, hplane T (hmaps hp)])).1 hf
    obtain ⟨v, hv⟩ := hsurj ⟨u, hu⟩
    have := hslope p hpτ hpU v (hcrit.2 v v.2)
    rw [show D p v = u from congrArg Subtype.val hv] at this
    exact absurd this hu2.not_ge
  · intro v hv w hw hv2 hw2 hcr
    have heq : (χ p).2 = (χ q).2 := by
      show p.2 + Θ (shadowPoint p, p.2) = q.2 + Θ (shadowPoint q, q.2)
      rw [← hsh, hpτ, hqτ]
    have hne' : χ p ≠ χ q := fun h => hne (Prod.ext (congrArg Prod.fst h :) (hpτ.trans hqτ.symm))
    exact (htwo _ (hmaps hp) _ (hmaps hq) (htime p hpτ hpU) heq hpU hsh hne' _ (himg p v hv) _
      (himg q w hw) (hslope p hpτ hpU v hv2) (hslope q hqτ (hsh ▸ hpU) w hw2) hcr).imp
      (fun h => hzero p v h hv2) fun h => hzero q w h hw2
  · have heq : ∀ s : SpaceTime, s.2 = τ → shadowPoint p = shadowPoint s → (χ p).2 = (χ s).2 :=
      fun s hsτ hs => by
        show p.2 + Θ (shadowPoint p, p.2) = s.2 + Θ (shadowPoint s, s.2)
        rw [← hs, hpτ, hsτ]
    have hχ : ∀ {a b : SpaceTime}, a.2 = τ → b.2 = τ → χ a = χ b → a = b := fun ha hb h =>
      Prod.ext (congrArg Prod.fst h :) (ha.trans hb.symm)
    exact (hthree _ (hmaps hp) _ (hmaps hq) _ (hmaps hr) (htime p hpτ hpU) (heq q hqτ hsh)
      (heq r hrτ hsh') hpU hsh hsh').imp (hχ hpτ hqτ) (Or.imp (hχ hpτ hrτ) (hχ hqτ hrτ))

end Canon.LinkCobordism
