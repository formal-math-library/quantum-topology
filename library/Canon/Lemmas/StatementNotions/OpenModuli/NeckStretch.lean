/-
Two copies of a half-annulus that cover it and overlap in a half-annulus.
-/
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Lemmas.Analysis.RescalingAdjust
import Canon.Lemmas.Manifold.RadialPush
import Canon.Lemmas.StatementNotions.OpenModuli.EndPush

/-!
# Stretching a neck

The half-annulus `1 < |z| < 8` is covered by two copies of itself, which overlap where `z = 4 w`.

## Main results

* `StatementNotions.OpenModuli.exists_neck`
-/

open Set Filter Topology Function Manifold TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

/-- A diffeomorphism of the plane that keeps the rays gives an embedding of the half-annulus. -/
theorem exists_isLocalDiffeomorph_of_rays {F G : Plane → Plane} (hF : ContDiff ℝ ∞ F)
    (hG : ContDiff ℝ ∞ G) (hGF : ∀ v, G (F v) = v) (hFG : ∀ v, F (G v) = v)
    (hr : ∀ v, ∃ c : ℝ, 0 < c ∧ F v = c • v)
    (hn : ∀ v, 1 < ‖v‖ → ‖v‖ < 8 → 1 < ‖F v‖ ∧ ‖F v‖ < 8) :
    ∃ f : halfAnnulus → halfAnnulus, IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ f ∧
      (∀ z, (f z).1.1 = F z.1.1) ∧ ∀ u : halfAnnulus, 1 < ‖G u.1.1‖ → ‖G u.1.1‖ < 8 →
        ∃ z, f z = u ∧ z.1.1 = G u.1.1 := by
  have h0 : ∀ v : Plane, 0 ≤ v 0 → 0 ≤ F v 0 := fun v hv => by
    obtain ⟨c, hc, h⟩ := hr v
    rw [h]
    exact mul_nonneg hc.le hv
  have h0' : ∀ v : Plane, 0 ≤ v 0 → 0 ≤ G v 0 := fun v hv => by
    obtain ⟨c, hc, h⟩ := hr (G v)
    rw [hFG] at h
    rw [h] at hv
    exact nonneg_of_mul_nonneg_right hv hc
  let f : halfAnnulus → halfAnnulus := fun z => ⟨⟨F z.1.1, h0 _ z.1.2⟩, hn _ z.2.1 z.2.2⟩
  let g : halfAnnulus → halfAnnulus := fun u => if h : 1 < ‖G u.1.1‖ ∧ ‖G u.1.1‖ < 8 then
    ⟨⟨G u.1.1, h0' _ u.1.2⟩, h⟩ else u
  have hg : ∀ u : halfAnnulus, 1 < ‖G u.1.1‖ ∧ ‖G u.1.1‖ < 8 → (g u).1.1 = G u.1.1 := fun u hu =>
    congrArg (fun z : halfAnnulus => z.1.1) (dif_pos hu)
  have hfg : ∀ u : halfAnnulus, 1 < ‖G u.1.1‖ ∧ ‖G u.1.1‖ < 8 → f (g u) = u := fun u hu =>
    Subtype.ext (Subtype.ext (by
      show F (g u).1.1 = u.1.1
      rw [hg u hu, hFG]))
  have hft : ∀ z, 1 < ‖G (f z).1.1‖ ∧ ‖G (f z).1.1‖ < 8 := fun z => by
    rw [show G (f z).1.1 = z.1.1 from hGF _]
    exact z.2
  refine ⟨f, fun z => ⟨⟨⟨f, g, univ, {u | 1 < ‖G u.1.1‖ ∧ ‖G u.1.1‖ < 8}, fun z _ => hft z,
    fun _ _ => mem_univ _, fun z _ => Subtype.ext (Subtype.ext ((hg _ (hft z)).trans (hGF _))),
    fun u hu => hfg u hu⟩, isOpen_univ, ?_, ?_, ?_⟩, mem_univ _, fun _ _ => rfl⟩, fun _ => rfl,
    fun u h1 h2 => ⟨g u, hfg u ⟨h1, h2⟩, hg u ⟨h1, h2⟩⟩⟩
  · have hc : Continuous fun u : halfAnnulus => ‖G u.1.1‖ :=
      (hG.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).norm
    exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
  · exact fun z _ => contMDiffWithinAt_strip
      (hF.contMDiff.comp contMDiff_coe_halfAnnulus z).contMDiffWithinAt
  · exact fun u hu => contMDiffWithinAt_strip
      ((hG.contMDiff.comp contMDiff_coe_halfAnnulus u).contMDiffWithinAt.congr (fun u hu => hg u hu)
        (hg u hu))

/-- The radial map of a profile that fixes a neighbourhood of the origin is smooth. -/
theorem contDiff_radial {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (h : ∀ t ≤ 2, ρ t = t) :
    ContDiff ℝ ∞ (radialAlong (fun v : E => ‖v‖) ρ) := by
  have h1 := contDiff_radialAlong (E := E) (p := fun v => ‖v‖) (ρ := fun _ => ρ)
      (fun y hy => contDiffAt_norm ℝ hy) continuous_norm norm_zero (fun y => norm_eq_zero.1)
      (hρ.comp contDiff_snd) two_pos fun _ => h
  exact ContDiff.comp (g := uncurry fun _ : ℝ => radialAlong (fun v : E => ‖v‖) ρ)
    (f := fun v => ((0 : ℝ), v)) h1 (contDiff_const.prodMk contDiff_id)

/-- A smooth increasing function that is `t` up to `2` and `4 t` from `4` on, and its inverse. -/
theorem exists_stretchProfile : ∃ φ ψ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ ψ ∧ StrictMono φ ∧
    StrictMono ψ ∧ (∀ t, ψ (φ t) = t) ∧ (∀ t, φ (ψ t) = t) ∧ (∀ t ≤ 2, φ t = t) ∧
      ∀ t, 4 ≤ t → φ t = 4 * t := by
  obtain ⟨φ, hφ, hd, h2, h4⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := 2) (b := 4) (f₀ := fun t => t) (f₁ := fun t => 4 * t) (by norm_num) isOpen_univ
    isOpen_univ (subset_univ _) (subset_univ _) contDiff_id.contDiffOn (by fun_prop)
    (fun t _ => by simp) (fun t _ => by
      rw [deriv_const_mul_field', deriv_id'']
      norm_num) fun t ht => by linarith [ht.1]
  obtain ⟨ψ, hψ, hψd, hψφ, hφψ⟩ := RescalingAdjust.exists_inverse hφ hd
    (tendsto_id.congr' ((eventually_le_atBot 2).mono fun t ht => (h2 t ht).symm))
    ((tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4)).congr'
      ((eventually_ge_atTop 4).mono fun t ht => (h4 t ht).symm))
  exact ⟨φ, ψ, hφ, hψ, strictMono_of_deriv_pos hd, strictMono_of_deriv_pos hψd, hψφ, hφψ, h2, h4⟩

/-- The half-annulus is covered by two copies of itself that overlap in the outer part of the first
and the inner part of the second.  The first copy keeps the points of small radius, the second those
of large radius. -/
theorem exists_neck : ∃ p q : halfAnnulus → halfAnnulus,
    IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ p ∧ Injective p ∧
    IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ q ∧ Injective q ∧
    (∀ u, u ∈ range p ∨ u ∈ range q) ∧ (∀ z, radius z ≤ 2 → p z = z) ∧
    (∀ w, 4 ≤ radius w → q w = w) ∧ ∀ z w, p z = q w ↔ z.1.1 = (4 : ℝ) • w.1.1 := by
  obtain ⟨φ, ψ, hφ, hψ, hφm, hψm, hψφ, hφψ, hφ2, hφ4⟩ := exists_stretchProfile
  have hψ2 : ∀ t ≤ 2, ψ t = t := fun t ht => by
    conv_lhs => rw [← hφ2 t ht]
    exact hψφ t
  have hψ4 : ∀ t, 4 ≤ t → ψ (4 * t) = t := fun t ht => by rw [← hφ4 t ht, hψφ]
  have h0 : ∀ {ρ : ℝ → ℝ}, StrictMono ρ → (∀ t ≤ 2, ρ t = t) → ∀ t, 0 < t → 0 < ρ t :=
    fun {ρ} hρ h t ht => by simpa [h 0 two_pos.le] using hρ ht
  obtain ⟨F, hF⟩ : ∃ F, F = radialAlong (fun v : Plane => ‖v‖) ψ := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = radialAlong (fun v : Plane => ‖v‖) φ := ⟨_, rfl⟩
  have hn : ∀ s : ℝ, 0 ≤ s → ∀ v : Plane, ‖s • v‖ = s * ‖v‖ := fun s hs v => by
    rw [norm_smul, Real.norm_of_nonneg hs]
  have hFs : ContDiff ℝ ∞ F := hF ▸ contDiff_radial hψ hψ2
  have hGs : ContDiff ℝ ∞ G := hG ▸ contDiff_radial hφ hφ2
  have hGF : ∀ v, G (F v) = v := fun v => by
    rw [hF, hG]
    exact radialAlong_radialAlong (fun _ => norm_nonneg _) (fun _ => norm_eq_zero.1) hn
      (hψ2 0 two_pos.le) (h0 hψm hψ2) hφψ v
  have hFG : ∀ v, F (G v) = v := fun v => by
    rw [hF, hG]
    exact radialAlong_radialAlong (fun _ => norm_nonneg _) (fun _ => norm_eq_zero.1) hn
      (hφ2 0 two_pos.le) (h0 hφm hφ2) hψφ v
  have hFn : ∀ v, ‖F v‖ = ψ ‖v‖ := fun v => by
    rw [hF]
    exact apply_radialAlong (p := fun v : Plane => ‖v‖) (fun _ => norm_nonneg _)
      (fun _ => norm_eq_zero.1) hn (hψ2 0 two_pos.le) (h0 hψm hψ2) v
  have hGn : ∀ v, ‖G v‖ = φ ‖v‖ := fun v => by
    rw [hG]
    exact apply_radialAlong (p := fun v : Plane => ‖v‖) (fun _ => norm_nonneg _)
      (fun _ => norm_eq_zero.1) hn (hφ2 0 two_pos.le) (h0 hφm hφ2) v
  have hFr : ∀ v, ∃ c : ℝ, 0 < c ∧ F v = c • v := fun v => by
    rcases eq_or_ne v 0 with rfl | hv
    · exact ⟨1, one_pos, by simp [hF, radialAlong]⟩
    · have hv' := norm_pos_iff.2 hv
      refine ⟨_, ?_, by rw [hF, radialAlong]⟩
      field_simp
      linarith [h0 hψm hψ2 _ hv']
  have hF' : ∀ v, v ≠ 0 → F v = (ψ ‖v‖ / ‖v‖) • v := fun v hv => by
    have hv' := (norm_pos_iff.2 hv).ne'
    rw [hF, radialAlong]
    congr 1
    field_simp
    ring
  have h1 : φ 1 = 1 := hφ2 1 (by norm_num)
  have h1' : ψ 1 = 1 := hψ2 1 (by norm_num)
  have h8 : φ 8 = 32 := by rw [hφ4 8 (by norm_num)]; norm_num
  have h8' : ψ 32 = 8 := by rw [← h8, hψφ]
  obtain ⟨p, hp, hpF, hpr⟩ := exists_isLocalDiffeomorph_of_rays hFs hGs hGF hFG hFr
    fun v hv hv' => by
      rw [hFn]
      exact ⟨h1' ▸ hψm hv, h8' ▸ hψm (hv'.trans (by norm_num))⟩
  obtain ⟨q, hq, hqF, hqr⟩ := exists_isLocalDiffeomorph_of_rays
    (F := fun v => F ((4 : ℝ) • v)) (G := fun v => (1 / 4 : ℝ) • G v)
    (hFs.comp (contDiff_const_smul _)) ((contDiff_const_smul _).comp hGs)
    (fun v => by simp [hGF, smul_smul]) (fun v => by simp [hFG, smul_smul])
    (fun v => by
      obtain ⟨c, hc, h⟩ := hFr ((4 : ℝ) • v)
      exact ⟨c * 4, by positivity, by rw [h, smul_smul]⟩) fun v hv hv' => by
    rw [hFn, hn 4 (by norm_num)]
    exact ⟨h1' ▸ hψm (by linarith), h8' ▸ hψm (by linarith)⟩
  have hpi : Injective p := fun z w h => Subtype.ext (Subtype.ext (by
    rw [← hGF z.1.1, ← hpF, h, hpF, hGF]))
  have hFi : Injective F := LeftInverse.injective hGF
  refine ⟨p, q, hp, hpi, hq, fun z w h => Subtype.ext (Subtype.ext ?_), fun u => ?_, fun z hz => ?_,
    fun w hw => ?_, fun z w => ?_⟩
  · have h2 := congrArg (fun z : halfAnnulus => z.1.1) h
    simp only [hqF] at h2
    exact smul_right_injective _ (four_ne_zero (α := ℝ)) (hFi h2)
  · have hu1 : 1 < ‖u.1.1‖ := u.2.1
    have hu8 : ‖u.1.1‖ < 8 := u.2.2
    have h3 := hφm hu1
    have h4 := hφm hu8
    rw [h1] at h3
    rw [h8] at h4
    rcases lt_or_ge (φ ‖u.1.1‖) 8 with h | h
    · obtain ⟨z, hz, -⟩ := hpr u (by rwa [hGn]) (by rwa [hGn])
      exact .inl ⟨z, hz⟩
    · obtain ⟨z, hz, -⟩ := hqr u (by rw [hn _ (by norm_num), hGn]; linarith)
        (by rw [hn _ (by norm_num), hGn]; linarith)
      exact .inr ⟨z, hz⟩
  · refine Subtype.ext (Subtype.ext ?_)
    have hz0 := norm_pos_halfAnnulus z
    rw [hpF, hF' _ (norm_pos_iff.1 hz0), hψ2 ‖z.1.1‖ hz, div_self hz0.ne', one_smul]
  · refine Subtype.ext (Subtype.ext ?_)
    have hw0 := norm_pos_halfAnnulus w
    have h4 : (4 : ℝ) • w.1.1 ≠ 0 := smul_ne_zero four_ne_zero (norm_pos_iff.1 hw0)
    rw [hqF, hF' _ h4, hn 4 (by norm_num), hψ4 ‖w.1.1‖ hw, smul_smul]
    convert one_smul ℝ _
    field_simp
  · rw [Subtype.ext_iff, Subtype.ext_iff, hpF, hqF, hFi.eq_iff]

end StatementNotions.OpenModuli

end
