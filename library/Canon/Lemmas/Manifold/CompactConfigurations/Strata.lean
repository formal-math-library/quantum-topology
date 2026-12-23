/-
The points of the compactified space of configurations are those of the strata.
-/
import Canon.Lemmas.Manifold.CompactConfigurations.Separation

/-!
# The strata of the compactified space of configurations

The compactified space of the configurations of `m` distinct points of a three-manifold `M` is
stratified by the nested families of sets of points that come together.  Its points are the points
of `M^m` with a family of screens, which show the points of each set from near.

## Main results

* `Manifold.RealBlowUp.ApproachesAt.exists_smul_eq`: directions of approach to a submanifold.
* `Manifold.CompactConfigurations.exists_equiv_isStratumPoint`: the points of the strata.
-/

open Set Filter Jacobi.PointClusters Gauge.AxelrodSinger FurtherNotions.StratumCoordinates
  ComplementaryLemmas.RealBlowUp
open scoped Manifold ContDiff Topology

universe u

noncomputable section

namespace Manifold

section Approach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {K : ModelWithCorners ℝ F G} {Y : Type*} [TopologicalSpace Y] [ChartedSpace G Y] {ι : Y → X}
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] {L : Type*} [TopologicalSpace L]
  {J : ModelWithCorners ℝ D L} {N : Type*} [TopologicalSpace N] [ChartedSpace L N] {k : ℕ}
  {Φ : Y × 𝔼 (k + 1) → X} {y : Y} {f : N → X} {v v' : N → 𝔼 (k + 1)} {n : N}

/-- **The direction of approach** to a submanifold is unique up to scaling, for a map whose values
are dense off the submanifold. -/
theorem RealBlowUp.ApproachesAt.exists_smul_eq (h : IsNormalAt I K ι Φ y)
    (hd : Dense (f ⁻¹' (range ι)ᶜ)) (hf : ApproachesAt K J Φ f y v n)
    (hf' : ApproachesAt K J Φ f y v' n) : ∃ r : ℝ, 0 < r ∧ v' n = r • v n := by
  obtain ⟨hv, hvn, p, s, hp, hs, hpn, hsn, hfa⟩ := hf
  obtain ⟨hv', hvn', p', s', hp', hs', hpn', hsn', hfa'⟩ := hf'
  obtain ⟨e, he, hΦ⟩ := h.isLocalDiffeomorphAt
  have hn : (𝓝[f ⁻¹' (range ι)ᶜ] n).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hd n)
  have hc {p : N → Y} {s : N → ℝ} {v : N → 𝔼 (k + 1)} (hp : ContMDiffAt J K ∞ p n)
      (hs : ContMDiffAt J 𝓘(ℝ) ∞ s n) (hv : ContMDiffAt J 𝓘(ℝ, 𝔼 (k + 1)) ∞ v n) (hpn : p n = y)
      (hsn : s n = 0) : Tendsto (fun a => (p a, s a • v a)) (𝓝 n) (𝓝 (y, 0)) := by
    simpa [hpn, hsn] using (hp.continuousAt.prodMk (hs.continuousAt.smul hv.continuousAt)).tendsto
  have key : ‖v n‖⁻¹ • v n = ‖v' n‖⁻¹ • v' n := by
    refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[f ⁻¹' (range ι)ᶜ] n)
      (((hvn.continuousAt.norm.inv₀ (norm_ne_zero_iff.2 hv)).smul
        hvn.continuousAt).tendsto.mono_left nhdsWithin_le_nhds)
      (((hvn'.continuousAt.norm.inv₀ (norm_ne_zero_iff.2 hv')).smul
        hvn'.continuousAt).tendsto.mono_left nhdsWithin_le_nhds) ?_
    have hpos {p : N → Y} {s : N → ℝ} {v : N → 𝔼 (k + 1)} (hp : ContMDiffAt J K ∞ p n)
        (hpn : p n = y) (hfa : ∀ᶠ a in 𝓝 n, 0 ≤ s a ∧ f a = Φ (p a, s a • v a)) :
        ∀ᶠ a in 𝓝[f ⁻¹' (range ι)ᶜ] n, 0 < s a := by
      have hι : ∀ᶠ a in 𝓝 n, Φ (p a, 0) = ι (p a) :=
        (hpn ▸ hp.continuousAt.tendsto : Tendsto p (𝓝 n) (𝓝 y)).eventually h.eventually_eq
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hfa,
        mem_nhdsWithin_of_mem_nhds hι] with a ha h1 h2
      refine h1.1.lt_of_ne fun h0 => ha ⟨p a, ?_⟩
      rw [h1.2, ← h0, zero_smul, h2]
    filter_upwards [hpos hp hpn hfa, hpos hp' hpn' hfa', mem_nhdsWithin_of_mem_nhds hfa,
      mem_nhdsWithin_of_mem_nhds hfa', mem_nhdsWithin_of_mem_nhds ((hc hp hs hvn hpn hsn).eventually
        (e.open_source.mem_nhds he)), mem_nhdsWithin_of_mem_nhds ((hc hp' hs' hvn' hpn' hsn'
          ).eventually (e.open_source.mem_nhds he))] with a h0 h0' h1 h1' h2 h2'
    have h3 : s a • v a = s' a • v' a := congrArg Prod.snd (e.injOn h2 h2'
      ((hΦ h2).symm.trans ((h1.2.symm.trans h1'.2).trans (hΦ h2'))))
    have h4 : v' a = ((s' a)⁻¹ * s a) • v a := by
      rw [mul_smul, h3, inv_smul_smul₀ h0'.ne']
    have h5 : (s' a)⁻¹ * s a ≠ 0 := (mul_pos (inv_pos.2 h0') h0).ne'
    show ‖v a‖⁻¹ • v a = ‖v' a‖⁻¹ • v' a
    rw [h4, norm_smul, Real.norm_of_nonneg (mul_pos (inv_pos.2 h0') h0).le, mul_inv, smul_smul,
      mul_right_comm, inv_mul_cancel₀ h5, one_mul]
  refine ⟨‖v' n‖ * ‖v n‖⁻¹, mul_pos (norm_pos_iff.2 hv') (inv_pos.2 (norm_pos_iff.2 hv)), ?_⟩
  rw [mul_smul, key, smul_inv_smul₀ (norm_ne_zero_iff.2 hv')]

end Approach

variable {m : ℕ} {M : Type u}

/-- The coordinates of configurations near a stratum with the screens of a point of it. -/
theorem IsStratumPoint.stratumDisplacement_eq_placement {𝒮 : Finset (Finset (Fin m))}
    {x : Fin m → M} {u : ↥𝒮 → Fin m → E3} (h : IsStratumPoint 𝒮 x u) {p : Fin m → E3}
    (hp : ∀ i j, x i = x j → p i = p j) (t : ↥𝒮 → ℝ) (i : Fin m) :
    stratumDisplacement ((p, u, t) : StratumParameters 𝒮) i = placement (p, u, t) i := by
  show blockMean (nestedBlock 𝒮 i) p +
    ∑ S : ↥𝒮, scaleProduct t S • normalisedScreen 𝒮 S.1 (u S) i = _
  rw [blockMean_nestedBlock fun S hS i hi j hj =>
    hp i j ((h.eq_iff i j).2 (Or.inr ⟨S, hS, hi, hj⟩))]
  simp only [normalisedScreen_screen h]
  rfl

variable [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] [T2Space M]

namespace CompactConfigurations

variable {c : CompactConfigurations m M} {x : Fin m → M} {𝒮 𝒮' : Finset (Finset (Fin m))}
  {u : ↥𝒮 → Fin m → E3} {u' : ↥𝒮' → Fin m → E3}

/-- Every point of a stratum is a point of the compactified space. -/
theorem exists_stratumChart_of_isStratumPoint (h : IsStratumPoint 𝒮 x u) :
    ∃ c : CompactConfigurations m M, Nonempty (StratumChart c x 𝒮 u) := by
  obtain ⟨χ, z, hz, hq, hp⟩ := h.exists_mem_domain_piece (c := x) (fun _ _ e => e)
    fun i => mem_chart_source E3 (x i)
  have h0 (k) : 0 ≤ z k := by
    by_cases hk : k ∈ range χ.face
    · obtain ⟨S, rfl⟩ := hk
      rw [← χ.scale_toFun, hq]
      rfl
    · exact (hz.1 k hk).le
  exact ⟨ofPiece _ ⟨⟨z, h0⟩, hz⟩, ⟨⟨h, χ, ⟨⟨z, h0⟩, hz⟩, hq, rfl⟩⟩⟩

/-- The directions of the points near a point of the compactified space do not depend on the
coordinates. -/
theorem StratumChart.sameDirections (K : StratumChart c x 𝒮 u) (K' : StratumChart c x 𝒮' u') :
    IsStratumPoint.SameDirections u u' := by
  intro A T T' hA hT hmin hT' hmin' k hk
  obtain ⟨d, ⟨e⟩⟩ := exists_offsetCoordinates hA ⟨k, hk⟩
  obtain ⟨r, hr, h⟩ := (K.approachesAt e hA hT hmin).exists_smul_eq
    (isNormalAt_diagonal (mem_extChartAt_source _) e) (dense_notMem_range_diagonal hA)
      (K'.approachesAt e hA hT' hmin')
  refine ⟨r, hr, fun i hi => ?_⟩
  rw [K.direction_self, K'.direction_self, ← map_smul, e.symm.injective.eq_iff] at h
  by_cases hik : i = k
  · rw [hik, sub_self, sub_self, smul_zero]
  · exact congrFun h ⟨⟨i, hi⟩, fun e => hik (congrArg Subtype.val e)⟩

/-- A point of a stratum is the limit of the configurations with its points and screens whose scales
are all `t`, as `t` tends to `0`. -/
theorem StratumChart.exists_tendsto_stratumCoordinates (K : StratumChart c x 𝒮 u) :
    ∃ σ : ℝ → CompactConfigurations m M, Tendsto σ (𝓝[>] 0) (𝓝 c) ∧ ∀ᶠ t in 𝓝[>] 0,
      Function.Injective (points (σ t)) ∧ points (σ t) = stratumCoordinates x
        ((fun i => extChartAt (𝓡 3) (x i) (x i), u, fun _ => t) : StratumParameters 𝒮) := by
  obtain ⟨σ, hσ, h⟩ := K.exists_tendsto
  refine ⟨σ, hσ, h.mono fun t ht => ⟨ht.1, ht.2.trans (funext fun i => ?_)⟩⟩
  exact congrArg (extChartAt (𝓡 3) (x i)).symm
    (K.isStratumPoint.stratumDisplacement_eq_placement (fun i j e => by rw [e]) _ i).symm

/-- **The points of the compactified space are those of the strata**: it is in bijection with the
families of sets `𝒮` with points `x` and screens `u` of the stratum of `𝒮`.  The configurations with
these points and screens whose scales are all `t` tend to the point as `t` tends to `0`. -/
theorem exists_equiv_isStratumPoint :
    ∃ e : CompactConfigurations m M ≃ {p : (𝒮 : Finset (Finset (Fin m))) ×
        (Fin m → M) × (↥𝒮 → Fin m → EuclideanSpace ℝ (Fin 3)) // IsStratumPoint p.1 p.2.1 p.2.2},
      ∀ c 𝒮 x u h, e c = ⟨⟨𝒮, x, u⟩, h⟩ → points c = x ∧
        ∃ σ : ℝ → CompactConfigurations m M, Tendsto σ (𝓝[>] 0) (𝓝 c) ∧ ∀ᶠ t in 𝓝[>] 0,
          Function.Injective (points (σ t)) ∧ points (σ t) =
            stratumCoordinates x (fun i => extChartAt (𝓡 3) (x i) (x i), u, fun _ => t) := by
  have hK (c : CompactConfigurations m M) : ∃ p : {p : (𝒮 : Finset (Finset (Fin m))) ×
      (Fin m → M) × (↥𝒮 → Fin m → E3) // IsStratumPoint p.1 p.2.1 p.2.2},
        Nonempty (StratumChart c p.1.2.1 p.1.1 p.1.2.2) := by
    obtain ⟨𝒮, u, ⟨K⟩⟩ := exists_stratumChart (c := c) rfl
    exact ⟨⟨⟨𝒮, points c, u⟩, K.isStratumPoint⟩, ⟨K⟩⟩
  choose f hf using hK
  refine ⟨.ofBijective f ⟨fun c c' h => ?_, ?_⟩, fun c 𝒮 x u h e => ?_⟩
  · obtain ⟨σ, hσ, hp⟩ := (hf c).some.exists_tendsto
    obtain ⟨σ', hσ', hp'⟩ := (h ▸ hf c').some.exists_tendsto
    refine tendsto_nhds_unique_of_eventuallyEq hσ hσ' ?_
    filter_upwards [hp, hp'] with t ht ht'
    exact injOn_points ht.1 ht'.1 (ht.2.trans ht'.2.symm)
  · rintro ⟨⟨𝒮, x, u⟩, h⟩
    obtain ⟨c, ⟨K⟩⟩ := exists_stratumChart_of_isStratumPoint h
    refine ⟨c, ?_⟩
    have hc := hf c
    generalize f c = p at hc
    obtain ⟨⟨𝒮', x', u'⟩, h'⟩ := p
    obtain ⟨K'⟩ := hc
    obtain rfl : x' = x := K'.points_eq.symm.trans K.points_eq
    have H := K'.sameDirections K
    obtain rfl := h'.sets_eq h H
    obtain rfl := h'.screen_eq h H
    rfl
  · have hc := hf c
    rw [show f c = _ from e] at hc
    exact ⟨hc.some.points_eq, hc.some.exists_tendsto_stratumCoordinates⟩

end CompactConfigurations

end Manifold
