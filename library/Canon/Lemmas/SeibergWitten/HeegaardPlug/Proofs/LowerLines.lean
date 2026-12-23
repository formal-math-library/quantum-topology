/-
The lines of a flow below its middle surface.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.SideExtension
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ChartSign
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.Cap
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.Lines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.SaddleChart
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The lines below the middle surface

A flow with one source and one sink has coordinates at its source and at its saddles of index one in
which the time is a quadratic form. On the middle surface the circles of these saddles have disjoint
annuli, as thin as wanted if the time grows fast at the saddles.

## Main results

* `SeibergWitten.HeegaardPlug.IsHeight.exists_saddle_neg`: a saddle and its annulus, with the sign.
* `SeibergWitten.HeegaardPlug.IsHeight.exists_lowerSide`: the lines below the surface.
-/

open Complex Filter Function Manifold Metric Set Topology
open scoped ComplexConjugate ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {N : Canon.ClosedOrientedManifold 3} {H : Canon.HeegaardFlow N} {m : H.MiddleSurface}
  {f : N.carrier → ℝ}

/-- The annulus is connected. -/
theorem isPreconnected_circleDomain : IsPreconnected circleDomain := by
  have h : circleDomain = Complex.exp '' (Complex.re ⁻¹' Ioo (-(1 / 4)) (1 / 4)) := by
    ext ζ
    refine ⟨fun h => ⟨Complex.log ζ, ?_, Complex.exp_log h.1⟩, ?_⟩
    · rw [mem_preimage, Complex.log_re]
      exact abs_lt.1 h.2
    · rintro ⟨z, hz, rfl⟩
      refine ⟨Complex.exp_ne_zero z, ?_⟩
      rw [Complex.norm_exp, Real.log_exp]
      exact abs_lt.2 hz
  rw [h]
  exact ((convex_Ioo _ _).linear_preimage Complex.reLm).isPreconnected.image _
    Complex.continuous_exp.continuousOn

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- Coordinates at a saddle and at its circle, on a Riemann surface. -/
theorem IsHeight.exists_saddle_neg [IsManifold 𝓘(ℂ) ω S] (hf : IsHeight m f)
    (φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ m.surface.carrier) {q : N.carrier} (hq : q ∈ H.zeros 1) {W : Set S}
    (hW : IsOpen W) (hqW : φ ⁻¹' m.comingFrom q ⊆ W) :
    ∀ᶠ κ in 𝓝[>] 0, ∀ ρ, IsClock κ ρ → ∃ (s : OpenPartialHomeomorph (ℂ × ℝ) N.carrier)
      (A : OpenPartialHomeomorph ℂ S), IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) s ∧
      s.source = saddleDomain ∧
      (∀ z ∈ saddleDomain, ρ (f (s z)) = 1 + ‖z.1‖ ^ 2 - z.2 ^ 2) ∧
      IsSmoothChart 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) A ∧ A.source = circleDomain ∧
      A '' sphere 0 1 = φ ⁻¹' m.comingFrom q ∧ A.target ⊆ W ∧
      (∀ ζ ∈ circleDomain, (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) A ζ).det < 0) ∧
      (∀ z ∈ saddleDomain, z.1 ≠ 0 →
        ∃ t, s z = m.collar (φ (A (Real.exp (‖z.1‖ * z.2) • (z.1 / ‖z.1‖))), t)) ∧
      ∀ x, 1 / 2 < ρ (f x) → Tendsto (fun t => H.flow t x) atTop (𝓝 q) →
        ∃ y : ℝ, y ^ 2 < 1 / 2 ∧ s (0, y) = x := by
  filter_upwards [hf.exists_saddle hq (W := φ.symm ⁻¹' W) (hW.preimage φ.symm.continuous)
    fun p hp => hqW (by simpa using hp)] with κ hκ ρ hρ
  obtain ⟨s, A, hs, hss, hsρ, hA, hAs, hAq, hAW, hsA, hsx⟩ := hκ ρ hρ
  set B := A.trans φ.symm.toHomeomorph.toOpenPartialHomeomorph with hB
  have hBc : IsSmoothChart 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) B :=
    hA.trans ⟨φ.symm.contMDiff.contMDiffOn, φ.contMDiff.contMDiffOn⟩
  have hBs : B.source = circleDomain := by simp [hB, hAs]
  obtain ⟨c, hc⟩ : ∃ c : ℂ ≃ₗᵢ[ℝ] ℂ, ∀ ζ ∈ circleDomain,
      (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (B ∘ c) ζ).det < 0 := by
    rcases det_neg_or_det_pos hBc (hBs ▸ isPreconnected_circleDomain) with h | h
    · exact ⟨.refl ℝ ℂ, fun ζ hζ => h ζ (hBs ▸ hζ)⟩
    · refine ⟨conjLIE, fun ζ hζ => ?_⟩
      have hζ' : conj ζ ∈ B.source := by
        rw [hBs]
        exact ⟨(map_ne_zero _).2 hζ.1, by rw [RCLike.norm_conj]; exact hζ.2⟩
      have h1 := (hBc.contMDiffOn.contMDiffAt (B.open_source.mem_nhds hζ')).mdifferentiableAt
        (by simp)
      have h2 := mfderiv_comp ζ (f := (conjLIE : ℂ → ℂ)) h1
        conjCLE.differentiableAt.mdifferentiableAt
      rw [h2, mfderiv_eq_fderiv]
      have h3 := h (conj ζ) hζ'
      set D : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) B (conj ζ)
      change (D.comp (fderiv ℝ conjCLE ζ)).det < 0
      rw [conjCLE.fderiv]
      change LinearMap.det ((D : ℂ →ₗ[ℝ] ℂ) ∘ₗ (conjLIE.toLinearEquiv : ℂ →ₗ[ℝ] ℂ)) < 0
      rw [LinearMap.det_comp, Complex.det_conjLIE, mul_neg_one, neg_lt_zero]
      exact h3
  have hcd : ∀ ζ, c ζ ∈ circleDomain ↔ ζ ∈ circleDomain := fun ζ => by
    simp [circleDomain]
  have hsd : ∀ z : ℂ × ℝ, (c z.1, z.2) ∈ saddleDomain ↔ z ∈ saddleDomain := fun z => by
    simp [saddleDomain]
  have hcn : ∀ (r : ℝ) (w : ℂ), c (r • (w / ‖w‖)) = r • (c w / ‖c w‖) := fun r w => by
    simp only [div_eq_inv_mul, ← Complex.ofReal_inv, ← Complex.real_smul, map_smul, c.norm_map]
  have hpr : ∀ c : ℂ ≃ₗᵢ[ℝ] ℂ, ContDiff ℝ ∞ fun z : ℂ × ℝ => (c z.1, z.2) := fun c =>
    (c.contDiff.comp contDiff_fst).prodMk contDiff_snd
  refine ⟨(c.toHomeomorph.prodCongr (.refl ℝ)).toOpenPartialHomeomorph.trans s,
    c.toHomeomorph.toOpenPartialHomeomorph.trans B,
    IsSmoothChart.trans (I' := 𝓘(ℝ, ℂ × ℝ)) ⟨(hpr c).contMDiff.contMDiffOn,
      (hpr c.symm).contMDiff.contMDiffOn⟩ hs, ?_, fun z hz => ?_,
    IsSmoothChart.trans (I' := 𝓘(ℝ, ℂ)) ⟨c.contDiff.contMDiff.contMDiffOn,
      c.symm.contDiff.contMDiff.contMDiffOn⟩ hBc, ?_, ?_, fun p hp => ?_, hc,
    fun z hz h0 => ?_, fun x hx hx' => ?_⟩
  · ext z
    rw [← hsd z, ← hss]
    exact ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
  · have h := hsρ _ ((hsd z).2 hz)
    rwa [c.norm_map] at h
  · ext z
    simpa [hBs] using hcd z
  · change (fun ζ => φ.symm (A (c ζ))) '' _ = _
    rw [← image_image (fun ζ => φ.symm (A ζ)), c.image_sphere, map_zero, ← image_image, hAq]
    exact φ.symm.toEquiv.image_eq_preimage_symm _
  · have h : φ p ∈ A.target := by simpa [hB] using hp
    simpa using hAW h
  · obtain ⟨t, ht⟩ := hsA _ ((hsd z).2 hz) (by simpa using h0)
    refine ⟨t, ht.trans ?_⟩
    change _ = m.collar (φ (φ.symm (A (c _))), t)
    rw [hcn, φ.apply_symm_apply, c.norm_map]
  · obtain ⟨y, hy, hyx⟩ := hsx x hx hx'
    refine ⟨y, hy, ?_⟩
    change s (c 0, y) = x
    rwa [map_zero]

/-- **The lines below the surface**, if the clock is fast at the saddles. -/
theorem IsHeight.exists_lowerSide {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} [RiemannSurface S] [CompactSpace S]
    (hf : IsHeight m f) (Φ : N.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M)
    (φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ m.surface.carrier) {a : Fin n → Circle → S} (e : Fin n ≃ H.zeros 1)
    (ha : ∀ i, φ '' range (a i) = m.comingFrom (e i).1) {K : Set S} (hK : IsClosed K)
    (hac : ∀ i, IsCompact (range (a i))) (hKa : ∀ i, Disjoint (range (a i)) K) :
    ∀ᶠ κ in 𝓝[>] 0, ∀ ρ, IsClock κ ρ → ∀ l : OpenPartialHomeomorph (S × ℝ) M,
      (∀ p s, (p, ρ (f (m.collar (φ p, s)))) ∈ l.source ∧
        l (p, ρ (f (m.collar (φ p, s)))) = Φ (m.collar (φ p, s))) →
      ∃ L : LowerSide (fun x => ρ (f (Φ.symm x))) l a, ∀ i, Disjoint (L.annulus i).target K := by
  have ha' : ∀ i, φ ⁻¹' m.comingFrom (e i).1 = range (a i) := fun i => by
    rw [← ha]
    exact preimage_image_eq _ φ.injective
  have hdis : Pairwise fun i j => Disjoint (range (a i)) (range (a j)) := fun i j hij => by
    beta_reduce
    rw [← ha', ← ha']
    exact disjoint_left.2 fun p hp hp' =>
      hij (e.injective (Subtype.ext (tendsto_nhds_unique hp hp')))
  obtain ⟨W, hW, haW, hWK, hWW⟩ :=
    FloerAnalysis.SpinClass.exists_pairwise_separated hac hK.isCompact hdis hKa
  have key := eventually_all.2 fun i =>
    hf.exists_saddle_neg φ (e i).2 (hW i) ((ha' i).trans_subset (haW i))
  filter_upwards [key] with κ hκ ρ hρ l hl
  obtain ⟨c, hc, hcs, hct, hcρ, hcr⟩ := hf.exists_cap hρ
  choose s A hs hss hsρ hA hAs hAq hAW hAd hsA hsx using fun i => hκ i ρ hρ
  have hΦ : IsSmoothChart (𝓡 3) (𝓡 3) Φ.toHomeomorph.toOpenPartialHomeomorph :=
    ⟨Φ.contMDiff.contMDiffOn, Φ.symm.contMDiff.contMDiffOn⟩
  refine ⟨{
    cap := c.trans Φ.toHomeomorph.toOpenPartialHomeomorph
    saddle := fun i => (s i).trans Φ.toHomeomorph.toOpenPartialHomeomorph
    annulus := A
    isSmoothChart_cap := hc.trans hΦ
    cap_source := by simp [hcs]
    cap_target := ?_
    time_cap := fun x hx => ?_
    exists_ray := fun p hp => ?_
    isSmoothChart_saddle := fun i => (hs i).trans hΦ
    saddle_source := fun i => by simp [hss]
    time_saddle := fun i z hz => ?_
    isSmoothChart_annulus := hA
    annulus_source := hAs
    image_annulus := fun i => (hAq i).trans (ha' i)
    det_annulus := hAd
    disjoint_annulus := fun i j hij => (hWW hij).mono (hAW i) (hAW j)
    saddle_eq := fun i z hz h0 => ?_
    exists_saddle_eq := fun x hx hx' => ?_ }, fun i => (hWK i).mono_left (hAW i)⟩
  · ext x
    simp [hct]
  · have h := hcρ x (by simpa using hx)
    change ρ (f (Φ.symm (Φ (c x)))) = _
    rwa [Φ.symm_apply_apply]
  · obtain ⟨v, hv, hvc⟩ := hcr (φ p) fun q hq hpq => hp (e.symm ⟨q, hq⟩) (by
      rw [← ha', e.apply_symm_apply]
      exact hpq)
    refine ⟨v, hv, fun t ht => ?_⟩
    have h0 : 0 < t + 1 := neg_lt_iff_pos_add.1 ht.1
    obtain ⟨r, hr⟩ := hvc (√(t + 1)) ⟨Real.sqrt_pos.2 h0,
      Real.sqrt_lt_sqrt h0.le (lt_sub_iff_add_lt.1 (ht.2.trans_le (by norm_num)))⟩
    have hn : ‖√(t + 1) • v‖ = √(t + 1) := by
      rw [norm_smul, hv, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have h1 := hcρ (√(t + 1) • v) (by
      rw [hcs, mem_ball_zero_iff, hn]
      exact Real.sqrt_lt_sqrt h0.le (lt_sub_iff_add_lt.1 (ht.2.trans_le (by norm_num))))
    rw [hn, Real.sq_sqrt h0.le, add_sub_cancel_right, hr] at h1
    have h2 := (hl p r).2
    rw [h1, ← hr] at h2
    exact h2
  · change ρ (f (Φ.symm (Φ (s i z)))) = _
    rw [Φ.symm_apply_apply, hsρ i z hz]
  · obtain ⟨t, ht⟩ := hsA i z hz h0
    have h := (hl (A i (Real.exp (‖z.1‖ * z.2) • (z.1 / ‖z.1‖))) t).2
    rw [← ht, hsρ i z hz] at h
    exact h.symm
  · have h1 : Φ.symm x ∉ range m.collar := fun ⟨⟨p, t⟩, hp⟩ => hx' (by
      have h := hl (φ.symm p) t
      rw [φ.apply_symm_apply, hp, Φ.apply_symm_apply] at h
      rw [← h.2]
      exact l.map_source h.1)
    rcases m.mem_lowGraph_union_highGraph_iff.2 h1 with (h | ⟨q, hq, h⟩) | h | ⟨q, hq, h⟩
    · have h2 := hx.1
      rw [hf.apply_zero 0 _ h, Nat.cast_zero, hρ.apply_zero] at h2
      norm_num at h2
    · obtain ⟨y, hy, hyx⟩ := hsx (e.symm ⟨q, hq⟩) _ hx.1 (by rwa [e.apply_symm_apply])
      exact ⟨_, y, hy, (congrArg Φ hyx).trans (Φ.apply_symm_apply x)⟩
    · have h2 := hx.2
      rw [hf.apply_zero 3 _ h, Nat.cast_ofNat, hρ.apply_three] at h2
      norm_num at h2
    · have h2 : f q ≤ f (Φ.symm x) := by
        by_cases h0 : H.field (Φ.symm x) = 0
        · have h3 := fun t => H.isFlow.eq_self_of_field_eq_zero H.contMDiff_field h0 t
          simp only [h3] at h
          rw [tendsto_nhds_unique h tendsto_const_nhds]
        · exact (hf.lt_of_tendsto_atBot h0 h).le
      rw [hf.apply_zero 2 q hq, Nat.cast_ofNat] at h2
      exact absurd hx.2 (not_lt.2 (hρ.apply_two.symm.trans_le (hρ.strictMono.monotone h2)))

end SeibergWitten.HeegaardPlug
