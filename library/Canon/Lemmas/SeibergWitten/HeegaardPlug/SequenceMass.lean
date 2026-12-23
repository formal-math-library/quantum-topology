/-
The mass of a sequence of solutions.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SteadyOn
import Canon.Lemmas.SeibergWitten.LargeField.CountMass
import Canon.Lemmas.SeibergWitten.LargeField.FlowMass

/-!
# The mass of a sequence of solutions

The mass of a sequence of solutions is bounded near a steady point, if one of the following holds.

## Main results

* `SeibergWitten.HeegaardPlug.PathSequence.IsSteadyAt.isBoundedAt`: it is bounded near the time 0.
* `SeibergWitten.HeegaardPlug.PathSequence.IsBoundedAt.of_isMIntegralCurveOn`: it is bounded near
  another point of the same line of the field.
* `SeibergWitten.HeegaardPlug.PathSequence.isBoundedAt_of_integral`: the mean number of zeros across
  the lines of a flow box is bounded.
-/

open Complex EmbeddedContact Filter Manifold MeasureTheory Metric Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The field zero has no divergence. -/
theorem codifferential_zero (E : ExactField o) (x : M) :
    FrameHodge.codifferential E.isFrame (fun k x => (0 : M → Fin 3 → ℝ) x k) x = 0 := by
  simp [FrameHodge.codifferential, FrameHodge.frameDeriv_constant]

namespace PathSequence

variable {P : PathSequence o} {D : ℝ} {x : M} [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  [T2Space M]

/-- **The mass at all times** is bounded near a point, if it is bounded near the time zero. -/
theorem IsSteadyAt.isBoundedAt (h : P.IsSteadyAt D x) {U : Set M} (hU : U ∈ 𝓝 x) {ρ C : ℝ}
    (hρ : 0 < ρ) (hC : ∀ᶠ n in atTop, P.mass n ρ U ≤ C) : P.IsBoundedAt x := by
  intro S
  obtain ⟨N, O, v, hO, hx, hOU, hv, hv1, hvN⟩ := h.exists_unit_field hU
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨K, hK, hxK, hKO⟩ := exists_compact_subset hO.isOpen hx
  have hS : 2 * ρ ≤ max S ρ + ρ := by linarith [le_max_right S ρ]
  obtain ⟨C', hC', h1⟩ := exists_mass_le_of_time (P.contMDiff_direction_field N)
    (P.direction_field_self N) hv hv1 (b := 0) contMDiff_const hO.isOpen
    (hO.codifferential_eq_zero hvN) (fun y _ => codifferential_zero _ y) hK hKO (max D C) hρ hS
  refine ⟨K, mem_interior_iff_mem_nhds.1 hxK, C', ?_⟩
  filter_upwards [hC, eventually_ge_atTop N, P.tendsto_strength.eventually_ge_atTop C',
    hO.isPathOn (max S ρ + ρ), hO.eventually_mass_le hx] with n h2 hn hr h3 h4
  have hsame := hO.isSameOn hvN hn
  have h5 := h1 _ hr _ (hsame.isPathOn subset_rfl (h3.mono (hC'.le.trans hr) (le_max_left D C)
    subset_rfl le_rfl ((mul_pos two_pos hρ).trans_le hS)))
      ((hsame.mass_eq subset_rfl).symm.trans_le
        ((h4 ρ ρ O U hOU le_rfl hρ.le).trans (h2.trans (le_max_right _ _))))
  rw [← hsame.mass_eq hKO, add_sub_cancel_right] at h5
  exact (h4 S _ K K subset_rfl (le_max_left S ρ) (hρ.le.trans (le_max_right S ρ))).trans h5

/-- **The mass along a line** of the field is bounded, if it is bounded at one of its points. -/
theorem IsBoundedAt.of_isMIntegralCurveOn {γ : ℝ → M} {L : ℝ} (h0 : P.IsBoundedAt (γ 0))
    (hγ : ∀ᶠ n in atTop, IsMIntegralCurveOn γ
      (fun x => (P.field n).vector ((P.field n).field x) x) (uIcc 0 L))
    (h : ∀ t ∈ uIcc 0 L, P.IsSteadyAt D (γ t)) : P.IsBoundedAt (γ L) := by
  refine isPreconnected_uIcc.induction₂' (fun s t => P.IsBoundedAt (γ s) → P.IsBoundedAt (γ t))
    (fun t ht => ?_) (fun _ _ _ _ _ _ h1 h2 h3 => h2 (h1 h3)) left_mem_uIcc right_mem_uIcc h0
  obtain ⟨N, O, v, hO, hx, -, hv, hv1, hvN⟩ := (h t ht).exists_unit_field univ_mem
  obtain ⟨n, hn, hγn⟩ := ((eventually_ge_atTop N).and hγ).exists
  have hγt : γ ⁻¹' O ∈ 𝓝[uIcc 0 L] t :=
    (hγn.continuousWithinAt ht).preimage_mem_nhdsWithin (hO.isOpen.mem_nhds hx)
  obtain ⟨ε, hε, h1⟩ := Metric.mem_nhdsWithin_iff.1 hγt
  have key (s s' : ℝ) (hs : uIcc s s' ⊆ ball t ε ∩ uIcc 0 L) (hb : P.IsBoundedAt (γ s)) :
      P.IsBoundedAt (γ s') := by
    have hss (τ : ℝ) (hτ : τ ∈ uIcc 0 (s' - s)) : τ + s ∈ uIcc s s' := by
      rwa [← mem_preimage (f := (· + s)), preimage_add_const_uIcc, sub_self]
    have h2 : IsMIntegralCurveOn (γ ∘ (· + s)) (fun x => ∑ k, v x k • (P.field N).frame k x)
        (uIcc 0 (s' - s)) := fun τ hτ => by
      have h3 := hs (hss τ hτ)
      have h4 := ((hγn.comp_add s).mono (fun τ hτ => (hs (hss τ hτ)).2)) τ hτ
      have h5 : (P.field n).vector ((P.field n).field (γ (τ + s))) (γ (τ + s)) =
          ∑ k, v (γ (τ + s)) k • (P.field N).frame k (γ (τ + s)) :=
        Finset.sum_congr rfl fun k _ => by
          rw [hO.field_eq n hn _ (h1 h3), hO.frame_eq n hn _ (h1 h3), hvN _ (h1 h3)]
      exact h4.congr_mfderiv (congrArg (fun w : EuclideanSpace ℝ (Fin 3) =>
        (1 : ℝ →L[ℝ] ℝ).smulRight w) h5)
    obtain ⟨V, hV, C, hC⟩ := hb 3
    obtain ⟨C', hC', W, hW, h3⟩ := exists_mass_le_of_isMIntegralCurveOn
      (P.contMDiff_direction_field N) (P.direction_field_self N) hv hv1 (b := 0) contMDiff_const
      hO.isOpen (hO.codifferential_eq_zero hvN) (fun y _ => codifferential_zero _ y) h2
      (fun τ hτ => h1 (hs (hss τ hτ))) (V := V ∩ O) (inter_mem (by simpa using hV)
        (hO.isOpen.mem_nhds (by simpa using h1 (hs left_mem_uIcc)))) (max D C)
    rw [Function.comp_apply, sub_add_cancel] at hW
    refine (h s' (hs right_mem_uIcc).2).isBoundedAt (inter_mem hW
      (hO.isOpen.mem_nhds (h1 (hs right_mem_uIcc)))) (C := C') one_pos ?_
    filter_upwards [hC, eventually_ge_atTop N, P.tendsto_strength.eventually_ge_atTop C',
      hO.isPathOn 3, hO.eventually_mass_le hx] with n h4 hn hr h5 h6
    have hsame := hO.isSameOn hvN hn
    have h7 := h3 _ hr _ (hsame.isPathOn subset_rfl (h5.mono (hC'.le.trans hr) (le_max_left D C)
      subset_rfl le_rfl three_pos)) ((hsame.mass_eq inter_subset_right).symm.trans_le
        ((h6 3 3 _ V inter_subset_left le_rfl zero_le_three).trans (h4.trans (le_max_right _ _))))
    exact (hsame.mass_eq inter_subset_right).trans_le ((mass_mono (P.contMDiff_direction_field N) hv
      (h5.isPathAt 0 (by simp) _ hx).smooth (hC'.le.trans hr) inter_subset_left le_rfl
        zero_le_one).trans h7)
  have h2 (s : ℝ) (hs : s ∈ ball t ε ∩ uIcc 0 L) (s' : ℝ) (hs' : s' ∈ ball t ε ∩ uIcc 0 L) :
      uIcc s s' ⊆ ball t ε ∩ uIcc 0 L := subset_inter
    ((convex_ball t ε).ordConnected.uIcc_subset hs.1 hs'.1) (uIcc_subset_uIcc hs.2 hs'.2)
  filter_upwards [inter_mem_nhdsWithin _ (ball_mem_nhds t hε)] with s hs
  have ht' : t ∈ ball t ε ∩ uIcc 0 L := ⟨mem_ball_self hε, ht⟩
  exact ⟨key t s (h2 t ht' s hs.symm), key s t (h2 s hs.symm t ht')⟩

/-- **The mass from the number of zeros**: the mass is bounded near a point of a flow box, if the
number of zeros across the lines is bounded in the mean. -/
theorem isBoundedAt_of_integral {f : OpenPartialHomeomorph (ℂ × ℝ) M}
    (hf : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f) (hfs : StarConvex ℝ 0 f.source)
    (hfv : ∀ᶠ n in atTop, ∀ p ∈ f.source, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p (0, 1) =
      (P.field n).vector ((P.field n).field (f p)) (f p))
    (h : ∀ y ∈ f.target, P.IsSteadyAt D y) {g : ℝ × ℂ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hg0 : ∀ p, 0 ≤ g p) (hgc : HasCompactSupport g) (hgs : tsupport g ⊆ univ ×ˢ f.source) {C : ℝ}
    (hC : ∀ᶠ n in atTop, |∫ p, g p ^ 2 * discDensity (P.form n)
      (fun w => (p.1, f (w, p.2.2))) p.2.1| ≤ C)
    {p : ℂ × ℝ} (hp : p ∈ f.source) (hgp : 0 < g (0, p)) : P.IsBoundedAt (f p) := by
  -- the fields do not change over the star-shaped hull of the support
  have hK₀ : IsCompact (Prod.snd '' tsupport g) := hgc.isCompact.image continuous_snd
  set K := (fun q : ℝ × ℂ × ℝ => q.1 • q.2) '' (Icc 0 1 ×ˢ (Prod.snd '' tsupport g)) with hKdef
  have hK : IsCompact K := (isCompact_Icc.prod hK₀).image (continuous_fst.smul continuous_snd)
  have hK₀K : Prod.snd '' tsupport g ⊆ K := fun q hq =>
    ⟨(1, q), ⟨right_mem_Icc.2 zero_le_one, hq⟩, one_smul ℝ q⟩
  have hKf : K ⊆ f.source := by
    rintro _ ⟨⟨t, _⟩, ⟨ht, q, hq, rfl⟩, rfl⟩
    have h1 := hfs (hgs hq).2 (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
    rwa [smul_zero, zero_add] at h1
  have hKs : StarConvex ℝ 0 K := by
    rintro _ ⟨⟨t, q⟩, ⟨ht, hq⟩, rfl⟩ a b ha hb hab
    refine ⟨(b * t, q), ⟨⟨mul_nonneg hb ht.1, mul_le_one₀ (by linarith) ht.1 ht.2⟩, hq⟩, ?_⟩
    simp [mul_smul]
  have hp0 : p ∈ Prod.snd '' tsupport g :=
    ⟨(0, p), subset_tsupport _ hgp.ne', rfl⟩
  have h0K : 0 ∈ K := ⟨(0, p), ⟨left_mem_Icc.2 zero_le_one, hp0⟩, zero_smul ℝ p⟩
  obtain ⟨D', N, O, hO, hKO⟩ := exists_isSteadyOn (hK.image_of_continuousOn
    (f.continuousOn.mono hKf)) (by
      rintro _ ⟨q, hq, rfl⟩
      exact h _ (f.map_source (hKf hq)))
  obtain ⟨v, hv, hv1, hvN⟩ := exists_unit_field_eq_of_starConvex (P.field N).contMDiff hf hK hKf h0K
    hKs fun q hq => eventually_of_mem (hO.isOpen.mem_nhds (hKO ⟨q, hq, rfl⟩)) hO.dotProduct_self
  obtain ⟨O', hO', hOo, hKO'⟩ : ∃ O', (∀ y ∈ O', y ∈ O ∧ v y = (P.field N).field y) ∧ IsOpen O' ∧
      ∀ q ∈ K, f q ∈ O' :=
    ⟨{y | ∀ᶠ y in 𝓝 y, y ∈ O ∧ v y = (P.field N).field y}, fun y hy => hy.self_of_nhds,
      isOpen_setOfPred_eventually_nhds, fun q hq =>
        (eventually_mem_set.2 (hO.isOpen.mem_nhds (hKO ⟨q, hq, rfl⟩))).and (hvN q hq)⟩
  have hO₁ := hO.mono hOo fun y hy => (hO' y hy).1
  have hvO := fun y hy => (hO' y hy).2
  -- the function is bounded below near the point
  obtain ⟨c, hc, ρ, hρ, hc'⟩ : ∃ c > 0, ∃ ρ > 0, ∀ᶠ q in 𝓝 p, ∀ t ∈ Icc (-ρ) ρ, c ≤ g (t, q) := by
    have h1 := (hg.continuous.tendsto (0, p)).eventually_const_le (half_lt_self hgp)
    rw [nhds_prod_eq, eventually_prod_iff] at h1
    obtain ⟨pa, hpa, pb, hpb, h1⟩ := h1
    obtain ⟨ρ, hρ, h2⟩ := nhds_basis_closedBall.eventually_iff.1 hpa
    rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at h2
    exact ⟨_, half_pos hgp, ρ, hρ, hpb.mono fun q hq t ht => h1 (h2 ht) hq⟩
  obtain ⟨S, hS, hS'⟩ := (hgc.isCompact.image continuous_fst).isBounded.subset_ball_lt 0 0
  have hgS (q : ℝ × ℂ × ℝ) (hq : q ∈ tsupport g) : q ∈ Ioo (-S) S ×ˢ K := by
    have h1 := hS' ⟨q, hq, rfl⟩
    rw [Real.ball_eq_Ioo, zero_sub, zero_add] at h1
    exact ⟨h1, hK₀K ⟨q, hq, rfl⟩⟩
  let f' := f.restrOpen _ (f.isOpen_inter_preimage hOo)
  have hf' : f'.source = f.source ∩ f ⁻¹' O' := inter_eq_right.2 inter_subset_left
  have hfO : f'.target ⊆ O' := fun y hy =>
    f'.right_inv hy ▸ (hf' ▸ f'.map_target hy : f'.symm y ∈ f.source ∩ f ⁻¹' O').2
  obtain ⟨n₀, hn₀, hfv₀⟩ := ((eventually_ge_atTop N).and hfv).exists
  obtain ⟨C', hC', h1⟩ := exists_mass_le_of_integral (P.contMDiff_direction_field N)
    (P.direction_field_self N) hv hv1 (b := 0) contMDiff_const hOo (hO₁.codifferential_eq_zero hvO)
    (fun y _ => codifferential_zero _ y) (f := f') (hf.contMDiffOn.mono inter_subset_left)
    (hf.contMDiffOn_symm.mono inter_subset_left) (fun q hq => (hfv₀ q hq.1).trans
      (Finset.sum_congr rfl fun k _ => by
        rw [hO₁.field_eq n₀ hn₀ _ hq.2.2, hO₁.frame_eq n₀ hn₀ _ hq.2.2, ← hvO _ hq.2.2]
        rfl))
    hfO (hKs.isPathConnected h0K).isConnected.isPreconnected
    (fun q hq => hf' ▸ ⟨hKf hq, hKO' q hq⟩) (S := S) (g := fun q => c⁻¹ * g q)
    (contDiff_const.mul hg) (fun q => mul_nonneg (inv_nonneg.2 hc.le) (hg0 q)) hgc.mul_left
    (tsupport_mul_subset_right.trans hgS) (max D' (c⁻¹ ^ 2 * C))
  have hpf : p ∈ f'.source := hf' ▸ ⟨hp, hKO' p (hK₀K hp0)⟩
  have hfp := f'.map_source hpf
  refine (h _ (f.map_source hp)).isBoundedAt (C := C') (inter_mem (f'.open_target.mem_nhds hfp)
    ((f'.continuousAt_symm hfp).eventually ((f'.left_inv hpf).symm ▸ hc'))) hρ ?_
  filter_upwards [hC, eventually_ge_atTop N, P.tendsto_strength.eventually_ge_atTop C',
    hO₁.isPathOn S] with n h2 hn hr h3
  have hsame := hO₁.isSameOn hvO hn
  have hz := (h3.isPathAt 0 (by simpa) _ (hKO' p (hK₀K hp0))).smooth
  obtain ⟨τ, hτ⟩ := exists_isWindingForm (P.contMDiff_direction_field N) (P.direction_field_self N)
    hv hz
  refine (hsame.mass_eq (inter_subset_left.trans hfO)).trans_le (h1 _ hr _ τ (hsame.isPathOn
    subset_rfl (h3.mono (hC'.le.trans hr) (le_max_left _ _) subset_rfl le_rfl hS)) hτ ?_ ρ _
      inter_subset_left fun t ht y hy => ?_)
  · have h4 (q : ℝ × ℂ × ℝ) :
        (c⁻¹ * g q) ^ 2 * discDensity τ (fun w => (q.1, f' (w, q.2.2))) q.2.1 =
          c⁻¹ ^ 2 * (g q ^ 2 * discDensity (P.form n) (fun w => (q.1, f (w, q.2.2))) q.2.1) := by
      rw [mul_pow, mul_assoc]
      by_cases hq : g q = 0
      · simp [hq]
      · congr 2
        exact DFunLike.congr_fun (hsame.symm.eq_of_isWindingForm (P.contMDiff_direction_field N)
          (P.direction_field_self N) hv hv1 hτ (P.isWindingForm n) (p := (q.1, f q.2))
            (hKO' _ (hgS q (subset_tsupport g hq)).2)) _
    simp_rw [h4]
    rw [integral_const_mul, abs_mul, abs_of_pos (by positivity)]
    exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_max_right _ _)
  · rw [← div_eq_inv_mul, one_le_div hc]
    exact hy.2 t (abs_le.1 ht)

end PathSequence

end SeibergWitten.HeegaardPlug
