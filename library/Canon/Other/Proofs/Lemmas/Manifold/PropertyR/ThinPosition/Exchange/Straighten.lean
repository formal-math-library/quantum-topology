import Canon.Other.Proofs.Lemmas.Manifold.DisplacementIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Exchange.LevelChart
import Canon.Other.Proofs.Lemmas.Topology.InverseOn
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Straightening a knot near a regular level

In a chart with flat levels, a closed curve crosses a thin slab about a regular level in finitely
many strands, graphs over the vertical line. A small displacement along the levels makes them
vertical; it fixes the level, keeps every height and is the end of an isotopy of the sphere.

## Main results

* `Canon.ThinPosition.exists_straight`
-/

noncomputable section

open Set Filter Function Topology
open scoped ContDiff NNReal

namespace Canon.ThinPosition

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A function of period one crosses a regular value finitely often in a period. -/
lemma finite_crossings {L : ℝ → ℝ} (hL : Continuous L) {y₀ : ℝ}
    (hreg : ∀ t, L t = y₀ → deriv L t ≠ 0) (a b : ℝ) : {t ∈ Icc a b | L t = y₀}.Finite := by
  refine IsCompact.finite (isCompact_Icc.inter_right (isClosed_eq hL continuous_const))
    (isDiscrete_iff_nhdsNE.2 fun t ht => inf_principal_eq_bot.2 ?_)
  filter_upwards [(differentiableAt_of_deriv_ne_zero (hreg t ht.2)).hasDerivAt.eventually_ne
    (hreg t ht.2) (c := y₀)] with s hs hs'
  exact hs hs'.2

/-- The strands of a curve in a thin slab about a regular level are made vertical by an isotopy
that keeps the height and fixes the level. -/
theorem exists_straight (R : E3 ≃ₗᵢ[ℝ] E3) {c : ℝ → ℂ} {L : ℝ → ℝ} (hc : ContDiff ℝ ∞ c)
    (hL : ContDiff ℝ ∞ L) (hcp : Periodic c 1) (hLp : Periodic L 1)
    (hinj : ∀ s t, c s = c t → L s = L t → ∃ k : ℤ, t = s + k) {y₀ : ℝ}
    (hreg : ∀ t, L t = y₀ → deriv L t ≠ 0) :
    ∃ δ > 0, ∃ c₁ : ℝ → ℂ, ContDiff ℝ ∞ c₁ ∧ Periodic c₁ 1 ∧
      (∀ t, |L t - y₀| ≤ δ → deriv L t ≠ 0 ∧ deriv c₁ t = 0) ∧
      (∀ t, deriv L t = 0 → c₁ =ᶠ[𝓝 t] c) ∧
      ∃ h : SphereThree ≃ₜ SphereThree, AreIsotopic (Homeomorph.refl SphereThree) h ∧
        (∀ t, h (chartMap R (c t, L t)) = chartMap R (c₁ t, L t)) ∧
        (∀ x, (h x).1 3 = x.1 3) ∧ ∀ x, x.1 3 = levelHeight y₀ → h x = x := by
  classical
  set T := (finite_crossings hL.continuous hreg 0 1).toFinset with hT
  have hTmem : ∀ t, t ∈ T ↔ t ∈ Icc (0 : ℝ) 1 ∧ L t = y₀ := fun t => by simp [hT]
  set P := T.image c with hP
  -- radius of the bumps
  obtain ⟨R₀, hR₀, hsep⟩ : ∃ R₀ > 0, ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 4 * R₀ ≤ ‖p - q‖ := by
    have h : ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 4 * x ≤ ‖p - q‖ := by
      refine P.eventually_all.2 fun p _ => P.eventually_all.2 fun q _ => ?_
      by_cases hpq : p = q
      · exact .of_forall fun _ h => absurd hpq h
      · have hpos : 0 < ‖p - q‖ := norm_pos_iff.2 (sub_ne_zero.2 hpq)
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < ‖p - q‖ / 4 by linarith)] with x hx _
        linarith [hx.2]
    obtain ⟨x, hx, hx'⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨x, hx', hx⟩
  let b : ContDiffBump (0 : ℂ) := ⟨R₀, 2 * R₀, hR₀, by linarith⟩
  obtain ⟨M, hM⟩ := ((b.contDiff (n := 1)).lipschitzWith_of_hasCompactSupport b.hasCompactSupport
    one_ne_zero)
  set η := min R₀ (1 / (2 * ((M : ℝ) + 1) * ((P.card : ℝ) + 1))) with hη
  have hη0 : 0 < η := lt_min hR₀ (by positivity)
  -- width of the windows
  obtain ⟨w, hw, hwin⟩ : ∃ w > 0, ∀ t ∈ T, ∀ s, |s - t| ≤ w →
      deriv L s ≠ 0 ∧ ‖c s - c t‖ < η := by
    have h : ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ t ∈ T, ∀ s, |s - t| ≤ x →
        deriv L s ≠ 0 ∧ ‖c s - c t‖ < η := by
      refine T.eventually_all.2 fun t ht => ?_
      have hd : Continuous (deriv L) := (contDiff_infty_iff_deriv.1 hL).2.continuous
      have he : ∀ᶠ s in 𝓝 t, deriv L s ≠ 0 ∧ ‖c s - c t‖ < η :=
        (hd.continuousAt.eventually_ne (hreg t ((hTmem t).1 ht).2)).and
          ((hc.continuous.sub continuous_const).norm.continuousAt.eventually_lt continuousAt_const
            (by simpa using hη0))
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 he
      filter_upwards [Ioo_mem_nhdsGT hε] with x hx s hs
      exact hball (by rw [Real.dist_eq]; linarith [hx.2])
    obtain ⟨x, hx, hx'⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨x, hx', hx⟩
  have hmono : ∀ t ∈ T, InjOn L (Icc (t - w) (t + w)) := fun t ht x hx y hy hxy => by
    by_contra hne
    wlog hlt : x < y generalizing x y
    · exact this y hy x hx hxy.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
    obtain ⟨z, hz, hz0⟩ := exists_deriv_eq_zero hlt hL.continuous.continuousOn hxy
    exact (hwin t ht z (abs_le.2 ⟨by linarith [hx.1, hz.1], by linarith [hy.2, hz.2]⟩)).1 hz0
  -- thickness of the slab
  obtain ⟨δ, hδ, hslab, hends⟩ : ∃ δ > 0,
      (∀ s, |L s - y₀| ≤ 2 * δ → ∃ t ∈ T, ∃ k : ℤ, |s + k - t| ≤ w) ∧
      ∀ t ∈ T, Icc (y₀ - 2 * δ) (y₀ + 2 * δ) ⊆ L '' Icc (t - w) (t + w) := by
    set C := Icc (0 : ℝ) 1 ∩ ⋂ t ∈ T, ⋂ k : ℤ, {s | w ≤ |s + k - t|} with hC
    have hCc : IsCompact C := isCompact_Icc.inter_right (isClosed_biInter fun t _ =>
      isClosed_iInter fun k => isClosed_le continuous_const (by fun_prop))
    have hCne : ∀ s ∈ C, L s ≠ y₀ := fun s hs he => by
      have := mem_iInter.1 (mem_iInter₂.1 hs.2 s ((hTmem s).2 ⟨hs.1, he⟩)) 0
      simp at this
      linarith
    have h1 : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ s ∈ C, 2 * d < |L s - y₀| := by
      obtain ⟨ε, hε, hεC⟩ : ∃ ε > 0, ∀ s ∈ C, ε ≤ |L s - y₀| := by
        rcases C.eq_empty_or_nonempty with h | h
        · exact ⟨1, one_pos, by simp [h]⟩
        · obtain ⟨s, hs, hmin⟩ := hCc.exists_isMinOn h
            (hL.continuous.sub continuous_const).abs.continuousOn
          exact ⟨_, abs_pos.2 (sub_ne_zero.2 (hCne s hs)), fun s' hs' => hmin hs'⟩
      filter_upwards [Ioo_mem_nhdsGT (half_pos hε)] with d hd s hs
      linarith [hd.2, hεC s hs]
    have h2 : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ t ∈ T,
        Icc (y₀ - 2 * d) (y₀ + 2 * d) ⊆ L '' Icc (t - w) (t + w) := by
      refine T.eventually_all.2 fun t ht => ?_
      have hnhds : L '' Icc (t - w) (t + w) ∈ 𝓝 y₀ := by
        rw [← ((hTmem t).1 ht).2]
        have h := (hL.contDiffAt (x := t)).hasStrictDerivAt (by simp)
        rw [← h.map_nhds_eq (hreg t ((hTmem t).1 ht).2)]
        exact image_mem_map (Icc_mem_nhds (by linarith) (by linarith))
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hnhds
      filter_upwards [Ioo_mem_nhdsGT (half_pos hε)] with d hd y hy
      exact hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;>
        linarith [hy.1, hy.2, hd.2])
    obtain ⟨d, ⟨hd1, hd2⟩, hd⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
    refine ⟨d, hd, fun s hs => ?_, hd2⟩
    by_contra! hno
    have hmem : Int.fract s ∈ C := by
      refine ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩,
        mem_iInter₂.2 fun t ht => mem_iInter.2 fun k => ?_⟩
      have := hno t ht (k - ⌊s⌋)
      simp only [mem_ofPred_eq, Int.fract]
      push_cast at this
      rw [show s + (k - (⌊s⌋ : ℝ)) - t = s - ⌊s⌋ + k - t by ring] at this
      exact this.le
    have := hd1 _ hmem
    rw [Int.fract, show L (s - ⌊s⌋) = L s by simpa using hLp.sub_int_mul_eq ⌊s⌋ (x := s)] at this
    linarith
  -- the strand through each point of the level
  have hex : ∀ p : ℂ, ∃ t, p ∈ P → t ∈ T ∧ c t = p := fun p => by
    by_cases hp : p ∈ P
    · obtain ⟨t, ht, htp⟩ := Finset.mem_image.1 hp
      exact ⟨t, fun _ => ⟨ht, htp⟩⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose τ hτ using hex
  let cl : ℝ → ℝ := fun y => max (y₀ - 2 * δ) (min y (y₀ + 2 * δ))
  have hcl : ∀ y, cl y ∈ Icc (y₀ - 2 * δ) (y₀ + 2 * δ) := fun y =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  let q : ℂ → ℝ → ℂ := fun p y => c (invFunOn L (Icc (τ p - w) (τ p + w)) (cl y))
  have hinv : ∀ p ∈ P, ∀ y, invFunOn L (Icc (τ p - w) (τ p + w)) (cl y) ∈
      Icc (τ p - w) (τ p + w) ∧ L (invFunOn L (Icc (τ p - w) (τ p + w)) (cl y)) = cl y :=
    fun p hp y => invFunOn_pos (hends _ (hτ p hp).1 (hcl y))
  have hq : ∀ p ∈ P, Continuous (q p) := fun p hp =>
    hc.continuous.comp ((continuousOn_invFunOn isCompact_Icc hL.continuous.continuousOn
      (hmono _ (hτ p hp).1)).comp_continuous (by fun_prop)
      fun y => hends _ (hτ p hp).1 (hcl y))
  have hqp : ∀ p ∈ P, ∀ y, ‖p - q p y‖ < η := fun p hp y => by
    have h := hwin _ (hτ p hp).1 (invFunOn L (Icc (τ p - w) (τ p + w)) (cl y))
      (abs_le.2 ⟨by linarith [(hinv p hp y).1.1], by linarith [(hinv p hp y).1.2]⟩)
    rw [(hτ p hp).2] at h
    rw [norm_sub_rev]
    exact h.2
  -- the points of the curve in the slab
  have hstrand : ∀ s, |L s - y₀| ≤ 2 * δ →
      deriv L s ≠ 0 ∧ ∃ p ∈ P, ‖c s - p‖ < η ∧ q p (L s) = c s := by
    intro s hs
    obtain ⟨t, ht, k, hk⟩ := hslab s hs
    have hck : ∀ u : ℝ, c (u + k) = c u := fun u => by simpa using hcp.int_mul k u
    have hLk : ∀ u : ℝ, L (u + k) = L u := fun u => by simpa using hLp.int_mul k u
    have hdk : deriv L (s + k) = deriv L s := by
      rw [← deriv_comp_add_const]
      exact congrArg (fun f => deriv f s) (funext hLk)
    refine ⟨hdk ▸ (hwin t ht _ hk).1, c t, Finset.mem_image_of_mem c ht,
      hck s ▸ (hwin t ht _ hk).2, ?_⟩
    have hp := Finset.mem_image_of_mem c ht
    obtain ⟨j, hj⟩ := hinj t (τ (c t)) (hτ _ hp).2.symm
      (((hTmem t).1 ht).2.trans ((hTmem _).1 (hτ _ hp).1).2.symm)
    have hu : s + k + j ∈ Icc (τ (c t) - w) (τ (c t) + w) := by
      rw [abs_le] at hk
      constructor <;> linarith
    have hcs : cl (L s) = L s := by
      rw [abs_le] at hs
      simp only [cl]
      rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    have hck' : c (s + k + j) = c (s + k) := by simpa using hcp.int_mul j (s + k)
    have hLk' : L (s + k + j) = L (s + k) := by simpa using hLp.int_mul j (s + k)
    show c (invFunOn L _ (cl (L s))) = c s
    rw [hmono _ (hτ _ hp).1 (hinv _ hp (L s)).1 hu
      ((hinv _ hp (L s)).2.trans (by rw [hcs, hLk', hLk])), hck', hck]
  let χ : ContDiffBump y₀ := ⟨δ, 3 / 2 * δ, hδ, by linarith⟩
  let v : ℂ × ℝ → ℂ × ℝ := fun x => (χ x.2 • ∑ p ∈ P, b (x.1 - p) • (p - q p x.2), 0)
  have hv : Continuous v := by
    refine ((χ.continuous.comp continuous_snd).smul (continuous_finsetSum P fun p hp => ?_)).prodMk
      continuous_const
    exact (b.continuous.comp (continuous_fst.sub continuous_const)).smul
      (continuous_const.sub ((hq p hp).comp continuous_snd))
  have hsupp : HasCompactSupport v := by
    refine HasCompactSupport.intro
      ((P.isCompact_biUnion fun p _ => isCompact_closedBall p (2 * R₀)).prod
        (isCompact_closedBall y₀ (3 / 2 * δ))) fun x hx => ?_
    rw [mem_prod, not_and_or] at hx
    simp only [v, Prod.mk_eq_zero, and_true]
    rcases hx with hx | hx
    · rw [Finset.sum_eq_zero fun p hp => ?_, smul_zero]
      rw [b.zero_of_le_dist (le_of_lt (not_le.1 fun h => hx
        (mem_iUnion₂.2 ⟨p, hp, by simpa [dist_eq_norm] using h⟩))), zero_smul]
    · rw [χ.zero_of_le_dist (le_of_lt (not_le.1 fun h => hx h)), zero_smul]
  have hlip : ∀ τ' ∈ Icc (0 : ℝ) 1, Injective fun x => x + τ' • v x := by
    rintro τ' hτ' ⟨z, y⟩ ⟨z', y'⟩ h
    simp only [v, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, Prod.mk.injEq] at h
    obtain ⟨h, rfl⟩ := h
    refine Prod.ext ?_ rfl
    by_contra hne
    have hzz : 0 < ‖z - z'‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    set D := ∑ p ∈ P, (b (z' - p) - b (z - p)) • (p - q p y)
    have hD : ‖D‖ ≤ P.card * (M * ‖z - z'‖ * η) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun p hp => ?_).trans_eq
        (nsmul_eq_mul _ _))
      rw [norm_smul]
      refine mul_le_mul ?_ (hqp p hp y).le (norm_nonneg _) (by positivity)
      have := hM.norm_sub_le (z' - p) (z - p)
      rwa [show z' - p - (z - p) = -(z - z') by ring, norm_neg] at this
    have hzd : z - z' = (τ' * χ y) • D := by
      have hDe : D = (∑ p ∈ P, b (z' - p) • (p - q p y)) -
          ∑ p ∈ P, b (z - p) • (p - q p y) := by
        simp only [D, sub_smul, Finset.sum_sub_distrib]
      rw [hDe, mul_smul, smul_sub, smul_sub, sub_eq_sub_iff_add_eq_add, h, add_comm]
    have h1 : ‖z - z'‖ ≤ P.card * (M * ‖z - z'‖ * η) := by
      refine le_trans ?_ hD
      conv_lhs => rw [hzd, norm_smul, Real.norm_of_nonneg (mul_nonneg hτ'.1 χ.nonneg)]
      exact mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ hτ'.2 χ.nonneg χ.le_one)
    have h2 : (P.card : ℝ) * M * η < 1 := by
      have hle : η ≤ 1 / (2 * ((M : ℝ) + 1) * ((P.card : ℝ) + 1)) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at hle
      nlinarith [M.coe_nonneg, (Nat.cast_nonneg P.card : (0 : ℝ) ≤ _), hη0]
    nlinarith
  obtain ⟨h, hiso, hh, hfix⟩ :=
    exists_isotopic_of_displacement (isOpenEmbedding_chartMap R) hv hsupp hlip
  let c₁ : ℝ → ℂ := fun s => c s + χ (L s) • ∑ p ∈ P, b (c s - p) • (p - c s)
  have hηR : η ≤ R₀ := min_le_left _ _
  have hone : ∀ s, |L s - y₀| ≤ 2 * δ → ∃ p ∈ P, ‖c s - p‖ < η ∧ q p (L s) = c s ∧
      ∀ f : ℂ → ℂ, ∑ p' ∈ P, b (c s - p') • f p' = f p := fun s hs => by
    obtain ⟨-, p, hp, hps, hq'⟩ := hstrand s hs
    refine ⟨p, hp, hps, hq', fun f => ?_⟩
    rw [Finset.sum_eq_single_of_mem p hp fun p' hp' hne => ?_,
      b.one_of_mem_closedBall (by simp [b]; linarith), one_smul]
    rw [b.zero_of_le_dist ?_, zero_smul]
    have h4 := hsep p hp p' hp' hne.symm
    have h3 := norm_sub_le_norm_sub_add_norm_sub p (c s) p'
    rw [norm_sub_rev p (c s)] at h3
    simp only [dist_zero_right]
    show 2 * R₀ ≤ _
    linarith
  have hvc : ∀ s, (c s, L s) + v (c s, L s) = (c₁ s, L s) := fun s => by
    simp only [v, c₁, Prod.mk_add_mk, add_zero, Prod.mk.injEq, and_true]
    by_cases hs : |L s - y₀| ≤ 2 * δ
    · obtain ⟨p, -, -, hq', hsum⟩ := hone s hs
      rw [hsum fun p => p - q p (L s), hsum fun p => p - c s, hq']
    · rw [χ.zero_of_le_dist (show 3 / 2 * δ ≤ dist (L s) y₀ by
        rw [Real.dist_eq]; linarith [not_le.1 hs]), zero_smul, zero_smul]
  have hloc : ∀ s, |L s - y₀| ≤ δ / 2 → ∃ p, c₁ =ᶠ[𝓝 s] fun _ => p := fun s hs => by
    obtain ⟨p, hp, hps, -, -⟩ := hone s (by linarith)
    refine ⟨p, ?_⟩
    filter_upwards [(hL.continuous.sub continuous_const).abs.continuousAt.eventually_lt
        continuousAt_const (show |L s - y₀| < δ by linarith),
      Metric.eventually_nhds_iff.2 (Metric.continuousAt_iff.1 hc.continuous.continuousAt R₀ hR₀)]
      with s' hs' hcs'
    simp only [Pi.sub_apply] at hs'
    obtain ⟨p', hp', hps', -, hsum⟩ := hone s' (by linarith)
    have hpp : p' = p := by
      by_contra hne
      have h4 := hsep p' hp' p hp hne
      rw [dist_eq_norm] at hcs'
      have h3 := norm_sub_le_norm_sub_add_norm_sub p' (c s') p
      have h5 := norm_sub_le_norm_sub_add_norm_sub (c s') (c s) p
      rw [norm_sub_rev p' (c s')] at h3
      linarith
    simp only [c₁]
    rw [hsum fun p => p - c s', hpp,
      χ.one_of_mem_closedBall (by rw [Metric.mem_closedBall, Real.dist_eq]; exact hs'.le),
      one_smul, add_sub_cancel]
  have hq0 : ∀ p ∈ P, q p y₀ = p := fun p hp => by
    have hcy : cl y₀ = y₀ := by
      simp only [cl]; rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    have hT' := (hτ p hp).1
    show c (invFunOn L _ (cl y₀)) = p
    rw [hmono _ hT' (hinv p hp y₀).1 ⟨by linarith, by linarith⟩
      ((hinv p hp y₀).2.trans (hcy.trans ((hTmem _).1 hT').2.symm)), (hτ p hp).2]
  refine ⟨δ / 2, half_pos hδ, c₁, ?_, fun s => ?_, fun t ht => ?_, fun t ht => ?_,
    h, hiso, fun t => by rw [hh, hvc], fun x => ?_, fun x hx => ?_⟩
  · refine hc.add ((χ.contDiff.comp hL).smul (ContDiff.sum fun p _ => ?_))
    exact (b.contDiff.comp (hc.sub contDiff_const)).smul (contDiff_const.sub hc)
  · simp only [c₁, hcp s, hLp s]
  · obtain ⟨p, hp⟩ := hloc t ht
    exact ⟨(hstrand t (by linarith)).1, by rw [hp.deriv_eq, deriv_const]⟩
  · have hgt : 2 * δ < |L t - y₀| := not_le.1 fun hle => (hstrand t hle).1 ht
    filter_upwards [continuousAt_const.eventually_lt
      (hL.continuous.sub continuous_const).abs.continuousAt hgt] with s hs
    simp only [c₁]
    simp only [Pi.sub_apply] at hs
    rw [χ.zero_of_le_dist (show 3 / 2 * δ ≤ dist (L s) y₀ by rw [Real.dist_eq]; linarith),
      zero_smul, add_zero]
  · by_cases hx : x ∈ range (chartMap R)
    · obtain ⟨u, rfl⟩ := hx
      rw [hh, height_chartMap, height_chartMap]
      simp [v]
    · rw [hfix x fun h' => hx (image_subset_range _ _ h')]
  · by_cases hx' : x ∈ range (chartMap R)
    · obtain ⟨u, rfl⟩ := hx'
      rw [height_chartMap] at hx
      rw [hh]
      congr 1
      have hu : u.2 = y₀ := strictMono_levelHeight.injective hx
      simp only [v, hu]
      rw [Finset.sum_eq_zero fun p hp => ?_]
      · ext <;> simp
      · rw [hq0 p hp, sub_self, smul_zero]
    · rw [hfix x fun h' => hx' (image_subset_range _ _ h')]

end Canon.ThinPosition

end
