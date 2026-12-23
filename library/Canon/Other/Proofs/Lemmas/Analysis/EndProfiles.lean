import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Parameters of an interval prescribed near its ends

Two smooth families of functions on the unit interval, one increasing near `0` from the value `0`
and one near `1` to the value `1`, are near the ends one smooth family of increasing bijections of
the interval, which has a smooth family of inverses.

## Main results

* `Canon.exists_endParameter`, `Canon.isInvertible_fst_prod`.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Canon

/-- A linear map of the plane that keeps the first coordinate is invertible when it does not
vanish on the vertical unit vector. -/
theorem isInvertible_fst_prod {L : ℝ × ℝ →L[ℝ] ℝ} (h : L (0, 1) ≠ 0) :
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod L).IsInvertible := by
  set A := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod L
  have hinj : Function.Injective A := (injective_iff_map_eq_zero A).2 fun v hv => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hv
    simp only [A, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', Prod.fst_zero,
      Prod.snd_zero] at h1 h2
    have hv' : v = v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp [h1]
    rw [hv', map_smul, smul_eq_mul] at h2
    rw [hv', (mul_eq_zero.1 h2).resolve_right h, zero_smul]
  exact ⟨(LinearEquiv.ofBijective A.toLinearMap
    ⟨hinj, LinearMap.surjective_of_injective (f := A.toLinearMap) hinj⟩).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun _ => rfl⟩

variable {g : ℝ × ℝ → ℝ}

private abbrev strip : Set (ℝ × ℝ) := univ ×ˢ Icc (0 : ℝ) 1

private lemma uniqueDiffOn_strip : UniqueDiffOn ℝ strip :=
  UniqueDiffOn.prod uniqueDiffOn_univ (uniqueDiffOn_Icc zero_lt_one)

/-- The derivative in the interval of a smooth family on the strip. -/
private lemma hasDerivWithinAt_slice (hg : ContDiffOn ℝ ∞ g strip) {s u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun x => g (s, x)) (fderivWithin ℝ g strip (s, u) (0, 1)) (Icc 0 1) u :=
  ((hg.differentiableOn (by simp)) (s, u) ⟨mem_univ _, hu⟩).hasFDerivWithinAt.comp_hasDerivWithinAt
    u ((hasDerivWithinAt_const u _ s).prodMk (hasDerivWithinAt_id u _))
    fun x hx => ⟨mem_univ _, hx⟩

/-- A continuous function above a number on an edge of the square is so near the edge. -/
private lemma exists_margin {D : ℝ × ℝ → ℝ} (hD : ContinuousOn D strip) {c e : ℝ}
    (he : e ∈ Icc (0 : ℝ) 1) (hc : ∀ s, c < D (s, e)) :
    ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, |u - e| ≤ δ → c < D (s, u) := by
  have hK : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ strip := prod_mono (subset_univ _) Subset.rfl
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_forall_le' (f := fun s => D (s, e) - c)
    ((hD.comp (continuous_id.prodMk continuous_const).continuousOn
      fun s _ => ⟨mem_univ _, he⟩).sub continuousOn_const) (a := 0) fun s _ => sub_pos.2 (hc s)
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff_le.1
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous (hD.mono hK))
    (m / 2) (half_pos hm)
  refine ⟨δ, hδ, fun s hs u hu hue => ?_⟩
  have := huc (s, u) ⟨hs, hu⟩ (s, e) ⟨hs, he⟩ (by simpa [Prod.dist_eq, Real.dist_eq, hδ.le])
  rw [Real.dist_eq, abs_le] at this
  linarith [hmin s hs]

/-- A family of increasing bijections of the interval, smooth on the strip, has a smooth family
of inverses. -/
private lemma exists_inverse (hG : ContDiffOn ℝ ∞ g strip)
    (hd : ∀ s, ∀ u ∈ Icc (0 : ℝ) 1, 0 < fderivWithin ℝ g strip (s, u) (0, 1))
    (h0 : ∀ s, g (s, 0) = 0) (h1 : ∀ s, g (s, 1) = 1) :
    ∃ ψ : ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ ψ strip ∧ MapsTo ψ strip (Icc 0 1) ∧
      (∀ p ∈ strip, g (p.1, ψ p) = p.2) ∧ ∀ p ∈ strip, ψ (p.1, g p) = p.2 ∧ g p ∈
        Icc (0 : ℝ) 1 := by
  have hcs : ∀ s, ContinuousOn (fun x => g (s, x)) (Icc 0 1) := fun s u hu =>
    (hasDerivWithinAt_slice hG hu).continuousWithinAt
  have hmono : ∀ s, StrictMonoOn (fun x => g (s, x)) (Icc 0 1) := fun s => by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (hcs s) fun u hu => ?_
    rw [interior_Icc] at hu
    rw [((hasDerivWithinAt_slice hG (Ioo_subset_Icc_self hu)).hasDerivAt
      (Icc_mem_nhds hu.1 hu.2)).deriv]
    exact hd s u (Ioo_subset_Icc_self hu)
  have hmaps : ∀ p ∈ strip, g p ∈ Icc (0 : ℝ) 1 := fun p hp =>
    ⟨h0 p.1 ▸ (hmono p.1).monotoneOn (left_mem_Icc.2 zero_le_one) hp.2 hp.2.1,
      h1 p.1 ▸ (hmono p.1).monotoneOn hp.2 (right_mem_Icc.2 zero_le_one) hp.2.2⟩
  have hex : ∀ p ∈ strip, ∃ u ∈ Icc (0 : ℝ) 1, g (p.1, u) = p.2 := fun p hp =>
    intermediate_value_Icc zero_le_one (hcs p.1) (by
      show p.2 ∈ Icc (g (p.1, 0)) (g (p.1, 1))
      rw [h0, h1]
      exact hp.2)
  set ψ : ℝ × ℝ → ℝ := fun p => Function.invFunOn (fun x => g (p.1, x)) (Icc 0 1) p.2
  have hψ : ∀ p ∈ strip, ψ p ∈ Icc (0 : ℝ) 1 ∧ g (p.1, ψ p) = p.2 := fun p hp =>
    Function.invFunOn_pos (hex p hp)
  have hc : ContinuousOn ψ strip := fun p hp => by
    have hsnd : Tendsto (fun q : ℝ × ℝ => q.2) (𝓝[strip] p) (𝓝 p.2) :=
      continuous_snd.continuousWithinAt
    have hlev : ∀ a ∈ Icc (0 : ℝ) 1,
        Tendsto (fun q : ℝ × ℝ => g (q.1, a) - q.2) (𝓝[strip] p) (𝓝 (g (p.1, a) - p.2)) :=
      fun a ha => ((hG.continuousOn.comp_continuous (continuous_fst.prodMk continuous_const)
        fun q => ⟨mem_univ _, ha⟩).continuousWithinAt.tendsto).sub hsnd
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · rcases lt_or_ge a 0 with h | h
      · filter_upwards [self_mem_nhdsWithin] with q hq using h.trans_le (hψ q hq).1.1
      have haI : a ∈ Icc (0 : ℝ) 1 := ⟨h, ha.le.trans (hψ p hp).1.2⟩
      have : g (p.1, a) - p.2 < 0 := sub_neg.2 ((hψ p hp).2 ▸ hmono p.1 haI (hψ p hp).1 ha)
      filter_upwards [(hlev a haI).eventually (eventually_lt_nhds this), self_mem_nhdsWithin]
        with q hq hqs
      refine not_le.1 fun hle => ?_
      have := (hmono q.1).monotoneOn (hψ q hqs).1 haI hle
      simp only [(hψ q hqs).2] at this
      linarith
    · rcases lt_or_ge 1 a with h | h
      · filter_upwards [self_mem_nhdsWithin] with q hq using (hψ q hq).1.2.trans_lt h
      have haI : a ∈ Icc (0 : ℝ) 1 := ⟨(hψ p hp).1.1.trans ha.le, h⟩
      have : 0 < g (p.1, a) - p.2 := sub_pos.2 ((hψ p hp).2 ▸ hmono p.1 (hψ p hp).1 haI ha)
      filter_upwards [(hlev a haI).eventually (eventually_gt_nhds this), self_mem_nhdsWithin]
        with q hq hqs
      refine not_le.1 fun hle => ?_
      have := (hmono q.1).monotoneOn haI (hψ q hqs).1 hle
      simp only [(hψ q hqs).2] at this
      linarith
  have hsm : ContDiffOn ℝ ∞ (fun p => (p.1, ψ p)) strip := by
    refine contDiffOn_of_comp_eq_of_isInvertible (f := fun p => (p.1, g p)) uniqueDiffOn_strip
      uniqueDiffOn_strip contDiffOn_id (contDiffOn_fst.prodMk hG)
      (continuous_fst.continuousOn.prodMk hc) (fun p hp => ⟨mem_univ _, (hψ p hp).1⟩)
      (fun p hp => Prod.ext rfl (hψ p hp).2) fun w hw => ?_
    have hw' : HasFDerivWithinAt (fun p => (p.1, g p))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderivWithin ℝ g strip w)) strip w :=
      hasFDerivWithinAt_fst.prodMk ((hG.differentiableOn (by simp)) w hw).hasFDerivWithinAt
    rw [hw'.fderivWithin (uniqueDiffOn_strip w hw)]
    exact isInvertible_fst_prod (hd w.1 w.2 hw.2).ne'
  exact ⟨ψ, hsm.snd, fun p hp => (hψ p hp).1, fun p hp => (hψ p hp).2, fun p hp =>
    ⟨(hmono p.1).injOn (hψ (p.1, g p) ⟨mem_univ _, hmaps p hp⟩).1 hp.2
      (hψ (p.1, g p) ⟨mem_univ _, hmaps p hp⟩).2, hmaps p hp⟩⟩

/-- A smooth family increasing near `0` from `0` and one increasing near `1` to `1`, repeating
those of the times in `[0, 1]`, are near the ends one smooth family of increasing bijections of
the interval, which has a smooth family of inverses. -/
theorem exists_endParameter {g₀ g₁ : ℝ × ℝ → ℝ} (h₀ : ContDiffOn ℝ ∞ g₀ (univ ×ˢ Icc 0 1))
    (h₁ : ContDiffOn ℝ ∞ g₁ (univ ×ˢ Icc 0 1)) (e₀ : ∀ s, g₀ (s, 0) = 0)
    (e₁ : ∀ s, g₁ (s, 1) = 1)
    (d₀ : ∀ s, 0 < derivWithin (fun u => g₀ (s, u)) (Icc 0 1) 0)
    (d₁ : ∀ s, 0 < derivWithin (fun u => g₁ (s, u)) (Icc 0 1) 1)
    (hper : ∀ s, ∃ s' ∈ Icc (0 : ℝ) 1, ∀ u, g₀ (s, u) = g₀ (s', u) ∧ g₁ (s, u) = g₁ (s', u)) :
    ∃ (G ψ : ℝ × ℝ → ℝ) (δ : ℝ), 0 < δ ∧ ContDiffOn ℝ ∞ G (univ ×ˢ Icc 0 1) ∧
      ContDiffOn ℝ ∞ ψ (univ ×ˢ Icc 0 1) ∧ (∀ s, ψ (s, 0) = 0 ∧ ψ (s, 1) = 1) ∧
      (∀ s, ∀ v ∈ Icc (0 : ℝ) 1, ψ (s, v) ∈ Icc (0 : ℝ) 1 ∧ G (s, ψ (s, v)) = v ∧
        G (s, v) ∈ Icc (0 : ℝ) 1 ∧ ψ (s, G (s, v)) = v ∧
        0 < derivWithin (fun x => ψ (s, x)) (Icc 0 1) v ∧
        (v ≤ δ → g₀ (s, ψ (s, v)) = v) ∧ (1 - δ ≤ v → g₁ (s, ψ (s, v)) = v)) := by
  have hslope : ∀ {g : ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ g strip → ∀ s, ∀ u ∈ Icc (0 : ℝ) 1,
      derivWithin (fun x => g (s, x)) (Icc 0 1) u = fderivWithin ℝ g strip (s, u) (0, 1) :=
    fun hg s u hu => (hasDerivWithinAt_slice hg hu).derivWithin
      (uniqueDiffOn_Icc zero_lt_one u hu)
  have hslopec : ∀ {g : ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ g strip →
      ContinuousOn (fun p => fderivWithin ℝ g strip p (0, 1)) strip := fun hg =>
    (hg.continuousOn_fderivWithin uniqueDiffOn_strip (by simp)).clm_apply continuousOn_const
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := exists_margin (hslopec h₀) hI0 (c := 0) fun s =>
    hslope h₀ s 0 hI0 ▸ d₀ s
  obtain ⟨δ₂, hδ₂, hδ₂'⟩ := exists_margin (hslopec h₁) hI1 (c := 0) fun s =>
    hslope h₁ s 1 hI1 ▸ d₁ s
  obtain ⟨δ₃, hδ₃, hδ₃'⟩ := exists_margin (D := fun p => -g₀ p) h₀.continuousOn.neg hI0
    (c := -(3 / 8)) fun s => by simp [e₀]
  obtain ⟨δ₄, hδ₄, hδ₄'⟩ := exists_margin h₁.continuousOn hI1 (c := 5 / 8) fun s => by
    rw [e₁]; norm_num
  set d := min (1 / 8) (min (min δ₁ δ₂) (min δ₃ δ₄) / 2)
  have hd : 0 < d := lt_min (by norm_num) (half_pos (lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄)))
  have hd8 : d ≤ 1 / 8 := min_le_left _ _
  have hdm : 2 * d ≤ min (min δ₁ δ₂) (min δ₃ δ₄) := by
    linarith [min_le_right (1 / 8) (min (min δ₁ δ₂) (min δ₃ δ₄) / 2)]
  simp only [le_min_iff] at hdm
  have hlow : ∀ s, ∀ u ∈ Icc (0 : ℝ) (2 * d),
      0 < fderivWithin ℝ g₀ strip (s, u) (0, 1) ∧ g₀ (s, u) < 3 / 8 := fun s u hu => by
    have huI : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, by linarith [hu.2]⟩
    obtain ⟨s', hs', he⟩ := hper s
    rw [← hslope h₀ s u huI, show (fun x => g₀ (s, x)) = fun x => g₀ (s', x) from
      funext fun x => (he x).1, hslope h₀ s' u huI, (he u).1]
    have ha : |u - 0| ≤ 2 * d := by rw [sub_zero, abs_of_nonneg hu.1]; exact hu.2
    exact ⟨hδ₁' s' hs' u huI (ha.trans hdm.1.1),
      neg_lt_neg_iff.1 (hδ₃' s' hs' u huI (ha.trans hdm.2.1))⟩
  have hhigh : ∀ s, ∀ u ∈ Icc (1 - 2 * d) 1,
      0 < fderivWithin ℝ g₁ strip (s, u) (0, 1) ∧ 5 / 8 < g₁ (s, u) := fun s u hu => by
    have huI : u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.1], hu.2⟩
    obtain ⟨s', hs', he⟩ := hper s
    rw [← hslope h₁ s u huI, show (fun x => g₁ (s, x)) = fun x => g₁ (s', x) from
      funext fun x => (he x).2, hslope h₁ s' u huI, (he u).2]
    have ha : |u - 1| ≤ 2 * d := by rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
    exact ⟨hδ₂' s' hs' u huI (ha.trans hdm.1.2), hδ₄' s' hs' u huI (ha.trans hdm.2.2)⟩
  set χ₀ : ℝ → ℝ := fun u => Real.smoothTransition ((2 * d - u) / d)
  set χ₁ : ℝ → ℝ := fun u => Real.smoothTransition ((u - (1 - 2 * d)) / d)
  have hχ₀ : ContDiff ℝ ∞ χ₀ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hχ₁ : ContDiff ℝ ∞ χ₁ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hχ₀' : Antitone χ₀ := fun x y h => Real.smoothTransition.monotone (by gcongr)
  have hχ₁' : Monotone χ₁ := fun x y h => Real.smoothTransition.monotone (by gcongr)
  have hχ₀0 : ∀ u, 2 * d ≤ u → χ₀ u = 0 := fun u hu => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)
  have hχ₁0 : ∀ u, u ≤ 1 - 2 * d → χ₁ u = 0 := fun u hu => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)
  have hχ₀1 : ∀ u, u ≤ d → χ₀ u = 1 := fun u hu => Real.smoothTransition.one_of_one_le
    ((one_le_div hd).2 (by linarith))
  have hχ₁1 : ∀ u, 1 - d ≤ u → χ₁ u = 1 := fun u hu => Real.smoothTransition.one_of_one_le
    ((one_le_div hd).2 (by linarith))
  set m : ℝ → ℝ := fun u => 3 / 8 + u / 4
  set G : ℝ × ℝ → ℝ := fun p =>
    m p.2 + χ₀ p.2 * (g₀ p - m p.2) + χ₁ p.2 * (g₁ p - m p.2) with hGdef
  have hm : ContDiff ℝ ∞ fun p : ℝ × ℝ => m p.2 := by fun_prop
  have hG : ContDiffOn ℝ ∞ G strip :=
    (hm.contDiffOn.add ((hχ₀.comp contDiff_snd).contDiffOn.mul (h₀.sub hm.contDiffOn))).add
      ((hχ₁.comp contDiff_snd).contDiffOn.mul (h₁.sub hm.contDiffOn))
  have hG' : ∀ s, ∀ u ∈ Icc (0 : ℝ) 1, 0 < fderivWithin ℝ G strip (s, u) (0, 1) := fun s u hu => by
    have dm : HasDerivWithinAt m (1 / 4) (Icc 0 1) u :=
      (((hasDerivAt_id u).div_const 4).const_add _).hasDerivWithinAt
    have d₀' := ((hχ₀.differentiable (by simp) u).hasDerivAt.hasDerivWithinAt (s := Icc 0 1)).mul
      ((hasDerivWithinAt_slice h₀ hu (s := s)).sub dm)
    have d₁' := ((hχ₁.differentiable (by simp) u).hasDerivAt.hasDerivWithinAt (s := Icc 0 1)).mul
      ((hasDerivWithinAt_slice h₁ hu (s := s)).sub dm)
    rw [← hslope hG s u hu, show (fun x => G (s, x)) =
      m + χ₀ * ((fun x => g₀ (s, x)) - m) + χ₁ * ((fun x => g₁ (s, x)) - m) from rfl,
      ((dm.add d₀').add d₁').derivWithin (uniqueDiffOn_Icc zero_lt_one u hu)]
    simp only [Pi.sub_apply]
    have n₀ : deriv χ₀ u ≤ 0 := hχ₀'.deriv_nonpos
    have n₁ : 0 ≤ deriv χ₁ u := hχ₁'.deriv_nonneg
    have b₀ := Real.smoothTransition.nonneg ((2 * d - u) / d)
    have b₀' := Real.smoothTransition.le_one ((2 * d - u) / d)
    have b₁ := Real.smoothTransition.nonneg ((u - (1 - 2 * d)) / d)
    have b₁' := Real.smoothTransition.le_one ((u - (1 - 2 * d)) / d)
    change 0 ≤ χ₀ u at b₀
    change χ₀ u ≤ 1 at b₀'
    change 0 ≤ χ₁ u at b₁
    change χ₁ u ≤ 1 at b₁'
    have z₀ : 2 * d < u → deriv χ₀ u = 0 := fun h => by
      rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ))
        ((eventually_gt_nhds h).mono fun x hx =>
        hχ₀0 x hx.le), deriv_const]
    have z₁ : u < 1 - 2 * d → deriv χ₁ u = 0 := fun h => by
      rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ))
        ((eventually_lt_nhds h).mono fun x hx =>
        hχ₁0 x hx.le), deriv_const]
    have hmu : m u = 3 / 8 + u / 4 := rfl
    rcases le_or_gt u (2 * d) with hl | hl
    · obtain ⟨p, q⟩ := hlow s u ⟨hu.1, hl⟩
      rw [z₁ (by linarith), hχ₁0 u (by linarith)]
      have t1 : 0 ≤ deriv χ₀ u * (g₀ (s, u) - m u) :=
        mul_nonneg_of_nonpos_of_nonpos n₀ (by rw [hmu]; linarith [hu.1])
      rcases b₀.eq_or_lt with h | h
      · nlinarith [h]
      · nlinarith [mul_pos h p, b₀']
    · rw [z₀ hl, hχ₀0 u hl.le]
      rcases lt_or_ge u (1 - 2 * d) with hr | hr
      · rw [z₁ hr, hχ₁0 u hr.le]; norm_num
      · obtain ⟨p, q⟩ := hhigh s u ⟨hr, hu.2⟩
        have t1 : 0 ≤ deriv χ₁ u * (g₁ (s, u) - m u) :=
          mul_nonneg n₁ (by rw [hmu]; linarith [hu.2])
        rcases b₁.eq_or_lt with h | h
        · nlinarith [h]
        · nlinarith [mul_pos h p, b₁']
  have hGl : ∀ s u, u ≤ d → G (s, u) = g₀ (s, u) := fun s u hu => by
    simp only [hGdef, hχ₀1 u hu, hχ₁0 u (by linarith)]
    ring
  have hGr : ∀ s u, 1 - d ≤ u → G (s, u) = g₁ (s, u) := fun s u hu => by
    simp only [hGdef, hχ₁1 u hu, hχ₀0 u (by linarith)]
    ring
  have hG0 : ∀ s, G (s, 0) = 0 := fun s => (hGl s 0 hd.le).trans (e₀ s)
  have hG1 : ∀ s, G (s, 1) = 1 := fun s => (hGr s 1 (by linarith)).trans (e₁ s)
  obtain ⟨ψ, hψs, hψm, hψr, hψl⟩ := exists_inverse hG hG' hG0 hG1
  obtain ⟨δ, hδ, hnear⟩ : ∃ δ > 0, ∀ s, ∀ v ∈ Icc (0 : ℝ) 1,
      (v ≤ δ → ψ (s, v) ≤ d) ∧ (1 - δ ≤ v → 1 - d ≤ ψ (s, v)) := by
    have hdI : d ∈ Icc (0 : ℝ) 1 := ⟨hd.le, by linarith⟩
    have hdI' : 1 - d ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hmonoG : ∀ s, StrictMonoOn (fun x => G (s, x)) (Icc 0 1) := fun s => by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
        (fun u hu => (hasDerivWithinAt_slice hG hu).continuousWithinAt) fun u hu => ?_
      rw [interior_Icc] at hu
      rw [((hasDerivWithinAt_slice hG (Ioo_subset_Icc_self hu)).hasDerivAt
        (Icc_mem_nhds hu.1 hu.2)).deriv]
      exact hG' s u (Ioo_subset_Icc_self hu)
    have hcd : ∀ e ∈ Icc (0 : ℝ) 1, ContinuousOn (fun s => G (s, e)) (Icc 0 1) := fun e he =>
      (hG.continuousOn.comp_continuous (f := fun s : ℝ => (s, e))
        (continuous_id.prodMk continuous_const) fun s => ⟨mem_univ _, he⟩).continuousOn
    obtain ⟨a, ha, ha'⟩ := isCompact_Icc.exists_forall_le' (f := fun s => min (G (s, d))
        (1 - G (s, 1 - d))) (s := Icc (0 : ℝ) 1) (a := 0)
      (continuous_min.comp_continuousOn ((hcd d hdI).prodMk
        (continuousOn_const.sub (hcd (1 - d) hdI'))))
      fun s _ => by
        have p₀ := hmonoG s hI0 hdI hd
        have p₁ := hmonoG s hdI' hI1 (show 1 - d < 1 by linarith)
        simp only [hG0, hG1] at p₀ p₁
        exact lt_min p₀ (sub_pos.2 p₁)
    refine ⟨a, ha, fun s v hv => ?_⟩
    obtain ⟨s', hs', he⟩ := hper s
    have hsame : ∀ x, G (s, x) = G (s', x) := fun x => by simp only [hGdef, (he x).1, (he x).2]
    have hp : G (s, ψ (s, v)) = v := hψr (s, v) ⟨mem_univ _, hv⟩
    obtain ⟨hl, hr⟩ := le_min_iff.1 (ha' s' hs')
    rw [← hsame] at hl hr
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> refine not_lt.1 fun h' => ?_
    · have := hmonoG s hdI (hψm ⟨mem_univ s, hv⟩) h'
      simp only [hp] at this
      linarith
    · have := hmonoG s (hψm ⟨mem_univ s, hv⟩) hdI' h'
      simp only [hp] at this
      linarith
  refine ⟨G, ψ, δ, hδ, hG, hψs, fun s => ⟨?_, ?_⟩, fun s v hv => ?_⟩
  · simpa only [hG0] using (hψl (s, 0) ⟨mem_univ _, hI0⟩).1
  · simpa only [hG1] using (hψl (s, 1) ⟨mem_univ _, hI1⟩).1
  have hp : (s, v) ∈ strip := ⟨mem_univ _, hv⟩
  refine ⟨hψm hp, hψr _ hp, (hψl _ hp).2, (hψl _ hp).1, ?_, fun h => ?_, fun h => ?_⟩
  · have hc := ((hasDerivWithinAt_slice hG (hψm hp) (s := s)).comp v
      (hasDerivWithinAt_slice hψs hv (s := s)) fun x hx => hψm ⟨mem_univ _, hx⟩)
    have he := (hc.congr_of_mem (fun x hx => (hψr (s, x) ⟨mem_univ _, hx⟩).symm) hv).derivWithin
      (uniqueDiffOn_Icc zero_lt_one v hv)
    rw [((hasDerivAt_id' v).hasDerivWithinAt (s := Icc (0 : ℝ) 1)).derivWithin
      (uniqueDiffOn_Icc zero_lt_one v hv)] at he
    rw [hslope hψs s v hv]
    exact pos_of_mul_pos_right (he ▸ one_pos) (hG' s _ (hψm hp)).le
  · exact (hGl s _ ((hnear s v hv).1 h)).symm.trans (hψr _ hp)
  · exact (hGr s _ ((hnear s v hv).2 h)).symm.trans (hψr _ hp)

end Canon

end
