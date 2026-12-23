/-
An arc from the origin to infinity is pulled onto the real axis by pushing the origin along it.
-/
import Canon.Lemmas.Port.Analysis.DiffeomorphStep
import Canon.Lemmas.Port.Manifold.PlaneCurves.GermStraightening
import Canon.Lemmas.Sutured.VerticalArcs.StripMotion
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Pushing a point along an arc

An embedded arc runs from the origin to infinity and is real far out.  The flow of a field tangent
to it pushes the origin along it into the real part, and translations cut off far out bring the
origin back.  So some motion of the plane with compact support that fixes the origin throughout
carries the arc into the real axis.

## Main results

* `Sutured.exists_pointPush`
-/

open Complex Set Filter Function Metric
open scoped Real ContDiff Topology Manifold

noncomputable section

namespace Sutured

/-- A smooth field with given values along a compact embedded arc. -/
private theorem exists_field_along {a : ℝ → ℂ} {U : Set ℝ} (hU : IsOpen U) {p q : ℝ}
    (hI : Icc p q ⊆ U) (ha : ContDiffOn ℝ ∞ a U) (hd : ∀ s ∈ Icc p q, deriv a s ≠ 0)
    (hinj : InjOn a (Icc p q)) {f : ℝ → ℂ} (hf : ContDiffOn ℝ ∞ f U) :
    ∃ Y : ℂ → ℂ, ContDiff ℝ ∞ Y ∧ ∀ s ∈ Icc p q, Y (a s) = f s := by
  obtain ⟨Y, hY⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := (⊤ : ℕ∞)) 𝓘(ℝ, ℂ)
    (t := fun z : ℂ => {v : ℂ | ∀ s ∈ Icc p q, a s = z → v = f s})
    (fun z v hv w hw c d _ _ hcd s hs hz => by
      rw [hv s hs hz, hw s hs hz, ← add_smul, hcd, one_smul])
    (fun z₀ => by
      by_cases hon : z₀ ∈ a '' Icc p q
      swap
      · exact ⟨(a '' Icc p q)ᶜ, ((isCompact_Icc.image_of_continuousOn
          (ha.continuousOn.mono hI)).isClosed.isOpen_compl.mem_nhds hon), fun _ => 0,
          contMDiffOn_const, fun y hy s hs e => (hy ⟨s, hs, e⟩).elim⟩
      obtain ⟨s₀, hs₀, rfl⟩ := hon
      obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := ℝ) (hd s₀ hs₀)
      have hder : deriv (fun s => ℓ (a s)) s₀ = 1 := by
        rw [← hℓ]
        exact (ℓ.hasFDerivAt.comp_hasDerivAt s₀
          (((ha.contDiffAt (hU.mem_nhds (hI hs₀))).differentiableAt (by simp)).hasDerivAt)).deriv
      obtain ⟨τ, W, hW, hW0, hτ, hev⟩ := Port.PlaneCurves.exists_localInverse_contDiffOn
        (h := fun s => ℓ (a s)) hU (hI hs₀) (ℓ.contDiff.comp_contDiffOn ha)
        (by rw [hder]; exact one_ne_zero)
      obtain ⟨O, hOev, hO, hsO⟩ := _root_.eventually_nhds_iff.1 hev
      have hτ₀ : τ (ℓ (a s₀)) = s₀ := hev.self_of_nhds
      have hrest : IsClosed (a '' (Icc p q \ O)) :=
        ((isCompact_Icc.diff hO).image_of_continuousOn
          (ha.continuousOn.mono (sdiff_subset.trans hI))).isClosed
      refine ⟨ℓ ⁻¹' (W ∩ τ ⁻¹' U) ∩ (a '' (Icc p q \ O))ᶜ, inter_mem
        (((hτ.continuousOn.isOpen_inter_preimage hW hU).preimage ℓ.continuous).mem_nhds
          ⟨hW0, by show τ (ℓ (a s₀)) ∈ U; rw [hτ₀]; exact hI hs₀⟩)
        (hrest.isOpen_compl.mem_nhds fun ⟨s, hs, e⟩ => hs.2 (hinj hs.1 hs₀ e ▸ hsO)),
        fun z => f (τ (ℓ z)), ?_, fun y hy s hs e => ?_⟩
      · exact contMDiffOn_iff_contDiffOn.2 (hf.comp ((hτ.comp ℓ.contDiff.contDiffOn
          fun z hz => hz.1.1)) fun z hz => hz.1.2)
      · have hsin : s ∈ O := by_contra fun h => hy.2 ⟨s, ⟨hs, h⟩, e⟩
        show f (τ (ℓ y)) = f s
        rw [← e, hOev s hsin])
  exact ⟨Y, Y.contMDiff.contDiff, fun s hs => hY (a s) s hs rfl⟩

/-- A flow of a field with compact support is a supported family. -/
private theorem exists_flowFamily {V : ℂ → ℂ} (hV : ContDiff ℝ ∞ V) (hs : HasCompactSupport V) :
    ∃ Θ, Manifold.IsSupportedFamily univ Θ ∧
      (∀ t x, HasDerivAt (fun s => Θ s x) (V (Θ t x)) t) ∧ ∀ t x, V x = 0 → Θ t x = x := by
  obtain ⟨Θ, hΘs, hΘ0, hΘd, hΘadd, hΘfix⟩ := SmoothFlow.exists_contDiff_flow hV hs
  exact ⟨Θ, ⟨hΘs, hΘ0, ⟨fun τ => Θ (-τ), hΘs.comp (contDiff_fst.neg.prodMk contDiff_snd),
    fun τ z => ⟨show Θ (-τ) (Θ τ z) = z by rw [← hΘadd, neg_add_cancel, hΘ0],
      show Θ τ (Θ (-τ) z) = z by rw [← hΘadd, add_neg_cancel, hΘ0]⟩⟩,
    tsupport V, hs.isCompact, subset_univ _,
    fun t z hz => hΘfix t z (image_eq_zero_of_notMem_tsupport hz)⟩, hΘd, hΘfix⟩

/-- A curve that solves the equation of a flow is its orbit. -/
private theorem eqOn_of_ode {V : ℂ → ℂ} (hV : ContDiff ℝ ∞ V) (hs : HasCompactSupport V)
    {Θ : ℝ → ℂ → ℂ} (hΘ : Manifold.IsSupportedFamily univ Θ)
    (hΘd : ∀ t x, HasDerivAt (fun s => Θ s x) (V (Θ t x)) t) {c : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hc : ∀ t ∈ Icc 0 T, HasDerivWithinAt c (V (c t)) (Icc 0 T) t) : Θ T (c 0) = c T := by
  obtain ⟨L, B, hL, -⟩ := SmoothFlow.exists_lipschitzWith_bound (hV.of_le (by simp)) hs
  exact ODE_solution_unique (v := fun _ => V) (K := L) (fun _ => hL)
    (f := fun s => Θ s (c 0)) (g := c) (a := 0) (b := T)
    (hΘ.1.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    (fun u _ => (hΘd u _).hasDerivWithinAt) (fun u hu => (hc u hu).continuousWithinAt)
    (fun u hu => ((hc u (Ico_subset_Icc_self hu)).mono Ico_subset_Icc_self).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.2 ⟨Iio T, isOpen_Iio, hu.2, fun w hw => ⟨le_trans hu.1 hw.2, hw.1⟩⟩))
    (by simp [hΘ.2.1]) (right_mem_Icc.2 hT)

/-- A translation in the direction `d`, cut off far out, by a time that varies with the stage. -/
private theorem exists_translation (d : ℂ) (r : ℝ) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hθ0 : θ 0 = 0) :
    ∃ Φ, Manifold.IsSupportedFamily univ Φ ∧
      (∀ τ (z : ℂ), ‖z‖ + |θ τ| * ‖d‖ ≤ r → Φ τ z = z + θ τ • d) ∧
      (∀ τ, θ τ = 0 → ∀ z, Φ τ z = z) ∧
      ∀ ℓ : ℂ →L[ℝ] ℝ, ℓ d = 0 → ∀ τ z, ℓ (Φ τ z) = ℓ z := by
  obtain ⟨χ, hχ, hχ1, hχs, -⟩ := Port.exists_contDiff_bump (isCompact_closedBall (0 : ℂ) r)
    isOpen_univ (subset_univ _)
  set V : ℂ → ℂ := fun z => χ z • d with hVdef
  have hV : ContDiff ℝ ∞ V := hχ.smul contDiff_const
  have hVs : HasCompactSupport V := hχs.smul_right
  obtain ⟨Θ, hΘ, hΘd, -⟩ := exists_flowFamily hV hVs
  refine ⟨_, hΘ.reparam hθ hθ0, fun τ z hz => ?_, fun τ hτ z => by rw [hτ, hΘ.2.1],
    fun ℓ hℓ τ z => ?_⟩
  swap
  · have h : ∀ s, HasDerivAt (fun s => ℓ (Θ s z)) 0 s := fun s => by
      have h := ℓ.hasFDerivAt.comp_hasDerivAt s (hΘd s z)
      simp only [hVdef, map_smul, hℓ, smul_zero] at h
      exact h
    simpa [hΘ.2.1] using
      is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) (θ τ) 0
  -- either the flow or, for negative times, the flow run back
  have hline : ∀ (w : ℂ) (T : ℝ), 0 ≤ T → ‖w‖ + T * ‖d‖ ≤ r → Θ T w = w + T • d := by
    intro w T hT hw
    have := eqOn_of_ode hV hVs hΘ hΘd (c := fun s : ℝ => w + s • d) hT fun s hs => by
      have hmem : w + s • d ∈ closedBall (0 : ℂ) r := by
        rw [mem_closedBall_zero_iff]
        refine (norm_add_le _ _).trans (le_trans ?_ hw)
        rw [norm_smul, Real.norm_of_nonneg hs.1]
        nlinarith [norm_nonneg d, hs.2]
      simp only [hVdef, hχ1.self_of_nhdsSet _ hmem, one_smul]
      simpa using (((hasDerivAt_id s).smul_const d).const_add w).hasDerivWithinAt
    simpa using this
  rcases le_total 0 (θ τ) with hp | hn
  · exact hline z _ hp (by rwa [abs_of_nonneg hp] at hz)
  · obtain ⟨L, B, hL, -⟩ := SmoothFlow.exists_lipschitzWith_bound (hV.of_le (by simp)) hVs
    have := ODE_solution_unique (v := fun _ w => -V w) (K := L) (fun _ => hL.neg)
      (f := fun s => Θ (-s) z) (g := fun s : ℝ => z + (-s) • d) (a := 0) (b := -θ τ)
      (hΘ.1.continuous.comp (continuous_neg.prodMk continuous_const)).continuousOn
      (fun u _ => by
        simpa [comp_def] using ((hΘd (-u) z).scomp u (hasDerivAt_neg u)).hasDerivWithinAt)
      (by fun_prop)
      (fun u hu => by
        have hmem : z + (-u) • d ∈ closedBall (0 : ℂ) r := by
          rw [mem_closedBall_zero_iff]
          refine (norm_add_le _ _).trans (le_trans ?_ hz)
          rw [norm_smul, norm_neg, Real.norm_of_nonneg hu.1, abs_of_nonpos hn]
          nlinarith [norm_nonneg d, hu.2]
        simp only [hVdef, hχ1.self_of_nhdsSet _ hmem, one_smul]
        simpa using (((hasDerivAt_neg u).smul_const d).const_add z).hasDerivWithinAt)
      (by simp [hΘ.2.1]) (right_mem_Icc.2 (by linarith))
    simpa using this

/-- **Pushing the origin along an arc.**  A motion of the plane with compact support that fixes
the origin at all stages carries an arc from the origin to infinity, which is real far out, into
the real axis. -/
theorem exists_pointPush {a : ℝ → ℂ} {U : Set ℝ} (hU : IsOpen U) (hI : Ico (0 : ℝ) 1 ⊆ U)
    (ha : ContDiffOn ℝ ∞ a U) (ha0 : a 0 = 0) (hd : ∀ s ∈ Ico (0 : ℝ) 1, deriv a s ≠ 0)
    (hinj : InjOn a (Ico 0 1)) {s₁ : ℝ} (hs₁ : s₁ ∈ Ioo (0 : ℝ) 1)
    (hreal : ∀ s ∈ Ico s₁ 1, (a s).im = 0)
    (htop : Tendsto (fun s => ‖a s‖) (𝓝[<] 1) atTop) :
    ∃ Θ, Manifold.IsSupportedFamily univ Θ ∧ (∀ τ, Θ τ 0 = 0) ∧
      ∀ s ∈ Ico (0 : ℝ) 1, (Θ 1 (a s)).im = 0 := by
  obtain ⟨S₂, h12, h21⟩ := exists_between hs₁.2
  obtain ⟨S₃, h23, h31⟩ := exists_between h21
  obtain ⟨S₄, h34, h41⟩ := exists_between h31
  have h02 : 0 < S₂ := hs₁.1.trans h12
  -- the speed along the arc
  set μ : ℝ → ℝ := fun s =>
    Real.smoothTransition ((S₃ - s) / (S₃ - S₂)) * Real.smoothTransition (s + 1) with hμdef
  have hμ : ContDiff ℝ ∞ μ :=
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const))
  have hμ0 : ∀ s, 0 ≤ μ s := fun s =>
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hμ1 : ∀ s ∈ Icc 0 S₂, μ s = 1 := fun s hs => by
    have h1 : 1 ≤ (S₃ - s) / (S₃ - S₂) := by
      rw [one_le_div (sub_pos.2 h23)]
      linarith [hs.2]
    simp [hμdef, Real.smoothTransition.one_of_one_le h1,
      Real.smoothTransition.one_of_one_le (show 1 ≤ s + 1 by linarith [hs.1])]
  have hμout : ∀ s, s ≤ -1 ∨ S₃ ≤ s → μ s = 0 := fun s hs => by
    rcases hs with h | h
    · simp [hμdef, Real.smoothTransition.zero_of_nonpos (show s + 1 ≤ 0 by linarith)]
    · simp [hμdef, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (sub_pos.2 h23).le)]
  have hμs : HasCompactSupport μ :=
    HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := S₃)) fun s hs => hμout s (by
      simp only [mem_Icc, not_and_or, not_le] at hs
      exact hs.imp le_of_lt le_of_lt)
  obtain ⟨φ, hφs, hφ0, hφd, hφadd, hφfix⟩ := SmoothFlow.exists_contDiff_flow hμ hμs
  have hφinj : ∀ t, Injective (φ t) := fun t =>
    LeftInverse.injective (g := φ (-t)) fun s => by rw [← hφadd, neg_add_cancel, hφ0]
  have hφge : ∀ t s, 0 ≤ t → s ≤ φ t s := fun t s ht => by
    have hm : Monotone fun t => φ t s := monotone_of_deriv_nonneg
      (fun t => (hφd t s).differentiableAt) fun t => by rw [(hφd t s).deriv]; exact hμ0 _
    have := hm ht
    simpa [hφ0] using this
  have hφlt : ∀ t s, s < 1 → φ t s < 1 := fun t s hs => by
    by_contra hle
    rw [not_lt] at hle
    have hfix := hφfix (-t) (φ t s) (hμout _ (.inr (h31.le.trans hle)))
    rw [← hφadd, neg_add_cancel, hφ0] at hfix
    linarith
  have hφmono : ∀ t, StrictMono (φ t) := fun t => by
    refine (Continuous.strictMono_of_inj (hφs.continuous.comp
      (continuous_const.prodMk continuous_id)) (hφinj t)).resolve_right fun h => ?_
    have := h (show (-1 : ℝ) < S₃ by linarith)
    simp only [comp_apply, id] at this
    rw [hφfix _ _ (hμout _ (.inl le_rfl)), hφfix _ _ (hμout _ (.inr le_rfl))] at this
    linarith
  have hφT : φ S₂ 0 = S₂ := by
    obtain ⟨L, B, hL, -⟩ := SmoothFlow.exists_lipschitzWith_bound (hμ.of_le (by simp)) hμs
    exact ODE_solution_unique (v := fun _ => μ) (K := L) (fun _ => hL) (f := fun s => φ s 0)
      (g := fun s => s) (a := 0) (b := S₂)
      (hφs.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
      (fun u _ => (hφd u _).hasDerivWithinAt) continuousOn_id
      (fun u hu => by rw [hμ1 u (Ico_subset_Icc_self hu)]; exact hasDerivWithinAt_id u _)
      (hφ0 0) (right_mem_Icc.2 h02.le)
  -- the field
  have hIc : Icc (0 : ℝ) S₄ ⊆ Ico (0 : ℝ) 1 := fun s hs => ⟨hs.1, hs.2.trans_lt h41⟩
  obtain ⟨Y₀, hY₀, hY₀a⟩ := exists_field_along hU (hIc.trans hI) ha (fun s hs => hd s (hIc hs))
    (hinj.mono hIc) (f := fun s => μ s • deriv a s)
    (hμ.contDiffOn.smul (ha.deriv_of_isOpen hU (by simp)))
  have hclosed : IsClosed (a '' Ico S₄ 1) := by
    refine isClosed_of_closure_subset fun z hz => ?_
    obtain ⟨S, hS, hSR⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1
      (htop.eventually_ge_atTop (‖z‖ + 1))
    set S' := max S₄ ((S + 1) / 2)
    have hS' : S < S' := lt_of_lt_of_le (by linarith [show S < 1 from hS]) (le_max_right _ _)
    have hS'1 : S' < 1 := max_lt h41 (by linarith [show S < 1 from hS])
    have hc : IsClosed (a '' Icc S₄ S') :=
      (isCompact_Icc.image_of_continuousOn (ha.continuousOn.mono fun s hs =>
        hI ⟨by linarith [hs.1], hs.2.trans_lt hS'1⟩)).isClosed
    have hsub : a '' Ico S₄ 1 ⊆ a '' Icc S₄ S' ∪ {w | ‖z‖ + 1 ≤ ‖w‖} := by
      rintro _ ⟨s, hs, rfl⟩
      rcases le_or_gt s S' with h | h
      · exact .inl ⟨s, ⟨hs.1, h⟩, rfl⟩
      · exact .inr (hSR ⟨hS'.trans h, hs.2⟩)
    rcases closure_minimal hsub (hc.union (isClosed_le continuous_const continuous_norm)) hz
      with h | h
    · exact (image_mono fun s hs => (⟨hs.1, hs.2.trans_lt hS'1⟩ : s ∈ Ico S₄ 1)) h
    · exact absurd h (by simp)
  obtain ⟨χ, hχ, hχ1, hχs, hχO⟩ := Port.exists_contDiff_bump
    (isCompact_Icc (a := (0 : ℝ)) (b := S₃) |>.image_of_continuousOn
      (ha.continuousOn.mono fun s hs => hI ⟨hs.1, hs.2.trans_lt h31⟩))
    hclosed.isOpen_compl fun _ ⟨s, hs, hz⟩ ⟨t, ht, hz'⟩ => by
      have := hinj ⟨hs.1, hs.2.trans_lt h31⟩ ⟨by linarith [ht.1], ht.2⟩ (hz.trans hz'.symm)
      linarith [hs.2, ht.1]
  set Y : ℂ → ℂ := fun z => χ z • Y₀ z with hYdef
  have hY : ContDiff ℝ ∞ Y := hχ.smul hY₀
  have hYa : ∀ s ∈ Ico (0 : ℝ) 1, Y (a s) = μ s • deriv a s := fun s hs => by
    rcases le_or_gt s S₃ with h | h
    · simp only [hYdef, hχ1.self_of_nhdsSet _ ⟨s, ⟨hs.1, h⟩, rfl⟩, one_smul,
        hY₀a s ⟨hs.1, by linarith⟩]
    · rw [hμout s (.inr h.le), zero_smul]
      rcases le_or_gt s S₄ with h' | h'
      · simp [hYdef, hY₀a s ⟨hs.1, h'⟩, hμout s (.inr h.le)]
      · have : χ (a s) = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
          hχO hm ⟨s, ⟨h'.le, hs.2⟩, rfl⟩
        simp [hYdef, this]
  have hYs : HasCompactSupport Y := hχs.smul_right
  obtain ⟨Θ, hΘ, hΘd, -⟩ := exists_flowFamily hY hYs
  have horbit : ∀ s ∈ Ico (0 : ℝ) 1, Θ S₂ (a s) = a (φ S₂ s) := fun s hs => by
    have hmem : ∀ t ∈ Icc 0 S₂, φ t s ∈ Ico (0 : ℝ) 1 := fun t ht =>
      ⟨hs.1.trans (hφge t s ht.1), hφlt t s hs.2⟩
    have := eqOn_of_ode hY hYs hΘ hΘd (c := fun t => a (φ t s)) h02.le fun t ht => by
      rw [hYa _ (hmem t ht)]
      exact (((ha.contDiffAt (hU.mem_nhds (hI (hmem t ht)))).differentiableAt (by
        simp)).hasDerivAt.scomp t (hφd t s)).hasDerivWithinAt
    simpa [hφ0] using this
  -- the origin is brought back
  obtain ⟨C, hC, -, hfix⟩ := hΘ.2.2.2
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn continuousOn_id
  set c : ℝ → ℂ := fun τ => Θ (S₂ * τ) 0 with hc
  have hcs : ContDiff ℝ ∞ c :=
    hΘ.1.comp ((contDiff_const.mul contDiff_id).prodMk contDiff_const)
  have hcB : ∀ τ, ‖c τ‖ ≤ |B| := fun τ => by
    by_cases h : Θ (S₂ * τ) 0 ∈ C
    · exact (hB _ h).trans (le_abs_self B)
    · have h0 : Θ (S₂ * τ) 0 = 0 :=
        (hΘ.bijective (S₂ * τ)).1 (hfix (S₂ * τ) _ h)
      simp [hc, h0]
  have hΘc : Manifold.IsSupportedFamily univ fun τ z => Θ (S₂ * τ) z :=
    hΘ.reparam (contDiff_const.mul contDiff_id) (mul_zero _)
  have hc0 : c 0 = 0 := by simp [hc, hΘ.2.1]
  obtain ⟨P, hP, hPe, hPfix, -⟩ := exists_translation I (3 * |B|) (θ := fun τ => -(c τ).im)
    (imCLM.contDiff.comp hcs).neg (by simp [hc0])
  obtain ⟨Q, hQ, hQe, -, hQim⟩ := exists_translation 1 (3 * |B|) (θ := fun τ => -(c τ).re)
    (reCLM.contDiff.comp hcs).neg (by simp [hc0])
  refine ⟨_, (hQ.comp hP).comp hΘc, fun τ => ?_, fun s hs => ?_⟩
  · have h1 : |(c τ).re| ≤ |B| := (abs_re_le_norm _).trans (hcB τ)
    have h2 : |(c τ).im| ≤ |B| := (abs_im_le_norm _).trans (hcB τ)
    show Q τ (P τ (c τ)) = 0
    have e : c τ + -(c τ).im • I = ((c τ).re : ℂ) := by apply Complex.ext <;> simp
    rw [hPe τ _ (by rw [abs_neg, norm_I, mul_one]; linarith [hcB τ, abs_nonneg B]), e,
      hQe τ _ (by
        rw [abs_neg, norm_one, mul_one, norm_real, Real.norm_eq_abs]
        linarith [h1, abs_nonneg B])]
    simp
  · have h1 : φ S₂ s ∈ Ico s₁ 1 :=
      ⟨h12.le.trans (hφT.symm.le.trans ((hφmono S₂).monotone hs.1)), hφlt _ _ hs.2⟩
    have hc1 : (c 1).im = 0 := by
      have := horbit 0 ⟨le_rfl, one_pos⟩
      rw [ha0, hφT] at this
      simp [hc, this, hreal S₂ ⟨h12.le, h21⟩]
    show (Q 1 (P 1 (Θ (S₂ * 1) (a s)))).im = 0
    rw [mul_one, horbit s hs]
    obtain ⟨x, hx⟩ : ∃ x : ℝ, a (φ S₂ s) = x :=
      ⟨(a (φ S₂ s)).re, Complex.ext rfl (by simp [hreal _ h1])⟩
    rw [hx]
    rw [hPfix 1 (by simp [hc1]) _]
    simpa using hQim imCLM (by simp) 1 x

end Sutured
