/-
Two parametrisations of one band: the transition between them and its behaviour at the edges.
-/
import Canon.Lemmas.Skein.BandGerm
import Canon.Lemmas.Skein.ComponentCount
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Two parametrisations of one band

An embedded annulus in a manifold can be swept out by many maps `ℝ × ℝ → M`.  This file compares
two of them, `b i` and `b' i'`, with the same image of the strip `ℝ × [-1, 1]`.

## Main definitions

* `Skein.bandHeight b i x`: the height `t ∈ [-1, 1]` of a point `x = b i (s, t)` of the `i`-th
  band of a family.

## Main results

* `Skein.exists_fibre_inverse`: a function on the strip which increases along the fibres near
  the lower edge has level curves which are graphs over the first variable (a statement of real
  analysis).
* `Skein.IsBandFamily.exists_transition`: near each point of the strip the second parametrisation
  is obtained from the first by a smooth change of parameters with invertible derivative.
* `Skein.IsBandFamily.bandHeight_edges`: the edges of the first band are the edges of the second,
  in the same or in the opposite order.
* `Skein.IsBandFamily.exists_fibre_reparam`: if the lower edges agree, the circles of constant
  height of the second band, for heights near `-1`, are graphs `t = ψ (s, t₀)` in the first band,
  for a smooth function `ψ` increasing in the second variable.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein

/-! ### Linear algebra in the plane -/

/-- An injective continuous linear map of the plane into a normed space has a continuous linear
left inverse. -/
theorem exists_continuousLinearMap_leftInverse {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (D : ℝ × ℝ →L[ℝ] F) (hD : Function.Injective D) :
    ∃ L : F →L[ℝ] ℝ × ℝ, ∀ v, L (D v) = v := by
  set S : Submodule ℝ F := LinearMap.range (D : ℝ × ℝ →ₗ[ℝ] F) with hS
  obtain ⟨P, hP⟩ := Submodule.ClosedComplemented.of_finiteDimensional S
  set e : (ℝ × ℝ) ≃ₗ[ℝ] S := LinearEquiv.ofInjective (D : ℝ × ℝ →ₗ[ℝ] F) hD with he
  set g : S →L[ℝ] ℝ × ℝ := LinearMap.toContinuousLinearMap e.symm.toLinearMap with hg
  refine ⟨g.comp P, fun v => ?_⟩
  have h1 : P (D v) = e v := by
    have := hP (e v)
    rw [← this]
    rfl
  simp [hg, h1]

/-- An injective continuous linear map of the plane to itself is a continuous linear
equivalence. -/
theorem exists_continuousLinearEquiv_of_injective (D : ℝ × ℝ →L[ℝ] ℝ × ℝ)
    (hD : Function.Injective D) :
    ∃ A : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ, (A : ℝ × ℝ →L[ℝ] ℝ × ℝ) = D := by
  refine ⟨(LinearEquiv.ofInjectiveEndo (D : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) hD).toContinuousLinearEquiv, ?_⟩
  ext <;> rfl

/-- The derivative of the map `(s, t) ↦ (s, ψ (s, t))` is injective where the derivative of `ψ`
in the second variable does not vanish. -/
theorem injective_fderiv_prodMk_fst {ψ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hψ : DifferentiableAt ℝ ψ p)
    (h : fderiv ℝ ψ p (0, 1) ≠ 0) :
    Function.Injective (fderiv ℝ (fun q : ℝ × ℝ => (q.1, ψ q)) p) := by
  have hd : HasFDerivAt (fun q : ℝ × ℝ => (q.1, ψ q))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ ψ p)) p :=
    hasFDerivAt_fst.prodMk hψ.hasFDerivAt
  rw [hd.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', Prod.mk_eq_zero] at hv
  obtain ⟨hv1, hv2⟩ := hv
  have hv' : v = v.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp [hv1]
  rw [hv', map_smul, smul_eq_mul, mul_eq_zero] at hv2
  rcases hv2 with h0 | h0
  · rw [hv', h0, zero_smul]
  · exact absurd h0 h

/-- The derivative of `τ ↦ ψ (s, τ)` is the derivative of `ψ` in the direction `(0, 1)`. -/
theorem hasDerivAt_comp_prodMk_left {ψ : ℝ × ℝ → ℝ} {s x : ℝ}
    (h : DifferentiableAt ℝ ψ (s, x)) :
    HasDerivAt (fun τ => ψ (s, τ)) (fderiv ℝ ψ (s, x) (0, 1)) x :=
  h.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const x s).prodMk (hasDerivAt_id x))

/-- **Inverting a height function along the fibres.**  Let `τ` be a function on the strip
`ℝ × [-1, 1]`, of period `1` in the first variable, continuous, equal to `-1` on the lower edge
and larger elsewhere, smooth in the open strip and with positive derivative in the second
variable near the lower edge.  Then there are a smooth function `ψ` of period `1` in the first
variable, increasing in the second variable, with values in `[-1, 1]`, and a continuous strictly
increasing function `lam` such that `τ (s, y) = lam t` exactly when `y = ψ (s, t)`: the curves
`y = ψ (s, t)`, `t` fixed, are level curves of `τ`. -/
theorem exists_fibre_inverse {τ : ℝ × ℝ → ℝ} (hper : ∀ s t, τ (s + 1, t) = τ (s, t))
    (hcont : ContinuousOn τ (univ ×ˢ Icc (-1) 1)) (hbot : ∀ s, τ (s, -1) = -1)
    (hgt : ∀ s t, -1 < t → t ≤ 1 → -1 < τ (s, t))
    (hsmooth : ∀ s t, -1 < t → t < 1 → ContDiffAt ℝ ∞ τ (s, t))
    (hder : ∀ s₀, ∀ᶠ p in 𝓝 ((s₀, -1) : ℝ × ℝ), -1 < p.2 → 0 < fderiv ℝ τ p (0, 1)) :
    ∃ (ψ : ℝ × ℝ → ℝ) (lam : ℝ → ℝ), ContDiff ℝ ∞ ψ ∧ (∀ s t, ψ (s + 1, t) = ψ (s, t)) ∧
      (∀ s t, |ψ (s, t)| ≤ 1) ∧ (∀ s t, 0 < fderiv ℝ ψ (s, t) (0, 1)) ∧
      Continuous lam ∧ StrictMono lam ∧ (∀ s t, τ (s, ψ (s, t)) = lam t) ∧
      ∀ s y t, |y| ≤ 1 → τ (s, y) = lam t → y = ψ (s, t) := by
  -- periodicity for integer shifts
  have hperZ : ∀ (m : ℤ) (s t : ℝ), τ (s + m, t) = τ (s, t) := by
    intro m s t
    have hp : Function.Periodic (fun s => τ (s, t)) 1 := fun s => hper s t
    have := (hp.int_mul m) s
    simpa using this
  have hfract : ∀ s t : ℝ, τ (Int.fract s, t) = τ (s, t) := by
    intro s t
    have := hperZ ⌊s⌋ (Int.fract s) t
    rw [Int.fract_add_floor] at this
    exact this.symm
  have hfderiv : ∀ s t : ℝ, fderiv ℝ τ (Int.fract s, t) = fderiv ℝ τ (s, t) := by
    intro s t
    have h1 : (fun p : ℝ × ℝ => τ (p + (-(⌊s⌋ : ℝ), 0))) = τ := by
      funext p
      have h := hperZ (-⌊s⌋) p.1 p.2
      have hp : p + (-(⌊s⌋ : ℝ), (0 : ℝ)) = (p.1 + ((-⌊s⌋ : ℤ) : ℝ), p.2) := by
        ext <;> simp
      rw [hp]
      exact h
    have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := τ) (x := (s, t)) (-(⌊s⌋ : ℝ), (0 : ℝ))
    rw [h1] at h2
    rw [h2]
    congr 2
    simp
  -- the derivative is positive on a strip of uniform width along the lower edge
  obtain ⟨δ, hδ0, hδ1, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ s t, -1 < t → t < -1 + δ → 0 < fderiv ℝ τ (s, t) (0, 1) := by
    set U : Set (ℝ × ℝ) := {p | ∀ᶠ q in 𝓝 p, -1 < q.2 → 0 < fderiv ℝ τ q (0, 1)} with hU
    have hUo : IsOpen U := isOpen_setOfPred_eventually_nhds
    have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ ({-1} : Set ℝ)) := isCompact_Icc.prod isCompact_singleton
    have hKU : Icc (0 : ℝ) 1 ×ˢ ({-1} : Set ℝ) ⊆ U := by
      rintro ⟨s, t⟩ ⟨-, ht⟩
      rw [mem_singleton_iff] at ht
      change t = -1 at ht
      subst ht
      exact hder s
    obtain ⟨δ, hδ, hsub⟩ := hK.exists_thickening_subset_open hUo hKU
    refine ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, fun s t ht1 ht2 => ?_⟩
    have hmem : (Int.fract s, t) ∈ Metric.thickening δ (Icc (0 : ℝ) 1 ×ˢ ({-1} : Set ℝ)) := by
      rw [Metric.mem_thickening_iff]
      refine ⟨(Int.fract s, -1), ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, rfl⟩, ?_⟩
      rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _), abs_of_pos (by linarith)]
      linarith [min_le_left δ 1]
    have := (hsub hmem).self_of_nhds ht1
    rwa [hfderiv] at this
  have hcontfib : ∀ s, ContinuousOn (fun y => τ (s, y)) (Icc (-1) 1) := fun s =>
    hcont.comp (by fun_prop : Continuous fun y : ℝ => (s, y)).continuousOn
      fun y hy => ⟨mem_univ _, hy⟩
  -- along the fibres the function is strictly increasing near the lower edge
  have hmono : ∀ s, StrictMonoOn (fun y => τ (s, y)) (Icc (-1) (-1 + δ)) := by
    intro s
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ fun y hy => ?_
    · exact (hcontfib s).mono (Icc_subset_Icc le_rfl (by linarith))
    · rw [interior_Icc] at hy
      have hd : DifferentiableAt ℝ τ (s, y) :=
        (hsmooth s y hy.1 (by linarith [hy.2])).differentiableAt (by simp)
      rw [(hasDerivAt_comp_prodMk_left hd).deriv]
      exact hδ s y hy.1 hy.2
  -- away from the lower edge the function is bounded below
  obtain ⟨cm, hcm, hcmle⟩ : ∃ cm : ℝ, -1 < cm ∧ ∀ s t, -1 + δ ≤ t → t ≤ 1 → cm ≤ τ (s, t) := by
    have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-1 + δ) 1) := isCompact_Icc.prod isCompact_Icc
    have hne : (Icc (0 : ℝ) 1 ×ˢ Icc (-1 + δ) 1).Nonempty :=
      ⟨(0, 1), ⟨⟨le_rfl, zero_le_one⟩, ⟨by linarith, le_rfl⟩⟩⟩
    obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hne
      (hcont.mono (prod_mono (subset_univ _) (Icc_subset_Icc (by linarith) le_rfl)))
    refine ⟨τ p, hgt p.1 p.2 (by linarith [hp.2.1]) hp.2.2, fun s t h1 h2 => ?_⟩
    have h3 : τ p ≤ τ (Int.fract s, t) :=
      hmin (a := (Int.fract s, t)) ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, h1, h2⟩
    rwa [hfract] at h3
  -- the levels between `-1` and `cm` are reached exactly once on each fibre
  have hex : ∀ s c, -1 < c → c < cm → ∃ y ∈ Ioo (-1) (-1 + δ), τ (s, y) = c := by
    intro s c hc1 hc2
    have hIVT := intermediate_value_Icc (by linarith : (-1 : ℝ) ≤ -1 + δ)
      ((hcontfib s).mono (Icc_subset_Icc le_rfl (by linarith)))
    have hcm' := hcmle s (-1 + δ) le_rfl (by linarith)
    obtain ⟨y, hy, hyc⟩ := hIVT ⟨by simp only [hbot]; exact hc1.le, by linarith⟩
    simp only at hyc
    refine ⟨y, ⟨?_, ?_⟩, hyc⟩
    · rcases hy.1.eq_or_lt with h | h
      · rw [← h, hbot] at hyc
        linarith
      · exact h
    · rcases hy.2.eq_or_lt with h | h
      · rw [h] at hyc
        linarith
      · exact h
  have huniq : ∀ s y y', y ∈ Ioo (-1) (-1 + δ) → |y'| ≤ 1 → τ (s, y') = τ (s, y) →
      τ (s, y) < cm → y' = y := by
    intro s y y' hy hy' heq hlt
    have hy'' : y' < -1 + δ := by
      by_contra hcon
      push Not at hcon
      have := hcmle s y' hcon (abs_le.1 hy').2
      linarith
    exact (hmono s).injOn ⟨(abs_le.1 hy').1, hy''.le⟩ ⟨hy.1.le, hy.2.le⟩ heq
  set G : ℝ × ℝ → ℝ := fun q =>
    Classical.epsilon fun y => y ∈ Ioo (-1) (-1 + δ) ∧ τ (q.1, y) = q.2 with hG
  have hGspec : ∀ s c, -1 < c → c < cm → G (s, c) ∈ Ioo (-1) (-1 + δ) ∧ τ (s, G (s, c)) = c :=
    fun s c h1 h2 => Classical.epsilon_spec
      (p := fun y => y ∈ Ioo (-1) (-1 + δ) ∧ τ (s, y) = c) (hex s c h1 h2)
  have hGeq : ∀ s y, y ∈ Ioo (-1) (-1 + δ) → G (s, τ (s, y)) = y := by
    intro s y hy
    obtain ⟨h1, h2⟩ := Classical.epsilon_spec
      (p := fun y' => y' ∈ Ioo (-1) (-1 + δ) ∧ τ (s, y') = τ (s, y)) ⟨y, hy, rfl⟩
    exact (hmono s).injOn ⟨h1.1.le, h1.2.le⟩ ⟨hy.1.le, hy.2.le⟩ h2
  -- the inverse is smooth
  have hGsmooth : ∀ s c, -1 < c → c < cm → ContDiffAt ℝ ∞ G (s, c) := by
    intro s c h1 h2
    obtain ⟨hy, hτ⟩ := hGspec s c h1 h2
    set y := G (s, c) with hy_def
    have hτs : ContDiffAt ℝ ∞ τ (s, y) := hsmooth s y hy.1 (by linarith [hy.2])
    have hd : DifferentiableAt ℝ τ (s, y) := hτs.differentiableAt (by simp)
    have hpos : 0 < fderiv ℝ τ (s, y) (0, 1) := hδ s y hy.1 hy.2
    set Θ : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, τ q) with hΘ
    have hΘs : ContDiffAt ℝ ∞ Θ (s, y) := contDiffAt_fst.prodMk hτs
    obtain ⟨A, hA⟩ : ∃ A : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ,
        (A : ℝ × ℝ →L[ℝ] ℝ × ℝ) = fderiv ℝ Θ (s, y) :=
      exists_continuousLinearEquiv_of_injective _ (injective_fderiv_prodMk_fst hd hpos.ne')
    have hΘd : HasFDerivAt Θ (A : ℝ × ℝ →L[ℝ] ℝ × ℝ) (s, y) := by
      rw [hA]
      exact (hΘs.differentiableAt (by simp)).hasFDerivAt
    have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    set g := hΘs.localInverse hΘd hn with hg
    have hΘsy : Θ (s, y) = (s, c) := by
      simp only [hΘ, hτ]
    have hgs : ContDiffAt ℝ ∞ g (s, c) := by
      have := hΘs.to_localInverse hΘd hn
      rwa [hΘsy] at this
    have hgsy : g (s, c) = (s, y) := by
      rw [← hΘsy]
      exact hΘs.localInverse_apply_image hΘd hn
    have hright : ∀ᶠ q in 𝓝 (s, c), Θ (g q) = q := by
      have := (hΘs.hasStrictFDerivAt' hΘd hn).eventually_right_inverse
      rwa [hΘsy] at this
    have hmem : ∀ᶠ q in 𝓝 (s, c), (g q).2 ∈ Ioo (-1) (-1 + δ) := by
      have hc : ContinuousAt (fun q => (g q).2) (s, c) :=
        continuous_snd.continuousAt.comp hgs.continuousAt
      refine hc.eventually_mem (isOpen_Ioo.mem_nhds ?_)
      simp only [hgsy]
      exact hy
    have heq : G =ᶠ[𝓝 (s, c)] fun q => (g q).2 := by
      filter_upwards [hright, hmem] with q hq1 hq2
      have h1 : (g q).1 = q.1 := by
        have := congrArg Prod.fst hq1
        simpa only [hΘ] using this
      have h2 : τ (g q) = q.2 := by
        have := congrArg Prod.snd hq1
        simpa only [hΘ] using this
      have h3 := hGeq (g q).1 (g q).2 hq2
      rw [show ((g q).1, (g q).2) = g q from rfl, h2, h1] at h3
      exact h3
    exact (contDiffAt_snd.comp (s, c) hgs).congr_of_eventuallyEq heq
  -- a smooth increasing function with values between `-1` and `cm`
  set r : ℝ := (cm + 1) / Real.pi with hr_def
  have hr : 0 < r := div_pos (by linarith) Real.pi_pos
  have hrpi : r * (Real.pi / 2) = (cm + 1) / 2 := by
    rw [hr_def]
    field_simp
  set lam : ℝ → ℝ := fun t => (cm - 1) / 2 + r * Real.arctan t with hlam
  have hlam1 : ∀ t, -1 < lam t := by
    intro t
    have := mul_lt_mul_of_pos_left (Real.neg_pi_div_two_lt_arctan t) hr
    simp only [hlam]
    linarith
  have hlam2 : ∀ t, lam t < cm := by
    intro t
    have := mul_lt_mul_of_pos_left (Real.arctan_lt_pi_div_two t) hr
    simp only [hlam]
    linarith
  have hlamd : ∀ t, HasDerivAt lam (r * (1 / (1 + t ^ 2))) t := fun t =>
    ((Real.hasDerivAt_arctan t).const_mul r).const_add _
  have hlamsmooth : ContDiff ℝ ∞ lam := contDiff_const.add (contDiff_const.mul Real.contDiff_arctan)
  have hlammono : StrictMono lam := fun a b hab => by
    have := mul_lt_mul_of_pos_left (Real.arctan_strictMono hab) hr
    show (cm - 1) / 2 + r * Real.arctan a < (cm - 1) / 2 + r * Real.arctan b
    linarith
  set ψ : ℝ × ℝ → ℝ := fun p => G (p.1, lam p.2) with hψ
  have hψspec : ∀ s t, ψ (s, t) ∈ Ioo (-1) (-1 + δ) ∧ τ (s, ψ (s, t)) = lam t := fun s t =>
    hGspec s (lam t) (hlam1 t) (hlam2 t)
  have hψsmooth : ContDiff ℝ ∞ ψ := by
    rw [contDiff_iff_contDiffAt]
    intro p
    have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (p.1, lam p.2)) p :=
      (contDiff_fst.prodMk (hlamsmooth.comp contDiff_snd)).contDiffAt
    exact (hGsmooth p.1 (lam p.2) (hlam1 _) (hlam2 _)).comp p h1
  refine ⟨ψ, lam, hψsmooth, fun s t => ?_, fun s t => ?_, fun s t => ?_, hlamsmooth.continuous,
    hlammono, fun s t => (hψspec s t).2, fun s y t hy hyt => ?_⟩
  · obtain ⟨hy, hτ⟩ := hψspec s t
    have h1 : τ (s + 1, ψ (s, t)) = lam t := by rw [hper, hτ]
    have h2 := hGeq (s + 1) (ψ (s, t)) hy
    rw [h1] at h2
    exact h2
  · obtain ⟨hy, -⟩ := hψspec s t
    rw [abs_le]
    exact ⟨hy.1.le, by linarith [hy.2]⟩
  · obtain ⟨hy, hτ⟩ := hψspec s t
    have hdψ : DifferentiableAt ℝ ψ (s, t) := hψsmooth.differentiable (by simp) _
    have h1 : HasDerivAt (fun x => ψ (s, x)) (fderiv ℝ ψ (s, t) (0, 1)) t :=
      hasDerivAt_comp_prodMk_left hdψ
    have hdτ : DifferentiableAt ℝ τ (s, ψ (s, t)) :=
      (hsmooth s _ hy.1 (by linarith [hy.2])).differentiableAt (by simp)
    have h2 : HasDerivAt (fun x => τ (s, ψ (s, x)))
        (fderiv ℝ τ (s, ψ (s, t)) (0, fderiv ℝ ψ (s, t) (0, 1))) t :=
      hdτ.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk h1)
    have h3 : (fun x => τ (s, ψ (s, x))) = lam := funext fun x => (hψspec s x).2
    rw [h3] at h2
    have h4 := h2.unique (hlamd t)
    have h5 : fderiv ℝ τ (s, ψ (s, t)) (0, fderiv ℝ ψ (s, t) (0, 1)) =
        fderiv ℝ ψ (s, t) (0, 1) * fderiv ℝ τ (s, ψ (s, t)) (0, 1) := by
      have : ((0 : ℝ), fderiv ℝ ψ (s, t) (0, 1)) = fderiv ℝ ψ (s, t) (0, 1) • ((0 : ℝ), (1 : ℝ)) := by
        simp
      rw [this, map_smul, smul_eq_mul]
    rw [h5] at h4
    have hpos : 0 < fderiv ℝ τ (s, ψ (s, t)) (0, 1) := hδ s _ hy.1 hy.2
    have hlampos : 0 < r * (1 / (1 + t ^ 2)) := by positivity
    by_contra hneg
    push Not at hneg
    have := mul_nonpos_of_nonpos_of_nonneg hneg hpos.le
    linarith
  · obtain ⟨hy0, hτ0⟩ := hψspec s t
    refine huniq s _ y hy0 hy ?_ ?_
    · rw [hyt, hτ0]
    · rw [hτ0]
      exact hlam2 t

/-! ### The local transition between two maps into a manifold -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **Local transition.**  Let `f` and `f'` be smooth maps of the plane into a manifold with
`f p₀ = f' p₀'`, the differential of `f'` being injective at `p₀'`.  Then there is a map `θ` of
the plane, smooth at `p₀`, with `θ p₀ = p₀'`, such that `θ p = q` whenever `q` is near `p₀'` and
`f' q = f p`. -/
theorem exists_contDiffAt_transition {f f' : ℝ × ℝ → M} (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f)
    (hf' : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f') {p₀ p₀' : ℝ × ℝ} (h0 : f p₀ = f' p₀')
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I f' p₀')) :
    ∃ θ : ℝ × ℝ → ℝ × ℝ, ContDiffAt ℝ ∞ θ p₀ ∧ θ p₀ = p₀' ∧
      ∃ N' ∈ 𝓝 p₀', ∀ p, ∀ q ∈ N', f' q = f p → θ p = q := by
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, f' p₀' = x₀ := ⟨_, rfl⟩
  set φ := extChartAt I x₀ with hφ
  have hsrc' : f' p₀' ∈ φ.source := by
    rw [hx₀]
    exact mem_extChartAt_source (I := I) x₀
  have hsrc : f p₀ ∈ φ.source := h0 ▸ hsrc'
  have hc' : ContDiffAt ℝ ∞ (φ ∘ f') p₀' := (contDiffOn_extChartAt_comp hf' x₀).contDiffAt
    ((isOpen_preimage_extChartAt_source hf'.continuous x₀).mem_nhds hsrc')
  have hc : ContDiffAt ℝ ∞ (φ ∘ f) p₀ := (contDiffOn_extChartAt_comp hf x₀).contDiffAt
    ((isOpen_preimage_extChartAt_source hf.continuous x₀).mem_nhds hsrc)
  have hDinj : Function.Injective (fderiv ℝ (φ ∘ f') p₀') :=
    (injective_mfderiv_iff_fderiv_extChartAt_comp hf' x₀ hsrc').1 hinj
  obtain ⟨L, hL⟩ := exists_continuousLinearMap_leftInverse _ hDinj
  set g' : ℝ × ℝ → ℝ × ℝ := fun q => L (φ (f' q)) with hg'
  have hg's : ContDiffAt ℝ ∞ g' p₀' := L.contDiff.contDiffAt.comp p₀' hc'
  have hg'd : HasFDerivAt g'
      ((ContinuousLinearEquiv.refl ℝ (ℝ × ℝ) : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ) p₀' := by
    have h1 : HasFDerivAt (φ ∘ f') (fderiv ℝ (φ ∘ f') p₀') p₀' :=
      (hc'.differentiableAt (by simp)).hasFDerivAt
    have h2 := L.hasFDerivAt.comp p₀' h1
    have h3 : L.comp (fderiv ℝ (φ ∘ f') p₀') =
        ((ContinuousLinearEquiv.refl ℝ (ℝ × ℝ) : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ) := by
      ext <;> simp [hL]
    rw [← h3]
    exact h2
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set h := hg's.localInverse hg'd hn with hh
  have hleft : ∀ᶠ q in 𝓝 p₀', h (g' q) = q :=
    (hg's.hasStrictFDerivAt' hg'd hn).eventually_left_inverse
  have hhs : ContDiffAt ℝ ∞ h (g' p₀') := hg's.to_localInverse hg'd hn
  have hval : L (φ (f p₀)) = g' p₀' := by simp only [hg', h0]
  refine ⟨fun p => h (L (φ (f p))), ?_, ?_, {q | h (g' q) = q}, hleft, fun p q hq hqp => ?_⟩
  · have h1 : ContDiffAt ℝ ∞ (fun p => L (φ (f p))) p₀ := L.contDiff.contDiffAt.comp p₀ hc
    rw [← hval] at hhs
    exact hhs.comp p₀ h1
  · show h (L (φ (f p₀))) = p₀'
    rw [hval]
    exact hg's.localInverse_apply_image hg'd hn
  · show h (L (φ (f p))) = q
    rw [← hqp]
    exact hq

/-! ### The height of a point of a band -/

variable {n n' : ℕ} {b : Fin n → ℝ × ℝ → M} {b' : Fin n' → ℝ × ℝ → M}

/-- The height of a point `x` of the `i`-th band of a family: the parameter `t ∈ [-1, 1]` with
`x = b i (s, t)` for some `s`, and `0` if `x` is not in the band. -/
def bandHeight (b : Fin n → ℝ × ℝ → M) (i : Fin n) (x : M) : ℝ :=
  Classical.epsilon fun t : ℝ => (∃ s, |t| ≤ 1 ∧ b i (s, t) = x) ∨ (x ∉ band b i ∧ t = 0)

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- A point of a band is the point of the band at its height, for some `s`. -/
theorem exists_apply_bandHeight {i : Fin n} {x : M} (hx : x ∈ band b i) :
    |bandHeight b i x| ≤ 1 ∧ ∃ s, b i (s, bandHeight b i x) = x := by
  obtain ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩ := hx
  have h := Classical.epsilon_spec
    (p := fun t' : ℝ => (∃ s', |t'| ≤ 1 ∧ b i (s', t') = b i (s, t)) ∨
      (b i (s, t) ∉ band b i ∧ t' = 0)) ⟨t, Or.inl ⟨s, abs_le.2 ht, rfl⟩⟩
  rcases h with ⟨s', h1, h2⟩ | ⟨h1, -⟩
  · exact ⟨h1, s', h2⟩
  · exact absurd ⟨(s, t), ⟨mem_univ _, ht⟩, rfl⟩ h1

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- Heights lie in `[-1, 1]`. -/
theorem abs_bandHeight_le (b : Fin n → ℝ × ℝ → M) (i : Fin n) (x : M) :
    |bandHeight b i x| ≤ 1 := by
  by_cases hx : x ∈ band b i
  · exact (exists_apply_bandHeight hx).1
  · have h := Classical.epsilon_spec
      (p := fun t' : ℝ => (∃ s', |t'| ≤ 1 ∧ b i (s', t') = x) ∨ (x ∉ band b i ∧ t' = 0))
      ⟨0, Or.inr ⟨hx, rfl⟩⟩
    rcases h with ⟨s', h1, -⟩ | ⟨-, h1⟩
    · exact h1
    · have h2 : bandHeight b i x = 0 := h1
      rw [h2]
      simp

omit [IsManifold I ∞ M] in
/-- The height of the point of parameters `(s, t)` of a band is `t`. -/
theorem IsBandFamily.bandHeight_apply (hb : IsBandFamily I b) (i : Fin n) {p : ℝ × ℝ}
    (hp : |p.2| ≤ 1) : bandHeight b i (b i p) = p.2 := by
  obtain ⟨h1, s, h2⟩ := exists_apply_bandHeight (b := b) (i := i) (x := b i p)
    ⟨p, ⟨mem_univ _, abs_le.1 hp⟩, rfl⟩
  exact (hb.2.2.2.1 i i s _ p.1 p.2 h1 hp h2).2.1

omit [IsManifold I ∞ M] in
/-- Every point of a band near `b i p₀` has parameters near `p₀`. -/
theorem IsBandFamily.exists_nhds_forall_exists [T2Space M] (hb : IsBandFamily I b) (i : Fin n)
    {p₀ : ℝ × ℝ} (hp₀ : |p₀.2| ≤ 1) {N : Set (ℝ × ℝ)} (hN : N ∈ 𝓝 p₀) :
    ∃ V ∈ 𝓝 (b i p₀), ∀ x ∈ V, x ∈ band b i → ∃ q ∈ N, |q.2| ≤ 1 ∧ b i q = x := by
  set K : Set (ℝ × ℝ) := (Icc (p₀.1 - 1 / 2) (p₀.1 + 1 / 2) ×ˢ Icc (-1) 1) \ interior N with hK
  have hKc : IsCompact K := (isCompact_Icc.prod isCompact_Icc).diff isOpen_interior
  have hcl : IsClosed (b i '' K) := (hKc.image (hb.continuous i)).isClosed
  have hnot : b i p₀ ∉ b i '' K := by
    rintro ⟨q, ⟨⟨hq1, hq2⟩, hqN⟩, hq⟩
    obtain ⟨-, ht, m, hm⟩ := hb.2.2.2.1 i i q.1 q.2 p₀.1 p₀.2 (abs_le.2 hq2) hp₀ hq
    have hm0 : m = 0 := by
      have h1 : |(m : ℝ)| ≤ 1 / 2 := by
        rw [abs_le]
        constructor <;> linarith [hq1.1, hq1.2]
      by_contra hne
      have h2 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      linarith
    have hqp : q = p₀ := by
      ext
      · simp [hm, hm0]
      · exact ht
    exact hqN (hqp ▸ mem_interior_iff_mem_nhds.2 hN)
  refine ⟨(b i '' K)ᶜ, hcl.isOpen_compl.mem_nhds hnot, fun x hx hxb => ?_⟩
  obtain ⟨q, ⟨-, hq2⟩, rfl⟩ := hxb
  set m : ℤ := round (q.1 - p₀.1) with hm
  have hq' : b i (q.1 - m, q.2) = b i q := by
    have := hb.apply_add_int i (q.1 - m) q.2 m
    rw [← this]
    simp
  have hr := abs_sub_round (q.1 - p₀.1)
  rw [abs_le] at hr
  refine ⟨(q.1 - m, q.2), ?_, abs_le.2 hq2, hq'⟩
  by_contra hnN
  exact hx ⟨(q.1 - m, q.2), ⟨⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, hq2⟩,
    fun h => hnN (interior_subset h)⟩, hq'⟩

/-! ### The transition between two parametrisations of a band -/

/-- **The transition between two parametrisations.**  If the `i`-th band of `b` lies in the
`i'`-th band of `b'` and `b i p₀ = b' i' p₀'` for points of the strips, there is a map `θ` of the
plane, smooth at `p₀` with injective derivative there, with `θ p₀ = p₀'`, which near `p₀` sends
the strip into the strip and satisfies `b' i' (θ p) = b i p` there. -/
theorem IsBandFamily.exists_transition [T2Space M] (hb : IsBandFamily I b)
    (hb' : IsBandFamily I b') {i : Fin n} {i' : Fin n'} (h : band b i ⊆ band b' i')
    {p₀ p₀' : ℝ × ℝ} (hp₀ : |p₀.2| ≤ 1) (hp₀' : |p₀'.2| ≤ 1) (h0 : b i p₀ = b' i' p₀') :
    ∃ θ : ℝ × ℝ → ℝ × ℝ, ContDiffAt ℝ ∞ θ p₀ ∧ θ p₀ = p₀' ∧
      (∀ᶠ p in 𝓝 p₀, |p.2| ≤ 1 → |(θ p).2| ≤ 1 ∧ b' i' (θ p) = b i p) ∧
      Function.Injective (fderiv ℝ θ p₀) := by
  obtain ⟨θ, hθ, hθ0, N', hN', hθN⟩ := exists_contDiffAt_transition (hb.1 i) (hb'.1 i') h0
    (hb'.2.2.1 i' p₀'.1 p₀'.2 hp₀')
  obtain ⟨V, hV, hVN⟩ := hb'.exists_nhds_forall_exists i' hp₀' hN'
  have hev : ∀ᶠ p in 𝓝 p₀, |p.2| ≤ 1 → |(θ p).2| ≤ 1 ∧ b' i' (θ p) = b i p := by
    have hpre : b i ⁻¹' V ∈ 𝓝 p₀ := (hb.continuous i).continuousAt.preimage_mem_nhds (h0 ▸ hV)
    filter_upwards [hpre] with p hpV hp
    obtain ⟨q, hqN, hq1, hq2⟩ := hVN (b i p) hpV (h ⟨p, ⟨mem_univ _, abs_le.1 hp⟩, rfl⟩)
    rw [hθN p q hqN hq2]
    exact ⟨hq1, hq2⟩
  refine ⟨θ, hθ, hθ0, hev, ?_⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, b' i' p₀' = x₀ := ⟨_, rfl⟩
  set φ := extChartAt I x₀ with hφ
  have hsrc' : b' i' p₀' ∈ φ.source := by
    rw [hx₀]
    exact mem_extChartAt_source (I := I) x₀
  have hsrc : b i p₀ ∈ φ.source := h0 ▸ hsrc'
  have hc' : ContDiffAt ℝ ∞ (φ ∘ b' i') p₀' := (contDiffOn_extChartAt_comp (hb'.1 i') x₀).contDiffAt
    ((isOpen_preimage_extChartAt_source (hb'.continuous i') x₀).mem_nhds hsrc')
  have hc : ContDiffAt ℝ ∞ (φ ∘ b i) p₀ := (contDiffOn_extChartAt_comp (hb.1 i) x₀).contDiffAt
    ((isOpen_preimage_extChartAt_source (hb.continuous i) x₀).mem_nhds hsrc)
  have hS : UniqueDiffWithinAt ℝ (univ ×ˢ Icc (-1 : ℝ) 1) p₀ :=
    (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc (by norm_num))) p₀ ⟨mem_univ _, abs_le.1 hp₀⟩
  have heq : (φ ∘ b i) =ᶠ[𝓝[univ ×ˢ Icc (-1 : ℝ) 1] p₀] (φ ∘ b' i') ∘ θ := by
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with p hp hpS
    simp only [Function.comp_apply, (hp (abs_le.2 hpS.2)).2]
  have hd2 : DifferentiableAt ℝ (φ ∘ b i) p₀ := hc.differentiableAt (by simp)
  have hd1' : DifferentiableAt ℝ (φ ∘ b' i') (θ p₀) := by
    rw [hθ0]
    exact hc'.differentiableAt (by simp)
  have hdθ : DifferentiableAt ℝ θ p₀ := hθ.differentiableAt (by simp)
  have hd1 : HasFDerivAt ((φ ∘ b' i') ∘ θ)
      ((fderiv ℝ (φ ∘ b' i') (θ p₀)).comp (fderiv ℝ θ p₀)) p₀ :=
    hd1'.hasFDerivAt.comp p₀ hdθ.hasFDerivAt
  have key : fderiv ℝ (φ ∘ b i) p₀ = (fderiv ℝ (φ ∘ b' i') (θ p₀)).comp (fderiv ℝ θ p₀) := by
    rw [← hd2.fderivWithin hS, heq.fderivWithin_eq (by simp [hθ0, h0]),
      hd1.differentiableAt.fderivWithin hS, hd1.fderiv]
  have hinj2 : Function.Injective (fderiv ℝ (φ ∘ b i) p₀) :=
    (injective_mfderiv_iff_fderiv_extChartAt_comp (hb.1 i) x₀ hsrc).1
      (hb.2.2.1 i p₀.1 p₀.2 hp₀)
  rw [key, ContinuousLinearMap.coe_comp] at hinj2
  exact Function.Injective.of_comp hinj2

/-- **The height in the second band, locally.**  If the `i`-th band of `b` lies in the `i'`-th
band of `b'`, then near each point `p₀` of the strip the height of `b i p` in the second band is
the second coordinate of a map `θ` of the plane, smooth at `p₀` with injective derivative there,
which sends the strip into the strip near `p₀`. -/
theorem IsBandFamily.exists_transition_bandHeight [T2Space M] (hb : IsBandFamily I b)
    (hb' : IsBandFamily I b') {i : Fin n} {i' : Fin n'} (h : band b i ⊆ band b' i')
    {p₀ : ℝ × ℝ} (hp₀ : |p₀.2| ≤ 1) :
    ∃ θ : ℝ × ℝ → ℝ × ℝ, ContDiffAt ℝ ∞ θ p₀ ∧ (θ p₀).2 = bandHeight b' i' (b i p₀) ∧
      (∀ᶠ p in 𝓝 p₀, |p.2| ≤ 1 → |(θ p).2| ≤ 1 ∧ bandHeight b' i' (b i p) = (θ p).2) ∧
      Function.Injective (fderiv ℝ θ p₀) := by
  have hx : b i p₀ ∈ band b' i' := h ⟨p₀, ⟨mem_univ _, abs_le.1 hp₀⟩, rfl⟩
  obtain ⟨h1, s', h2⟩ := exists_apply_bandHeight hx
  obtain ⟨θ, hθ, hθ0, hev, hinj⟩ := hb.exists_transition hb' h hp₀
    (p₀' := (s', bandHeight b' i' (b i p₀))) h1 h2.symm
  refine ⟨θ, hθ, by rw [hθ0], ?_, hinj⟩
  filter_upwards [hev] with p hp hp1
  obtain ⟨h3, h4⟩ := hp hp1
  refine ⟨h3, ?_⟩
  rw [← h4]
  exact hb'.bandHeight_apply i' h3

/-- The height in the second band is a continuous function on the strip of the first band. -/
theorem IsBandFamily.continuousOn_bandHeight [T2Space M] (hb : IsBandFamily I b)
    (hb' : IsBandFamily I b') {i : Fin n} {i' : Fin n'} (h : band b i ⊆ band b' i') :
    ContinuousOn (fun p => bandHeight b' i' (b i p)) (univ ×ˢ Icc (-1) 1) := by
  rintro p₀ ⟨-, hp₀⟩
  obtain ⟨θ, hθ, hθ0, hev, -⟩ := hb.exists_transition_bandHeight hb' h (abs_le.2 hp₀)
  have h1 : ContinuousWithinAt (fun p => (θ p).2) (univ ×ˢ Icc (-1) 1) p₀ :=
    (continuous_snd.continuousAt.comp hθ.continuousAt).continuousWithinAt
  refine h1.congr_of_eventuallyEq ?_ hθ0.symm
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with p hp hpS
  exact (hp (abs_le.2 hpS.2)).2

/-- The height in the second band is a smooth function in the open strip of the first band. -/
theorem IsBandFamily.contDiffAt_bandHeight [T2Space M] (hb : IsBandFamily I b)
    (hb' : IsBandFamily I b') {i : Fin n} {i' : Fin n'} (h : band b i ⊆ band b' i')
    {p₀ : ℝ × ℝ} (hp₀ : |p₀.2| < 1) :
    ContDiffAt ℝ ∞ (fun p => bandHeight b' i' (b i p)) p₀ := by
  obtain ⟨θ, hθ, -, hev, -⟩ := hb.exists_transition_bandHeight hb' h hp₀.le
  have h1 : ContDiffAt ℝ ∞ (fun p => (θ p).2) p₀ := contDiffAt_snd.comp p₀ hθ
  refine h1.congr_of_eventuallyEq ?_
  have hopen : ∀ᶠ p : ℝ × ℝ in 𝓝 p₀, |p.2| < 1 :=
    (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds hp₀
  filter_upwards [hev, hopen] with p hp hp1
  exact (hp hp1.le).2

/-- Interior points of the first band are interior points of the second: the height of a point
of the open strip is strictly between `-1` and `1`. -/
theorem IsBandFamily.abs_bandHeight_lt [T2Space M] (hb : IsBandFamily I b)
    (hb' : IsBandFamily I b') {i : Fin n} {i' : Fin n'} (h : band b i ⊆ band b' i')
    {p₀ : ℝ × ℝ} (hp₀ : |p₀.2| < 1) : |bandHeight b' i' (b i p₀)| < 1 := by
  obtain ⟨θ, hθ, hθ0, hev, hinj⟩ := hb.exists_transition_bandHeight hb' h hp₀.le
  obtain ⟨A, hA⟩ := exists_continuousLinearEquiv_of_injective _ hinj
  have hd : HasFDerivAt θ (A : ℝ × ℝ →L[ℝ] ℝ × ℝ) p₀ := by
    rw [hA]
    exact (hθ.differentiableAt (by simp)).hasFDerivAt
  have hmap := (hθ.hasStrictFDerivAt' hd (by simp)).map_nhds_eq_of_equiv
  have hopen : ∀ᶠ p : ℝ × ℝ in 𝓝 p₀, |p.2| < 1 :=
    (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds hp₀
  have hS : {q : ℝ × ℝ | |q.2| ≤ 1} ∈ 𝓝 (θ p₀) := by
    rw [← hmap, Filter.mem_map]
    filter_upwards [hev, hopen] with p hp hp1
    exact (hp hp1.le).1
  have hline : Icc (-1 : ℝ) 1 ∈ 𝓝 (θ p₀).2 := by
    have hc : ContinuousAt (fun t : ℝ => ((θ p₀).1, t)) (θ p₀).2 := by fun_prop
    have h1 := hc.preimage_mem_nhds hS
    have h2 : (fun t : ℝ => ((θ p₀).1, t)) ⁻¹' {q : ℝ × ℝ | |q.2| ≤ 1} = Icc (-1 : ℝ) 1 := by
      ext t
      simp [abs_le]
    rwa [h2] at h1
  rw [Icc_mem_nhds_iff] at hline
  rw [← hθ0, abs_lt]
  exact hline

/-- Edge points of the first band are edge points of the second, if the two bands are the same
set. -/
theorem IsBandFamily.abs_bandHeight_eq_one [T2Space M] (hb : IsBandFamily I b)
    (hb' : IsBandFamily I b') {i : Fin n} {i' : Fin n'} (h : band b i = band b' i')
    {p₀ : ℝ × ℝ} (hp₀ : |p₀.2| = 1) : |bandHeight b' i' (b i p₀)| = 1 := by
  have hx : b i p₀ ∈ band b' i' := h ▸ ⟨p₀, ⟨mem_univ _, abs_le.1 hp₀.le⟩, rfl⟩
  obtain ⟨h1, s', h2⟩ := exists_apply_bandHeight hx
  by_contra hne
  have hlt : |bandHeight b' i' (b i p₀)| < 1 := lt_of_le_of_ne h1 hne
  have h3 := hb'.abs_bandHeight_lt hb h.symm.subset (p₀ := (s', bandHeight b' i' (b i p₀))) hlt
  rw [h2, hb.bandHeight_apply i hp₀.le, hp₀] at h3
  exact lt_irrefl _ h3

/-- **The edges of two parametrisations of one band.**  If two bands are the same set, the lower
and upper edges of the first are the lower and upper edges of the second, or the upper and lower
edges of the second. -/
theorem IsBandFamily.bandHeight_edges [T2Space M] (hb : IsBandFamily I b)
    (hb' : IsBandFamily I b') {i : Fin n} {i' : Fin n'} (h : band b i = band b' i') :
    (∀ s, bandHeight b' i' (b i (s, -1)) = -1 ∧ bandHeight b' i' (b i (s, 1)) = 1) ∨
      ∀ s, bandHeight b' i' (b i (s, -1)) = 1 ∧ bandHeight b' i' (b i (s, 1)) = -1 := by
  set τ : ℝ × ℝ → ℝ := fun p => bandHeight b' i' (b i p) with hτ
  have hcont : ContinuousOn τ (univ ×ˢ Icc (-1) 1) := hb.continuousOn_bandHeight hb' h.subset
  have hval : ∀ c : ℝ, |c| = 1 → ∀ s, τ (s, c) = 1 ∨ τ (s, c) = -1 := fun c hc s =>
    (abs_eq (by norm_num)).1 (hb.abs_bandHeight_eq_one hb' h (p₀ := (s, c)) hc)
  have hconst : ∀ c : ℝ, |c| = 1 → ∀ s, τ (s, c) = τ (0, c) := by
    intro c hc s
    have hline : ContinuousOn (fun x : ℝ => τ (x, c)) (uIcc 0 s) :=
      hcont.comp (by fun_prop : Continuous fun x : ℝ => (x, c)).continuousOn
        fun x _ => ⟨mem_univ _, abs_le.1 hc.le⟩
    by_contra hne
    have h0 : (0 : ℝ) ∈ uIcc (τ (0, c)) (τ (s, c)) := by
      rcases hval c hc s with h1 | h1 <;> rcases hval c hc 0 with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · rw [h1, h2, mem_uIcc]
        norm_num
      · rw [h1, h2, mem_uIcc]
        norm_num
      · exact absurd (h1.trans h2.symm) hne
    obtain ⟨x, -, hx⟩ := intermediate_value_uIcc hline h0
    rcases hval c hc x with h1 | h1 <;>
    · simp only at hx
      rw [h1] at hx
      norm_num at hx
  have hne : τ (0, -1) ≠ τ (0, 1) := by
    intro heq
    have he : τ (0, -1) = 1 ∨ τ (0, -1) = -1 := hval (-1) (by simp) 0
    obtain ⟨e, he_def⟩ : ∃ e, τ (0, -1) = e := ⟨_, rfl⟩
    rw [he_def] at he heq
    have he1 : |-e| ≤ 1 := by
      rcases he with h1 | h1 <;> rw [h1] <;> simp
    have hmem : b' i' (0, -e) ∈ band b i := by
      rw [h]
      exact ⟨(0, -e), ⟨mem_univ _, abs_le.1 he1⟩, rfl⟩
    obtain ⟨p, ⟨-, hp⟩, hpe⟩ := hmem
    have hτp : τ p = -e := by
      simp only [hτ]
      rw [hpe]
      exact hb'.bandHeight_apply i' he1
    have hedge : |p.2| = 1 := by
      by_contra hlt
      have h1 : |τ p| < 1 :=
        hb.abs_bandHeight_lt hb' h.subset (p₀ := p) (lt_of_le_of_ne (abs_le.2 hp) hlt)
      rw [hτp] at h1
      rcases he with h2 | h2 <;> rw [h2] at h1 <;> norm_num at h1
    have hτp' : τ p = e := by
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 hedge with h1 | h1
      · have h2 := hconst 1 (by simp) p.1
        rw [← heq] at h2
        rw [show p = (p.1, 1) from Prod.ext rfl h1]
        exact h2
      · have h2 := hconst (-1) (by simp) p.1
        rw [he_def] at h2
        rw [show p = (p.1, -1) from Prod.ext rfl h1]
        exact h2
    rw [hτp] at hτp'
    rcases he with h1 | h1 <;> rw [h1] at hτp' <;> norm_num at hτp'
  rcases hval (-1) (by simp) 0 with h1 | h1 <;> rcases hval 1 (by simp) 0 with h2 | h2
  · exact absurd (h1.trans h2.symm) hne
  · exact Or.inr fun s => ⟨(hconst (-1) (by simp) s).trans h1, (hconst 1 (by simp) s).trans h2⟩
  · exact Or.inl fun s => ⟨(hconst (-1) (by simp) s).trans h1, (hconst 1 (by simp) s).trans h2⟩
  · exact absurd (h1.trans h2.symm) hne

/-- **The height increases across the lower edge.**  If the lower edge of the first band is the
lower edge of the second, the height in the second band has positive derivative in the width
variable at all points of the open strip near the lower edge. -/
theorem IsBandFamily.eventually_fderiv_bandHeight_pos [T2Space M] (hb : IsBandFamily I b)
    (hb' : IsBandFamily I b') {i : Fin n} {i' : Fin n'} (h : band b i ⊆ band b' i')
    (hbot : ∀ s, bandHeight b' i' (b i (s, -1)) = -1) (s₀ : ℝ) :
    ∀ᶠ p in 𝓝 ((s₀, -1) : ℝ × ℝ),
      -1 < p.2 → 0 < fderiv ℝ (fun p => bandHeight b' i' (b i p)) p (0, 1) := by
  set τ : ℝ × ℝ → ℝ := fun p => bandHeight b' i' (b i p) with hτ
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : ℝ × ℝ, p₀ = (s₀, -1) := ⟨_, rfl⟩
  rw [← hp₀]
  have hp₀2 : p₀.2 = -1 := by rw [hp₀]
  have hp₀1 : p₀.1 = s₀ := by rw [hp₀]
  obtain ⟨θ, hθ, hθ0, hev, hinj⟩ := hb.exists_transition_bandHeight hb' h (p₀ := p₀)
    (by rw [hp₀2]; simp)
  set τ' : ℝ × ℝ → ℝ := fun p => (θ p).2 with hτ'
  have hτ's : ContDiffAt ℝ ∞ τ' p₀ := contDiffAt_snd.comp p₀ hθ
  have hdθ : DifferentiableAt ℝ θ p₀ := hθ.differentiableAt (by simp)
  have hdτ' : HasFDerivAt τ' ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ θ p₀)) p₀ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp p₀ hdθ.hasFDerivAt
  have hτ'0 : τ' p₀ = -1 := by
    show (θ p₀).2 = -1
    rw [hθ0, hp₀]
    exact hbot s₀
  -- the derivative along the edge vanishes
  have h10 : (fderiv ℝ θ p₀ (1, 0)).2 = 0 := by
    have hline : HasDerivAt (fun s => τ' (s, -1)) ((fderiv ℝ θ p₀ (1, 0)).2) s₀ := by
      have h1 : HasFDerivAt τ' ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ θ p₀)) (s₀, -1) := by
        rw [← hp₀]
        exact hdτ'
      have hγ : HasDerivAt (fun s : ℝ => ((s, -1) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) s₀ :=
        (hasDerivAt_id s₀).prodMk (hasDerivAt_const s₀ (-1 : ℝ))
      exact h1.comp_hasDerivAt s₀ hγ
    have hconst : (fun s => τ' (s, -1)) =ᶠ[𝓝 s₀] fun _ => (-1 : ℝ) := by
      have hc : ContinuousAt (fun s : ℝ => ((s, -1) : ℝ × ℝ)) s₀ := by fun_prop
      have hev' : ∀ᶠ p in 𝓝 ((s₀, -1) : ℝ × ℝ),
          |p.2| ≤ 1 → |(θ p).2| ≤ 1 ∧ bandHeight b' i' (b i p) = (θ p).2 := by
        rw [← hp₀]
        exact hev
      filter_upwards [hc.eventually hev'] with s hs
      have h2 := (hs (by simp)).2
      show (θ (s, -1)).2 = -1
      rw [← h2]
      exact hbot s
    exact hline.unique ((hasDerivAt_const s₀ (-1 : ℝ)).congr_of_eventuallyEq hconst)
  -- the derivative across the edge is nonnegative
  have h01 : 0 ≤ (fderiv ℝ θ p₀ (0, 1)).2 := by
    have hline : HasDerivAt (fun t => τ' (s₀, t)) ((fderiv ℝ θ p₀ (0, 1)).2) (-1) := by
      have h1 : HasFDerivAt τ' ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ θ p₀)) (s₀, -1) := by
        rw [← hp₀]
        exact hdτ'
      have hγ : HasDerivAt (fun t : ℝ => ((s₀, t) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) (-1) :=
        (hasDerivAt_const (-1 : ℝ) s₀).prodMk (hasDerivAt_id (-1 : ℝ))
      exact h1.comp_hasDerivAt (-1 : ℝ) hγ
    have hlim := hline.tendsto_slope_zero_right
    refine ge_of_tendsto hlim ?_
    have hc : ContinuousAt (fun t : ℝ => ((s₀, -1 + t) : ℝ × ℝ)) 0 := by fun_prop
    have hev' : ∀ᶠ p in 𝓝 ((s₀, -1 + 0) : ℝ × ℝ),
        |p.2| ≤ 1 → |(θ p).2| ≤ 1 ∧ bandHeight b' i' (b i p) = (θ p).2 := by
      rw [add_zero, ← hp₀]
      exact hev
    filter_upwards [nhdsWithin_le_nhds (hc.eventually hev'), self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 2))] with t ht htpos ht2
    have htpos' : 0 < t := htpos
    have ht2' : t < 2 := ht2
    have h1 := ht (by rw [abs_le]; constructor <;> linarith)
    have h2 : τ' (s₀, -1) = -1 := by
      rw [← hp₀]
      exact hτ'0
    have h3 : -1 ≤ τ' (s₀, -1 + t) := (abs_le.1 h1.1).1
    rw [h2, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 htpos'.le) (by linarith)
  -- the derivative across the edge does not vanish
  have hne : (fderiv ℝ θ p₀ (0, 1)).2 ≠ 0 := by
    intro hz
    obtain ⟨a, ha⟩ : ∃ a, (fderiv ℝ θ p₀ (1, 0)).1 = a := ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c, (fderiv ℝ θ p₀ (0, 1)).1 = c := ⟨_, rfl⟩
    have hv : fderiv ℝ θ p₀ (c, -a) = 0 := by
      have h1 : ((c, -a) : ℝ × ℝ) = c • ((1 : ℝ), (0 : ℝ)) + (-a) • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [h1, map_add, map_smul, map_smul]
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, ha, hc, Prod.fst_zero]
        ring
      · simp [h10, hz]
    have hca : ((c, -a) : ℝ × ℝ) = 0 := hinj (hv.trans (map_zero _).symm)
    have hc0 : c = 0 := (Prod.mk_eq_zero.1 hca).1
    have ha0 : a = 0 := neg_eq_zero.1 (Prod.mk_eq_zero.1 hca).2
    have h1 : fderiv ℝ θ p₀ (1, 0) = 0 := Prod.ext (by rw [ha, ha0]; rfl) h10
    have h2 : ((1 : ℝ), (0 : ℝ)) = 0 := hinj (h1.trans (map_zero _).symm)
    simp at h2
  have hpos : 0 < fderiv ℝ τ' p₀ (0, 1) := by
    rw [hdτ'.fderiv]
    exact lt_of_le_of_ne h01 (Ne.symm hne)
  have hcd : ContinuousAt (fun q => fderiv ℝ τ' q (0, 1)) p₀ := by
    have h1 : ContDiffAt ℝ 0 (fderiv ℝ τ') p₀ := hτ's.fderiv_right (m := 0) (by simp)
    exact ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.continuousAt).comp
      h1.continuousAt
  have hev1 : ∀ᶠ q in 𝓝 p₀, 0 < fderiv ℝ τ' q (0, 1) := hcd.eventually (lt_mem_nhds hpos)
  have hev2 : ∀ᶠ q in 𝓝 p₀, ∀ᶠ p in 𝓝 q, |p.2| ≤ 1 → |(θ p).2| ≤ 1 ∧ τ p = (θ p).2 :=
    eventually_eventually_nhds.2 hev
  have hev3 : ∀ᶠ q : ℝ × ℝ in 𝓝 p₀, q.2 < 1 :=
    (isOpen_lt continuous_snd continuous_const).mem_nhds
      (by show p₀.2 < 1; rw [hp₀2]; norm_num)
  filter_upwards [hev1, hev2, hev3] with q hq1 hq2 hq3 hq4
  have heq : τ =ᶠ[𝓝 q] τ' := by
    have hopen : ∀ᶠ p : ℝ × ℝ in 𝓝 q, |p.2| < 1 :=
      (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds
        (abs_lt.2 ⟨hq4, hq3⟩)
    filter_upwards [hq2, hopen] with p hp hp1
    exact (hp hp1.le).2
  rw [heq.fderiv_eq]
  exact hq1

/-- **Circles of constant height of one band as graphs in another.**  Let two bands be the same
set, with the same lower edge.  Then there are a smooth function `ψ` on the plane, of period `1`
in the first variable, with values in `[-1, 1]` and increasing in the second variable, and a
continuous strictly increasing function `lam` with values in `[-1, 1]`, such that for every `t`
the curve `s ↦ b i (s, ψ (s, t))` in the first band is the circle of height `lam t` of the
second band. -/
theorem IsBandFamily.exists_fibre_reparam [T2Space M] (hb : IsBandFamily I b)
    (hb' : IsBandFamily I b') {i : Fin n} {i' : Fin n'} (h : band b i = band b' i')
    (hbot : ∀ s, bandHeight b' i' (b i (s, -1)) = -1) :
    ∃ (ψ : ℝ × ℝ → ℝ) (lam : ℝ → ℝ), ContDiff ℝ ∞ ψ ∧ (∀ s t, ψ (s + 1, t) = ψ (s, t)) ∧
      (∀ s t, |ψ (s, t)| ≤ 1) ∧ (∀ s t, 0 < fderiv ℝ ψ (s, t) (0, 1)) ∧
      Continuous lam ∧ StrictMono lam ∧ (∀ t, |lam t| ≤ 1) ∧
      ∀ t, (range fun s => b i (s, ψ (s, t))) = range fun s => b' i' (s, lam t) := by
  set τ : ℝ × ℝ → ℝ := fun p => bandHeight b' i' (b i p) with hτ
  have htop : ∀ s, τ (s, 1) = 1 := by
    rcases hb.bandHeight_edges hb' h with h1 | h1
    · exact fun s => (h1 s).2
    · have h2 := (h1 0).1
      rw [hbot 0] at h2
      norm_num at h2
  obtain ⟨ψ, lam, hψ, hψper, hψabs, hψder, hlamc, hlamm, hτψ, huniq⟩ :=
    exists_fibre_inverse (τ := τ)
      (fun s t => by simp only [hτ]; rw [hb.2.1 i s t])
      (hb.continuousOn_bandHeight hb' h.subset) hbot
      (fun s t ht1 ht2 => by
        rcases ht2.eq_or_lt with h1 | h1
        · rw [h1, htop]
          norm_num
        · exact (abs_lt.1 (hb.abs_bandHeight_lt hb' h.subset (p₀ := (s, t))
            (abs_lt.2 ⟨ht1, h1⟩))).1)
      (fun s t ht1 ht2 => hb.contDiffAt_bandHeight hb' h.subset (abs_lt.2 ⟨ht1, ht2⟩))
      (hb.eventually_fderiv_bandHeight_pos hb' h.subset hbot)
  have hlamabs : ∀ t, |lam t| ≤ 1 := fun t => by
    rw [← hτψ 0 t]
    exact abs_bandHeight_le _ _ _
  refine ⟨ψ, lam, hψ, hψper, hψabs, hψder, hlamc, hlamm, hlamabs, fun t => ?_⟩
  apply subset_antisymm
  · rintro x ⟨s, rfl⟩
    have hx : b i (s, ψ (s, t)) ∈ band b' i' :=
      h ▸ ⟨(s, ψ (s, t)), ⟨mem_univ _, abs_le.1 (hψabs s t)⟩, rfl⟩
    obtain ⟨-, s', hs'⟩ := exists_apply_bandHeight hx
    have h1 : bandHeight b' i' (b i (s, ψ (s, t))) = lam t := hτψ s t
    rw [h1] at hs'
    exact ⟨s', hs'⟩
  · rintro x ⟨s', rfl⟩
    have hx : b' i' (s', lam t) ∈ band b i := by
      rw [h]
      exact ⟨(s', lam t), ⟨mem_univ _, abs_le.1 (hlamabs t)⟩, rfl⟩
    obtain ⟨⟨s, y⟩, ⟨-, hy⟩, hxy⟩ := hx
    have hτy : τ (s, y) = lam t := by
      simp only [hτ]
      rw [hxy]
      exact hb'.bandHeight_apply i' (hlamabs t)
    have h1 := huniq s y t (abs_le.2 hy) hτy
    refine ⟨s, ?_⟩
    simp only
    rw [← h1]
    exact hxy

end Skein
