/-
Long polar rectangles of small derivative: they move little and their middle carries little energy.
-/
import Canon.Lemmas.FloerAnalysis.REG.Removal.Puncture
import Canon.Lemmas.Symplectic.GromovCompactness.TamingChart

/-!
# Long thin necks

In logarithmic polar coordinates a neck is a long rectangle.  If both derivatives of a solution
there, read in the ambient space, are at most a small `ε`, then the whole rectangle moves by at
most a constant times `ε`, and the energy left after `σ` is cut off both ends is at most a
constant times `ε ^ 2 / σ`.  The constants do not depend on the length, the structure, the
solution or the centre.

## Main results

* `Symplectic.GromovCompactness.IsTamedRect.mul_integral_middle_le`: the energy of the middle.
* `Symplectic.GromovCompactness.exists_neck_rect`: the bounds on a neck.
-/

open Set Metric Filter MeasureTheory
open scoped Manifold ContDiff Topology Real
open FloerAnalysis

namespace Symplectic.GromovCompactness

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- After `σ` is cut off both ends of a tamed rectangle, `σ` times the energy left is at most a
constant times the whole energy. -/
theorem IsTamedRect.mul_integral_middle_le [CompleteSpace V] {Ω : V →L[ℝ] V →L[ℝ] ℝ} {c a b : ℝ} {u : ℝ × ℝ → V}
    (h : IsTamedRect Ω c a b u) {σ : ℝ} (hσ : σ ∈ Icc 0 ((b - a) / 2)) :
    σ * ∫ t in (a + σ)..(b - σ), rectDensity Ω u a b t ≤
      (‖Ω‖ / (2 * c) + 1) * ∫ t in a..b, rectDensity Ω u a b t := by
  have hK : 0 ≤ ‖Ω‖ / (2 * c) + 1 := by
    have := div_nonneg Ω.opNorm_nonneg (mul_nonneg zero_le_two h.pos.le)
    linarith
  set K := ‖Ω‖ / (2 * c) + 1
  set g := rectDensity Ω u a b
  have hg : ContinuousOn g (Icc a b) := h.continuousOn_rectDensity
  have hint : ∀ p q, a ≤ p → p ≤ q → q ≤ b → IntervalIntegrable g volume p q :=
    fun p q hp hpq hq => (hg.mono (Icc_subset_Icc hp hq)).intervalIntegrable_of_Icc hpq
  have hσ0 := hσ.1
  have hpt : ∀ τ ∈ Icc 0 σ, ∫ t in (a + σ)..(b - σ), g t ≤ K * (g (a + τ) + g (b - τ)) :=
    fun τ hτ => by
      refine le_trans (intervalIntegral.integral_mono_interval (by linarith [hτ.2])
        (by linarith [hσ.2]) (by linarith [hτ.2]) ?_ (hint _ _ (by linarith [hτ.1])
          (by linarith [hσ.2, hτ.2]) (by linarith [hτ.1]))) (h.integral_rectDensity_le
          (by linarith [hτ.1]) (by linarith [hσ.2, hτ.2]) (by linarith [hτ.1]))
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact h.rectDensity_nonneg ⟨by linarith [hτ.1, ht.1], by linarith [hτ.1, ht.2]⟩
  have h1 : ContinuousOn (fun τ => g (a + τ)) (Icc 0 σ) :=
    hg.comp (by fun_prop) fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2, hσ.2]⟩
  have h2 : ContinuousOn (fun τ => g (b - τ)) (Icc 0 σ) :=
    hg.comp (by fun_prop) fun τ hτ => ⟨by linarith [hτ.2, hσ.2], by linarith [hτ.1]⟩
  have h3 : ContinuousOn (fun τ => K * (g (a + τ) + g (b - τ))) (Icc 0 σ) :=
    continuousOn_const.mul (h1.add h2)
  have hsum := intervalIntegral.integral_mono_on hσ0 (intervalIntegrable_const (μ := volume))
    (h3.intervalIntegrable_of_Icc hσ0) hpt
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (h1.intervalIntegrable_of_Icc hσ0) (h2.intervalIntegrable_of_Icc hσ0),
    intervalIntegral.integral_comp_add_left, intervalIntegral.integral_comp_sub_left, add_zero,
    sub_zero] at hsum
  refine hsum.trans (mul_le_mul_of_nonneg_left ?_ hK)
  have hm : 0 ≤ ∫ t in (a + σ)..(b - σ), g t := intervalIntegral.integral_nonneg
    (by linarith [hσ.2]) fun t ht => h.rectDensity_nonneg
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint a (b - σ) le_rfl
      (by linarith [hσ.2]) (by linarith)) (hint (b - σ) b (by linarith [hσ.2]) (by linarith) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals (hint a (a + σ) le_rfl (by linarith)
      (by linarith [hσ.2])) (hint (a + σ) (b - σ) (by linarith) (by linarith [hσ.2]) (by linarith))]
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W] {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X] {T₀ T₁ : Set X} {e : X → W} {ι : Type*}
  {J : ι → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- The sum of the squares of the two derivatives of a map of a rectangle. -/
noncomputable def rectGradSq (f : ℝ × ℝ → W) (a b : ℝ) (p : ℝ × ℝ) : ℝ :=
  ‖rectDeriv f a b (1, 0) p‖ ^ 2 + ‖rectDeriv f a b (0, 1) p‖ ^ 2

/-- The conclusion on a neck: the oscillation, the energy, and the energy of the middle. -/
def IsThinNeck (f : ℝ × ℝ → W) (a b C ε : ℝ) : Prop :=
  (∀ p ∈ timeRect a b, ∀ p' ∈ timeRect a b, ‖f p' - f p‖ ≤ C * ε) ∧
    (∫ t in a..b, ∫ s in (0 : ℝ)..1, rectGradSq f a b (s, t)) ≤ C * ε ^ 2 ∧
    ∀ σ ∈ Icc 0 ((b - a) / 2),
      σ * ∫ t in (a + σ)..(b - σ), ∫ s in (0 : ℝ)..1, rectGradSq f a b (s, t) ≤ C * ε ^ 2

/-- The neck bounds with a larger constant. -/
theorem IsThinNeck.mono {f : ℝ × ℝ → W} {a b C C' ε : ℝ} (h : IsThinNeck f a b C ε)
    (hC : C ≤ C') (hε : 0 ≤ ε) : IsThinNeck f a b C' ε :=
  ⟨fun p hp p' hp' => (h.1 p hp p' hp').trans (mul_le_mul_of_nonneg_right hC hε),
    h.2.1.trans (mul_le_mul_of_nonneg_right hC (sq_nonneg _)),
    fun σ hσ => (h.2.2 σ hσ).trans (mul_le_mul_of_nonneg_right hC (sq_nonneg _))⟩

/-- The neck bounds near the points of one chart, when its subspace is totally real and contains
the values on the two sides, or the two sides are glued. -/
theorem exists_neck_chart [FiniteDimensional ℝ E] (hT : IsStripTarget (E := E) T₀ T₁ e)
    (hJ : IsStructureFamily T₀ T₁ J) (hJz : ∀ i z, J i z = J i 0)
    {φ : OpenPartialHomeomorph X E} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X) {q : X}
    (hq : q ∈ φ.source) {L : Submodule ℝ E} {C₀ : ℝ}
    (hL : ∀ i, ∀ v ∈ L, ∀ w ∈ L, ‖v‖ ≤ C₀ * ‖chartCoeff φ (J i) (0, φ q) v - w‖) :
    ∃ ρ > 0, ∃ ε₀ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : ι) (D : Set (ℝ × ℝ)) (v : ℝ × ℝ → X),
      IsStripSolution T₀ T₁ (J i) D v → ∀ (z₀ : ℝ × ℝ) (κ θ₀ a b : ℝ), a < b →
        MapsTo (polarMap z₀ κ θ₀) (timeRect a b) (D ∩ Icc (0 : ℝ) 1 ×ˢ univ) →
        ((∀ t, polarMap z₀ κ θ₀ (0, t) = polarMap z₀ κ θ₀ (1, t)) ∨ ∀ t ∈ Icc a b,
          (v (polarMap z₀ κ θ₀ (0, t)) ∈ φ.source → φ (v (polarMap z₀ κ θ₀ (0, t))) ∈ L) ∧
            (v (polarMap z₀ κ θ₀ (1, t)) ∈ φ.source → φ (v (polarMap z₀ κ θ₀ (1, t))) ∈ L)) →
        ∀ ε ≤ ε₀, (∀ p ∈ timeRect a b, ‖rectDeriv (e ∘ v ∘ polarMap z₀ κ θ₀) a b (1, 0) p‖ ≤ ε ∧
          ‖rectDeriv (e ∘ v ∘ polarMap z₀ κ θ₀) a b (0, 1) p‖ ≤ ε) →
        dist (e (v (polarMap z₀ κ θ₀ (0, a)))) (e q) < ρ →
        IsThinNeck (e ∘ v ∘ polarMap z₀ κ θ₀) a b C ε := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : T2Space X := hT.isClosedEmbedding.isEmbedding.t2Space
  set y₀ := φ q with hy₀
  obtain ⟨c, hc, N, hN, M, r, hr, hball, hforms⟩ :=
    exists_tamingForms_chart hJ hJz hφ (φ.map_source hq) hL
  set g := e ∘ φ.symm with hg
  have hgd : ContDiffOn ℝ ∞ g φ.target := contDiffOn_comp_symm hφ hT.contMDiff
  obtain ⟨Ce, hCe, hlow⟩ := exists_norm_le_fderiv_embedding hφ hT.contMDiff hT.injective_mfderiv
    (isCompact_closedBall y₀ r) hball
  obtain ⟨Bg, hBg, hup⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ closedBall y₀ r, ‖fderiv ℝ g y‖ ≤ B := by
    obtain ⟨B, hB⟩ := (isCompact_closedBall y₀ r).exists_bound_of_continuousOn
      ((hgd.continuousOn_fderiv_of_isOpen φ.open_target (by simp)).mono hball)
    exact ⟨max B 0, le_max_right _ _, fun y hy => (hB y hy).trans (le_max_left _ _)⟩
  set c' := c / (1 + M ^ 2) with hc'
  have hc'0 : 0 < c' := by positivity
  set K := N / (2 * c') + 1 with hK
  have hK0 : 0 ≤ K := by positivity
  set Kc := 2 + 4 * Real.sqrt (K / c') * Real.sqrt (2 * K * N) with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  obtain ⟨δe, hδe, hamb⟩ : ∃ δe > 0, ∀ x, dist (e x) (e q) < δe →
      x ∈ φ.source ∧ φ x ∈ ball y₀ (r / 4) := by
    have h : φ.source ∩ φ ⁻¹' ball y₀ (r / 4) ∈ 𝓝 q :=
      inter_mem (φ.open_source.mem_nhds hq)
        ((φ.continuousAt hq).preimage_mem_nhds (ball_mem_nhds _ (by positivity)))
    rw [hT.isClosedEmbedding.isInducing.nhds_eq_comap q, Filter.mem_comap] at h
    obtain ⟨U, hU, hUs⟩ := h
    obtain ⟨δe, hδe, hδeU⟩ := Metric.mem_nhds_iff.1 hU
    exact ⟨δe, hδe, fun x hx => hUs (hδeU hx)⟩
  refine ⟨δe / 2, half_pos hδe, min (δe / 4) (r / (4 * (Kc * Ce + 1))),
    lt_min (by positivity) (by positivity),
    max (Bg * (Kc * Ce)) (Bg ^ 2 / c' * ((K + 1) * (K * (2 * N * Ce ^ 2)))),
    le_max_of_le_left (by positivity),
    fun i D v hv z₀ κ θ₀ a b hab hmem hedge ε hε hgrad hstart => ?_⟩
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  set Φ := polarMap z₀ κ θ₀ with hΦ
  set f := e ∘ v ∘ Φ with hf
  set u := φ ∘ v ∘ Φ with hu
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hgrad (0, a) ⟨h01, left_mem_Icc.2 hab.le⟩).1
  have hεK : Kc * (Ce * ε) ≤ r / 4 := by
    have h1 : ε * (4 * (Kc * Ce + 1)) ≤ r :=
      (le_div_iff₀ (by positivity)).1 (hε.trans (min_le_right _ _))
    linarith
  obtain ⟨Ω, hΩN, hΩ, hΩL, htame⟩ := hforms i
  have hfd : ContDiffOn ℝ ∞ f (timeRect a b) :=
    (hv.contDiffOn_embedding hT.contMDiff).comp contDiff_polarMap.contDiffOn
      fun p hp => ⟨(hmem hp).2, (hmem hp).1⟩
  have hfder : ∀ p ∈ timeRect a b,
      HasFDerivWithinAt f (fderivWithin ℝ f (timeRect a b) p) (timeRect a b) p := fun p hp =>
    ((hfd.differentiableOn (by simp)) p hp).hasFDerivWithinAt
  -- what holds on a part of the rectangle with values in the ball
  have hpart : ∀ T ∈ Ioc a b, (∀ p ∈ timeRect a T, v (Φ p) ∈ φ.source ∧
      φ (v (Φ p)) ∈ closedBall y₀ r) →
      IsTamedRect Ω c' a T u ∧ ∀ p ∈ timeRect a T, ∀ d,
        rectDeriv f a b d p = fderiv ℝ g (u p) (rectDeriv u a T d p) := by
    intro T hT' hrect
    have hsub : timeRect a T ⊆ timeRect a b := prod_mono Subset.rfl (Icc_subset_Icc le_rfl hT'.2)
    obtain ⟨htamed, -⟩ := hv.isTamedRect_polar hJ hφ hΩ hΩL (M := M) hc hT'.1
      (fun p hp => hmem (hsub hp)) (fun p hp => (hrect p hp).1)
      (fun p hp => htame _ _ (hrect p hp).2)
      (hedge.imp id fun h t ht =>
        ⟨(h t ⟨ht.1, ht.2.trans hT'.2⟩).1 (hrect (0, t) ⟨h01, ht⟩).1,
          (h t ⟨ht.1, ht.2.trans hT'.2⟩).2 (hrect (1, t) ⟨right_mem_Icc.2 zero_le_one, ht⟩).1⟩)
    refine ⟨htamed, fun p hp d => ?_⟩
    have hud : HasFDerivWithinAt u (fderivWithin ℝ u (timeRect a T) p) (timeRect a T) p :=
      ((htamed.contDiffOn.differentiableOn (by norm_num)) p hp).hasFDerivWithinAt
    have hgp : HasFDerivAt g (fderiv ℝ g (u p)) (u p) :=
      ((hgd.differentiableOn (by simp)).differentiableAt
        (φ.open_target.mem_nhds (hball (hrect p hp).2))).hasFDerivAt
    have heq : ∀ x ∈ timeRect a T, f x = (g ∘ u) x := fun x hx => by
      simp only [hf, hu, hg, Function.comp_apply, φ.left_inv (hrect x hx).1]
    have hcomp := (hgp.comp_hasFDerivWithinAt p hud).congr heq (heq p hp)
    have := (((uniqueDiffOn_Icc one_pos).prod (uniqueDiffOn_Icc hT'.1)) p hp).eq
      ((hfder p (hsub hp)).mono hsub) hcomp
    rw [rectDeriv, this]
    rfl
  have hsmallu : ∀ T ∈ Ioc a b, (∀ p ∈ timeRect a T, v (Φ p) ∈ φ.source ∧
      φ (v (Φ p)) ∈ closedBall y₀ r) → ∀ p ∈ timeRect a T,
      ‖rectDeriv u a T (1, 0) p‖ ≤ Ce * ε ∧ ‖rectDeriv u a T (0, 1) p‖ ≤ Ce * ε := by
    intro T hT' hrect p hp
    have hp' : p ∈ timeRect a b := ⟨hp.1, hp.2.1, hp.2.2.trans hT'.2⟩
    refine ⟨(hlow _ (hrect p hp).2 _).trans (mul_le_mul_of_nonneg_left ?_ hCe),
      (hlow _ (hrect p hp).2 _).trans (mul_le_mul_of_nonneg_left ?_ hCe)⟩
    · exact ((hpart T hT' hrect).2 p hp (1, 0)).symm ▸ (hgrad p hp').1
    · exact ((hpart T hT' hrect).2 p hp (0, 1)).symm ▸ (hgrad p hp').2
  have hosc : ∀ T ∈ Ioc a b, (∀ p ∈ timeRect a T, v (Φ p) ∈ φ.source ∧
      φ (v (Φ p)) ∈ closedBall y₀ r) → ∀ p ∈ timeRect a T, ∀ p' ∈ timeRect a T,
      ‖u p' - u p‖ ≤ Kc * (Ce * ε) := by
    intro T hT' hrect p hp p' hp'
    refine ((hpart T hT' hrect).1.oscillation_le (fun z hz => (hsmallu T hT' hrect z hz).1)
      (fun z hz => (hsmallu T hT' hrect z hz).2) hp hp').trans
      (mul_le_mul_of_nonneg_right ?_ (mul_nonneg hCe hε0))
    rw [hKc, hK]
    gcongr
  -- the first segment
  have hfirst : ∀ s ∈ Icc (0 : ℝ) 1,
      v (Φ (s, a)) ∈ φ.source ∧ φ (v (Φ (s, a))) ∈ ball y₀ (r / 4) := by
    intro s hs
    refine hamb _ ?_
    have hd : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun τ => f (τ, a))
        (rectDeriv f a b (1, 0) (τ, a)) (Icc 0 1) τ := fun τ hτ =>
      (hfder (τ, a) ⟨hτ, left_mem_Icc.2 hab.le⟩).comp_hasDerivWithinAt (f := fun τ => (τ, a)) τ
        ((hasDerivWithinAt_id τ _).prodMk (hasDerivWithinAt_const τ _ a))
        fun x hx => ⟨hx, left_mem_Icc.2 hab.le⟩
    have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hd
      (C := ε) (fun τ hτ => (hgrad (τ, a) ⟨hτ, left_mem_Icc.2 hab.le⟩).1) h01 hs
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1, ← dist_eq_norm] at h
    have h2 : dist (e (v (Φ (s, a)))) (e (v (Φ (0, a)))) ≤ ε :=
      h.trans (mul_le_of_le_one_right hε0 hs.2)
    linarith [dist_triangle (e (v (Φ (s, a)))) (e (v (Φ (0, a)))) (e q),
      hε.trans (min_le_left _ _)]
  -- all segments stay in the ball
  set G := φ.source ∩ φ ⁻¹' ball y₀ r with hG
  have hGo : IsOpen G := φ.isOpen_inter_preimage isOpen_ball
  set Kx := φ.symm '' closedBall y₀ r with hKx
  have hKxc : IsClosed Kx := ((isCompact_closedBall y₀ r).image_of_continuousOn
    (φ.continuousOn_symm.mono hball)).isClosed
  have hKxN : ∀ x ∈ Kx, x ∈ φ.source ∧ φ x ∈ closedBall y₀ r := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨φ.map_target (hball hy), by rwa [φ.right_inv (hball hy)]⟩
  set w : ℝ × ℝ → X := fun p =>
    v (Φ ((projIcc 0 1 zero_le_one p.2 : ℝ), (projIcc a b hab.le p.1 : ℝ))) with hw
  have hwc : Continuous w := by
    refine hv.contMDiffOn.continuousOn.comp_continuous
      ((contDiff_polarMap (n := 1)).continuous.comp (by fun_prop)) fun p => ?_
    exact hmem ⟨Subtype.prop _, Subtype.prop _⟩
  have hwv : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc a b, w (t, s) = v (Φ (s, t)) := fun s hs t ht => by
    simp only [hw, projIcc_of_mem zero_le_one hs, projIcc_of_mem hab.le ht]
  set U := {t : ℝ | ∀ s ∈ Icc (0 : ℝ) 1, w (t, s) ∈ G} with hU
  have hUo : IsOpen U := isOpen_iff_mem_nhds.2 fun t ht =>
    isCompact_Icc.eventually_forall_of_forall_eventually (P := fun t s => w (t, s) ∈ G)
      fun s hs => hwc.continuousAt.preimage_mem_nhds (hGo.mem_nhds (ht s hs))
  have hall : ∀ t ∈ Icc a b, t ∈ U := by
    by_contra! hcon
    set B := Icc a b ∩ Uᶜ with hB
    have hBc : IsClosed B := isClosed_Icc.inter hUo.isClosed_compl
    obtain ⟨t', ht', htU'⟩ := hcon
    set T := sInf B
    have hbdd : BddBelow B := ⟨a, fun τ hτ => hτ.1.1⟩
    have hTB : T ∈ B := hBc.csInf_mem ⟨t', ht', htU'⟩ hbdd
    have haU : a ∈ U := fun s hs => by
      rw [hwv s hs a (left_mem_Icc.2 hab.le)]
      exact ⟨(hfirst s hs).1, ball_subset_ball (by linarith) (hfirst s hs).2⟩
    have haT : a < T := lt_of_le_of_ne hTB.1.1 fun h => hTB.2 (h ▸ haU)
    have hrect : ∀ p ∈ timeRect a T, v (Φ p) ∈ φ.source ∧ φ (v (Φ p)) ∈ closedBall y₀ r := by
      have h1 : Ico a T ⊆ {t | ∀ s ∈ Icc (0 : ℝ) 1, w (t, s) ∈ Kx} := fun t ht s hs => by
        have hx := not_not.1 (fun h => ht.2.not_ge (csInf_le hbdd
          ⟨⟨ht.1, ht.2.le.trans hTB.1.2⟩, h⟩)) s hs
        exact ⟨_, ball_subset_closedBall hx.2, φ.left_inv hx.1⟩
      have h2 : IsClosed {t | ∀ s ∈ Icc (0 : ℝ) 1, w (t, s) ∈ Kx} := by
        simp only [ofPred_forall]
        exact isClosed_iInter fun s => isClosed_iInter fun _ =>
          hKxc.preimage (hwc.comp (Continuous.prodMk_left s))
      intro p hp
      refine hKxN _ ?_
      rw [← hwv p.1 hp.1 p.2 ⟨hp.2.1, hp.2.2.trans hTB.1.2⟩]
      exact closure_minimal h1 h2 (by rw [closure_Ico haT.ne]; exact hp.2) p.1 hp.1
    refine hTB.2 fun s hs => ?_
    rw [hwv s hs T ⟨haT.le, hTB.1.2⟩]
    refine ⟨(hrect (s, T) ⟨hs, right_mem_Icc.2 haT.le⟩).1, ?_⟩
    have ho := hosc T ⟨haT, hTB.1.2⟩ hrect (0, a) ⟨h01, left_mem_Icc.2 haT.le⟩ (s, T)
      ⟨hs, right_mem_Icc.2 haT.le⟩
    have hst : dist (φ (v (Φ (0, a)))) y₀ < r / 4 := (hfirst 0 h01).2
    rw [← dist_eq_norm] at ho
    simp only [hu, Function.comp_apply] at ho
    simp only [mem_preimage, mem_ball]
    linarith [dist_triangle (φ (v (Φ (s, T)))) (φ (v (Φ (0, a)))) y₀]
  have hrect : ∀ p ∈ timeRect a b, v (Φ p) ∈ φ.source ∧ φ (v (Φ p)) ∈ closedBall y₀ r :=
    fun p hp => by
      have h := hall p.2 hp.2 p.1 hp.1
      rw [hwv p.1 hp.1 p.2 hp.2] at h
      exact ⟨h.1, ball_subset_closedBall h.2⟩
  have hb : b ∈ Ioc a b := right_mem_Ioc.2 hab
  obtain ⟨htamed, hchain⟩ := hpart b hb hrect
  have hfu : ∀ x ∈ timeRect a b, f x = g (u x) := fun x hx => by
    simp only [hf, hu, hg, Function.comp_apply, φ.left_inv (hrect x hx).1]
  have hden : ∀ t ∈ Icc a b, rectDensity Ω u a b t ≤ N * (Ce * ε) ^ 2 := fun t ht => by
    have h := intervalIntegral.integral_mono_on zero_le_one
      ((continuousOn_rect_segment htamed.continuousOn_integrand ht).intervalIntegrable_of_Icc
        zero_le_one) (intervalIntegrable_const (μ := volume) (c := N * (Ce * ε) ^ 2))
      fun s hs => (le_abs_self _).trans ((Ω.le_opNorm₂ _ _).trans (by
        rw [mul_assoc, sq]
        exact mul_le_mul hΩN (mul_le_mul (hsmallu b hb hrect _ ⟨hs, ht⟩).1
          (hsmallu b hb hrect _ ⟨hs, ht⟩).2 (norm_nonneg _) (by positivity)) (by positivity) hN))
    simpa [rectDensity] using h
  have hKΩ : ‖Ω‖ / (2 * c') + 1 ≤ K := by
    rw [hK]
    gcongr
  have hK1 : 0 ≤ ‖Ω‖ / (2 * c') + 1 := by positivity
  have htot : ∫ t in a..b, rectDensity Ω u a b t ≤ K * (2 * N * (Ce * ε) ^ 2) := by
    refine (htamed.integral_rectDensity_le le_rfl hab.le le_rfl).trans ?_
    have h1 := hden a (left_mem_Icc.2 hab.le)
    have h2 := hden b (right_mem_Icc.2 hab.le)
    exact mul_le_mul hKΩ (by linarith) (add_nonneg (htamed.rectDensity_nonneg
      (left_mem_Icc.2 hab.le)) (htamed.rectDensity_nonneg (right_mem_Icc.2 hab.le))) hK0
  have hsqc : ContinuousOn (rectGradSq f a b) (timeRect a b) := by
    have h : ∀ d, ContinuousOn (rectDeriv f a b d) (timeRect a b) := fun d =>
      (hfd.continuousOn_fderivWithin ((uniqueDiffOn_Icc zero_lt_one).prod
        (uniqueDiffOn_Icc hab)) (by simp)).clm_apply continuousOn_const
    exact ((h _).norm.pow 2).add ((h _).norm.pow 2)
  have hpw : ∀ α β, α ≤ β → Icc α β ⊆ Icc a b →
      ∫ t in α..β, ∫ s in (0 : ℝ)..1, rectGradSq f a b (s, t) ≤
        Bg ^ 2 / c' * ∫ t in α..β, rectDensity Ω u a b t := by
    intro α β hαβ hsub
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hαβ
      (((continuousOn_integral_segment hab.le hsqc).mono hsub).intervalIntegrable_of_Icc hαβ)
      (((htamed.continuousOn_rectDensity.mono hsub).intervalIntegrable_of_Icc hαβ).const_mul _)
      fun t ht => ?_
    rw [rectDensity, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((continuousOn_rect_segment hsqc (hsub ht)).intervalIntegrable_of_Icc zero_le_one)
      (((continuousOn_rect_segment htamed.continuousOn_integrand
        (hsub ht)).intervalIntegrable_of_Icc zero_le_one).const_mul _) fun s hs => ?_
    have hp : (s, t) ∈ timeRect a b := ⟨hs, hsub ht⟩
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left (htamed.tamed _ hp)
      (by positivity : (0 : ℝ) ≤ Bg ^ 2 / c')))
    rw [rectGradSq, hchain _ hp, hchain _ hp, ← mul_assoc,
      div_mul_cancel₀ _ hc'0.ne', mul_add, ← mul_pow, ← mul_pow]
    have hle : ∀ x, ‖fderiv ℝ g (u (s, t)) x‖ ^ 2 ≤ (Bg * ‖x‖) ^ 2 := fun x =>
      pow_le_pow_left₀ (norm_nonneg _) ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hup _ (hrect _ hp).2) (norm_nonneg _))) 2
    exact add_le_add (hle _) (hle _)
  have hmain : Bg ^ 2 / c' * (K * (2 * N * (Ce * ε) ^ 2)) ≤
      max (Bg * (Kc * Ce)) (Bg ^ 2 / c' * ((K + 1) * (K * (2 * N * Ce ^ 2)))) * ε ^ 2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    have : 0 ≤ Bg ^ 2 / c' * (K * (K * (2 * N * Ce ^ 2))) * ε ^ 2 := by positivity
    linarith
  refine ⟨fun p hp p' hp' => ?_,
    (hpw a b hab.le Subset.rfl).trans ((mul_le_mul_of_nonneg_left htot (by positivity)).trans hmain),
    fun σ hσ => ?_⟩
  · -- oscillation
    have hlip := (convex_closedBall y₀ r).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy => (hgd.differentiableOn (by simp)).differentiableAt
        (φ.open_target.mem_nhds (hball hy))) hup (hrect p hp).2 (hrect p' hp').2
    rw [hfu p hp, hfu p' hp']
    refine hlip.trans ((mul_le_mul_of_nonneg_left (hosc b hb hrect p hp p' hp') hBg).trans ?_)
    rw [show Bg * (Kc * (Ce * ε)) = Bg * (Kc * Ce) * ε by ring]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hε0
  · -- energy of the middle
    have hI : a + σ ≤ b - σ := by linarith [hσ.2]
    have hsub : Icc (a + σ) (b - σ) ⊆ Icc a b :=
      Icc_subset_Icc (by linarith [hσ.1]) (by linarith [hσ.1])
    calc σ * ∫ t in (a + σ)..(b - σ), ∫ s in (0 : ℝ)..1, rectGradSq f a b (s, t)
        ≤ Bg ^ 2 / c' * (σ * ∫ t in (a + σ)..(b - σ), rectDensity Ω u a b t) :=
          (mul_le_mul_of_nonneg_left (hpw _ _ hI hsub) hσ.1).trans_eq (mul_left_comm _ _ _)
      _ ≤ Bg ^ 2 / c' * (K * (K * (2 * N * (Ce * ε) ^ 2))) := by
          refine mul_le_mul_of_nonneg_left ((IsTamedRect.mul_integral_middle_le htamed hσ).trans
            (mul_le_mul hKΩ htot (intervalIntegral.integral_nonneg hab.le fun t ht =>
              htamed.rectDensity_nonneg ht) hK0)) (by positivity)
      _ = Bg ^ 2 / c' * (K * (K * (2 * N * Ce ^ 2))) * ε ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
            (by positivity)) (by positivity)) (le_max_right _ _)) (sq_nonneg _)

/-- **A thin neck.**  In a compact target there are `ε₀ > 0` and `C` such that a polar rectangle of
a solution, glued along its sides or with both sides in `T₀`, whose derivatives are at most
`ε ≤ ε₀`, oscillates by at most `C ε` and has energy at most `C ε ^ 2 / σ` after `σ` is cut off
both ends. -/
theorem exists_neck_rect [FiniteDimensional ℝ E] [CompactSpace X]
    (hT : IsStripTarget (E := E) T₀ T₁ e) (hJ : IsStructureFamily T₀ T₁ J)
    (hJz : ∀ i z, J i z = J i 0) :
    ∃ ε₀ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : ι) (D : Set (ℝ × ℝ)) (v : ℝ × ℝ → X),
      IsStripSolution T₀ T₁ (J i) D v → ∀ (z₀ : ℝ × ℝ) (κ θ₀ a b : ℝ), a < b →
        MapsTo (polarMap z₀ κ θ₀) (timeRect a b) (D ∩ Icc (0 : ℝ) 1 ×ˢ univ) →
        ((∀ t, polarMap z₀ κ θ₀ (0, t) = polarMap z₀ κ θ₀ (1, t)) ∨ ∀ t ∈ Icc a b,
          v (polarMap z₀ κ θ₀ (0, t)) ∈ T₀ ∧ v (polarMap z₀ κ θ₀ (1, t)) ∈ T₀) →
        ∀ ε ≤ ε₀, (∀ p ∈ timeRect a b, ‖rectDeriv (e ∘ v ∘ polarMap z₀ κ θ₀) a b (1, 0) p‖ ≤ ε ∧
          ‖rectDeriv (e ∘ v ∘ polarMap z₀ κ θ₀) a b (0, 1) p‖ ≤ ε) →
        IsThinNeck (e ∘ v ∘ polarMap z₀ κ θ₀) a b C ε := by
  set P : Set X → Prop := fun s => ∃ ε₀ > 0, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (i : ι) (D : Set (ℝ × ℝ)) (v : ℝ × ℝ → X),
      IsStripSolution T₀ T₁ (J i) D v → ∀ (z₀ : ℝ × ℝ) (κ θ₀ a b : ℝ), a < b →
        MapsTo (polarMap z₀ κ θ₀) (timeRect a b) (D ∩ Icc (0 : ℝ) 1 ×ˢ univ) →
        v (polarMap z₀ κ θ₀ (0, a)) ∈ s →
        ((∀ t, polarMap z₀ κ θ₀ (0, t) = polarMap z₀ κ θ₀ (1, t)) ∨ ∀ t ∈ Icc a b,
          v (polarMap z₀ κ θ₀ (0, t)) ∈ T₀ ∧ v (polarMap z₀ κ θ₀ (1, t)) ∈ T₀) →
        ∀ ε ≤ ε₀, (∀ p ∈ timeRect a b, ‖rectDeriv (e ∘ v ∘ polarMap z₀ κ θ₀) a b (1, 0) p‖ ≤ ε ∧
          ‖rectDeriv (e ∘ v ∘ polarMap z₀ κ θ₀) a b (0, 1) p‖ ≤ ε) →
        IsThinNeck (e ∘ v ∘ polarMap z₀ κ θ₀) a b C ε with hP
  suffices hu : P univ by
    obtain ⟨ε₀, hε₀, C, hC, h⟩ := hu
    exact ⟨ε₀, hε₀, C, hC, fun i D v hv z₀ κ θ₀ a b hab hm =>
      h i D v hv z₀ κ θ₀ a b hab hm (mem_univ _)⟩
  refine isCompact_univ.induction_on ⟨1, one_pos, 0, le_rfl, fun _ _ _ _ _ _ _ _ _ _ _ h => h.elim⟩
    (fun s t hst ⟨ε₀, hε₀, C, hC, h⟩ => ⟨ε₀, hε₀, C, hC,
      fun i D v hv z₀ κ θ₀ a b hab hm hs => h i D v hv z₀ κ θ₀ a b hab hm (hst hs)⟩)
    ?_ fun q _ => ?_
  · rintro s t ⟨ε₁, hε₁, C₁, hC₁, h₁⟩ ⟨ε₂, hε₂, C₂, hC₂, h₂⟩
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, max C₁ C₂, hC₁.trans (le_max_left _ _),
      fun i D v hv z₀ κ θ₀ a b hab hm hs he ε hε hg => ?_⟩
    have hε0 : 0 ≤ ε :=
      (norm_nonneg _).trans (hg (0, a) ⟨left_mem_Icc.2 zero_le_one, left_mem_Icc.2 hab.le⟩).1
    rcases hs with hs | hs
    · exact (h₁ i D v hv z₀ κ θ₀ a b hab hm hs he ε (hε.trans (min_le_left _ _)) hg).mono
        (le_max_left _ _) hε0
    · exact (h₂ i D v hv z₀ κ θ₀ a b hab hm hs he ε (hε.trans (min_le_right _ _)) hg).mono
        (le_max_right _ _) hε0
  obtain ⟨ρ₁, hρ₁, ε₁, hε₁, C₁, hC₁, h₁⟩ := exists_neck_chart hT hJ hJz
    (IsManifold.chart_mem_maximalAtlas q) (mem_chart_source E q) (L := ⊥) (C₀ := 0)
    fun i v hv w _ => by simp [(Submodule.mem_bot ℝ).1 hv]
  by_cases hq : q ∈ T₀
  · obtain ⟨φ, L, hqs, -, hstr⟩ := hT.straight_zero q hq
    obtain ⟨C₀, hC₀⟩ := hJ.totallyReal_zero φ L hstr {φ q}
      (singleton_subset_iff.2 (φ.map_source hqs)) isCompact_singleton
    obtain ⟨ρ₂, hρ₂, ε₂, hε₂, C₂, hC₂, h₂⟩ := exists_neck_chart hT hJ hJz hstr.1 hqs
      (L := L) (C₀ := C₀) fun i => hC₀ i 0 _ rfl ((hstr.2 q hqs).1 hq)
    refine ⟨{x | dist (e x) (e q) < min ρ₁ ρ₂}, mem_nhdsWithin_of_mem_nhds
      ((hT.isClosedEmbedding.continuous.continuousAt).preimage_mem_nhds
        (ball_mem_nhds (e q) (lt_min hρ₁ hρ₂))), min ε₁ ε₂, lt_min hε₁ hε₂, max C₁ C₂,
      hC₁.trans (le_max_left _ _), fun i D v hv z₀ κ θ₀ a b hab hm hs he ε hε hg => ?_⟩
    have hε0 : 0 ≤ ε :=
      (norm_nonneg _).trans (hg (0, a) ⟨left_mem_Icc.2 zero_le_one, left_mem_Icc.2 hab.le⟩).1
    rcases he with he | he
    · exact (h₁ i D v hv z₀ κ θ₀ a b hab hm (Or.inl he) ε (hε.trans (min_le_left _ _)) hg
        (hs.trans_le (min_le_left _ _))).mono (le_max_left _ _) hε0
    · exact (h₂ i D v hv z₀ κ θ₀ a b hab hm (Or.inr fun t ht =>
        ⟨fun h => (hstr.2 _ h).1 (he t ht).1, fun h => (hstr.2 _ h).1 (he t ht).2⟩) ε
        (hε.trans (min_le_right _ _)) hg
        (hs.trans_le (min_le_right _ _))).mono (le_max_right _ _) hε0
  · refine ⟨{x | dist (e x) (e q) < ρ₁} ∩ T₀ᶜ, mem_nhdsWithin_of_mem_nhds (inter_mem
      ((hT.isClosedEmbedding.continuous.continuousAt).preimage_mem_nhds
        (ball_mem_nhds (e q) hρ₁)) (hT.isClosed_zero.isOpen_compl.mem_nhds hq)), ε₁, hε₁, C₁,
      hC₁, fun i D v hv z₀ κ θ₀ a b hab hm hs he ε hε hg => ?_⟩
    rcases he with he | he
    · exact h₁ i D v hv z₀ κ θ₀ a b hab hm (Or.inl he) ε hε hg hs.1
    · exact absurd (he a (left_mem_Icc.2 hab.le)).1 hs.2

end Symplectic.GromovCompactness
