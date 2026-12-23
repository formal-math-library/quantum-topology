/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.MovingVelocity
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.WeakCrossing

/-!
# Pairings of moving fields across a time

In the components of a fixed frame the field of a path of frames and gradients is
`N t (* F_B + G t B)`, with a smooth path of matrices `N`.  Its pairing with a smooth form is that
of `* F_B + G t B` with the transposed form, so it takes the derivative off `B` and is continuous
in the time and in the supremum of `B`.  This is the hypothesis of continuity of the weak crossing
of a time by such fields.

## Main results

* `FarTopology.InstantonClosed.exists_eventually_abs_movingMode_sub_le`: continuity.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology Matrix
open Set Filter MeasureTheory

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M] {e : OrientedFrame o}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- A matrix moves to the other side of the pointwise product as its transpose. -/
theorem sum_inner_matForm (T : M → Matrix (Fin 3) (Fin 3) ℝ) (ψ V : Form M) (x : M) :
    ∑ a, ⟪ψ a x, matForm T V a x⟫ = ∑ b, ⟪matForm (fun y => (T y)ᵀ) ψ b x, V b x⟫ := by
  simp only [matForm, inner_sum, sum_inner, real_inner_smul_left, real_inner_smul_right,
    Matrix.transpose_apply]
  exact Finset.sum_comm

/-- The pairing with `T (* F_C + g)` has no derivative of the connection `C`. -/
theorem l2Inner_matForm_starCurvature_add {T : M → Matrix (Fin 3) (Fin 3) ℝ} {ψ C g : Form M}
    (hχ : IsConnection (matForm (fun y => (T y)ᵀ) ψ))
    (hρc : ∀ i, Continuous (starCovCurl e 0 (matForm (fun y => (T y)ᵀ) ψ) i))
    (hC : IsConnection C) (hg : ∀ i, Continuous (g i)) :
    l2Inner e ψ (matForm T (starCurvature e C + g)) =
      ∫ x, ∑ i, (⟪starCovCurl e 0 (matForm (fun y => (T y)ᵀ) ψ) i x, C i x⟫ +
        ⟪matForm (fun y => (T y)ᵀ) ψ i x, ⁅C (i + 1) x, C (i + 2) x⁆ + g i x⟫)
          ∂Manifold.frameVolume e.toFun := by
  set χ : Form M := matForm (fun y => (T y)ᵀ) ψ
  have hC' : ∀ i, Continuous (C i) := fun i => (hC i).1.continuous
  have hcurl : ∀ i, Continuous fun x => starCovCurl e 0 C i x := fun i => by
    refine (((isConnection_starCurvature (e := e) hC) i).1.continuous.sub
      (show Continuous fun x => ⁅C (i + 1) x, C (i + 2) x⁆ by
        simp only [Ring.lie_def]; fun_prop)).congr fun x => ?_
    simp only [Pi.sub_apply, starCovCurl, starCurvature, Pi.zero_apply, Ring.lie_def, zero_mul,
      mul_zero]
    abel
  have hrest : ∀ i, Continuous fun x => ⁅C (i + 1) x, C (i + 2) x⁆ + g i x := fun i => by
    have h := hg i
    simp only [Ring.lie_def]
    fun_prop
  rw [show l2Inner e ψ (matForm T (starCurvature e C + g)) =
      l2Inner e (χ) (fun i x => starCovCurl e 0 C i x +
        (⁅C (i + 1) x, C (i + 2) x⁆ + g i x)) from
    integral_congr_ae (.of_forall fun x => by
      simp only [sum_inner_matForm]
      refine Finset.sum_congr rfl fun i _ => congrArg (⟪χ i x, ·⟫) ?_
      simp only [Pi.add_apply, starCovCurl, starCurvature, Pi.zero_apply, Ring.lie_def,
        zero_mul, mul_zero]
      abel)]
  have hχc : ∀ i, Continuous (χ i) := fun i => (hχ i).1.continuous
  have h1 : l2Inner e (χ) (starCovCurl e 0 C) = l2Inner e ((starCovCurl e 0 χ)) C :=
    (l2Inner_starCovCurl_comm e isConnection_trivial (hχ) hC).symm
  simp only [l2Inner] at h1 ⊢
  simp only [Finset.sum_add_distrib]
  rw [show (fun x => ∑ i, ⟪χ i x,
      starCovCurl e 0 C i x + (⁅C (i + 1) x, C (i + 2) x⁆ + g i x)⟫) =
    fun x => ∑ i, ⟪χ i x, starCovCurl e 0 C i x⟫ +
      ∑ i, ⟪χ i x, ⁅C (i + 1) x, C (i + 2) x⁆ + g i x⟫ from funext fun x => by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => inner_add_right _ _ _]
  rw [integral_add (integrable_inner_forms e hχc hcurl) (integrable_inner_forms e hχc hrest),
    h1, integral_add (integrable_inner_forms e
      hρc hC')
      (integrable_inner_forms e hχc hrest)]

/-- **The pairing of the moving field is continuous in the time and the supremum.** -/
theorem exists_eventually_abs_movingMode_sub_le {G : ℝ → Form M → Form M} {L : ℝ}
    (hG : IsBoundedGradient e G L)
    (hGc : ∀ t B, IsConnection B → ∀ i, Continuous (G t B i))
    {N : ℝ → M → Matrix (Fin 3) (Fin 3) ℝ} (hN : ∀ a b, IsSmoothFamily fun t x => N t x a b)
    {ψ : Form M} (hψ : IsConnection ψ) (t₀ : ℝ) {β' : Form M} (hβ' : ∀ i, Continuous (β' i))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d > 0, ∀ᶠ p : ℝ × ℝ in 𝓝 t₀ ×ˢ 𝓝 t₀, ∀ B B', IsConnection B → IsConnection B' →
      (∀ i x, ‖B i x - β' i x‖ ≤ d) → (∀ i x, ‖B' i x - β' i x‖ ≤ d) →
        |l2Inner e ψ (matForm (N p.1) (starCurvature e B + G p.1 B)) -
          l2Inner e ψ (matForm (N p.2) (starCurvature e B' + G p.2 B'))| ≤ ε := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (Manifold.frameVolume e.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  set χ : ℝ → Form M := fun t => matForm (fun y => (N t y)ᵀ) ψ
  have hχs : IsSmoothPath χ :=
    isSmoothPath_matForm (T := fun t y => (N t y)ᵀ) (fun a b => hN b a)
      (B := fun _ => ψ) fun a => (hψ a).1.comp contMDiff_snd
  have hχ : ∀ t, IsConnection (χ t) := fun t a =>
    ⟨contMDiff_slice (hχs a) t, fun x => by
      simp [χ, matForm, Fin.sum_univ_three, (hψ 0).2 x, (hψ 1).2 x, (hψ 2).2 x]⟩
  set ρ : ℝ → Form M := fun t => starCovCurl e 0 (χ t)
  have hρeq : ∀ t i x, ρ t i x =
      starCurvature e (χ t) i x - ⁅χ t (i + 1) x, χ t (i + 2) x⁆ := fun t i x => by
    simp only [ρ, starCovCurl, starCurvature, Pi.zero_apply, Ring.lie_def, zero_mul, mul_zero]
    abel
  have hρc : ∀ i, Continuous fun p : ℝ × M => ρ p.1 i p.2 := fun i => by
    refine Continuous.congr ?_ fun p => (hρeq p.1 i p.2).symm
    simp only [Ring.lie_def]
    exact (isSmoothPath_starCurvature e hχs i).continuous.sub
      (((hχs (i + 1)).continuous.mul (hχs (i + 2)).continuous).sub
        ((hχs (i + 2)).continuous.mul (hχs (i + 1)).continuous))
  choose Bβ hBβ using fun i => isCompact_univ.exists_bound_of_continuousOn (hβ' i).continuousOn
  choose Bχ hBχ using fun i => isCompact_univ.exists_bound_of_continuousOn
    (f := fun x => χ t₀ i x) ((hχs i).continuous.comp (Continuous.prodMk_right t₀)).continuousOn
  choose Bρ hBρ using fun i => isCompact_univ.exists_bound_of_continuousOn
    (f := fun x => ρ t₀ i x) ((hρc i).comp (Continuous.prodMk_right t₀)).continuousOn
  set R := ∑ i, |Bβ i| + 1
  set S := ∑ i, (|Bχ i| + |Bρ i|) + 1
  have hR : 0 ≤ R := by positivity
  have hS : 0 ≤ S := by positivity
  set vol := (Manifold.frameVolume e.toFun).real univ
  have hvol : 0 ≤ vol := measureReal_nonneg
  set K := 2 * R + 2 * S + 2 * (2 * R ^ 2 + |L|) + S * (8 * R + 4 * |L|)
  have hK : 0 ≤ K := by positivity
  set δ := min 1 (ε / (3 * vol * K + 1))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hu : ∀ {f : ℝ × M → ℍ[ℝ]}, Continuous f →
      ∀ᶠ t in 𝓝 t₀, ∀ x, dist (f (t₀, x)) (f (t, x)) < δ := fun {f} hf =>
    (isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun t x => dist (f (t₀, x)) (f (t, x)) < δ) fun x _ =>
        (isOpen_lt ((hf.comp (continuous_const.prodMk continuous_snd)).dist hf)
          continuous_const).mem_nhds (by simpa using hδ)).mono fun t ht x => ht x trivial
  have hev : ∀ᶠ t in 𝓝 t₀, dist t t₀ < δ ∧ (∀ i x, dist (χ t₀ i x) (χ t i x) < δ) ∧
      ∀ i x, dist (ρ t₀ i x) (ρ t i x) < δ := by
    have h1 : ∀ i, ∀ᶠ t in 𝓝 t₀, ∀ x, dist (χ t₀ i x) (χ t i x) < δ := fun i =>
      hu (f := fun p => χ p.1 i p.2) (hχs i).continuous
    have h2 : ∀ i, ∀ᶠ t in 𝓝 t₀, ∀ x, dist (ρ t₀ i x) (ρ t i x) < δ := fun i =>
      hu (f := fun p => ρ p.1 i p.2) (hρc i)
    filter_upwards [Metric.ball_mem_nhds t₀ hδ, eventually_all.2 h1, eventually_all.2 h2]
      with t ht ht1 ht2
    exact ⟨ht, ht1, ht2⟩
  refine ⟨δ, hδ, (hev.prod_mk hev).mono fun p ⟨⟨ht, htχ, htρ⟩, ⟨hs, hsχ, hsρ⟩⟩
    B B' hB hB' hBd hBd' => ?_⟩
  set t := p.1
  set s := p.2
  have hρr : ∀ (r : ℝ) i, Continuous (ρ r i) := fun r i => by
    have h := (hρc i).comp (Continuous.prodMk_right (X := ℝ) (Y := M) r)
    simpa only [Function.comp_def] using h
  have hexp : ∀ (r : ℝ) (C : Form M), IsConnection C →
      l2Inner e ψ (matForm (N r) (starCurvature e C + G r C)) =
        ∫ x, ∑ i, (⟪ρ r i x, C i x⟫ + ⟪χ r i x, ⁅C (i + 1) x, C (i + 2) x⁆ + G r C i x⟫)
          ∂Manifold.frameVolume e.toFun := fun r C hC =>
    l2Inner_matForm_starCurvature_add (T := N r) (ψ := ψ) (C := C) (g := G r C) (hχ r)
      (hρr r) hC (hGc r C hC)
  rw [hexp t B hB, hexp s B' hB', ← integral_sub (Continuous.integrable_of_hasCompactSupport
      ?_ (HasCompactSupport.of_compactSpace _)) (Continuous.integrable_of_hasCompactSupport
      ?_ (HasCompactSupport.of_compactSpace _)), ← Real.norm_eq_abs]
  rotate_left
  · exact continuous_finsetSum _ fun i _ => (hρr t i).inner
      (hB i).1.continuous |>.add (((hχ t i).1.continuous).inner (by
        have h := hGc t B hB i
        have h1 := (hB (i + 1)).1.continuous
        have h2 := (hB (i + 2)).1.continuous
        simp only [Ring.lie_def]; fun_prop))
  · exact continuous_finsetSum _ fun i _ => (hρr s i).inner
      (hB' i).1.continuous |>.add (((hχ s i).1.continuous).inner (by
        have h := hGc s B' hB' i
        have h1 := (hB' (i + 1)).1.continuous
        have h2 := (hB' (i + 2)).1.continuous
        simp only [Ring.lie_def]; fun_prop))
  refine (norm_integral_le_of_norm_le_const (C := 3 * K * δ) (ae_of_all _ fun x => ?_)).trans ?_
  swap
  · have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 3 * vol * K + 1)).1
      (min_le_right 1 (ε / (3 * vol * K + 1)))
    nlinarith
  rw [← Finset.sum_sub_distrib]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum (g := fun _ => K * δ) fun i _ => ?_)).trans_eq
    (by simp; ring)
  have hin : ∀ a a' c c' : ℍ[ℝ], |⟪a, c⟫ - ⟪a', c'⟫| ≤ ‖a - a'‖ * ‖c‖ + ‖a'‖ * ‖c - c'‖ :=
    fun a a' c c' => by
      rw [show ⟪a, c⟫ - ⟪a', c'⟫ = ⟪a - a', c⟫ + ⟪a', c - c'⟫ by
        rw [inner_sub_left, inner_sub_right]; ring]
      exact (abs_add_le _ _).trans
        (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))
  have hd1 : δ ≤ 1 := min_le_left _ _
  have hBR : ∀ {C : Form M}, (∀ i x, ‖C i x - β' i x‖ ≤ δ) → ∀ j, ‖C j x‖ ≤ R := fun {C} hC j => by
    linarith [norm_le_norm_add_norm_sub' (C j x) (β' j x), hC j x,
      ((hBβ j x trivial).trans (le_abs_self _)).trans
        (Finset.single_le_sum (fun k _ => abs_nonneg (Bβ k)) (Finset.mem_univ j))]
  have hBB : ∀ j, ‖B j x - B' j x‖ ≤ 2 * δ := fun j => by
    linarith [norm_sub_le_norm_sub_add_norm_sub (B j x) (β' j x) (B' j x), hBd j x, hBd' j x,
      norm_sub_rev (β' j x) (B' j x)]
  have hχρ : ‖χ t i x - χ s i x‖ ≤ 2 * δ ∧ ‖ρ t i x - ρ s i x‖ ≤ 2 * δ ∧
      ‖χ s i x‖ ≤ S ∧ ‖ρ s i x‖ ≤ S := by
    have h1 := htχ i x
    have h2 := hsχ i x
    have h3 := htρ i x
    have h4 := hsρ i x
    rw [dist_eq_norm] at h1 h2 h3 h4
    have hb := Finset.single_le_sum (f := fun k => |Bχ k| + |Bρ k|) (fun k _ => by positivity)
      (Finset.mem_univ i)
    refine ⟨?_, ?_, ?_, ?_⟩
    · linarith [norm_sub_le_norm_sub_add_norm_sub (χ t i x) (χ t₀ i x) (χ s i x),
        norm_sub_rev (χ t i x) (χ t₀ i x)]
    · linarith [norm_sub_le_norm_sub_add_norm_sub (ρ t i x) (ρ t₀ i x) (ρ s i x),
        norm_sub_rev (ρ t i x) (ρ t₀ i x)]
    · linarith [norm_le_norm_add_norm_sub' (χ s i x) (χ t₀ i x), norm_sub_rev (χ s i x) (χ t₀ i x),
        (hBχ i x trivial).trans (le_abs_self _), abs_nonneg (Bρ i)]
    · linarith [norm_le_norm_add_norm_sub' (ρ s i x) (ρ t₀ i x), norm_sub_rev (ρ s i x) (ρ t₀ i x),
        (hBρ i x trivial).trans (le_abs_self _), abs_nonneg (Bχ i)]
  have hlie : ∀ u w : ℍ[ℝ], ‖⁅u, w⁆‖ ≤ 2 * ‖u‖ * ‖w‖ := fun u w => by
    rw [Ring.lie_def]
    exact (norm_sub_le _ _).trans_eq (by rw [norm_mul, norm_mul]; ring)
  have hB1 := hBR hBd
  have hB1' := hBR hBd'
  have hV : ‖⁅B (i + 1) x, B (i + 2) x⁆ + G t B i x‖ ≤ 2 * R ^ 2 + |L| := by
    refine (norm_add_le _ _).trans (add_le_add ((hlie _ _).trans ?_)
      ((hG.bound t B hB i x).trans (le_abs_self L)))
    nlinarith [mul_le_mul (hB1 (i + 1)) (hB1 (i + 2)) (norm_nonneg _) hR]
  have hVV : ‖⁅B (i + 1) x, B (i + 2) x⁆ + G t B i x -
      (⁅B' (i + 1) x, B' (i + 2) x⁆ + G s B' i x)‖ ≤ (8 * R + 4 * |L|) * δ := by
    have hg := hG.lipschitz t s B' (B + (-1 : ℝ) • B') (2 * δ) hB' (hB.add (hB'.smul _))
      (by positivity) (fun j y => by
        simp only [Pi.add_apply, Pi.smul_apply]
        rw [neg_one_smul, ← sub_eq_add_neg]
        linarith [norm_sub_le_norm_sub_add_norm_sub (B j y) (β' j y) (B' j y), hBd j y, hBd' j y,
          norm_sub_rev (β' j y) (B' j y)]) i x
    rw [show B' + (B + (-1 : ℝ) • B') = B by module] at hg
    have hts : |t - s| ≤ 2 * δ := by
      rw [Real.dist_eq] at ht hs
      linarith [abs_sub_le t t₀ s, abs_sub_comm t₀ s]
    have h1 : ‖⁅B (i + 1) x, B (i + 2) x⁆ - ⁅B' (i + 1) x, B' (i + 2) x⁆‖ ≤ 8 * R * δ := by
      rw [show ⁅B (i + 1) x, B (i + 2) x⁆ - ⁅B' (i + 1) x, B' (i + 2) x⁆ =
        ⁅B (i + 1) x - B' (i + 1) x, B (i + 2) x⁆ + ⁅B' (i + 1) x, B (i + 2) x - B' (i + 2) x⁆ by
          simp only [Ring.lie_def]; noncomm_ring]
      refine (norm_add_le _ _).trans ((add_le_add (hlie _ _) (hlie _ _)).trans ?_)
      nlinarith [mul_le_mul (hBB (i + 1)) (hB1 (i + 2)) (norm_nonneg _) (by linarith : 0 ≤ 2 * δ),
        mul_le_mul (hB1' (i + 1)) (hBB (i + 2)) (norm_nonneg _) hR]
    rw [add_sub_add_comm]
    refine (norm_add_le _ _).trans ?_
    have h2 : L * (|t - s| + 2 * δ) ≤ |L| * (4 * δ) :=
      mul_le_mul (le_abs_self L) (by linarith) (by positivity) (abs_nonneg L)
    linarith
  rw [Real.norm_eq_abs, add_sub_add_comm]
  refine (abs_add_le _ _).trans ((add_le_add (hin _ _ _ _) (hin _ _ _ _)).trans ?_)
  obtain ⟨hχd, hρd, hχS, hρS⟩ := hχρ
  have h1 := mul_le_mul hρd (hB1 i) (norm_nonneg _) (by linarith : 0 ≤ 2 * δ)
  have h2 := mul_le_mul hρS (hBB i) (norm_nonneg _) hS
  have h3 := mul_le_mul hχd hV (norm_nonneg _) (by linarith : 0 ≤ 2 * δ)
  have h4 := mul_le_mul hχS hVV (norm_nonneg _) hS
  have h5 : K * δ = 2 * δ * R + S * (2 * δ) + 2 * δ * (2 * R ^ 2 + |L|) +
      S * ((8 * R + 4 * |L|) * δ) := by simp only [K]; ring
  linarith

end FarTopology.InstantonClosed

end
