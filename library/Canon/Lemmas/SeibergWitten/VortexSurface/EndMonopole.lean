/-
Approximate trajectories that are monopoles at both ends.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ConstantEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.ErrorDecay
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyEstimate
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowSum
import Canon.Lemmas.SeibergWitten.VortexSurface.UniformRules

/-!
# Approximate trajectories with monopoles at the ends

Let an approximate solution of the Seiberg-Witten equations on the product of the line with a
three-manifold be constant for large times, as well as the perturbation, and let it satisfy uniform
estimates. Then there are monopoles near both ends, and a small variation makes it constant and
equal to them for large times. The uniform estimates persist.

## Main result

* `SeibergWitten.VortexSurface.exists_endVariation`: the variation.
-/

open MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- Monopoles solve the equations on the product. -/
theorem pathError_eq_zero_of_isMonopole {w : Y → Fin 3 → ℝ} {x : MonopoleFloer.Field Y}
    (hx : FurtherProofs.MonopoleKnot.IsMonopole he u (fun _ => (w, 0)) x) (t : ℝ) (y : Y) :
    pathError he u (fun _ => w) (fun _ y => imQ (x.1 y)) (fun _ => x.2) t y = 0 := by
  have h1 : transversePart (fun y => imQ (x.1 y)) x.2 = x :=
    Prod.ext (funext fun y => funext fun i => by fin_cases i <;> rfl) rfl
  have h2 : (fun y => (imQ (x.1 y)).re / 2) = 0 := funext fun y => zero_div 2
  have h3 := pathError_const (he := he) (u := u) (A := fun y => imQ (x.1 y)) (φ := x.2) (v := w)
    (b := 0) (r := 1) (imQCLM.contMDiff.comp hx.smooth.1)
  simp only [one_smul, Pi.zero_apply, sub_zero] at h3
  have h4 : perturbation w 0 1 = fun _ => (w, 0) := by
    funext z
    simp [perturbation]
  rw [congrFun (pathError_const_apply t) y, h3, h1, h2, h4, hx.gradient_eq_zero,
    orbitDirection_zero, add_zero, Prod.mk_zero_zero, map_zero]
  rfl

section Ends

variable {S τ ρ : ℝ} {v w m : ℝ → Y → Fin 3 → ℝ} {χ : ℝ → Y → ℝ} {A φ : ℝ → Y → ℍ[ℝ]}
  (hend : ∀ s ∈ ({-1, 1} : Set ℝ), ∀ t, S ≤ t → w (s * t) = w (s * S) ∧ v (s * t) = v (s * S) ∧
    m (s * t) = m (s * S) ∧ χ (s * t) = χ (s * S) ∧ A (s * t) = A (s * S) ∧ φ (s * t) = φ (s * S))
  {s : ℝ} (hs : s ∈ ({-1, 1} : Set ℝ))

include hend hs

/-- The error at the ends. -/
theorem pathError_end {t : ℝ} (ht : S < t) (t' : ℝ) :
    pathError he u w A φ (s * t) =
      pathError he u (fun _ => w (s * S)) (fun _ => A (s * S)) (fun _ => φ (s * S)) t' := by
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h1 (y : Y) : ∀ᶠ p : ℝ × Y in 𝓝 (s * t, y), S < s * p.1 :=
    (isOpen_lt continuous_const (continuous_const.mul continuous_fst)).mem_nhds
      (show S < s * (s * t) by rwa [← mul_assoc, hs2, one_mul])
  rw [pathError_const_apply t', ← pathError_const_apply (s * t)]
  funext y
  rw [pathError_eq_of_eq (hend s hs t ht.le).1]
  refine pathError_congr ?_ ?_ <;> filter_upwards [h1 y] with p hp <;>
    have h2 := hend s hs _ hp.le <;> rw [← mul_assoc, hs2, one_mul] at h2
  exacts [congrFun h2.2.2.2.2.1 p.2, congrFun h2.2.2.2.2.2 p.2]

variable [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **Uniform estimates at the ends.** -/
theorem IsUniformlyOnto.of_end (h : IsUniformlyOnto he u v m τ ρ χ A φ) :
    IsUniformlyOnto he u (fun _ => v (s * S)) (fun _ => m (s * S)) τ ρ (fun _ => χ (s * S))
      (fun _ => A (s * S)) fun _ => φ (s * S) := by
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h1 : Continuous fun y : Y => (s * S, y) := by fun_prop
  refine h.of_shift he (h.continuous_cutoff.comp (h1.comp continuous_snd))
    (h.continuous_plane.comp (h1.comp continuous_snd)) fun R => ⟨s * (S + R), fun t ht => ?_⟩
  have h2 : s * (S + R) + t = s * (S + R + s * t) := by linear_combination (-t) * hs2
  have h3 : S ≤ S + R + s * t := by
    have h4 := abs_le.1 ht
    rcases hs with rfl | rfl <;> linarith
  rw [h2]
  exact (hend s hs _ h3).2

end Ends

variable [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Paths that are constant for large times, on intervals. -/
theorem windowMean_end_le {E : Type*} [NormedAddCommGroup E]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ) {f g : ℝ → Y → E}
    {s S B : ℝ} (hs : s ∈ ({-1, 1} : Set ℝ)) (h : ∀ t, S < t → ∀ t', f (s * t) = g t')
    (hB : ∀ t, windowMean e f t ≤ B) : windowMean e g 0 ≤ B := by
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  refine le_trans (le_of_eq ?_) (hB (s * (S + 3 / 2) - 1 / 2 + 0))
  rw [← windowMean_comp_add he]
  refine congrArg Real.sqrt (setIntegral_congr_fun (measurableSet_Icc.prod .univ) fun p hp => ?_)
  have h1 : s * (S + 3 / 2) - 1 / 2 + p.1 = s * (S + 3 / 2 + s * (p.1 - 1 / 2)) := by
    linear_combination (1 / 2 - p.1) * hs2
  have h2 : S < S + 3 / 2 + s * (p.1 - 1 / 2) := by
    have h3 := hp.1.1
    have h4 := hp.1.2
    rcases hs with rfl | rfl <;> linarith
  simp only [h1, h _ h2 p.1]

/-- Quadratic bounds, in mean square on intervals. -/
private theorem windowMean_le_quadratic
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    {F G V W : ℝ → Y → SpinorPair} (hF : Continuous fun p : ℝ × Y => F p.1 p.2)
    (hG : Continuous fun p : ℝ × Y => G p.1 p.2) (hV : Continuous fun p : ℝ × Y => V p.1 p.2)
    (hW : Continuous fun p : ℝ × Y => W p.1 p.2)
    (h : ∀ t y, ‖F t y‖ ≤ ‖G t y‖ + 24 * (‖V t y‖ + ‖W t y‖) + 9 * (‖V t y‖ + ‖W t y‖) ^ 2)
    (s : ℝ) : windowMean e F s ≤ windowMean e G s + 24 * (windowMean e V s + windowMean e W s) +
      9 * (windowFour e V s + windowFour e W s) ^ 2 := by
  set X : ℝ → Y → ℝ := fun t y => ‖V t y‖ + ‖W t y‖
  have hX : Continuous fun p : ℝ × Y => X p.1 p.2 := hV.norm.add hW.norm
  have hX2 : Continuous fun p : ℝ × Y => ‖X p.1 p.2‖ ^ 2 := hX.norm.pow 2
  have h0 (t : ℝ) (y : Y) : ‖X t y‖ = ‖V t y‖ + ‖W t y‖ := Real.norm_of_nonneg (by positivity)
  have h1 := windowMean_le_add he hV hW hX zero_le_one zero_le_one (fun t y => by simp [h0]) s
  have h2 := windowFour_le_add he hV hW hX zero_le_one zero_le_one (fun t y => by simp [h0]) s
  have h3 := windowMean_le_add he (g := fun t y => ‖X t y‖ ^ 2)
    (h := fun t y => 24 * ‖X t y‖ + 9 * ‖X t y‖ ^ 2) (b := 24) (c := 9) hX hX2
    ((hX.norm.const_mul 24).add (hX2.const_mul 9)) (by norm_num) (by norm_num)
    (fun t y => by rw [Real.norm_of_nonneg (by positivity), norm_pow, norm_norm]) s
  have h4 := windowMean_le_add he (g := fun t y => 24 * ‖X t y‖ + 9 * ‖X t y‖ ^ 2) hG
    ((hX.norm.const_mul 24).add (hX2.const_mul 9)) hF zero_le_one zero_le_one (fun t y => by
      rw [one_mul, one_mul, Real.norm_of_nonneg (by positivity), h0]
      linarith [h t y]) s
  rw [windowMean_norm_sq] at h3
  rw [one_mul, one_mul] at h2
  have h5 : windowFour e X s ^ 2 ≤ (windowFour e V s + windowFour e W s) ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
  linarith

variable [ConnectedSpace Y] [T2Space Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- **Approximate trajectories that are monopoles at both ends.** -/
theorem exists_endVariation : ∃ N : ℝ, 1 ≤ N ∧ ∀ τ, 0 < τ → N * τ ≤ 1 → ∃ ρ₀ : ℝ,
    ∀ (ρ : ℝ) (v m w : ℝ → Y → Fin 3 → ℝ) (χ : ℝ → Y → ℝ) (A φ : ℝ → Y → ℍ[ℝ]), ρ₀ ≤ ρ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun p : ℝ × Y => v p.1 p.2) →
      (∀ t y, v t y ⬝ᵥ v t y = 1) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun p : ℝ × Y => w p.1 p.2) →
      (∀ s ∈ ({-1, 1} : Set ℝ), IsTame he u fun _ => (w (s * ρ ^ τ), 0)) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      (∀ s ∈ ({-1, 1} : Set ℝ), ∀ t, ρ ^ τ ≤ t → w (s * t) = w (s * ρ ^ τ) ∧
        v (s * t) = v (s * ρ ^ τ) ∧ m (s * t) = m (s * ρ ^ τ) ∧ χ (s * t) = χ (s * ρ ^ τ) ∧
        A (s * t) = A (s * ρ ^ τ) ∧ φ (s * t) = φ (s * ρ ^ τ)) →
      IsUniformlyOnto he u v m τ ρ χ A φ →
      (∀ t y, ‖A t y‖ ≤ ρ ^ (1 + τ) ∧ ‖φ t y‖ ≤ ρ ^ (1 + τ) ∧
        ‖pathError he u w A φ t y‖ ≤ ρ ^ (1 + τ)) →
      (∀ s, windowMean e (pathError he u w A φ) s ≤ ρ ^ (τ - 1)) →
      ∃ (V : ℝ → Y → SpinorPair) (x : ℝ → MonopoleFloer.Field Y) (A' φ' : ℝ → Y → ℍ[ℝ]),
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ (fun p : ℝ × Y => V p.1 p.2) ∧
        A' = (fun t y => A t y - 2 * star (V t y).fst) ∧ φ' = (fun t y => φ t y + (V t y).snd) ∧
        (∀ s ∈ ({-1, 1} : Set ℝ),
          FurtherProofs.MonopoleKnot.IsMonopole he u (fun _ => (w (s * ρ ^ τ), 0)) (x s) ∧
          MonopoleFloer.IsNondegenerate he u (fun _ => (w (s * ρ ^ τ), 0)) (blowUp e (x s)) ∧
          ∀ t, ρ ^ τ + 1 ≤ t → V (s * t) = V (s * (ρ ^ τ + 1)) ∧
            A' (s * t) = (fun y => imQ ((x s).1 y)) ∧ φ' (s * t) = (x s).2) ∧
        IsUniformlyOnto he u v m (N * τ) ρ χ A' φ' ∧
        pathMean e (pathError he u w A' φ') ≤ ρ ^ (N * τ - 1) ∧
        (∀ t y, ‖A' t y‖ ≤ ρ ^ (1 + N * τ) ∧ ‖φ' t y‖ ≤ ρ ^ (1 + N * τ) ∧
          ‖pathError he u w A' φ' t y‖ ≤ ρ ^ (1 + N * τ)) ∧
        (∀ t, windowMean e V t ≤ ρ ^ (N * τ - 1)) ∧ (∀ t y, ‖V t y‖ ≤ ρ ^ (1 / 2 + N * τ)) ∧
        IsSlowlySmall he u v m (N * τ) ρ χ V := by
  obtain ⟨N, hN, H⟩ := exists_isMonopole_of_isUniformlyOnto (he := he) hu hu0
  obtain ⟨M, hM, K⟩ := exists_isUniformlyOnto_add (he := he) hu hu0
  refine ⟨2 * M * (N + 1), by nlinarith, fun τ hτ hNτ => ?_⟩
  have hMN : (N + 1) * τ ≤ M * ((N + 1) * τ) := le_mul_of_one_le_left (by positivity) hM
  obtain ⟨ρ₁, H⟩ := H τ hτ (by nlinarith)
  obtain ⟨ρ₂, K⟩ := K ((N + 1) * τ) (by positivity) (by nlinarith)
  refine ⟨max (max ρ₁ ρ₂) (1000 ^ (1 / τ)), ?_⟩
  intro ρ v m w χ A φ hρ hv hv1 hw ht hA hφ hend h hAφ hE
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  have hρ1 : 1 ≤ ρ :=
    (Real.one_le_rpow (by norm_num) (by positivity)).trans ((le_max_right _ _).trans hρ)
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have hρτ : 1000 ≤ ρ ^ τ := by
    have h1 := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hρ) hτ.le
    rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hτ.ne', Real.rpow_one] at h1
  have key {K a c : ℝ} (hK : K ≤ 1000) (hac : a + τ ≤ c) : K * ρ ^ a ≤ ρ ^ c :=
    (mul_le_mul_of_nonneg_right (hK.trans hρτ) (by positivity)).trans
      ((Real.rpow_add hρ0 τ a).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith)))
  set S := ρ ^ τ
  have hS0 : 0 < S := by positivity
  -- the monopoles
  have hw0 (s : ℝ) : (fun (_ : ℝ) y => (0 : ℝ) • v (s * S) y - (-w (s * S)) y) =
      fun _ => w (s * S) := by
    funext _ y
    simp
  have hp (s : ℝ) : perturbation (v (s * S)) (-w (s * S)) 0 = fun _ => (w (s * S), 0) := by
    funext z
    simp only [perturbation, zero_mul, zero_sub, Pi.neg_apply, neg_neg]
  have H (s : ℝ) (hs : s ∈ ({-1, 1} : Set ℝ)) := H ρ 0 (v (s * S)) (-w (s * S)) (m (s * S))
    (χ (s * S)) (A (s * S)) (φ (s * S)) (((le_max_left _ _).trans (le_max_left _ _)).trans hρ)
    (IsSmoothFunctionFamily.contMDiff hv _) (hv1 _) (IsSmoothFunctionFamily.contMDiff hw _).neg
  simp only [hw0, hp] at H
  have H (s : ℝ) (hs : s ∈ ({-1, 1} : Set ℝ)) := H s hs (ht s hs)
    (IsSmoothFunctionFamily.contMDiff hA _) (IsSmoothFunctionFamily.contMDiff hφ _)
    (h.of_end hend hs) (fun y => ⟨(hAφ _ y).1, (hAφ _ y).2.1, by
      rw [← pathError_end hend hs (lt_add_one S)]
      exact (hAφ _ y).2.2⟩) le_rfl (by positivity)
    (windowMean_end_le he hs (fun t ht => pathError_end hend hs ht) hE)
  choose! V x hV hVx hx hx' hV1 hV2 hV3 using H
  -- the variation
  set W := endVariation S V
  have hW : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => W p.1 p.2 :=
    contMDiff_endVariation hV
  have hWs : IsSlowlySmall he u v m ((N + 1) * τ) ρ χ W :=
    IsSlowlySmall.endVariation hn.continuous hv.continuous h.continuous_plane h.continuous_cutoff
      hρ0 (by rw [show (N + 1) * τ - N * τ = τ by ring]; linarith) hS0.le hV
      (fun s hs t ht => ⟨(hend s hs t ht).2.1, (hend s hs t ht).2.2.1, (hend s hs t ht).2.2.2.1⟩)
      hV3
  have hWend {s t : ℝ} (hs : s ∈ ({-1, 1} : Set ℝ)) (ht : S + 1 ≤ t) : W (s * t) = V s := by
    have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    funext y
    refine (endVariation_eq hs (by rw [← mul_assoc, hs2]; linarith) y).trans ?_
    rw [← mul_assoc, hs2, Real.smoothTransition.one_of_one_le (by linarith), one_smul]
  set A' : ℝ → Y → ℍ[ℝ] := fun t y => A t y - 2 * star (W t y).fst
  set φ' : ℝ → Y → ℍ[ℝ] := fun t y => φ t y + (W t y).snd
  have hAend {s t : ℝ} (hs : s ∈ ({-1, 1} : Set ℝ)) (ht : S + 1 ≤ t) (y : Y) :
      A' (s * t) y = imQ ((x s).1 y) ∧ φ' (s * t) y = (x s).2 y := by
    have h1 := (hend s hs t (by linarith)).2.2.2.2
    simp only [A', φ', hWend hs ht, h1.1, h1.2]
    exact hVx s hs y
  -- the estimates
  have hB (l : List (Fin 4)) : ∃ B, ∀ t y, ‖pathDerivs e A l t y‖ ≤ B ∧
      ‖pathDerivs e φ l t y‖ ≤ B ∧ ‖pathDerivs e W l t y‖ ≤ B := by
    obtain ⟨B₁, h₁⟩ := exists_norm_pathDerivs_le he hA
      (fun s hs t ht y => congrFun (hend s hs t ht).2.2.2.2.1 y) l
    obtain ⟨B₂, h₂⟩ := exists_norm_pathDerivs_le he hφ
      (fun s hs t ht y => congrFun (hend s hs t ht).2.2.2.2.2 y) l
    obtain ⟨B₃, h₃⟩ := exists_norm_pathDerivs_le he hW (R := S + 1)
      (fun s hs t ht y => by rw [hWend hs ht, hWend hs le_rfl]) l
    exact ⟨max B₁ (max B₂ B₃), fun t y => ⟨(h₁ t y).trans (le_max_left _ _),
      ((h₂ t y).trans (le_max_left _ _)).trans (le_max_right _ _),
      ((h₃ t y).trans (le_max_right _ _)).trans (le_max_right _ _)⟩⟩
  have hK := K ρ v m χ A φ W (((le_max_right _ _).trans (le_max_left _ _)).trans hρ) hv hv1 hA hφ hW
    hB (h.mono (by nlinarith) hρ1) hWs
  have hE' (t : ℝ) (y : Y) : ∃ s ∈ ({-1, 1} : Set ℝ),
      ‖pathError he u w A' φ' t y‖ ≤ ‖pathError he u w A φ t y‖ + 24 * ‖V s y‖ + 9 * ‖V s y‖ ^ 2 ∧
      (S + 1 < |t| → pathError he u w A' φ' t y = 0) := by
    obtain ⟨s, hs, hst⟩ : ∃ s ∈ ({-1, 1} : Set ℝ), s * t = |t| := by
      rcases le_total 0 t with h | h
      · exact ⟨1, by simp, by rw [one_mul, abs_of_nonneg h]⟩
      · exact ⟨-1, by simp, by rw [neg_one_mul, abs_of_nonpos h]⟩
    have h1 := norm_pathError_endVariation_le hV hn1 hA hφ hS0 (w := w) hs
      (hst.symm ▸ abs_nonneg t) (fun t ht => ⟨(hend s hs t ht).1, (hend s hs t ht).2.2.2.2⟩)
        (fun t y => by
          simp only [(hVx s hs _).1, (hVx s hs _).2]
          exact pathError_eq_zero_of_isMonopole (hx s hs) t y) y rfl
    rw [hst] at h1
    exact ⟨s, hs, h1⟩
  have hF := (contMDiff_pathError (he := he) hu hu0 hA hφ hw).continuous
  have hF' := (contMDiff_pathError (he := he) (A := A') (φ := φ') hu hu0
    (contMDiff_sub_two_mul_star_fst hA hW) (contMDiff_add_snd hφ hW) hw).continuous
  have hVc {s : ℝ} (hs : s ∈ ({-1, 1} : Set ℝ)) : Continuous fun p : ℝ × Y => V s p.2 :=
    (hV s hs).continuous.comp continuous_snd
  have hVm {s : ℝ} (hs : s ∈ ({-1, 1} : Set ℝ)) (t : ℝ) :
      windowMean e (fun _ => V s) t ≤ ρ ^ (N * τ - 1) := by
    rw [windowMean_const he (hV s hs).continuous, ← windowMean_const he (hV s hs).continuous 0]
    exact hV1 s hs
  have h1s : (1 : ℝ) ∈ ({-1, 1} : Set ℝ) := by simp
  have h2s : (-1 : ℝ) ∈ ({-1, 1} : Set ℝ) := by simp
  have hmean (t : ℝ) : windowMean e (pathError he u w A' φ') t ≤
      85 * ρ ^ (2 * (N * τ) - 1) := by
    have h1 := windowMean_le_quadratic he (V := fun _ => V 1) (W := fun _ => V (-1)) hF' hF
      (hVc h1s) (hVc h2s) (fun t y => by
        obtain ⟨s, hs, h1, -⟩ := hE' t y
        have h2 : ‖V s y‖ ≤ ‖V 1 y‖ + ‖V (-1) y‖ := by
          rcases hs with rfl | rfl
          exacts [le_add_of_nonneg_left (norm_nonneg _), le_add_of_nonneg_right (norm_nonneg _)]
        have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
        linarith) t
    have h2 : (windowFour e (fun _ => V 1) t + windowFour e (fun _ => V (-1)) t) ^ 2 ≤
        4 * ρ ^ (2 * (N * τ) - 1) := by
      have h3 : 0 ≤ windowFour e (fun _ => V 1) t + windowFour e (fun _ => V (-1)) t :=
        add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      refine (pow_le_pow_left₀ h3 (add_le_add (hV3 1 h1s t).1 (hV3 (-1) h2s t).1) 2).trans_eq ?_
      rw [← two_mul, mul_pow, ← Real.rpow_natCast (ρ ^ _), ← Real.rpow_mul hρ0.le]
      ring_nf
    have h3 : ρ ^ (τ - 1) ≤ ρ ^ (2 * (N * τ) - 1) :=
      Real.rpow_le_rpow_of_exponent_le hρ1 (by nlinarith)
    have h4 : ρ ^ (N * τ - 1) ≤ ρ ^ (2 * (N * τ) - 1) :=
      Real.rpow_le_rpow_of_exponent_le hρ1 (by nlinarith)
    linarith [hE t, hVm h1s t, hVm h2s t]
  have hpath : pathMean e (pathError he u w A' φ') ≤
      ρ ^ (2 * M * (N + 1) * τ - 1) := by
    obtain ⟨n, hn1, hn2⟩ : ∃ n : ℕ, S + 1 ≤ n ∧ (n : ℝ) ≤ 3 * S :=
      ⟨⌈S + 1⌉₊, Nat.le_ceil _, by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ S + 1)]⟩
    have h1 := pathMean_le_of_windowMean_le he hF' (n := n) (fun t y ht => by
      obtain ⟨s, -, -, h⟩ := hE' t y
      exact h (hn1.trans_lt ht)) hmean
    have h2 : √(2 * n) ≤ 6 * S := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    have h3 : S * ρ ^ (2 * (N * τ) - 1) = ρ ^ (τ + (2 * (N * τ) - 1)) :=
      (Real.rpow_add hρ0 _ _).symm
    have h4 := key (K := 510) (by norm_num)
      (show τ + (2 * (N * τ) - 1) + τ ≤ 2 * M * (N + 1) * τ - 1 by linarith)
    rw [← h3] at h4
    have h5 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 85 * ρ ^ (2 * (N * τ) - 1))
    linarith
  have hWn (t : ℝ) (y : Y) : ‖W t y‖ ≤ 2 * ρ ^ (1 / 2 + N * τ) := by
    have h1 : ‖W t y‖ ≤ ‖V 1 y‖ + ‖V (-1) y‖ := norm_endVariation_le t y
    linarith [hV2 1 h1s y, hV2 (-1) h2s y]
  have h1 : ρ ^ (1 / 2 + N * τ) ≤ ρ ^ (1 + 2 * (N * τ)) :=
    Real.rpow_le_rpow_of_exponent_le hρ1 (by nlinarith)
  have h2 : ρ ^ (1 + τ) ≤ ρ ^ (1 + 2 * (N * τ)) :=
    Real.rpow_le_rpow_of_exponent_le hρ1 (by nlinarith)
  have h3 := key (K := 34) (by norm_num)
    (show 1 + 2 * (N * τ) + τ ≤ 1 + 2 * M * (N + 1) * τ by linarith)
  have h4 : 0 ≤ ρ ^ (1 + 2 * (N * τ)) := by positivity
  have h5 : 0 ≤ M * ((N + 1) * τ) := by positivity
  refine ⟨W, x, A', φ', hW, rfl, rfl, fun s hs => ⟨hx s hs, hx' s hs, fun t ht =>
    ⟨(hWend hs ht).trans (hWend hs le_rfl).symm, funext fun y => (hAend hs ht y).1,
      funext fun y => (hAend hs ht y).2⟩⟩, hK.mono (by linarith) hρ1, hpath,
    fun t y => ⟨?_, ?_, ?_⟩, fun t => ?_,
    fun t y => (hWn t y).trans (key (by norm_num) (by linarith)), hWs.mono (by linarith) hρ1⟩
  · have h5 : ‖A' t y‖ ≤ ‖A t y‖ + 2 * ‖W t y‖ := by
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
      rw [two_mul, two_mul]
      refine (norm_add_le _ _).trans ?_
      rw [norm_star]
      exact add_le_add (WithLp.norm_fst_le _ _) (WithLp.norm_fst_le _ _)
    linarith [hWn t y, (hAφ t y).1]
  · have h5 : ‖φ' t y‖ ≤ ‖φ t y‖ + ‖W t y‖ :=
      (norm_add_le _ _).trans (add_le_add le_rfl (WithLp.norm_snd_le _ _))
    linarith [hWn t y, (hAφ t y).2.1]
  · obtain ⟨s, hs, h5, -⟩ := hE' t y
    have h6 := hV2 s hs y
    have h7 := pow_le_pow_left₀ (norm_nonneg _) h6 2
    rw [← Real.rpow_natCast (ρ ^ _), ← Real.rpow_mul hρ0.le,
      show (1 / 2 + N * τ) * (2 : ℕ) = 1 + 2 * (N * τ) by push_cast; ring] at h7
    linarith [(hAφ t y).2.2]
  · have h5 := windowMean_le_add he (f := fun _ => V 1) (g := fun _ => V (-1)) (hVc h1s) (hVc h2s)
      hW.continuous zero_le_one zero_le_one (fun t y => by
        rw [one_mul, one_mul]
        exact norm_endVariation_le t y) t
    have h6 := key (K := 2) (by norm_num)
      (show N * τ - 1 + τ ≤ 2 * M * (N + 1) * τ - 1 by nlinarith)
    linarith [hVm h1s t, hVm h2s t]

end SeibergWitten.VortexSurface
