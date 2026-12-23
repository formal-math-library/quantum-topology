/-
The mass of a solution with a large perturbation near a time of bounded energy.
-/
import Canon.Lemmas.SeibergWitten.LargeField.Bounds
import Canon.Lemmas.SeibergWitten.LargeField.MassTransport
import Canon.Lemmas.SeibergWitten.LargeField.SlabDerivative

/-!
# The mass near a time of bounded energy

Let `(a, φ)` be a solution with the perturbation `r v - b` on the cylinder over a closed
three-manifold, with energy at most `D r` on pieces of length one, and let `l` be a one-form with
`l · v > 0`.  The mass of a piece of length one, the integral of `r (1 - |α|²)`, is comparable with
the integral of `-l · ⋆F`, and the latter varies slowly.  So if it is bounded at one time, up to the
root of the mass, then the mass grows at most like a power of the distance to this time.  A cut-off
restricts all integrals to a part of the manifold.

## Main results

* `SeibergWitten.LargeField.exists_integral_mul_le_of_energy`,
  `SeibergWitten.LargeField.exists_integral_le_of_energy`: the bound of the mass.
-/

open scoped Manifold ContDiff RealInnerProductSpace Matrix
open Set Quaternion Manifold MeasureTheory FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

/-- **A bound for functions on the line** that are bounded by the root of their means. -/
theorem exists_forall_le_mul_pow {C : ℝ} (hC : 1 ≤ C) : ∃ K, 0 < K ∧ ∀ (M X X' : ℝ → ℝ) (t₀ : ℝ),
    (∀ s, 0 ≤ M s) → BddAbove (range M) → (∀ s, HasDerivAt X (X' s) s) →
    (∀ s, |X' s| ≤ C * √(M (s - 1) + M s + M (s + 1) + C)) →
    |X t₀| ≤ C * √(M (t₀ - 1) + M t₀ + M (t₀ + 1) + C) →
    (∀ s, M s ≤ C * (|X s| + √(M (s - 1) + M s + M (s + 1) + C))) →
    ∀ s, M s ≤ K * (1 + |s - t₀|) ^ 4 := by
  refine ⟨4 * C ^ 4 * (33 + C) + 1, by positivity, fun M X X' t₀ hM ⟨B, hB⟩ hX hX' h0 h s => ?_⟩
  set d : ℝ → ℝ := fun s => 1 + |s - t₀|
  have hd (s : ℝ) : 1 ≤ d s := le_add_of_nonneg_right (abs_nonneg _)
  set Q := ⨆ s, M s / d s ^ 4
  have hbdd : BddAbove (range fun s => M s / d s ^ 4) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact (div_le_self (hM s) (one_le_pow₀ (hd s))).trans (hB ⟨s, rfl⟩)
  have hQ (s : ℝ) : M s ≤ Q * d s ^ 4 := by
    rw [← div_le_iff₀ (by have := hd s; positivity)]
    exact le_ciSup hbdd s
  have hQ0 : 0 ≤ Q := (div_nonneg (hM 0) (by have := hd 0; positivity)).trans (le_ciSup hbdd 0)
  have hQ1 (s t : ℝ) (ht : |t - s| ≤ 1) : M t ≤ 16 * Q * d s ^ 4 := by
    have h1 : d t ≤ 2 * d s := by
      have h2 := abs_add_le (t - s) (s - t₀)
      rw [sub_add_sub_cancel] at h2
      linarith [hd s, show d t = 1 + |t - t₀| from rfl, show d s = 1 + |s - t₀| from rfl]
    have h2 := pow_le_pow_left₀ (zero_le_one.trans (hd t)) h1 4
    refine (hQ t).trans ((mul_le_mul_of_nonneg_left h2 hQ0).trans_eq ?_)
    ring
  set R := √(33 * Q + C)
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hR (s : ℝ) : √(M (s - 1) + M s + M (s + 1) + C) ≤ R * d s ^ 2 := by
    have h1 : M (s - 1) + M s + M (s + 1) + C ≤ (33 * Q + C) * (d s ^ 2) ^ 2 := by
      have h2 : C ≤ C * d s ^ 4 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ (hd s))
      have h3 := hQ1 s (s - 1) (by simp)
      have h4 := hQ1 s (s + 1) (by simp)
      linarith [hQ s]
    refine (Real.sqrt_le_sqrt h1).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (sq_nonneg _)]
  have hXs (s : ℝ) : |X s| ≤ C * R * d s ^ 3 := by
    have h1 : ∀ t ∈ uIcc t₀ s, ‖X' t‖ ≤ C * R * d s ^ 2 := fun t ht => by
      have h2 : d t ≤ d s := by
        have h3 := abs_sub_left_of_mem_uIcc ht
        exact add_le_add_right h3 1
      refine (hX' t).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ((hR t).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans (hd t)) h2 2) hR0)) (by linarith)
    have h2 := (convex_uIcc t₀ s).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (hX t).hasDerivWithinAt) h1 left_mem_uIcc right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h2
    have h3 : |X t₀| ≤ C * R := by
      refine h0.trans (mul_le_mul_of_nonneg_left ((hR t₀).trans_eq ?_) (by linarith))
      simp [d]
    have h4 := abs_sub_abs_le_abs_sub (X s) (X t₀)
    have h5 : d s ^ 3 = d s ^ 2 + d s ^ 2 * |s - t₀| := by
      simp only [d]
      ring
    have h6 : C * R * 1 ≤ C * R * d s ^ 2 :=
      mul_le_mul_of_nonneg_left (one_le_pow₀ (hd s)) (by positivity)
    rw [h5]
    linarith
  have hQ2 : Q ≤ 2 * C ^ 2 * R := ciSup_le fun s => by
    have h1 := hd s
    rw [div_le_iff₀ (by positivity)]
    have h2 : d s ^ 3 ≤ d s ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    have h3 : d s ^ 2 ≤ d s ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    have h4 := mul_le_mul_of_nonneg_left (add_le_add (hXs s) (hR s)) (by linarith : 0 ≤ C)
    have h5 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ C * (C * R))
    have h6 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ C * R)
    have h7 : C * R * d s ^ 4 ≤ C * (C * R * d s ^ 4) :=
      le_mul_of_one_le_left (by positivity) hC
    linarith [h s]
  have hQ3 : Q ≤ 4 * C ^ 4 * (33 + C) + 1 := by
    rcases le_total Q 1 with h1 | h1
    · have : 0 ≤ 4 * C ^ 4 * (33 + C) := by positivity
      linarith
    · have h2 := pow_le_pow_left₀ hQ0 hQ2 2
      have h3 : R ^ 2 = 33 * Q + C := Real.sq_sqrt (by positivity)
      have h4 : Q * Q ≤ 4 * C ^ 4 * (33 + C) * Q := by
        have h5 : C ≤ C * Q := le_mul_of_one_le_right (by linarith) h1
        have h6 : 4 * C ^ 4 * (33 * Q + C) ≤ 4 * C ^ 4 * (33 * Q + C * Q) := by gcongr
        rw [mul_pow, h3] at h2
        linarith
      linarith [le_of_mul_le_mul_right h4 (by linarith)]
  exact (hQ s).trans (mul_le_mul_of_nonneg_right hQ3 (by have := hd s; positivity))

/-- **The mass density** of a solution at a point, by the component of the curvature along a field
`l` with `l · v ≥ c`: `A` is the derivative of the connection in the time. -/
theorem div_two_mul_le_neg_dotProduct_add {v n l A F b : Fin 3 → ℝ} {φ : ℍ[ℝ]} {r κ c L B : ℝ}
    (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1) (hr : 0 < r) (hκ : 0 < κ) (hκr : κ ≤ r) (hc : 0 < c)
    (hlv : c ≤ l ⬝ᵥ v) (hL : ‖imQ l‖ ≤ L) (hb : ‖imQ b‖ ≤ B) (hφ : ‖φ‖ ≤ 2)
    (hβ : r * ‖betaPart v n φ‖ ^ 2 ≤ κ * (1 - ‖alphaPart v n φ‖ ^ 2 + κ / r))
    (h : ∀ k, A k = -F k + r * (spinorVector n φ k - v k) + b k) :
    c / 2 * (r * (1 - ‖alphaPart v n φ‖ ^ 2)) ≤
      -(l ⬝ᵥ F) + L * ‖imQ A‖ + (L * (B + 2 * κ) + c * κ / 2 + 72 * L ^ 2 * κ / c) := by
  have h1 := (abs_le.1 (abs_dotProduct_add_le hv hn hr hκ hκr hL hb hφ hβ h)).2
  set m := r * |1 - ‖alphaPart v n φ‖ ^ 2|
  set β := ‖betaPart v n φ‖
  have h2 : r * (1 - ‖alphaPart v n φ‖ ^ 2) ≤ m := mul_le_mul_of_nonneg_left (le_abs_self _) hr.le
  have h3 : (r * β) ^ 2 ≤ κ * (m + κ) := by
    have h4 := mul_le_mul_of_nonneg_left hβ hr.le
    have h5 (a : ℝ) : r * (κ * (a + κ / r)) = κ * (r * a + κ) := by field_simp
    rw [h5] at h4
    linarith [mul_le_mul_of_nonneg_left h2 hκ.le]
  have h4 : 12 * L * (r * β) ≤ c / 2 * (m + κ) + 72 * L ^ 2 * κ / c := by
    have h8 : 0 ≤ c / (2 * κ) * (r * β - 12 * L * κ / c) ^ 2 := by positivity
    have h9 : c / (2 * κ) * (r * β - 12 * L * κ / c) ^ 2 =
        c / (2 * κ) * (r * β) ^ 2 - 12 * L * (r * β) + 72 * L ^ 2 * κ / c := by
      field_simp
      ring
    have h10 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ c / (2 * κ))
    have h11 : c / (2 * κ) * (κ * (m + κ)) = c / 2 * (m + κ) := by
      field_simp
    linarith
  have h5 := mul_le_mul_of_nonneg_right hlv
    (mul_nonneg hr.le (abs_nonneg (1 - ‖alphaPart v n φ‖ ^ 2)))
  have h6 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ c / 2)
  linarith

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b l : Y → Fin 3 → ℝ} [CompactSpace Y] [T2Space Y]
  [MeasurableSpace Y] [BorelSpace Y] {U : Set Y} {ζ : Y → ℝ}

variable (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)

include hdir hn hv hb in
/-- **The mass near a time of bounded energy**, on a part of the manifold: it grows at most like a
power of the distance. -/
theorem exists_integral_mul_le_of_energy (hU : IsOpen U)
    (hζ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ ζ) (hζ0 : ∀ y, 0 ≤ ζ y) (hζU : tsupport ζ ⊆ U)
    (hvU : ∀ y ∈ U, v y ⬝ᵥ v y = 1)
    (hv0 : ∀ y ∈ U, FrameHodge.codifferential he (fun k x => v x k) y = 0)
    (hb0 : ∀ y ∈ U, FrameHodge.codifferential he (fun k x => b x k) y = 0)
    (hl : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ l) {c κ : ℝ} (hc : 0 < c)
    (hlv : ∀ y ∈ U, c ≤ l y ⬝ᵥ v y) (hκ : 0 < κ) (D Λ : ℝ) :
    ∃ C, 0 < C ∧ ∀ r, C ≤ r → ∀ z, MonopoleFloer.IsSmoothFamily z →
      (∀ t, ∀ y ∈ U, IsPathAt he u v b r z t y) →
      (∀ t, ∀ y ∈ U, ‖(z t).2 y‖ ^ 2 ≤ 1 + κ / r) →
      (∀ t, ∀ y ∈ U, r * ‖betaPath he u v z t y‖ ^ 2 ≤
        κ * (1 - ‖alphaPath he u v z t y‖ ^ 2 + κ / r)) →
      (∀ s, ∫ t in s..(s + 1), ∫ y in U, (‖imQ fun k => deriv (fun s => (z s).1 y k) t‖ ^ 2 +
        r * ‖deriv (fun s => (z s).2 y) t‖ ^ 2) ∂frameVolume e ≤ D * r) → ∀ t₀,
      |∫ t in t₀..(t₀ + 1), ∫ y in U, ζ y ^ 2 * (l y ⬝ᵥ MonopoleFloer.starCurvature he u (z t).1 y)
        ∂frameVolume e| ≤ Λ * √(Λ + ∫ t in (t₀ - 1)..(t₀ + 2), ∫ y in U,
          ζ y ^ 2 * (r * (1 - ‖alphaPath he u v z t y‖ ^ 2)) ∂frameVolume e) → ∀ s,
      ∫ t in s..(s + 1), ∫ y in U, ζ y ^ 2 * (r * (1 - ‖alphaPath he u v z t y‖ ^ 2))
        ∂frameVolume e ≤ C * (1 + |s - t₀|) ^ 4 := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_integral_mul_norm_deriv_le_of_forall (he := he) hdir hn hv hb hU hζ
    hζ0 hζU hvU hv0 hb0 D κ
  obtain ⟨Z, hZ, h₃⟩ := exists_norm_le_of_continuous fun _ : Fin 1 => hζ.continuous
  obtain ⟨Z', hZ', h₄⟩ := exists_norm_le_of_continuous fun i : Fin 3 =>
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hζ).continuous
  obtain ⟨K₂, hK₂, h₂⟩ := exists_abs_slabIntegral_frameCurl_le (he := he) (U := U) hl (Z + Z')
  obtain ⟨L, hL, h₅⟩ := exists_norm_le_of_continuous
    fun _ : Fin 1 => (imQCLM.contMDiff.comp hl).continuous
  obtain ⟨B, hB, h₇⟩ := exists_norm_le_of_continuous
    fun _ : Fin 1 => (imQCLM.contMDiff.comp hb).continuous
  set V := (frameVolume e).real U
  have hV : 0 ≤ V := measureReal_nonneg
  set C₂ := L * (B + 2 * κ) + c * κ / 2 + 72 * L ^ 2 * κ / c
  set m₀ := κ * (Z ^ 2 * V)
  set E := 1 + L * Z * C₁ + C₂ * (Z ^ 2 * V)
  have hC₂ : 0 ≤ C₂ := by positivity
  have hm₀ : 0 ≤ m₀ := by positivity
  have hE : 0 ≤ E := by positivity
  obtain ⟨K, hK, h₆⟩ := exists_forall_le_mul_pow (C := 1 + C₁ + K₂ * C₁ + |Λ| + 2 / c * E + m₀) (by
    have : 0 ≤ C₁ + K₂ * C₁ + |Λ| + 2 / c * E + m₀ := by positivity
    linarith)
  refine ⟨K + C₁ + κ, by positivity, fun r hr z hs hz hφ hβ hD t₀ ht₀ s => ?_⟩
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hκr : |κ| ≤ r := by
    rw [abs_of_pos hκ]
    linarith
  have hα := isSmoothFunctionFamily_alphaPath (he := he) (u := u) hdir hv hs
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hs.1
  have hA := isSmoothFunctionFamily_connectionDeriv hs
  have hA' : Continuous fun p : ℝ × Y => imQ (connectionDeriv z p.1 p.2) :=
    imQCLM.continuous.comp hA.continuous
  have hF (k : Fin 3) : IsSmoothFunctionFamily
      fun t y => MonopoleFloer.starCurvature he u (z t).1 y k :=
    isSmoothFunctionFamily_starCurvature hdir ha k
  have hcA := isSmoothFunctionFamily_frameCurl (he := he) hA
  have hζ' : Continuous fun p : ℝ × Y => ζ p.2 := hζ.continuous.comp continuous_snd
  have hl' (k : Fin 3) : Continuous fun p : ℝ × Y => l p.2 k :=
    (continuous_apply k).comp (hl.continuous.comp continuous_snd)
  let M : C(ℝ × Y, ℝ) := ⟨fun p => ζ p.2 ^ 2 * (r * (1 - ‖alphaPath he u v z p.1 p.2‖ ^ 2)),
    (hζ'.pow 2).mul (continuous_const.mul (continuous_const.sub (hα.continuous.norm.pow 2)))⟩
  let P : C(ℝ × Y, ℝ) := ⟨fun p => ζ p.2 * ‖imQ (connectionDeriv z p.1 p.2)‖, hζ'.mul hA'.norm⟩
  let F : C(ℝ × Y, ℝ) := ⟨fun p => ζ p.2 ^ 2 * (l p.2 ⬝ᵥ MonopoleFloer.starCurvature he u (z p.1).1
    p.2), (hζ'.pow 2).mul (continuous_finsetSum _ fun k _ => (hl' k).mul (hF k).continuous)⟩
  let Q : C(ℝ × Y, ℝ) := ⟨fun p => ζ p.2 ^ 2 * ∑ k, l p.2 k *
    frameCurl he (fun i y => connectionDeriv z p.1 y i) k p.2, (hζ'.pow 2).mul
      (continuous_finsetSum _ fun k _ => (hl' k).mul ((continuous_apply k).comp hcA.continuous))⟩
  have hFQ (t : ℝ) (y : Y) : HasDerivAt (fun s => F (s, y)) (Q (t, y)) t := by
    refine HasDerivAt.const_mul (ζ y ^ 2)
      (HasDerivAt.fun_sum fun k _ => HasDerivAt.const_mul (l y k) ?_)
    have h7 := ((hF k).differentiableAt y t).hasDerivAt
    rwa [deriv_starCurvature ha] at h7
  have hm3 (s : ℝ) : slabIntegral he U (s - 1) (s + 2) M = slabIntegral he U (s - 1) (s - 1 + 1) M +
      slabIntegral he U s (s + 1) M + slabIntegral he U (s + 1) (s + 1 + 1) M := by
    have e1 : s - 1 + 1 = s := by ring
    have e2 : s + 1 + 1 = s + 2 := by ring
    rw [e1, e2, slabIntegral_add_adjacent, slabIntegral_add_adjacent]
  have hPs (s : ℝ) : slabIntegral he U s (s + 1) P ≤
      C₁ * √(C₁ + slabIntegral he U (s - 1) (s + 2) M) := h₁ r (by linarith) z hs hz hφ hD s
  have hU1 (t : ℝ) (y : Y) (hy : y ∈ U) := norm_sq_le_and_mul_one_sub_norm_sq (hvU y hy) (hn y) hr0
    hκr (hφ t y hy)
  have hζZ (y : Y) : ζ y ^ 2 ≤ Z ^ 2 := pow_le_pow_left₀ (hζ0 y) ((le_abs_self _).trans (h₃ 0 y)) 2
  have hone (s c : ℝ) : slabIntegral he U s (s + 1) (c • 1) = c * V := by
    rw [map_smul, slabIntegral_one, smul_eq_mul, add_sub_cancel_left, one_mul]
  set C₃ := 1 + C₁ + K₂ * C₁ + |Λ| + 2 / c * E + m₀
  have hM0 (s : ℝ) : 0 ≤ slabIntegral he U s (s + 1) M + m₀ := by
    have h7 : slabIntegral he U s (s + 1) ((-(κ * Z ^ 2)) • 1) ≤ slabIntegral he U s (s + 1) M :=
      slabIntegral_mono hU.measurableSet (by linarith) fun t _ y hy => by
        obtain ⟨-, h8, h9⟩ := hU1 t y hy
        rw [abs_of_pos hκ] at h8
        have h10 := mul_le_mul_of_nonneg_left (h8.trans h9) (sq_nonneg (ζ y))
        have h11 := mul_le_mul_of_nonneg_left (hζZ y) hκ.le
        have h12 : -(κ * Z ^ 2) * 1 ≤ ζ y ^ 2 * (r * (1 - ‖alphaPart (v y) (direction he u y)
          ((z t).2 y)‖ ^ 2)) := by linarith
        exact h12
    rw [hone] at h7
    linarith
  have hW (s c : ℝ) (hc : c ≤ C₃) : √(c + slabIntegral he U (s - 1) (s + 2) M) ≤
      √(slabIntegral he U (s - 1) (s - 1 + 1) M + m₀ + (slabIntegral he U s (s + 1) M + m₀) +
        (slabIntegral he U (s + 1) (s + 1 + 1) M + m₀) + C₃) := by
    refine Real.sqrt_le_sqrt ?_
    rw [hm3]
    linarith
  have hC₃ : 0 ≤ K₂ * C₁ + |Λ| + 2 / c * E + m₀ := by positivity
  refine (le_add_of_nonneg_right hm₀).trans ((h₆ (fun s => slabIntegral he U s (s + 1) M + m₀)
    (fun s => slabIntegral he U s (s + 1) F) (fun s => slabIntegral he U s (s + 1) Q) t₀
    hM0 ⟨r * (Z ^ 2 * V) + m₀, ?_⟩ (hasDerivAt_slabIntegral hFQ) (fun s => ?_) ?_
    (fun s => ?_) s).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
  · rintro _ ⟨s, rfl⟩
    have h7 : slabIntegral he U s (s + 1) M ≤ slabIntegral he U s (s + 1) ((r * Z ^ 2) • 1) :=
      slabIntegral_mono hU.measurableSet (by linarith) fun t _ y _ => by
        have h8 : r * (1 - ‖alphaPath he u v z t y‖ ^ 2) ≤ r :=
          mul_le_of_le_one_right hr0.le (sub_le_self _ (sq_nonneg _))
        have h9 := mul_le_mul_of_nonneg_left h8 (sq_nonneg (ζ y))
        have h10 := mul_le_mul_of_nonneg_right (hζZ y) hr0.le
        exact (h9.trans h10).trans_eq (by simp [mul_comm])
    rw [hone] at h7
    linarith
  · have h7 := h₂ (fun _ => ζ) (hζ.comp contMDiff_snd) (fun _ => hζ0)
      (fun _ y => (le_abs_self _).trans ((h₃ 0 y).trans (le_add_of_nonneg_right hZ')))
      (fun i _ y => (h₄ i y).trans (le_add_of_nonneg_left hZ))
      (fun _ y hy => image_eq_zero_of_notMem_tsupport fun h => hy (hζU h)) (connectionDeriv z) P Q
      hA (fun _ _ => rfl) (fun _ _ => rfl) s (s + 1) (by linarith)
    refine (h7.trans (mul_le_mul_of_nonneg_left ((hPs s).trans (mul_le_mul_of_nonneg_left
      (hW s C₁ (by linarith)) hC₁.le)) hK₂)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg Λ, (by positivity : 0 ≤ 2 / c * E)])
      (Real.sqrt_nonneg _)
  · have h7 : Λ ≤ C₃ := by
      linarith [le_abs_self Λ, (by positivity : 0 ≤ 2 / c * E), (by positivity : 0 ≤ K₂ * C₁)]
    have h8 := mul_le_mul_of_nonneg_right h7 (Real.sqrt_nonneg (Λ + slabIntegral he U (t₀ - 1)
      (t₀ + 2) M))
    exact (ht₀.trans h8).trans (mul_le_mul_of_nonneg_left (hW t₀ Λ h7) (by linarith))
  · have h7 : slabIntegral he U s (s + 1) ((c / 2) • M) ≤
        slabIntegral he U s (s + 1) (-F + (L * Z) • P + (C₂ * Z ^ 2) • 1) :=
      slabIntegral_mono hU.measurableSet (by linarith) fun t _ y hy => by
        have h8 : c / 2 * (r * (1 - ‖alphaPart (v y) (direction he u y) ((z t).2 y)‖ ^ 2)) ≤
            -(l y ⬝ᵥ MonopoleFloer.starCurvature he u (z t).1 y) +
              L * ‖imQ (connectionDeriv z t y)‖ + C₂ :=
          div_two_mul_le_neg_dotProduct_add (hvU y hy) (hn y) hr0 hκ ((le_abs_self κ).trans hκr) hc
            (hlv y hy) (h₅ 0 y) (h₇ 0 y)
            (abs_le_of_sq_le_sq' (by linarith [(hU1 t y hy).1]) zero_le_two |>.2) (hβ t y hy)
            (hz t y hy).deriv_form.self_of_nhds
        have h9 := mul_le_mul_of_nonneg_left h8 (sq_nonneg (ζ y))
        have h10 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans (h₃ 0 y)) (hζ0 y))
          (mul_nonneg hL (norm_nonneg (imQ (connectionDeriv z t y))))
        have h11 := mul_le_mul_of_nonneg_left (hζZ y) hC₂
        have h12 : c / 2 * (ζ y ^ 2 * (r * (1 - ‖alphaPart (v y) (direction he u y)
            ((z t).2 y)‖ ^ 2))) ≤ -(ζ y ^ 2 * (l y ⬝ᵥ MonopoleFloer.starCurvature he u (z t).1 y)) +
              L * Z * (ζ y * ‖imQ (connectionDeriv z t y)‖) + C₂ * Z ^ 2 * 1 := by
          linarith
        exact h12
    rw [map_add, map_add, map_neg, hone, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h7
    have h8 := (hPs s).trans (mul_le_mul_of_nonneg_left (hW s C₁ (by linarith)) hC₁.le)
    have h9 : 1 ≤ √(slabIntegral he U (s - 1) (s - 1 + 1) M + m₀ +
        (slabIntegral he U s (s + 1) M + m₀) + (slabIntegral he U (s + 1) (s + 1 + 1) M + m₀) +
          C₃) := Real.one_le_sqrt.2 (by linarith [hM0 (s - 1), hM0 s, hM0 (s + 1)])
    change slabIntegral he U s (s + 1) M + m₀ ≤ C₃ * (|slabIntegral he U s (s + 1) F| + _)
    generalize √(slabIntegral he U (s - 1) (s - 1 + 1) M + m₀ +
      (slabIntegral he U s (s + 1) M + m₀) + (slabIntegral he U (s + 1) (s + 1 + 1) M + m₀) +
        C₃) = x at h8 h9 ⊢
    have h10 := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ L * Z)
    have h11 := mul_le_mul_of_nonneg_left h9 (by positivity : 0 ≤ C₂ * (Z ^ 2 * V))
    set y := |slabIntegral he U s (s + 1) F| + x
    have h12 : 1 ≤ y := h9.trans (le_add_of_nonneg_left (abs_nonneg _))
    have h13 : x ≤ y := le_add_of_nonneg_left (abs_nonneg _)
    have h14 := mul_le_mul_of_nonneg_left h13 (by positivity : 0 ≤ L * Z * C₁ + C₂ * (Z ^ 2 * V))
    have h15 : c / 2 * slabIntegral he U s (s + 1) M ≤ E * y := by
      simp only [E]
      linarith [neg_abs_le (slabIntegral he U s (s + 1) F),
        show y = |slabIntegral he U s (s + 1) F| + x from rfl]
    have h16 := mul_le_mul_of_nonneg_left h15 (by positivity : 0 ≤ 2 / c)
    have h17 : 2 / c * (c / 2 * slabIntegral he U s (s + 1) M) = slabIntegral he U s (s + 1) M := by
      field_simp
    have h18 := mul_le_mul_of_nonneg_left h12 hm₀
    have h19 : 0 ≤ (1 + C₁ + K₂ * C₁ + |Λ|) * y := by positivity
    have h20 : C₃ * y = (1 + C₁ + K₂ * C₁ + |Λ|) * y + 2 / c * (E * y) + m₀ * y := by
      simp only [C₃]
      ring
    rw [h20]
    linarith

include hdir hn hv hv1 hb in
/-- **The mass near a time of bounded energy**: it grows at most like a power of the distance. -/
theorem exists_integral_le_of_energy
    (hv0 : ∀ y, FrameHodge.codifferential he (fun k x => v x k) y = 0)
    (hb0 : ∀ y, FrameHodge.codifferential he (fun k x => b x k) y = 0)
    (hl : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ l) (hlv : ∀ y, l y ⬝ᵥ v y = 1) (D Λ : ℝ) :
    ∃ C, 0 < C ∧ ∀ r, C ≤ r → ∀ z B, IsPath he u v b r z → (∀ t y, ‖(z t).2 y‖ ≤ B) →
    (∀ s, ∫ t in s..(s + 1), ∫ y, (‖imQ fun k => deriv (fun s => (z s).1 y k) t‖ ^ 2 +
      r * ‖deriv (fun s => (z s).2 y) t‖ ^ 2) ∂frameVolume e ≤ D * r) →
    ∀ t₀, |∫ t in t₀..(t₀ + 1), ∫ y, l y ⬝ᵥ MonopoleFloer.starCurvature he u (z t).1 y
      ∂frameVolume e| ≤ Λ * √(Λ + ∫ t in (t₀ - 1)..(t₀ + 2), ∫ y,
        r * (1 - ‖alphaPath he u v z t y‖ ^ 2) ∂frameVolume e) →
    ∀ s, ∫ t in s..(s + 1), ∫ y, r * (1 - ‖alphaPath he u v z t y‖ ^ 2) ∂frameVolume e ≤
      C * (1 + |s - t₀|) ^ 4 := by
  obtain ⟨κ, hκ, h₁⟩ := exists_norm_sq_spinor_le (he := he) hdir hn hv hv1 hb
  obtain ⟨k, hk, h₂⟩ := exists_norm_sq_betaPath_le (he := he) hdir hn hv hv1 hb
  obtain ⟨C, hC, h₃⟩ := exists_integral_mul_le_of_energy (he := he) (ζ := fun _ => 1) (c := 1)
    (κ := κ + k) hdir hn hv hb isOpen_univ contMDiff_const (fun _ => zero_le_one) (subset_univ _)
    (fun y _ => hv1 y) (fun y _ => hv0 y) (fun y _ => hb0 y) hl one_pos (fun y _ => (hlv y).ge)
    (by positivity) D Λ
  simp only [Measure.restrict_univ, one_pow, one_mul] at h₃
  refine ⟨C + k, by positivity, fun r hr z B hz hB hD t₀ ht₀ s => (h₃ r (by linarith) z hz.smooth
    (fun t y _ => hz.isPathAt t y) (fun t y _ => ?_) (fun t y _ => ?_) hD t₀ ht₀ s).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))⟩
  · refine (h₁ r (by linarith) z B hz hB t y).trans (add_le_add_right ?_ 1)
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  · have hr0 : 0 < r := by linarith
    have h4 := h₂ r (by linarith) z B hz hB t y
    have h5 : 0 ≤ 1 - ‖alphaPath he u v z t y‖ ^ 2 + k / r :=
      (mul_nonneg_iff_of_pos_left hk).1 ((by positivity : 0 ≤ r * _).trans h4)
    have h6 : k / r ≤ (κ + k) / r := div_le_div_of_nonneg_right (by linarith) hr0.le
    exact h4.trans (mul_le_mul (by linarith) (by linarith) h5 (by positivity))

end SeibergWitten.LargeField
