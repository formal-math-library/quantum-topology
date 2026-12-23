/-
Further unknowns and equations of the linearised Seiberg-Witten equations at nearby spinors.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.DeformedHessian
import Canon.Lemmas.SeibergWitten.VortexSurface.UniformRules
import Canon.Lemmas.SeibergWitten.VortexSurface.WindowNorms

/-!
# Borders at nearby spinors

The further unknowns and equations that we add to the linearised Seiberg-Witten equations near
vortices along a curve depend on the spinor. They change little when the spinor does.

## Main results

* `SeibergWitten.VortexSurface.isTestField_borderField`: smoothness and support.
* `SeibergWitten.VortexSurface.exists_pathMean_borderField_sub_le`: the change.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The change of the strength of a border at a point. -/
private theorem norm_border_sub_le {K ρ r b t : ℝ} (hK : 1 ≤ K) (hρ : 0 < ρ) (hr : ρ ^ 2 ≤ K * r)
    (hb : 0 < b) (ht : 0 ≤ t) {φ h : ℍ[ℝ]} {V : SpinorPair} (hφ : ‖φ‖ ≤ ρ * t) (hh : ‖h‖ ≤ K) :
    ‖((‖φ + V.snd‖ ^ 2 - r) / √r) • h - ((‖φ‖ ^ 2 - r) / √r) • h‖ ≤
      K ^ 2 * t * b * ‖(1 : ℝ)‖ + K ^ 2 * (t / b + 1 / ρ) * ‖‖V‖ ^ 2‖ := by
  have hr0 : 0 < r := pos_of_mul_pos_right ((pow_pos hρ 2).trans_le hr) (by linarith)
  have h1 : ρ ≤ K * √r := by
    refine le_of_sq_le_sq (hr.trans ?_) (by positivity)
    rw [mul_pow, Real.sq_sqrt hr0.le]
    gcongr
    exact le_self_pow₀ hK two_ne_zero
  have h2 : |‖φ + V.snd‖ ^ 2 - ‖φ‖ ^ 2| ≤ ρ * t * (2 * ‖V‖) + ‖V‖ ^ 2 := by
    have h3 := WithLp.norm_snd_le _ V
    have h4 : |⟪φ, V.snd⟫| ≤ ρ * t * ‖V‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul hφ h3 (norm_nonneg _) (by positivity))
    have h5 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    rw [norm_add_sq_real]
    rw [abs_le] at h4 ⊢
    constructor <;> linarith [h4.1, h4.2, sq_nonneg ‖V.snd‖, sq_nonneg ‖V‖]
  have h3 : 2 * ‖V‖ ≤ b + ‖V‖ ^ 2 / b := by
    have h4 : b + ‖V‖ ^ 2 / b - 2 * ‖V‖ = (b - ‖V‖) ^ 2 / b := by
      field_simp
      ring
    linarith [div_nonneg (sq_nonneg (b - ‖V‖)) hb.le]
  rw [← sub_smul, ← sub_div, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_div,
    abs_of_nonneg (Real.sqrt_nonneg r), norm_one, norm_pow, norm_norm]
  calc |‖φ + V.snd‖ ^ 2 - ‖φ‖ ^ 2| / √r * ‖h‖
      ≤ (ρ * t * (b + ‖V‖ ^ 2 / b) + ‖V‖ ^ 2) / (ρ / K) * K := by
        gcongr
        · exact h2.trans (by gcongr)
        · exact (div_le_iff₀' (by linarith)).2 h1
    _ = _ := by
        field_simp
        ring

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)

omit [CompactSpace Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The further unknowns and equations are given by test fields. -/
theorem isTestField_borderField {φ h : ℝ → Y → ℍ[ℝ]} (r : ℝ)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    {Ω : Set (ℝ × Y)} (hh : IsTestField Ω h) : IsTestField Ω (borderField r φ h) := by
  have h1 : Function.support (fun p : ℝ × Y => borderField r φ h p.1 p.2) ⊆
      Function.support fun p : ℝ × Y => h p.1 p.2 := fun p hp h0 => hp (by
    simp [borderField, show h p.1 p.2 = 0 from h0])
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y =>
      (‖φ p.1 p.2‖ ^ 2 - r) / √r :=
    (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _).contMDiff.comp hφ
  exact ⟨((WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inl ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp (h2.smul hh.1), hh.2.1.mono h1,
    (closure_mono h1).trans hh.2.2⟩

omit [CompactSpace Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] in
private theorem continuous_borderField {φ h : ℝ → Y → ℍ[ℝ]} (r : ℝ)
    (hφ : Continuous fun p : ℝ × Y => φ p.1 p.2) (hh : Continuous fun p : ℝ × Y => h p.1 p.2) :
    Continuous fun p : ℝ × Y => borderField r φ h p.1 p.2 :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.continuous.comp
    (((((hφ.norm.pow 2).sub continuous_const).div_const _).smul hh).prodMk continuous_const)

include he

private theorem windowMean_borderField_sub_le {K τ ρ r b : ℝ} {φ h : ℝ → Y → ℍ[ℝ]}
    {V : ℝ → Y → SpinorPair} (hK : 1 ≤ K) (hρ : 0 < ρ) (hr : ρ ^ 2 ≤ K * r) (hb : 0 < b)
    (hb1 : b ≤ ρ * ρ ^ τ)
    (hV : Continuous fun p : ℝ × Y => V p.1 p.2) (hf : Continuous fun p : ℝ × Y =>
      borderField r (fun t y => φ t y + (V t y).snd) h p.1 p.2 - borderField r φ h p.1 p.2)
    (hφ1 : ∀ t y, ‖φ t y‖ ≤ ρ * ρ ^ τ) (hhK : ∀ t y, ‖h t y‖ ≤ K) (s : ℝ)
    (hV4 : windowFour e V s ≤ b) :
    windowMean e (fun t y => borderField r (fun t y => φ t y + (V t y).snd) h t y -
      borderField r φ h t y) s ≤
        K ^ 2 * (windowMean e (fun _ _ => (1 : ℝ)) 0 + 2) * (ρ ^ τ * b) := by
  have h2 := windowMean_le_add he (f := fun _ _ => (1 : ℝ)) (g := fun t y => ‖V t y‖ ^ 2)
    (h := fun t y => borderField r (fun t y => φ t y + (V t y).snd) h t y - borderField r φ h t y)
    continuous_const (hV.norm.pow 2) hf (b := K ^ 2 * ρ ^ τ * b)
    (c := K ^ 2 * (ρ ^ τ / b + 1 / ρ)) (by positivity) (by positivity) (fun t y => ?_) s
  · have h3 := windowMean_comp_add he s (fun _ _ => (1 : ℝ)) 0
    rw [add_zero] at h3
    rw [windowMean_norm_sq, ← h3] at h2
    have h4 : windowFour e V s ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hV4 2
    have h5 : (ρ ^ τ / b + 1 / ρ) * b ^ 2 ≤ 2 * (ρ ^ τ * b) := by
      have h6 : (ρ ^ τ / b + 1 / ρ) * b ^ 2 = ρ ^ τ * b + b * (b / ρ) := by
        field_simp
      have h7 : b / ρ ≤ ρ ^ τ := (div_le_iff₀' hρ).2 hb1
      have h8 := mul_le_mul_of_nonneg_left h7 hb.le
      linarith
    set M := windowMean e (fun _ _ => (1 : ℝ)) 0
    calc _ ≤ K ^ 2 * ρ ^ τ * b * M + K ^ 2 * (ρ ^ τ / b + 1 / ρ) * b ^ 2 := h2.trans (by gcongr)
      _ = K ^ 2 * (ρ ^ τ * b) * M + K ^ 2 * ((ρ ^ τ / b + 1 / ρ) * b ^ 2) := by ring
      _ ≤ K ^ 2 * (ρ ^ τ * b) * M + K ^ 2 * (2 * (ρ ^ τ * b)) := by gcongr
      _ = _ := by ring
  · have h3 := norm_border_sub_le hK hρ hr hb (t := ρ ^ τ) (by positivity) (V := V t y)
      (hφ1 t y) (hhK t y)
    refine Eq.trans_le ?_ h3
    change ‖(WithLp.toLp 2 _ : SpinorPair) - WithLp.toLp 2 _‖ = _
    rw [← WithLp.toLp_sub, Prod.mk_sub_mk, sub_zero, WithLp.norm_toLp_fst]

/-- Functions with support in an interval are small if they are so on all intervals of unit
length. -/
private theorem pathMean_le_of_forall_mem {f : ℝ → Y → SpinorPair}
    (hf : Continuous fun p : ℝ × Y => f p.1 p.2) {a K B : ℝ} (hK : 1 ≤ K)
    (ha : ∀ t y, f t y ≠ 0 → t ∈ Set.Icc a (a + K)) (hB : ∀ s, windowMean e f s ≤ B) :
    pathMean e f ≤ 2 * K * B := by
  rw [← pathMean_comp_add he a]
  refine (pathMean_le_of_windowMean_le he (n := ⌈K⌉₊) (f := fun s => f (a + s))
    (hf.comp ((continuous_const.add continuous_fst).prodMk continuous_snd)) (fun t y ht => ?_)
    fun s => (windowMean_comp_add he a f s).trans_le (hB _)).trans ?_
  · by_contra h1
    have h2 := ha _ _ h1
    have h3 := Nat.le_ceil K
    exact (ht.trans_le (abs_le.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩)).false
  · refine mul_le_mul_of_nonneg_right ?_ ((Real.sqrt_nonneg _).trans (hB 0))
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ K)]

/-- **The further unknowns and equations change little** under a variation whose norms with exponent
four on intervals are small. -/
theorem exists_pathMean_borderField_sub_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (K τ ρ r a : ℝ)
    (φ h : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair), 1 ≤ K → 1 ≤ ρ → 0 ≤ τ → ρ ^ 2 ≤ K * r →
    Continuous (fun p : ℝ × Y => φ p.1 p.2) → Continuous (fun p : ℝ × Y => h p.1 p.2) →
    Continuous (fun p : ℝ × Y => V p.1 p.2) → (∀ t y, ‖φ t y‖ ≤ ρ ^ (1 + τ)) →
    (∀ s, windowFour e V s ≤ ρ ^ (τ - 1 / 2)) → (∀ t y, ‖h t y‖ ≤ K) →
    (∀ t y, h t y ≠ 0 → t ∈ Set.Icc a (a + K)) →
    pathMean e (fun t y => borderField r (fun t y => φ t y + (V t y).snd) h t y -
      borderField r φ h t y) ≤ C * K ^ 3 * ρ ^ (2 * τ - 1 / 2) := by
  refine ⟨2 * (windowMean e (fun _ _ => (1 : ℝ)) 0 + 2), mul_nonneg zero_le_two
    (add_nonneg (Real.sqrt_nonneg _) zero_le_two),
    fun K τ ρ r a φ h V hK hρ hτ hr hφ hh hV hφ1 hV4 hhK ha => ?_⟩
  have hρ0 : 0 < ρ := by linarith
  have hρτ : ρ ^ (1 + τ) = ρ * ρ ^ τ := Real.rpow_one_add' hρ0.le (by linarith)
  have hf : Continuous fun p : ℝ × Y =>
      borderField r (fun t y => φ t y + (V t y).snd) h p.1 p.2 - borderField r φ h p.1 p.2 :=
    (continuous_borderField r (φ := fun t y => φ t y + (V t y).snd)
      (hφ.add ((WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]).continuous.comp hV)) hh).sub
        (continuous_borderField r hφ hh)
  have h1 (s : ℝ) := windowMean_borderField_sub_le he hK hρ0 hr (b := ρ ^ (τ - 1 / 2))
    (by positivity) (hρτ ▸ Real.rpow_le_rpow_of_exponent_le hρ (by linarith)) hV hf
    (fun t y => (hφ1 t y).trans_eq hρτ) hhK s (hV4 s)
  refine (pathMean_le_of_forall_mem he hf hK (fun t y h2 => ha t y fun h3 => h2 ?_) h1).trans_eq ?_
  · simp [borderField, h3]
  · rw [← Real.rpow_add hρ0]
    ring_nf

end SeibergWitten.VortexSurface
