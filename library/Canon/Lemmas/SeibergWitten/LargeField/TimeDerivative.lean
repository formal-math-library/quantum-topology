/-
The integral of the derivative in the time of the connection of a solution.
-/
import Canon.Lemmas.SeibergWitten.LargeField.ConnectionDeriv
import Canon.Lemmas.SeibergWitten.LargeField.CutOff
import Canon.Lemmas.SeibergWitten.LargeField.PathOn

/-!
# The derivative of the connection in the mean

Let `(a, φ)` be a solution with the perturbation `r v - b` over an open set `U` of a closed
three-manifold, for times between `-S` and `S`, whose energy is at most `D r`.  Let `η` be a cut-off
there. The mass is the integral of `η² r |1 - |α|²|`. The integral of `η² |∇ φ|²` is bounded by the
mass, and that of `η |∂ a / ∂ t|`, which may be `√r` at first sight, is bounded by its root.

## Main results

* `SeibergWitten.LargeField.exists_integral_sq_mul_gradientNorm_sq_le`: the gradient of the spinor.
* `SeibergWitten.LargeField.exists_integral_mul_norm_deriv_le`: the derivative of the connection.
-/

open scoped Manifold ContDiff RealInnerProductSpace Matrix
open Set Quaternion Manifold MeasureTheory FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

/-- The pointwise inequality behind the bound of the derivative of the connection: `w` is a weight,
`x`, `a`, `g`, `p` are the lengths of the spinor, of the derivative of the connection, of the
gradient and of the derivative of the spinor. -/
theorem mul_le_add_of_mul_sub_one_le {w x a g p r θ L Z κ m K : ℝ} (hr : 0 < r) (hθ : 0 < θ)
    (hw : 0 ≤ w) (hwZ : w ≤ Z) (hx : 0 ≤ x) (hx2 : x ≤ 2) (ha : 0 ≤ a) (hK : 0 ≤ K) (hκ0 : 0 ≤ κ)
    (hκ : -κ ≤ r * (1 - x)) (hm : r * (1 - x) ≤ m)
    (h : r * x * (a - 1) ≤ L + 12 * r * g * p + K * a) :
    w * a ≤ w * (r⁻¹ * L) + (6 * θ * (w ^ 2 * g ^ 2) + 6 * θ⁻¹ * p ^ 2 +
      (K * Z * r⁻¹ + θ⁻¹ * r⁻¹) * a ^ 2 + (K * Z * r⁻¹ + 2 * Z) +
        θ * (w ^ 2 * m + 2 * κ * w ^ 2)) := by
  have hr' : 0 < r⁻¹ := inv_pos.2 hr
  have hθ' : 0 < θ⁻¹ := inv_pos.2 hθ
  have hrr : r⁻¹ * r = 1 := inv_mul_cancel₀ hr.ne'
  have hθθ : θ⁻¹ * θ = 1 := inv_mul_cancel₀ hθ.ne'
  have h1 : x * (a - 1) ≤ r⁻¹ * L + 12 * g * p + K * r⁻¹ * a := by
    have h2 := mul_le_mul_of_nonneg_left h hr'.le
    calc x * (a - 1) = r⁻¹ * r * (x * (a - 1)) := by rw [hrr, one_mul]
      _ ≤ r⁻¹ * (L + 12 * r * g * p + K * a) := by linarith
      _ = r⁻¹ * L + r⁻¹ * r * (12 * g * p) + K * r⁻¹ * a := by ring
      _ = _ := by rw [hrr, one_mul]
  have h2 := mul_le_mul_of_nonneg_left h1 hw
  have h3 : 12 * (w * g * p) ≤ 6 * θ * (w ^ 2 * g ^ 2) + 6 * θ⁻¹ * p ^ 2 := by
    have h4 := mul_nonneg hθ'.le (sq_nonneg (θ * (w * g) - p))
    have h5 : θ⁻¹ * (θ * (w * g) - p) ^ 2 = θ⁻¹ * θ * (θ * (w ^ 2 * g ^ 2) - 2 * (w * g * p)) +
      θ⁻¹ * p ^ 2 := by ring
    rw [h5, hθθ, one_mul] at h4
    linarith
  have h4 : w * a ≤ Z * (1 + a ^ 2) := by
    have h5 : a ≤ 1 + a ^ 2 := by nlinarith [sq_nonneg (a - 1)]
    exact mul_le_mul hwZ h5 ha (hw.trans hwZ)
  have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hK hr'.le)
  have h6 : w * x ≤ 2 * Z := by nlinarith
  have h7 : w * (1 - x) * a ≤ θ * (w ^ 2 * (r * (1 - x) ^ 2)) + θ⁻¹ * r⁻¹ * a ^ 2 := by
    have h8 := mul_nonneg (mul_nonneg hθ'.le hr'.le) (sq_nonneg (θ * r * (w * (1 - x)) - a))
    have h9 : θ⁻¹ * r⁻¹ * (θ * r * (w * (1 - x)) - a) ^ 2 = (θ⁻¹ * θ) * (r⁻¹ * r) *
      (θ * (w ^ 2 * (r * (1 - x) ^ 2)) - 2 * (w * (1 - x) * a)) + θ⁻¹ * r⁻¹ * a ^ 2 := by ring
    rw [h9, hθθ, hrr, one_mul, one_mul] at h8
    have h10 : 0 ≤ θ * (w ^ 2 * (r * (1 - x) ^ 2)) + θ⁻¹ * r⁻¹ * a ^ 2 := by positivity
    linarith
  have h8 : r * (1 - x) ^ 2 ≤ m + 2 * κ := by
    rcases le_total 0 (1 - x) with h9 | h9
    · have h10 : (1 - x) ^ 2 ≤ 1 - x := by nlinarith
      linarith [mul_le_mul_of_nonneg_left h10 hr.le]
    · have h10 : (1 - x) ^ 2 ≤ -(1 - x) := by nlinarith
      linarith [mul_le_mul_of_nonneg_left h10 hr.le]
  have h9 := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ θ * w ^ 2)
  linarith

/-- Bounds of the length of a spinor and of its part `α`. -/
theorem norm_sq_le_and_mul_one_sub_norm_sq {v n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1)
    {φ : ℍ[ℝ]} {r κ : ℝ} (hr : 0 < r) (hκ : |κ| ≤ r) (h : ‖φ‖ ^ 2 ≤ 1 + κ / r) :
    ‖φ‖ ^ 2 ≤ 2 ∧ -|κ| ≤ r * (1 - ‖φ‖ ^ 2) ∧
      r * (1 - ‖φ‖ ^ 2) ≤ r * (1 - ‖alphaPart v n φ‖ ^ 2) := by
  have h2 : κ / r ≤ |κ| / r := div_le_div_of_nonneg_right (le_abs_self κ) hr.le
  have h3 : |κ| / r ≤ 1 := (div_le_one hr).2 hκ
  have h4 : r * (|κ| / r) = |κ| := mul_div_cancel₀ _ hr.ne'
  refine ⟨by linarith, ?_, mul_le_mul_of_nonneg_left ?_ hr.le⟩
  · rw [← h4, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith) hr.le
  · linarith [sq_nonneg ‖betaPart v n φ‖, norm_sq_eq (φ := φ) hv hn]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ} [CompactSpace Y] [T2Space Y]
  [MeasurableSpace Y] [BorelSpace Y] {S : ℝ} {U : Set Y}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hvU : ∀ y ∈ U, v y ⬝ᵥ v y = 1)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) (hS : 0 < S) (hU : IsOpen U)

include hdir hn hv hvU hb hS hU in
/-- **The integral of the gradient of the spinor** with a cut-off is bounded by the mass. -/
theorem exists_integral_sq_mul_gradientNorm_sq_le (K : ℝ) : ∃ C, 0 < C ∧
    ∀ η, IsCutOff he K S U η → ∀ r, 0 ≤ r → ∀ D z, IsPathOn he u v b r D S U z →
      ∫ t in (-S)..S, ∫ y in U, η t y ^ 2 *
        gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y ^ 2 ∂frameVolume e ≤
      C * (1 + ∫ t in (-S)..S, ∫ y in U,
        η t y ^ 2 * (r * |1 - ‖alphaPath he u v z t y‖ ^ 2|) ∂frameVolume e) := by
  have hSS : -S ≤ S := by linarith
  obtain ⟨K₁, hK₁, h₁⟩ := exists_gradientNorm_sq_le_metricLaplacian (he := he) (v := v) hdir hn hb
  set V := (S - -S) * (frameVolume e).real U
  have hV : 0 ≤ V := mul_nonneg (by linarith) measureReal_nonneg
  refine ⟨1 + 10 * K ^ 2 * (4 * V) + 4 * K₁ * K ^ 2 * V, by positivity,
    fun η hη r hr D z hz => ?_⟩
  rcases U.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · simp only [Measure.restrict_empty, integral_zero_measure, intervalIntegral.integral_zero]
    positivity
  have hη2 : IsSmoothFunctionFamily fun t y => η t y ^ 2 := hη.smooth.pow 2
  have hη2U : tsupport (fun p : ℝ × Y => η p.1 p.2 ^ 2) ⊆ Ioo (-S) S ×ˢ U := by
    simp only [sq]
    exact tsupport_mul_subset_left.trans hη.tsupport_subset
  have hs := (hz.isPathAt 0 (by simpa using hS) y₀ hy₀).smooth
  have hα := isSmoothFunctionFamily_alphaPath (he := he) (u := u) hdir hv hs
  have hφs : IsSmoothFunctionFamily fun t => (z t).2 := hs.2
  have hφ2 := isSmoothFunctionFamily_norm_sq hφs
  have hG := isSmoothFunctionFamily_gradientNorm_sq (he := he) (u := u) (a := fun t => (z t).1) hdir
    hs.1 hφs
  let F : C(ℝ × Y, ℝ) := ⟨fun p => ‖(z p.1).2 p.2‖ ^ 2, hφs.continuous.norm.pow 2⟩
  let L : C(ℝ × Y, ℝ) := ⟨fun p => η p.1 p.2 ^ 2 *
    metricLaplacian he (fun t y => ‖(z t).2 y‖ ^ 2) p.1 p.2, hη2.continuous.mul
      (continuous_metricLaplacian he hφ2)⟩
  let G : C(ℝ × Y, ℝ) := ⟨fun p => η p.1 p.2 ^ 2 *
    gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) p.1 p.2 ^ 2,
    hη2.continuous.mul hG.continuous⟩
  let M : C(ℝ × Y, ℝ) := ⟨fun p => η p.1 p.2 ^ 2 * (r * |1 - ‖alphaPath he u v z p.1 p.2‖ ^ 2|),
    hη2.continuous.mul
      (continuous_const.mul (continuous_const.sub (hα.continuous.norm.pow 2)).abs)⟩
  have hφ (t : ℝ) (ht : t ∈ Ioo (-S) S) (y : Y) (hy : y ∈ U) : ‖(z t).2 y‖ ^ 2 ≤ 4 :=
    (pow_le_pow_left₀ (norm_nonneg _) (hz.norm_le t (abs_lt.2 ht) y hy) 2).trans_eq (by norm_num)
  have h3 : slabIntegral he U (-S) S F ≤ slabIntegral he U (-S) S ((4 : ℝ) • 1) :=
    slabIntegral_mono hU.measurableSet hSS fun t ht y hy => (hφ t ht y hy).trans_eq (mul_one 4).symm
  have h4 : slabIntegral he U (-S) S ((2 : ℝ) • G) ≤
      slabIntegral he U (-S) S (L + M + (4 * K₁ * K ^ 2) • 1) :=
    slabIntegral_mono hU.measurableSet hSS fun t ht y hy => by
      have h5 := h₁ r hr z t y (hz.isPathAt t (abs_lt.2 ht) y hy) (hvU y hy)
      have h7 : r * (1 - ‖(z t).2 y‖ ^ 2) * ‖(z t).2 y‖ ^ 2 ≤
          r * |1 - ‖alphaPath he u v z t y‖ ^ 2| := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hr
        have h8 := norm_sq_eq (φ := (z t).2 y) (hvU y hy) (hn y)
        have h9 := sq_nonneg ‖betaPart (v y) (direction he u y) ((z t).2 y)‖
        have h10 : 1 - ‖(z t).2 y‖ ^ 2 ≤ |1 - ‖alphaPath he u v z t y‖ ^ 2| :=
          (sub_le_sub_left (le_of_add_le_of_nonneg_left h8.ge h9) 1).trans (le_abs_self _)
        rcases le_total 0 (1 - ‖(z t).2 y‖ ^ 2) with h11 | h11
        · exact (mul_le_of_le_one_right h11 (sub_nonneg.1 h11)).trans h10
        · exact (mul_nonpos_of_nonpos_of_nonneg h11 (sq_nonneg _)).trans (abs_nonneg _)
      have h8 := mul_le_mul_of_nonneg_left (hφ t ht y hy) hK₁
      have h9 := mul_le_mul_of_nonneg_left (h5.trans (by linarith : _ ≤
        metricLaplacian he (fun t y => ‖(z t).2 y‖ ^ 2) t y +
          (r * |1 - ‖alphaPath he u v z t y‖ ^ 2| + 4 * K₁))) (sq_nonneg (η t y))
      have h10 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hη.nonneg t y) (hη.le t y) 2)
        (by positivity : 0 ≤ 4 * K₁)
      change 2 * (η t y ^ 2 * _) ≤ η t y ^ 2 * metricLaplacian he _ t y +
        η t y ^ 2 * (r * |1 - ‖alphaPath he u v z t y‖ ^ 2|) + 4 * K₁ * K ^ 2 * 1
      linarith
  have h5 : slabIntegral he U (-S) S L ≤ 10 * K ^ 2 * slabIntegral he U (-S) S F :=
    slabIntegral_mul_metricLaplacian_le hSS hU.measurableSet hη2 hη2U hη.metricLaplacian_sq_le hφ2
      (fun _ _ => sq_nonneg _) fun _ _ => rfl
  have h6 : 0 ≤ slabIntegral he U (-S) S M := slabIntegral_nonneg hU.measurableSet hSS
    fun t _ y _ => by
      change 0 ≤ η t y ^ 2 * (r * |1 - ‖alphaPath he u v z t y‖ ^ 2|)
      positivity
  change slabIntegral he U (-S) S G ≤ _ * (1 + slabIntegral he U (-S) S M)
  simp only [map_add, map_smul, slabIntegral_one, smul_eq_mul] at h3 h4
  have h7 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 10 * K ^ 2)
  have h8 : 0 ≤ (10 * K ^ 2 * (4 * V) + 4 * K₁ * K ^ 2 * V) * slabIntegral he U (-S) S M := by
    positivity
  have h9 : 0 ≤ 10 * K ^ 2 * (4 * V) + 4 * K₁ * K ^ 2 * V := by positivity
  linarith

include hdir hn hv hvU hb hS hU in
/-- **The derivative of the connection in the time** has an integral with a cut-off that is bounded
by the root of the mass. -/
theorem exists_integral_mul_norm_deriv_le
    (hv0 : ∀ y ∈ U, FrameHodge.codifferential he (fun k x => v x k) y = 0)
    (hb0 : ∀ y ∈ U, FrameHodge.codifferential he (fun k x => b x k) y = 0) (K D κ : ℝ) :
    ∃ C, 0 < C ∧ ∀ η, IsCutOff he K S U η → ∀ r, C ≤ r → ∀ z, IsPathOn he u v b r D S U z →
      (∀ t, |t| < S → ∀ y ∈ U, ‖(z t).2 y‖ ^ 2 ≤ 1 + κ / r) →
      ∫ t in (-S)..S, ∫ y in U, η t y * ‖imQ fun k => deriv (fun s => (z s).1 y k) t‖
        ∂frameVolume e ≤
      C * √(1 + ∫ t in (-S)..S, ∫ y in U,
        η t y ^ 2 * (r * |1 - ‖alphaPath he u v z t y‖ ^ 2|) ∂frameVolume e) := by
  have hSS : -S ≤ S := by linarith
  obtain ⟨K₁, hK₁, h₁⟩ := exists_mul_norm_sub_one_le (he := he) (v := v) hdir hn hb hv
  obtain ⟨K₃, hK₃, h₃⟩ := exists_integral_sq_mul_gradientNorm_sq_le (he := he) hdir hn hv hvU hb hS
    hU K
  set V := (S - -S) * (frameVolume e).real U
  have hV : 0 ≤ V := mul_nonneg (by linarith) measureReal_nonneg
  refine ⟨1 + |κ| + |K| * (V + |D|) + 6 * K₃ + 7 * |D| + K₁ * |K| * |D| +
    (K₁ * |K| + 2 * |K|) * V + 2 * |κ| * (K ^ 2 * V), by positivity, fun η hη r hr z hz hφ => ?_⟩
  have hr1 : 1 ≤ r := by
    have : 0 ≤ |κ| + |K| * (V + |D|) + 6 * K₃ + 7 * |D| + K₁ * |K| * |D| +
      (K₁ * |K| + 2 * |K|) * V + 2 * |κ| * (K ^ 2 * V) := by positivity
    linarith
  have hr0 : 0 < r := one_pos.trans_le hr1
  have hκ : |κ| ≤ r := by
    have : 0 ≤ |K| * (V + |D|) + 6 * K₃ + 7 * |D| + K₁ * |K| * |D| +
      (K₁ * |K| + 2 * |K|) * V + 2 * |κ| * (K ^ 2 * V) := by positivity
    linarith
  rcases U.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · simp only [Measure.restrict_empty, integral_zero_measure, intervalIntegral.integral_zero]
    positivity
  have hK : 0 ≤ K := (hη.nonneg 0 y₀).trans (hη.le 0 y₀)
  rw [abs_of_nonneg hK]
  have hs := (hz.isPathAt 0 (by simpa using hS) y₀ hy₀).smooth
  have hα := isSmoothFunctionFamily_alphaPath (he := he) (u := u) hdir hv hs
  have hφs : IsSmoothFunctionFamily fun t => (z t).2 := hs.2
  have hA : IsSmoothFunctionFamily fun t y => imQ (connectionDeriv z t y) :=
    (isSmoothFunctionFamily_connectionDeriv hs).clm_comp imQCLM
  have hN := isSmoothFunctionFamily_smoothNorm hA
  have hF := hN.const_smul r⁻¹
  have hG := isSmoothFunctionFamily_gradientNorm_sq (he := he) (u := u) (a := fun t => (z t).1) hdir
    hs.1 hφs
  have hη' := hη.smooth.continuous
  let E : C(ℝ × Y, ℝ) := ⟨fun p => η p.1 p.2 ^ 2, hη'.pow 2⟩
  let A : C(ℝ × Y, ℝ) := ⟨fun p => ‖imQ (connectionDeriv z p.1 p.2)‖ ^ 2, hA.continuous.norm.pow 2⟩
  let P : C(ℝ × Y, ℝ) := ⟨fun p => η p.1 p.2 * ‖imQ (connectionDeriv z p.1 p.2)‖,
    hη'.mul hA.continuous.norm⟩
  let F : C(ℝ × Y, ℝ) :=
    ⟨fun p => r⁻¹ * smoothNorm (fun t y => imQ (connectionDeriv z t y)) p.1 p.2, hF.continuous⟩
  let L : C(ℝ × Y, ℝ) := ⟨fun p => η p.1 p.2 * metricLaplacian he (fun t y => F (t, y)) p.1 p.2,
    hη'.mul (continuous_metricLaplacian he hF)⟩
  let Q : C(ℝ × Y, ℝ) := ⟨fun p => ‖deriv (fun s => (z s).2 p.2) p.1‖ ^ 2,
    hφs.deriv.continuous.norm.pow 2⟩
  let G : C(ℝ × Y, ℝ) := ⟨fun p => η p.1 p.2 ^ 2 *
    gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) p.1 p.2 ^ 2,
    (hη'.pow 2).mul hG.continuous⟩
  let M : C(ℝ × Y, ℝ) := ⟨fun p => η p.1 p.2 ^ 2 * (r * |1 - ‖alphaPath he u v z p.1 p.2‖ ^ 2|),
    (hη'.pow 2).mul
      (continuous_const.mul (continuous_const.sub (hα.continuous.norm.pow 2)).abs)⟩
  set m := slabIntegral he U (-S) S M
  have hm : 0 ≤ m := slabIntegral_nonneg hU.measurableSet hSS fun t _ y _ => by
    change 0 ≤ η t y ^ 2 * (r * |1 - ‖alphaPath he u v z t y‖ ^ 2|)
    positivity
  have hx1 : 1 ≤ √(1 + m) := Real.one_le_sqrt.2 (le_add_of_nonneg_right hm)
  have hx2 : √(1 + m) * √(1 + m) = 1 + m := Real.mul_self_sqrt (by linarith)
  change slabIntegral he U (-S) S P ≤ _ * √(1 + m)
  set x := √(1 + m)
  have hx0 : 0 < x := one_pos.trans_le hx1
  have h4 : slabIntegral he U (-S) S P ≤ slabIntegral he U (-S) S (L + ((6 * x⁻¹) • G +
      (6 * x⁻¹⁻¹) • Q + (K₁ * K * r⁻¹ + x⁻¹⁻¹ * r⁻¹) • A + (K₁ * K * r⁻¹ + 2 * K) • 1 +
        x⁻¹ • (M + (2 * |κ|) • E))) :=
    slabIntegral_mono hU.measurableSet hSS fun t ht y hy => by
      have h5 := norm_sq_le_and_mul_one_sub_norm_sq (hvU y hy) (hn y) hr0 hκ
        (hφ t (abs_lt.2 ht) y hy)
      have h6 := h₁ r hr0.le z t y (hz.isPathAt t (abs_lt.2 ht) y hy)
        ((hU.eventually_mem hy).mono hv0) ((hU.eventually_mem hy).mono hb0)
      have h7 := mul_le_add_of_mul_sub_one_le hr0 (inv_pos.2 hx0) (hη.nonneg t y) (hη.le t y)
        (sq_nonneg _) h5.1 (norm_nonneg _) hK₁ (abs_nonneg κ) h5.2.1
        (h5.2.2.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hr0.le)) h6
      rw [← metricLaplacian_const_mul he hN r⁻¹ t y, ← mul_one (K₁ * K * r⁻¹ + 2 * K)] at h7
      exact h7
  have iL : slabIntegral he U (-S) S L ≤ K * slabIntegral he U (-S) S F :=
    slabIntegral_mul_metricLaplacian_le hSS hU.measurableSet hη.smooth hη.tsupport_subset
      hη.metricLaplacian_le hF
      (fun t y => mul_nonneg (inv_nonneg.2 hr0.le) (smoothNorm_pos _ t y).le) fun _ _ => rfl
  have iF : slabIntegral he U (-S) S F ≤ slabIntegral he U (-S) S (r⁻¹ • (1 + A)) := by
    refine slabIntegral_mono hU.measurableSet hSS fun t _ y _ =>
      mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hr0.le)
    have h6 := smoothNorm_sq (fun t y => imQ (connectionDeriv z t y)) t y
    have h7 := sq_nonneg ‖imQ (connectionDeriv z t y)‖
    exact abs_le_of_sq_le_sq' (by nlinarith) (by positivity :
      0 ≤ 1 + ‖imQ (connectionDeriv z t y)‖ ^ 2) |>.2
  have iD : slabIntegral he U (-S) S (A + r • Q) ≤ |D| * r :=
    hz.integral_le.trans (mul_le_mul_of_nonneg_right (le_abs_self D) hr0.le)
  have iA : 0 ≤ slabIntegral he U (-S) S A :=
    slabIntegral_nonneg hU.measurableSet hSS fun _ _ _ _ => sq_nonneg _
  have iQ : 0 ≤ slabIntegral he U (-S) S Q :=
    slabIntegral_nonneg hU.measurableSet hSS fun _ _ _ _ => sq_nonneg _
  have iG : slabIntegral he U (-S) S G ≤ K₃ * (1 + m) := h₃ η hη r hr0.le D z hz
  have iE : slabIntegral he U (-S) S E ≤ slabIntegral he U (-S) S ((K ^ 2) • 1) :=
    slabIntegral_mono hU.measurableSet hSS fun t ht y _ =>
      (pow_le_pow_left₀ (hη.nonneg t y) (hη.le t y) 2).trans_eq (mul_one (K ^ 2)).symm
  simp only [map_add, map_smul, slabIntegral_one, smul_eq_mul, inv_inv] at h4 iF iD iE
  change _ ≤ _ * V at iE
  change _ ≤ r⁻¹ * (V + _) at iF
  generalize slabIntegral he U (-S) S P = g at *
  generalize slabIntegral he U (-S) S F = f at *
  generalize slabIntegral he U (-S) S L = l at *
  generalize slabIntegral he U (-S) S G = g' at *
  generalize slabIntegral he U (-S) S A = a at *
  generalize slabIntegral he U (-S) S Q = q at *
  generalize slabIntegral he U (-S) S E = z' at *
  have e1 : r⁻¹ * r = 1 := inv_mul_cancel₀ hr0.ne'
  have e2 : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1
  have e3 : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx1
  have e4 : x⁻¹ * (1 + m) = x := by rw [← hx2, inv_mul_cancel_left₀ hx0.ne']
  have j1 : r⁻¹ * a ≤ |D| := by
    have h5 := mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hr0.le iQ] : a ≤ |D| * r)
      (inv_nonneg.2 hr0.le)
    rwa [mul_left_comm, e1, mul_one] at h5
  have j2 : q ≤ |D| := le_of_mul_le_mul_left (by linarith) hr0
  have j3 : K * f ≤ K * (V + |D|) := by
    refine mul_le_mul_of_nonneg_left ?_ hK
    have h5 := mul_le_mul_of_nonneg_right e2 hV
    linarith
  have j4 : x⁻¹ * g' ≤ K₃ * x := by
    have h5 := mul_le_mul_of_nonneg_left iG (inv_nonneg.2 hx0.le)
    rwa [mul_left_comm, e4] at h5
  have j5 : (K₁ * K + x) * (r⁻¹ * a) ≤ (K₁ * K + x) * |D| :=
    mul_le_mul_of_nonneg_left j1 (by positivity)
  have j6 : x * q ≤ x * |D| := mul_le_mul_of_nonneg_left j2 hx0.le
  have j7 : K₁ * K * V * r⁻¹ ≤ K₁ * K * V * 1 := mul_le_mul_of_nonneg_left e2 (by positivity)
  have j8 : x⁻¹ * (2 * |κ| * z') ≤ 2 * |κ| * (K ^ 2 * V) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left iE (by positivity))
      (inv_nonneg.2 hx0.le)).trans (mul_le_of_le_one_left (by positivity) e3)
  have j9 := mul_le_mul_of_nonneg_left hx1 (by positivity : 0 ≤ K * (V + |D|) + K₁ * K * |D| +
    (K₁ * K + 2 * K) * V + 2 * |κ| * (K ^ 2 * V))
  linarith [mul_nonneg (abs_nonneg κ) hx0.le, inv_nonneg.2 hx0.le]

end SeibergWitten.LargeField
