/-
Localisation of the entropy by a pair of cutoff functions.
-/
import Canon.Lemmas.Riemannian.Entropy.SquareEntropy

/-!
# Localisation of the entropy

For smooth `φ, ψ` with `φ² + ψ² = 1` the entropies of `φ w` and `ψ w` add up to that of `w` and
the integral of `(4τ (|dφ|² + |dψ|²) + negMulLog φ² + negMulLog ψ²) w²`, which lives where both
cutoffs are non-zero.

* `Riemannian.Global.gradInner_mul_add_gradInner_mul`: `|d(φw)|² + |d(ψw)|²`.
* `Riemannian.Global.gradInner_eq_zero_of_eq_zero`: a non-negative cutoff has no gradient at its
  zeros, nor where the other one vanishes.
* `Riemannian.Global.entropySq_mul_add_entropySq_mul`: the identity.
* `Riemannian.Global.entropySq_mul_add_entropySq_mul_le`: the resulting inequality.
-/

open scoped Manifold ContDiff Topology
open Bundle MeasureTheory Filter Set

namespace Riemannian

namespace Coord

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {y : Space n}

/-- The gradients of `φ w` and `ψ w` when `φ² + ψ² = 1` near the point. -/
theorem gradInner_mul_add_gradInner_mul {φ ψ w : Space n → ℝ} (hφ : DifferentiableAt ℝ φ y)
    (hψ : DifferentiableAt ℝ ψ y) (hw : DifferentiableAt ℝ w y)
    (h1 : (fun z => φ z * φ z + ψ z * ψ z) =ᶠ[𝓝 y] fun _ => 1) :
    gradInner g (fun z => φ z * w z) (fun z => φ z * w z) y +
        gradInner g (fun z => ψ z * w z) (fun z => ψ z * w z) y =
      gradInner g w w y + w y ^ 2 * (gradInner g φ φ y + gradInner g ψ ψ y) := by
  have h0 : ∀ i, φ y * pd i φ y + ψ y * pd i ψ y = 0 := fun i => by
    have h := pd_congr h1 i
    rw [pd_const, pd_add (hφ.fun_mul hφ) (hψ.fun_mul hψ), pd_mul hφ hφ, pd_mul hψ hψ] at h
    linarith
  have h2 : φ y * φ y + ψ y * ψ y = 1 := h1.self_of_nhds
  simp only [gradInner, pd_mul hφ hw, pd_mul hψ hw, mul_add, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  linear_combination (ginv g i j y * (pd i w y * pd j w y)) * h2 +
    (ginv g i j y * pd j w y * w y) * h0 i + (ginv g i j y * pd i w y * w y) * h0 j

end Coord

namespace Global

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

/-- The gradients of `φ w` and `ψ w` when `φ² + ψ² = 1`. -/
theorem gradInner_mul_add_gradInner_mul {φ ψ w : M → ℝ} (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ)
    (hψ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ) (hw : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ w)
    (h1 : ∀ x, φ x ^ 2 + ψ x ^ 2 = 1) (x : M) :
    gradInner g (fun z => φ z * w z) (fun z => φ z * w z) x +
        gradInner g (fun z => ψ z * w z) (fun z => ψ z * w z) x =
      gradInner g w w x + w x ^ 2 * (gradInner g φ φ x + gradInner g ψ ψ x) := by
  set c := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hy : chartPt x ∈ c.target := c.map_source (mem_chart_source _ x)
  have hd : ∀ {f : M → ℝ}, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f →
      DifferentiableAt ℝ (f ∘ c.symm) (chartPt x) := fun hf =>
    Coord.differentiableAt_of_contDiffOn c.open_target
      (contDiffOn_comp_symm (chart_mem_atlas _ x) hf) hy
  have h := Coord.gradInner_mul_add_gradInner_mul (g := chartG g x) (hd hφ) (hd hψ) (hd hw)
    (Eventually.of_forall fun z => by
      simp only [Function.comp_apply, ← pow_two]
      exact h1 _)
  rw [show (w ∘ c.symm) (chartPt x) = w x by
    rw [Function.comp_apply, chartPt, c.left_inv (mem_chart_source _ x)]] at h
  exact h

/-- A non-negative function has no gradient at a zero. -/
theorem gradInner_eq_zero_of_eq_zero {φ : M → ℝ} (h0 : ∀ z, 0 ≤ φ z) {x : M} (hx : φ x = 0) :
    gradInner g φ φ x = 0 := by
  set c := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hmin : IsLocalMin (φ ∘ c.symm) (chartPt x) := Eventually.of_forall fun z => by
    simp only [Function.comp_apply, chartPt, c, (chartAt (EuclideanSpace ℝ (Fin n)) x).left_inv
      (mem_chart_source _ x), hx]
    exact h0 _
  have hd : ∀ i, Coord.pd i (φ ∘ c.symm) (chartPt x) = 0 := fun i => by
    simp [Coord.pd, hmin.fderiv_eq_zero]
  show Coord.gradInner (chartG g x) (φ ∘ c.symm) (φ ∘ c.symm) (chartPt x) = 0
  simp [Coord.gradInner, hd]

/-- A function with values at most one has no gradient where it is one. -/
theorem gradInner_eq_zero_of_eq_one {φ : M → ℝ} (h1 : ∀ z, φ z ≤ 1) {x : M} (hx : φ x = 1) :
    gradInner g φ φ x = 0 := by
  set c := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hmax : IsLocalMax (φ ∘ c.symm) (chartPt x) := Eventually.of_forall fun z => by
    simp only [Function.comp_apply, chartPt, c, (chartAt (EuclideanSpace ℝ (Fin n)) x).left_inv
      (mem_chart_source _ x), hx]
    exact h1 _
  have hd : ∀ i, Coord.pd i (φ ∘ c.symm) (chartPt x) = 0 := fun i => by
    simp [Coord.pd, hmax.fderiv_eq_zero]
  show Coord.gradInner (chartG g x) (φ ∘ c.symm) (φ ∘ c.symm) (chartPt x) = 0
  simp [Coord.gradInner, hd]

/-- The error of a localisation is continuous. -/
theorem continuous_localizationError (τ : ℝ) {φ ψ w : M → ℝ}
    (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ) (hψ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ) (hw : Continuous w) :
    Continuous fun x => (4 * τ * (gradInner g φ φ x + gradInner g ψ ψ x) +
      (Real.negMulLog (φ x ^ 2) + Real.negMulLog (ψ x ^ 2))) * w x ^ 2 :=
  ((continuous_const.mul
    ((contMDiff_gradInner g hφ hφ).continuous.add (contMDiff_gradInner g hψ hψ).continuous)).add
    ((Real.continuous_negMulLog.comp (hφ.continuous.pow 2)).add
      (Real.continuous_negMulLog.comp (hψ.continuous.pow 2)))).mul (hw.pow 2)

variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- **Localisation of the entropy.** -/
theorem entropySq_mul_add_entropySq_mul (τ : ℝ) {φ ψ w : M → ℝ}
    (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ) (hψ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ)
    (hw : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ w) (h1 : ∀ x, φ x ^ 2 + ψ x ^ 2 = 1) :
    entropySq g τ (fun x => φ x * w x) + entropySq g τ (fun x => ψ x * w x) =
      entropySq g τ w + ∫ x, (4 * τ * (gradInner g φ φ x + gradInner g ψ ψ x) +
        (Real.negMulLog (φ x ^ 2) + Real.negMulLog (ψ x ^ 2))) * w x ^ 2
          ∂(Riemannian.volumeMeasure g) := by
  have hφw : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => φ x * w x := hφ.smul hw
  have hψw : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => ψ x * w x := hψ.smul hw
  have he := integrable_of_continuous g (continuous_localizationError g τ hφ hψ hw.continuous)
  unfold entropySq
  rw [← integral_add (integrable_entropySqDensity g τ hφw) (integrable_entropySqDensity g τ hψw),
    ← integral_add (integrable_entropySqDensity g τ hw) he]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hg := gradInner_mul_add_gradInner_mul g hφ hψ hw h1 x
  simp only [entropySqDensity, mul_pow, Real.negMulLog_mul]
  linear_combination (4 * τ) * hg + (τ * scal g x * w x ^ 2 + Real.negMulLog (w x ^ 2)
    - ((n : ℝ) / 2 * Real.log (4 * Real.pi * τ) + n) * w x ^ 2) * h1 x

/-- With non-negative cutoffs and a bound `A` of the error where both are non-zero, the entropy of
`w` is at least the sum of those of the pieces less `A` times the mass of the transition. -/
theorem entropySq_mul_add_entropySq_mul_le (τ : ℝ) {φ ψ w : M → ℝ}
    (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ) (hψ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ)
    (hw : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ w) (h1 : ∀ x, φ x ^ 2 + ψ x ^ 2 = 1)
    (hφ0 : ∀ x, 0 ≤ φ x) (hψ0 : ∀ x, 0 ≤ ψ x) {A : ℝ}
    (hA : ∀ x, φ x ≠ 0 → ψ x ≠ 0 → 4 * τ * (gradInner g φ φ x + gradInner g ψ ψ x) +
      (Real.negMulLog (φ x ^ 2) + Real.negMulLog (ψ x ^ 2)) ≤ A) :
    entropySq g τ (fun x => φ x * w x) + entropySq g τ (fun x => ψ x * w x) ≤
      entropySq g τ w +
        A * ∫ x in {x | φ x ≠ 0 ∧ ψ x ≠ 0}, w x ^ 2 ∂(Riemannian.volumeMeasure g) := by
  have hS : MeasurableSet {x | φ x ≠ 0 ∧ ψ x ≠ 0} :=
    ((isOpen_ne_fun hφ.continuous continuous_const).inter
      (isOpen_ne_fun hψ.continuous continuous_const)).measurableSet
  rw [entropySq_mul_add_entropySq_mul g τ hφ hψ hw h1, ← integral_const_mul,
    ← integral_indicator hS]
  refine add_le_add le_rfl (integral_mono
    (integrable_of_continuous g (continuous_localizationError g τ hφ hψ hw.continuous))
    ((integrable_of_continuous g (f := fun x => A * w x ^ 2)
      (continuous_const.mul (hw.continuous.pow 2))).indicator hS) fun x => ?_)
  by_cases hx : φ x ≠ 0 ∧ ψ x ≠ 0
  · rw [indicator_of_mem (show x ∈ {x | φ x ≠ 0 ∧ ψ x ≠ 0} from hx)]
    exact mul_le_mul_of_nonneg_right (hA x hx.1 hx.2) (sq_nonneg _)
  · rw [indicator_of_notMem (show x ∉ {x | φ x ≠ 0 ∧ ψ x ≠ 0} from hx)]
    refine le_of_eq ?_
    have hle : ∀ a b : M → ℝ, (∀ z, a z ^ 2 + b z ^ 2 = 1) → ∀ z, a z ≤ 1 := fun a b h z => by
      nlinarith [h z, sq_nonneg (b z), sq_nonneg (a z - 1)]
    rcases not_and_or.1 hx with h | h <;> rw [not_not] at h
    · have hb : ψ x = 1 := by nlinarith [h1 x, hψ0 x, h]
      rw [gradInner_eq_zero_of_eq_zero g hφ0 h, gradInner_eq_zero_of_eq_one g
        (hle ψ φ fun z => by rw [add_comm]; exact h1 z) hb, h, hb]
      simp
    · have hb : φ x = 1 := by nlinarith [h1 x, hφ0 x, h]
      rw [gradInner_eq_zero_of_eq_zero g hψ0 h, gradInner_eq_zero_of_eq_one g (hle φ ψ h1) hb,
        h, hb]
      simp

end Global

end Riemannian
