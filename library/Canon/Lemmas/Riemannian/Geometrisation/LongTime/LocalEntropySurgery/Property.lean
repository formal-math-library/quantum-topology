/-
The entropy weighted by a solution of the heat equation, and weights with Hamilton's estimate.
-/
import Canon.Lemmas.Riemannian.Entropy.Local.Transfer

/-!
# Weighted bounds of the entropy

A weight is a smooth function `h` with `c ≤ h ≤ 3/4` and `t |dh|² ≤ -h² log h`, `t` the time since
it started. The bound `μ ∫ u ≤ ∫ v h` for all `u > 0` with `∫ u h = 1`, `v` Perelman's function of
`u`, is kept along a flow by `localEntropy_le` when the weight follows the heat equation. In the
square root `a` of `u` it says `μ ∫ a² + negMulLog ∫ h a² + ∫ q a² ≤ E(√h a)` with
`q = 4τ |d√h|² + negMulLog h`, which is the form that is localised at a surgery.

* `Riemannian.Global.IsEntropyWeight`, `weightError`, `WeightedEntropyGe`.
* `Riemannian.Global.WeightedEntropyGe.le_entropySq`, `weightedEntropyGe_of_le_entropySq`: the
  square form.
* `Riemannian.Global.exists_weight_start`: a weight made of a cutoff, whose bound depends only on
  the cutoff and on the entropy near its support.
* `Riemannian.Global.WeightedEntropyGe.exists_forward`: the bound moves forwards along a flow.
* `Riemannian.Global.WeightedEntropyGe.div_le_entropySq`: it bounds the entropy of the functions
  supported where the weight is not small.
-/

open scoped Manifold ContDiff Topology
open Bundle Filter Set MeasureTheory
open Parabolic (IsSolutionOnManifold)

namespace Riemannian.Global

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

/-- A weight of age `t`: its values lie in `[c, 3/4]` and Hamilton's estimate
`t |dh|² ≤ -h² log h` holds. -/
structure IsEntropyWeight (t c : ℝ) (h : M → ℝ) : Prop where
  /-- The weight is smooth. -/
  contMDiff : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ h
  /-- It is at least `c`. -/
  le_apply : ∀ x, c ≤ h x
  /-- It is at most `3/4`. -/
  apply_le : ∀ x, h x ≤ 3 / 4
  /-- The estimate. -/
  gradient : ∀ x, t * gradInner g h h x ≤ -(h x ^ 2 * Real.log (h x))

/-- The error `4τ |d√h|² + negMulLog h` of a weight. -/
noncomputable def weightError (τ : ℝ) (h : M → ℝ) (x : M) : ℝ :=
  4 * τ * gradInner g (fun z => √(h z)) (fun z => √(h z)) x + Real.negMulLog (h x)

/-- Perelman's function of every positive `u` with `∫ u h = 1`, integrated against the weight, is
at least `μ ∫ u`. -/
def WeightedEntropyGe [MeasurableSpace M] [BorelSpace M] (τ : ℝ) (h : M → ℝ) (μ : ℝ) : Prop :=
  ∀ u : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u → (∀ x, 0 < u x) →
    ∫ x, u x * h x ∂(Riemannian.volumeMeasure g) = 1 →
      μ * ∫ x, u x ∂(Riemannian.volumeMeasure g) ≤
        ∫ x, entropyV g τ u x * h x ∂(Riemannian.volumeMeasure g)

variable {g} {t c τ μ : ℝ} {h : M → ℝ}

/-- The error is continuous. -/
theorem continuous_weightError (hh : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ h) (hpos : ∀ x, 0 < h x) :
    Continuous (weightError g τ h) :=
  (continuous_const.mul (contMDiff_gradInner g (contMDiff_sqrt hh hpos)
    (contMDiff_sqrt hh hpos)).continuous).add (Real.continuous_negMulLog.comp hh.continuous)

/-- The error is not negative. -/
theorem weightError_nonneg (hτ : 0 ≤ τ) (x : M) (h0 : 0 ≤ h x) (h1 : h x ≤ 1) :
    0 ≤ weightError g τ h x :=
  add_nonneg (mul_nonneg (by positivity) (gradInner_self_nonneg g _ x))
    (Real.negMulLog_nonneg h0 h1)

/-- The error of a weight is bounded by the ratio of the scale to the age. -/
theorem IsEntropyWeight.weightError_le_add (hh : IsEntropyWeight g t c h) (hc : 0 < c) (ht : 0 < t)
    (hτ : 0 ≤ τ) (x : M) : weightError g τ h x ≤ τ / t + 1 := by
  have hpos : ∀ z, 0 < h z := fun z => hc.trans_le (hh.le_apply z)
  have hx := hpos x
  have hN : Real.negMulLog (h x) ≤ 1 := by
    linarith [Real.negMulLog_le_one_sub_self hx.le]
  have hsq : 4 * gradInner g (fun z => √(h z)) (fun z => √(h z)) x = gradInner g h h x / h x :=
    (gradInner_self_div_eq g hh.contMDiff hpos x).symm
  have hdiv : gradInner g h h x / h x ≤ 1 / t := by
    rw [div_le_div_iff₀ hx ht]
    have := hh.gradient x
    have e : -(h x ^ 2 * Real.log (h x)) = h x * Real.negMulLog (h x) := by
      rw [Real.negMulLog]; ring
    rw [e] at this
    linarith [mul_le_mul_of_nonneg_left hN hx.le]
  unfold weightError
  have := mul_le_mul_of_nonneg_left (hsq.trans_le hdiv) hτ
  rw [mul_one_div] at this
  linarith

/-- The error of a weight is at most a multiple of the weight. -/
theorem IsEntropyWeight.weightError_le (hh : IsEntropyWeight g t c h) (hc : 0 < c) (ht : 0 < t)
    (hτ : 0 ≤ τ) (x : M) : weightError g τ h x ≤ (τ / t + 1) / c * h x := by
  refine (hh.weightError_le_add hc ht hτ x).trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  exact mul_le_mul_of_nonneg_left (hh.le_apply x) (by positivity)

variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

omit [CompactSpace M] [T2Space M] in
/-- A smaller bound holds as well. -/
theorem WeightedEntropyGe.mono {μ' : ℝ} (hP : WeightedEntropyGe g τ h μ) (hle : μ' ≤ μ) :
    WeightedEntropyGe g τ h μ' := fun u hu hpos hone =>
  (mul_le_mul_of_nonneg_right hle (integral_nonneg fun x => (hpos x).le)).trans
    (hP u hu hpos hone)

/-- **The square form of a weighted bound.** -/
theorem WeightedEntropyGe.le_entropySq (hP : WeightedEntropyGe g τ h μ) (hτ : 0 ≤ τ)
    (hh : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ h) (hh0 : ∀ x, 0 < h x) {a : M → ℝ}
    (ha : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ a) :
    μ * (∫ x, a x ^ 2 ∂(Riemannian.volumeMeasure g)) +
        Real.negMulLog (∫ x, h x * a x ^ 2 ∂(Riemannian.volumeMeasure g)) +
        ∫ x, weightError g τ h x * a x ^ 2 ∂(Riemannian.volumeMeasure g) ≤
      Global.entropySq g τ (fun x => √(h x) * a x) := by
  set m := Riemannian.volumeMeasure g with hm
  have : IsFiniteMeasure m := isFiniteMeasure_volumeMeasure g
  rcases isEmpty_or_nonempty M with hM | hM
  · simp [entropySq, ← hm, m.eq_zero_of_isEmpty]
  set ψ : M → ℝ := fun x => √(h x) * a x with hψdef
  have hsh := contMDiff_sqrt hh hh0
  have hψ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ := hsh.mul ha
  have hψ2 : ∀ x, ψ x ^ 2 = h x * a x ^ 2 := fun x => by
    simp only [hψdef, mul_pow, Real.sq_sqrt (hh0 x).le]
  set k := (n : ℝ) / 2 * Real.log (4 * Real.pi * τ) + n
  set q := weightError g τ h
  have hqc : Continuous q := continuous_weightError hh hh0
  have hki : Continuous fun x => 1 / h x := continuous_const.div hh.continuous fun x => (hh0 x).ne'
  have hint : ∀ {F : M → ℝ}, Continuous F → Integrable F m := fun hF =>
    integrable_of_continuous g hF
  have ha2 : Continuous fun x => a x ^ 2 := ha.continuous.pow 2
  set X : ℝ → ℝ := fun ε => (∫ x, a x ^ 2 ∂m) + ε * ∫ x, 1 / h x ∂m
  set Z : ℝ → ℝ := fun ε => (∫ x, ψ x ^ 2 ∂m) + ε * m.real univ
  set W : ℝ → ℝ := fun ε => (∫ x, q x * a x ^ 2 ∂m) + ε * ∫ x, q x * (1 / h x) ∂m
  set F : ℝ → M → ℝ := fun ε x => τ * (4 * gradInner g ψ ψ x + scal g x * (ψ x ^ 2 + ε))
    + Real.negMulLog (ψ x ^ 2 + ε) - k * (ψ x ^ 2 + ε)
  have hFc : Continuous (Function.uncurry F) := by
    have h1 : Continuous fun p : ℝ × M => gradInner g ψ ψ p.2 :=
      (contMDiff_gradInner g hψ hψ).continuous.comp continuous_snd
    have h2 : Continuous fun p : ℝ × M => scal g p.2 :=
      (contMDiff_scal g).continuous.comp continuous_snd
    have h3 : Continuous fun p : ℝ × M => ψ p.2 ^ 2 + p.1 :=
      ((hψ.continuous.comp continuous_snd).pow 2).add continuous_fst
    exact ((continuous_const.mul ((continuous_const.mul h1).add (h2.mul h3))).add
      (Real.continuous_negMulLog.comp h3)).sub (continuous_const.mul h3)
  have hI : Continuous fun ε => ∫ x, F ε x ∂m := by
    have := continuous_parametric_integral_of_continuous (μ := m) hFc isCompact_univ
    simpa only [setIntegral_univ] using this
  have hposV : 0 < m.real univ :=
    ENNReal.toReal_pos (volumeMeasure_pos_of_isOpen g isOpen_univ univ_nonempty).ne'
      (measure_ne_top m _)
  have key : ∀ ε > 0, μ * X ε + Real.negMulLog (Z ε) + W ε ≤ ∫ x, F ε x ∂m := by
    intro ε hε
    have hZ : 0 < Z ε :=
      add_pos_of_nonneg_of_pos (integral_nonneg fun x => sq_nonneg _) (mul_pos hε hposV)
    set φ : M → ℝ := fun x => (Z ε)⁻¹ * (ψ x ^ 2 + ε) with hφdef
    have hφ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ := contMDiff_const.mul ((hψ.pow 2).add contMDiff_const)
    have hφ0 : ∀ x, 0 < φ x := fun x =>
      mul_pos (inv_pos.2 hZ) (add_pos_of_nonneg_of_pos (sq_nonneg _) hε)
    have hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => φ x / h x := hφ.div₀ hh fun x => (hh0 x).ne'
    have hupos : ∀ x, 0 < φ x / h x := fun x => div_pos (hφ0 x) (hh0 x)
    have hψε : Integrable (fun x => ψ x ^ 2 + ε) m :=
      hint (F := fun x => ψ x ^ 2 + ε) ((hψ.continuous.pow 2).add continuous_const)
    have hintψ : ∫ x, (ψ x ^ 2 + ε) ∂m = Z ε := by
      rw [integral_add (hint (F := fun x => ψ x ^ 2) (hψ.continuous.pow 2)) (integrable_const ε),
        integral_const,
        smul_eq_mul, mul_comm (m.real univ) ε]
    have hone : ∫ x, φ x ∂m = 1 := by
      simp only [hφdef, integral_const_mul, hintψ]
      exact inv_mul_cancel₀ hZ.ne'
    have heq : ∀ x, φ x / h x = (Z ε)⁻¹ * (a x ^ 2 + ε * (1 / h x)) := fun x => by
      simp only [hφdef, hψ2]
      field_simp [(hh0 x).ne']
    have hX : ∫ x, φ x / h x ∂m = (Z ε)⁻¹ * X ε := by
      simp only [heq]
      rw [integral_const_mul, integral_add (hint ha2)
        (hint (F := fun x => ε * (1 / h x)) (continuous_const.mul hki)),
        integral_const_mul]
    have hW : ∫ x, q x * (φ x / h x) ∂m = (Z ε)⁻¹ * W ε := by
      simp only [heq]
      have e : ∀ x, q x * ((Z ε)⁻¹ * (a x ^ 2 + ε * (1 / h x))) =
          (Z ε)⁻¹ * (q x * a x ^ 2 + ε * (q x * (1 / h x))) := fun x => by ring
      simp only [e]
      rw [integral_const_mul, integral_add (hint (F := fun x => q x * a x ^ 2) (hqc.mul ha2))
        (hint (F := fun x => ε * (q x * (1 / h x))) (continuous_const.mul (hqc.mul hki))),
        integral_const_mul]
    have hVh := hP _ hu hupos (by
      rw [← hone]
      exact integral_congr_ae (Eventually.of_forall fun x => div_mul_cancel₀ _ (hh0 x).ne'))
    have hid := integral_entropyV_mul_sq g hu hupos hsh τ
    simp only [Real.sq_sqrt (hh0 _).le] at hid
    rw [hid, show (fun z => √(φ z / h z) * √(h z)) = fun z => √(φ z) from funext fun z => by
      rw [← Real.sqrt_mul (hupos z).le, div_mul_cancel₀ _ (hh0 z).ne'],
      entropySq_sqrt g τ hφ hφ0, show (∫ x, (4 * τ * gradInner g (fun z => √(h z))
        (fun z => √(h z)) x + Real.negMulLog (h x)) * (φ x / h x) ∂m) =
        ∫ x, q x * (φ x / h x) ∂m from rfl, hX, hW] at hVh
    have hd := hint (contMDiff_entropyDensity g (τ := τ) hφ hφ0).continuous
    have hle := integral_mono ((hd.const_mul (Z ε)).sub (hψε.const_mul (Real.log (Z ε))))
      (hint (hFc.uncurry_left ε)) (mul_entropyDensity_le g hτ hε hZ hψ)
    rw [integral_sub' (hd.const_mul _) (hψε.const_mul _), integral_const_mul, integral_const_mul,
      hintψ] at hle
    have hmul := mul_le_mul_of_nonneg_left hVh hZ.le
    rw [mul_sub, ← mul_assoc (Z ε) (Z ε)⁻¹, mul_inv_cancel₀ hZ.ne', one_mul, ← mul_assoc,
      mul_comm (Z ε) μ, mul_assoc, ← mul_assoc (Z ε) (Z ε)⁻¹, mul_inv_cancel₀ hZ.ne',
      one_mul] at hmul
    rw [Real.negMulLog]
    simp only [entropy, hm] at hle hmul ⊢
    linarith
  have hl : Continuous fun ε => μ * X ε + Real.negMulLog (Z ε) + W ε := by
    simp only [X, Z, W]
    fun_prop
  have := le_of_tendsto_of_tendsto ((hl.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    ((hI.tendsto 0).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall key)
  simpa [X, Z, W, F, entropySq, entropySqDensity, k, hψ2] using this

/-- The square form on the functions with `∫ h a² = 1` gives the weighted bound. -/
theorem weightedEntropyGe_of_le_entropySq (hh : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ h)
    (hh0 : ∀ x, 0 < h x)
    (hle : ∀ a : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ a →
      ∫ x, h x * a x ^ 2 ∂(Riemannian.volumeMeasure g) = 1 →
      μ * (∫ x, a x ^ 2 ∂(Riemannian.volumeMeasure g)) +
          ∫ x, weightError g τ h x * a x ^ 2 ∂(Riemannian.volumeMeasure g) ≤
        Global.entropySq g τ (fun x => √(h x) * a x)) :
    WeightedEntropyGe g τ h μ := fun u hu hpos hone => by
  have hsq : ∀ x, √(u x) ^ 2 = u x := fun x => Real.sq_sqrt (hpos x).le
  have := hle _ (contMDiff_sqrt hu hpos) (by simp only [hsq, mul_comm (h _), hone])
  simp only [hsq] at this
  have hid := integral_entropyV_mul_sq g hu hpos (contMDiff_sqrt hh hh0) τ
  simp only [Real.sq_sqrt (hh0 _).le, mul_comm (√(u _)) (√(h _))] at hid
  rw [hid]
  simp only [weightError] at this
  linarith

/-- **The weight at the start.** If `η` takes values in `[0, 1]` with `|dη|² ≤ K`, the functions
supported in its support have entropy at least `-C m + negMulLog m`, `m` their mass, and all
entropies are at least `μg`, then for small `c` the weight `η²/2 + c` has the age `c / (8K + 1)`
and a bound that knows nothing of `μg` and `c`. -/
theorem exists_weight_start (hc : 0 < c) (hc1 : c ≤ 1 / 4) (hτ : 0 ≤ τ) {K C μg : ℝ} (hK : 0 ≤ K)
    {η : M → ℝ} (hη : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ η) (hη1 : ∀ x, η x ∈ Icc 0 1)
    (hηK : ∀ x, gradInner g η η x ≤ K)
    (hloc : ∀ w : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ w → tsupport w ⊆ tsupport η →
      -C * (∫ x, w x ^ 2 ∂(Riemannian.volumeMeasure g)) +
        Real.negMulLog (∫ x, w x ^ 2 ∂(Riemannian.volumeMeasure g)) ≤ entropySq g τ w)
    (hglob : ∀ u : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u → (∀ x, 0 < u x) →
      ∫ x, u x ∂(Riemannian.volumeMeasure g) = 1 → μg ≤ entropy g τ u)
    (hcμ : -1 ≤ c * μg) :
    IsEntropyWeight g (c / (8 * K + 1)) c (fun x => η x ^ 2 / 2 + c) ∧
      WeightedEntropyGe g τ (fun x => η x ^ 2 / 2 + c) (-(|C| + 4 * τ * K + 4)) := by
  set h₀ : M → ℝ := fun x => η x ^ 2 / 2 + c with hh₀
  have hlow : ∀ x, c ≤ h₀ x := fun x => le_add_of_nonneg_left (by positivity)
  have hup : ∀ x, h₀ x ≤ 3 / 4 := fun x => by
    have := pow_le_one₀ (n := 2) (hη1 x).1 (hη1 x).2
    simp only [hh₀]
    linarith
  have hs : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ h₀ := ((hη.pow 2).div_const 2).add contMDiff_const
  refine ⟨⟨hs, hlow, hup, fun x => ?_⟩, fun u hu hpos hone => ?_⟩
  · have hg : gradInner g h₀ h₀ x = η x ^ 2 * gradInner g η η x := by
      have := gradInner_mul_sq_add g hη (1 / 2) (2 * c) x
      rw [show h₀ = fun z => 1 / 2 * (η z ^ 2 + 2 * c) from funext fun z => by
        simp only [hh₀]; ring, this]
      ring
    have hlog : Real.log (h₀ x) ≤ -(1 / 4) := by
      linarith [Real.log_le_sub_one_of_pos (hc.trans_le (hlow x)), hup x]
    have h1 : gradInner g h₀ h₀ x ≤ 2 * h₀ x * K := by
      rw [hg]
      exact mul_le_mul (by simp only [hh₀]; linarith) (hηK x) (gradInner_self_nonneg g η x)
        (by linarith [hlow x])
    have h2 : c / (8 * K + 1) * gradInner g h₀ h₀ x ≤ h₀ x ^ 2 / 4 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      refine (mul_le_mul_of_nonneg_left h1 hc.le).trans ?_
      nlinarith [mul_le_mul_of_nonneg_right (hlow x) (mul_nonneg (hc.le.trans (hlow x)) hK),
        sq_nonneg (h₀ x)]
    nlinarith [mul_le_mul_of_nonneg_left hlog (sq_nonneg (h₀ x))]
  set m := Riemannian.volumeMeasure g
  have hfin : IsFiniteMeasure m := isFiniteMeasure_volumeMeasure g
  have hint : ∀ {F : M → ℝ}, Continuous F → Integrable F m := fun hF =>
    integrable_of_continuous g hF
  have hV := (contMDiff_entropyV g (τ := τ) hu hpos).continuous
  set X := ∫ x, u x ∂m
  set Y := ∫ x, u x * η x ^ 2 ∂m with hY
  have hY0 : 0 ≤ Y := integral_nonneg fun x => mul_nonneg (hpos x).le (sq_nonneg _)
  have hX0 : 0 ≤ X := integral_nonneg fun x => (hpos x).le
  have hsum : Y / 2 + c * X = 1 := by
    rw [← hone, hY, ← integral_div, ← integral_const_mul, ← integral_add
      (hint (F := fun x => u x * η x ^ 2 / 2)
        ((hu.continuous.mul (hη.continuous.pow 2)).div_const 2))
      (hint (F := fun x => c * u x) (continuous_const.mul hu.continuous))]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [hh₀]; ring)
  have hX1 : 1 ≤ X := by
    rw [← hone]
    exact integral_mono (hint (hu.continuous.mul hs.continuous)) (hint hu.continuous) fun x =>
      mul_le_of_le_one_right (hpos x).le (by linarith [hup x])
  have hsplit : ∫ x, entropyV g τ u x * h₀ x ∂m =
      (∫ x, entropyV g τ u x * η x ^ 2 ∂m) / 2 + c * ∫ x, entropyV g τ u x ∂m := by
    rw [← integral_div, ← integral_const_mul, ← integral_add
      (hint (F := fun x => entropyV g τ u x * η x ^ 2 / 2)
        ((hV.mul (hη.continuous.pow 2)).div_const 2))
      (hint (F := fun x => c * entropyV g τ u x) (continuous_const.mul hV))]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [hh₀]; ring)
  rw [hsplit, integral_entropyV g hu hpos τ, integral_entropyV_mul_sq g hu hpos hη τ]
  -- the part near the support
  have hw := hloc (fun x => √(u x) * η x) ((contMDiff_sqrt hu hpos).mul hη)
    tsupport_mul_subset_right
  rw [show ∫ x, (√(u x) * η x) ^ 2 ∂m = Y from integral_congr_ae (Eventually.of_forall fun x => by
    simp only [mul_pow, Real.sq_sqrt (hpos x).le])] at hw
  have herr : ∫ x, (4 * τ * gradInner g η η x + Real.negMulLog (η x ^ 2)) * u x ∂m ≤
      (4 * τ * K + 1) * X := by
    rw [← integral_const_mul]
    refine integral_mono (hint (((continuous_const.mul
      (contMDiff_gradInner g hη hη).continuous).add (Real.continuous_negMulLog.comp
        (hη.continuous.pow 2))).mul hu.continuous)) (hint (continuous_const.mul hu.continuous))
      fun x => mul_le_mul_of_nonneg_right (add_le_add
        (mul_le_mul_of_nonneg_left (hηK x) (by positivity)) ?_) (hpos x).le
    linarith [Real.negMulLog_le_one_sub_self (sq_nonneg (η x)), sq_nonneg (η x)]
  -- the constant part
  have hall := le_entropySq_of_le_entropy g hτ hglob (contMDiff_sqrt hu hpos)
  rw [entropySq_sqrt g τ hu hpos] at hall
  simp only [Real.sq_sqrt (hpos _).le] at hall
  have hXc : X ≤ 1 / c := by rw [le_div_iff₀ hc]; linarith
  have hnX : -X ≤ c * Real.negMulLog X := by
    have h1 : Real.log X ≤ Real.log (1 / c) := Real.log_le_log (by linarith) hXc
    have h2 : c * Real.log (1 / c) ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (one_div_pos.2 hc)
      have := mul_le_mul_of_nonneg_left this hc.le
      rw [mul_sub, mul_one_div_cancel hc.ne'] at this
      linarith
    rw [Real.negMulLog]
    nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hc.le hX0),
      mul_le_mul_of_nonneg_left h2 hX0]
  have hnY : -2 ≤ Real.negMulLog Y := by
    rcases le_or_gt Y 1 with h | h
    · linarith [Real.negMulLog_nonneg hY0 h]
    · rw [Real.negMulLog]
      nlinarith [Real.log_le_sub_one_of_pos (one_pos.trans h),
        show Y ≤ 2 by nlinarith [mul_nonneg hc.le hX0]]
  have hCY : -|C| * X ≤ -C * Y / 2 := by
    nlinarith [le_abs_self C, abs_nonneg C, mul_nonneg hc.le hX0]
  have hcall := mul_le_mul_of_nonneg_left hall hc.le
  have hμX : -X ≤ c * (μg * X) := by
    have := mul_le_mul_of_nonneg_right hcμ hX0
    linarith
  rw [mul_add] at hcall
  nlinarith [mul_nonneg (mul_nonneg hτ hK) hX0]

variable {G : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {T σ a : ℝ}

/-- **A weighted bound moves forwards along a flow**, with the weight solving the heat equation;
the weight stays above every fixed function below it less a bound of its Laplacians times the
time. -/
theorem WeightedEntropyGe.exists_forward (hT : 0 < T) (hG : IsRicciFlowOn G (Icc 0 T))
    (hσ : 0 ≤ σ) (hc : 0 < c) {h₀ : M → ℝ} (hw : IsEntropyWeight (G 0) σ c h₀) (ha : T < a)
    (hP : WeightedEntropyGe (G 0) a h₀ μ) :
    ∃ h₁, IsEntropyWeight (G T) (T + σ) c h₁ ∧ WeightedEntropyGe (G T) (a - T) h₁ μ ∧
      ∀ (η : M → ℝ) (A : ℝ), ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ η →
        (∀ s ∈ Icc 0 T, ∀ x, -A ≤ lap (G s) η x) → (∀ x, η x ≤ h₀ x) →
          ∀ x, η x - A * T ≤ h₁ x := by
  obtain ⟨h, hh, hh0⟩ := exists_heat hG subset_rfl hT hw.contMDiff
  have hTI : T ∈ Icc 0 T := right_mem_Icc.2 hT.le
  have h0I : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT.le
  have hlow : ∀ x, c ≤ h 0 x := fun x => by rw [hh0]; exact hw.le_apply x
  have hpos : ∀ x, 0 < h 0 x := fun x => hc.trans_le (hlow x)
  have hwT : IsEntropyWeight (G T) (T + σ) c (h T) :=
    ⟨hh.contMDiff hTI, le_of_le_heat hh hlow hTI,
      le_of_heat hh (fun x => by rw [hh0]; exact hw.apply_le x) hTI, fun x => by
      simpa using sub_mul_gradInner_le_of_heat hG hh hpos (a := -σ) (neg_nonpos.2 hσ)
        (fun z => by simpa [hh0] using hw.gradient z) hTI x⟩
  refine ⟨h T, hwT, fun u hu hupos hone => ?_, fun η A hη hlap h0 =>
    sub_mul_le_of_heat_of_le_lap hh hη hlap (fun x => by rw [hh0]; exact h0 x) hTI⟩
  obtain ⟨v, hvT, hvpos, hvs, hveq⟩ := exists_conjugateHeat hG subset_rfl hT.le hu hupos
  obtain ⟨hmass, -⟩ := entropy_le_of_conjugateHeat (a := a) hT.le hG hvs hvpos ha hveq
  obtain ⟨hcons, hmono⟩ := localEntropy_le (a := a) hT.le hG hvs hvpos hveq hh
    (fun x => (hpos x).le) ha
  have := hP (v 0) (contMDiff_of_jointly hvs h0I) (hvpos 0 h0I) (by
    rw [← hh0, hcons, hvT]; exact hone)
  rw [← hh0, hmass, hvT] at this
  rw [hvT] at hmono
  exact this.trans hmono

/-- A weighted bound bounds the entropy of functions supported where the weight is at least
`m`. -/
theorem WeightedEntropyGe.div_le_entropySq (hP : WeightedEntropyGe g τ h μ) (hτ : 0 ≤ τ)
    (hμ : μ ≤ 0) (hh : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ h) (hh0 : ∀ x, 0 < h x) (hh1 : ∀ x, h x ≤ 1)
    {m : ℝ} (hm : 0 < m) {ψ : M → ℝ} (hψ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ)
    (hψm : ∀ x, ψ x ≠ 0 → m ≤ h x) (hψ1 : ∫ x, ψ x ^ 2 ∂(Riemannian.volumeMeasure g) = 1) :
    μ / m ≤ entropySq g τ ψ := by
  have hsh := contMDiff_sqrt hh hh0
  have hs0 : ∀ x, √(h x) ≠ 0 := fun x => (Real.sqrt_pos.2 (hh0 x)).ne'
  have ha : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => ψ x / √(h x) := hψ.div₀ hsh hs0
  have key := hP.le_entropySq hτ hh hh0 ha
  simp only [fun x => show √(h x) * (ψ x / √(h x)) = ψ x from mul_div_cancel₀ _ (hs0 x), div_pow,
    Real.sq_sqrt (hh0 _).le, fun x => show h x * (ψ x ^ 2 / h x) = ψ x ^ 2 from
      mul_div_cancel₀ _ (hh0 x).ne', hψ1, Real.negMulLog_one, add_zero] at key
  have hq : 0 ≤ ∫ x, weightError g τ h x * (ψ x ^ 2 / h x) ∂(Riemannian.volumeMeasure g) :=
    integral_nonneg fun x => mul_nonneg (weightError_nonneg hτ x (hh0 x).le (hh1 x))
      (div_nonneg (sq_nonneg _) (hh0 x).le)
  have hle : ∫ x, ψ x ^ 2 / h x ∂(Riemannian.volumeMeasure g) ≤ 1 / m := by
    rw [← hψ1, ← integral_div]
    refine integral_mono (integrable_of_continuous g ((hψ.continuous.pow 2).div hh.continuous
      fun x => (hh0 x).ne')) (integrable_of_continuous g ((hψ.continuous.pow 2).div_const m))
      fun x => ?_
    rcases eq_or_ne (ψ x) 0 with h0 | h0
    · simp [h0]
    · exact div_le_div_of_nonneg_left (sq_nonneg _) hm (hψm x h0)
  have := mul_le_mul_of_nonpos_left hle hμ
  rw [mul_one_div] at this
  linarith

end Riemannian.Global
