/-
Perelman's entropy as a functional of the square root of the density.
-/
import Canon.Lemmas.Riemannian.Entropy.LowerBound

/-!
# The entropy in the square root of the density

For a smooth function `w` of any mass `m = ∫ w²` put
`E(τ, w) = ∫ τ (4 |dw|² + R w²) + negMulLog (w²) - (n/2 log (4πτ) + n) w²`.
It is the entropy of `w²` for positive `w` of mass one, and makes sense for functions with zeros,
so for functions cut off to a region.

* `Riemannian.Global.entropySq`, `entropySq_sqrt`, `entropySq_eq`.
* `Riemannian.Global.le_entropySq_of_le_entropy`: a lower bound `μ` of the entropy gives
  `μ m + negMulLog m ≤ E(τ, w)`.
* `Riemannian.Global.le_entropySq_of_le_scal`: at a larger scale the bound improves where the
  scalar curvature is large.
-/

open scoped Manifold ContDiff Topology
open Bundle MeasureTheory Filter Set

namespace Riemannian.Global

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

/-- The integrand of the entropy at the scale `τ` in the square root `w` of the density. -/
noncomputable def entropySqDensity (τ : ℝ) (w : M → ℝ) (x : M) : ℝ :=
  τ * (4 * gradInner g w w x + scal g x * w x ^ 2) + Real.negMulLog (w x ^ 2)
    - ((n : ℝ) / 2 * Real.log (4 * Real.pi * τ) + n) * w x ^ 2

/-- The entropy at the scale `τ` in the square root `w` of the density. -/
noncomputable def entropySq [MeasurableSpace M] [BorelSpace M] (τ : ℝ) (w : M → ℝ) : ℝ :=
  ∫ x, entropySqDensity g τ w x ∂(Riemannian.volumeMeasure g)

/-- The integrand is continuous. -/
theorem continuous_entropySqDensity (τ : ℝ) {w : M → ℝ} (hw : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ w) :
    Continuous (entropySqDensity g τ w) :=
  ((continuous_const.mul ((continuous_const.mul (contMDiff_gradInner g hw hw).continuous).add
    ((contMDiff_scal g).continuous.mul (hw.continuous.pow 2)))).add
    (Real.continuous_negMulLog.comp (hw.continuous.pow 2))).sub
    (continuous_const.mul (hw.continuous.pow 2))

variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- The integrand is integrable. -/
theorem integrable_entropySqDensity (τ : ℝ) {w : M → ℝ} (hw : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ w) :
    Integrable (entropySqDensity g τ w) (Riemannian.volumeMeasure g) :=
  integrable_of_continuous g (continuous_entropySqDensity g τ hw)

omit [CompactSpace M] [T2Space M] in
/-- The entropy of a positive density is that of its square root. -/
theorem entropySq_sqrt (τ : ℝ) {u : M → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u)
    (hpos : ∀ x, 0 < u x) : entropySq g τ (fun x => √(u x)) = entropy g τ u := by
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [entropySqDensity, entropyDensity, gradInner_self_div_eq g hu hpos,
    Real.sq_sqrt (hpos x).le, Real.negMulLog]
  ring

/-- The entropy split into its three terms. -/
theorem entropySq_eq (τ : ℝ) {w : M → ℝ} (hw : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ w) :
    entropySq g τ w =
      τ * (∫ x, (4 * gradInner g w w x + scal g x * w x ^ 2) ∂(Riemannian.volumeMeasure g))
        + (∫ x, Real.negMulLog (w x ^ 2) ∂(Riemannian.volumeMeasure g))
        - ((n : ℝ) / 2 * Real.log (4 * Real.pi * τ) + n) *
          ∫ x, w x ^ 2 ∂(Riemannian.volumeMeasure g) := by
  have hA := integrable_of_continuous g (f := fun x => 4 * gradInner g w w x + scal g x * w x ^ 2)
    ((continuous_const.mul (contMDiff_gradInner g hw hw).continuous).add
      ((contMDiff_scal g).continuous.mul (hw.continuous.pow 2)))
  have hB := integrable_of_continuous g (f := fun x => Real.negMulLog (w x ^ 2))
    (Real.continuous_negMulLog.comp (hw.continuous.pow 2))
  have hC := integrable_of_continuous g (f := fun x => w x ^ 2) (hw.continuous.pow 2)
  simp only [entropySq, entropySqDensity]
  rw [integral_sub, integral_add, integral_const_mul, integral_const_mul]
  exacts [hA.const_mul τ, hB, (hA.const_mul τ).add hB, hC.const_mul _]

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- The squared gradient is homogeneous of degree two. -/
theorem gradInner_const_mul_self {w : M → ℝ} (hw : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ w) (a : ℝ) (x : M) :
    gradInner g (fun z => a * w z) (fun z => a * w z) x = a ^ 2 * gradInner g w w x :=
  Coord.gradInner_of_pd_eq fun i => Coord.pd_const_mul (Coord.differentiableAt_of_contDiffOn
    (chartAt (EuclideanSpace ℝ (Fin n)) x).open_target
    (contDiffOn_comp_symm (chart_mem_atlas _ x) hw)
    ((chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x))) a i

/-- The entropy of a multiple. -/
theorem entropySq_const_mul (τ a : ℝ) {w : M → ℝ} (hw : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ w) :
    entropySq g τ (fun x => a * w x) = a ^ 2 * entropySq g τ w +
      Real.negMulLog (a ^ 2) * ∫ x, w x ^ 2 ∂(Riemannian.volumeMeasure g) := by
  simp only [entropySq]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add
    ((integrable_entropySqDensity g τ hw).const_mul _)
    ((integrable_of_continuous g (f := fun x => w x ^ 2) (hw.continuous.pow 2)).const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [entropySqDensity, gradInner_const_mul_self g hw, mul_pow, Real.negMulLog_mul]
  ring

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- The entropy integrand of the normalised density `Z⁻¹ (w² + ε)`, in terms of `w`. -/
theorem mul_entropyDensity_le {τ ε Z : ℝ} (hτ : 0 ≤ τ) (hε : 0 < ε) (hZ : 0 < Z) {w : M → ℝ}
    (hw : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ w) (x : M) :
    Z * entropyDensity g τ (fun z => Z⁻¹ * (w z ^ 2 + ε)) x - Real.log Z * (w x ^ 2 + ε) ≤
      τ * (4 * gradInner g w w x + scal g x * (w x ^ 2 + ε)) + Real.negMulLog (w x ^ 2 + ε)
        - ((n : ℝ) / 2 * Real.log (4 * Real.pi * τ) + n) * (w x ^ 2 + ε) := by
  have hη : 0 < w x ^ 2 + ε := add_pos_of_nonneg_of_pos (sq_nonneg _) hε
  have hdiv : w x ^ 2 / (w x ^ 2 + ε) * gradInner g w w x ≤ gradInner g w w x :=
    mul_le_of_le_one_left (gradInner_self_nonneg g w x)
      ((div_le_one hη).2 (le_add_of_nonneg_right hε.le))
  have hgrad : Z * ((2 * Z⁻¹ * w x) ^ 2 * gradInner g w w x / (Z⁻¹ * (w x ^ 2 + ε))) =
      4 * (w x ^ 2 / (w x ^ 2 + ε) * gradInner g w w x) := by
    field_simp
    ring
  have hlog : Real.log (Z⁻¹ * (w x ^ 2 + ε)) = Real.log (w x ^ 2 + ε) - Real.log Z := by
    rw [Real.log_mul (inv_ne_zero hZ.ne') hη.ne', Real.log_inv]
    ring
  have hone : Z * (Z⁻¹ * (w x ^ 2 + ε)) = w x ^ 2 + ε := by field_simp
  calc Z * entropyDensity g τ (fun z => Z⁻¹ * (w z ^ 2 + ε)) x - Real.log Z * (w x ^ 2 + ε)
      = τ * (Z * ((2 * Z⁻¹ * w x) ^ 2 * gradInner g w w x / (Z⁻¹ * (w x ^ 2 + ε))) +
          scal g x * (Z * (Z⁻¹ * (w x ^ 2 + ε))))
        - Z * (Z⁻¹ * (w x ^ 2 + ε)) * Real.log (Z⁻¹ * (w x ^ 2 + ε))
        - ((n : ℝ) / 2 * Real.log (4 * Real.pi * τ) + n) * (Z * (Z⁻¹ * (w x ^ 2 + ε)))
        - Real.log Z * (w x ^ 2 + ε) := by
        rw [entropyDensity, gradInner_mul_sq_add g hw Z⁻¹ ε x]
        ring
    _ ≤ _ := by
        rw [hgrad, hone, hlog, Real.negMulLog]
        have := mul_le_mul_of_nonneg_left hdiv hτ
        linarith

/-- A lower bound of the entropy of positive densities of mass one bounds the entropy of all
smooth square roots, whatever their mass. -/
theorem le_entropySq_of_le_entropy {τ μ : ℝ} (hτ : 0 ≤ τ)
    (hμ : ∀ u : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u → (∀ x, 0 < u x) →
      ∫ x, u x ∂(Riemannian.volumeMeasure g) = 1 → μ ≤ entropy g τ u)
    {w : M → ℝ} (hw : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ w) :
    μ * (∫ x, w x ^ 2 ∂(Riemannian.volumeMeasure g)) +
        Real.negMulLog (∫ x, w x ^ 2 ∂(Riemannian.volumeMeasure g)) ≤ entropySq g τ w := by
  set m := Riemannian.volumeMeasure g with hm
  have hfin : IsFiniteMeasure m := isFiniteMeasure_volumeMeasure g
  rcases isEmpty_or_nonempty M with hM | hM
  · have h0 : m = 0 := m.eq_zero_of_isEmpty
    simp [entropySq, ← hm, h0]
  set c := (n : ℝ) / 2 * Real.log (4 * Real.pi * τ) + n
  set Z : ℝ → ℝ := fun ε => (∫ x, w x ^ 2 ∂m) + ε * m.real univ with hZ
  set F : ℝ → M → ℝ := fun ε x => τ * (4 * gradInner g w w x + scal g x * (w x ^ 2 + ε))
    + Real.negMulLog (w x ^ 2 + ε) - c * (w x ^ 2 + ε)
  have hFc : Continuous (Function.uncurry F) := by
    have h1 : Continuous fun p : ℝ × M => gradInner g w w p.2 :=
      (contMDiff_gradInner g hw hw).continuous.comp continuous_snd
    have h2 : Continuous fun p : ℝ × M => scal g p.2 :=
      (contMDiff_scal g).continuous.comp continuous_snd
    have h3 : Continuous fun p : ℝ × M => w p.2 ^ 2 + p.1 :=
      ((hw.continuous.comp continuous_snd).pow 2).add continuous_fst
    exact ((continuous_const.mul ((continuous_const.mul h1).add (h2.mul h3))).add
      (Real.continuous_negMulLog.comp h3)).sub (continuous_const.mul h3)
  have hI : Continuous fun ε => ∫ x, F ε x ∂m := by
    have := continuous_parametric_integral_of_continuous (μ := m) hFc isCompact_univ
    simpa only [setIntegral_univ] using this
  have hposV : 0 < m.real univ :=
    ENNReal.toReal_pos (volumeMeasure_pos_of_isOpen g isOpen_univ univ_nonempty).ne'
      (measure_ne_top m _)
  have key : ∀ ε > 0, μ * Z ε + Real.negMulLog (Z ε) ≤ ∫ x, F ε x ∂m := by
    intro ε hε
    have hη : ∀ x, 0 < w x ^ 2 + ε := fun x => add_pos_of_nonneg_of_pos (sq_nonneg _) hε
    have hηs : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => w x ^ 2 + ε :=
      ((contDiff_id.pow 2).add (contDiff_const (c := ε))).contMDiff.comp hw
    have hw2 := integrable_of_continuous g (f := fun x => w x ^ 2) (hw.continuous.pow 2)
    have hint : ∫ x, (w x ^ 2 + ε) ∂m = Z ε := by
      rw [integral_add hw2 (integrable_const ε), integral_const, smul_eq_mul, hZ, mul_comm]
    have hZpos : 0 < Z ε :=
      add_pos_of_nonneg_of_pos (integral_nonneg fun x => sq_nonneg _) (mul_pos hε hposV)
    set u : M → ℝ := fun x => (Z ε)⁻¹ * (w x ^ 2 + ε) with hu
    have hus : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u :=
      ((contDiff_const (c := (Z ε)⁻¹)).mul contDiff_id).contMDiff.comp hηs
    have h1 : ∫ x, u x ∂m = 1 := by
      simp only [hu, integral_const_mul, hint]
      exact inv_mul_cancel₀ hZpos.ne'
    have h := hμ u hus (fun x => mul_pos (inv_pos.2 hZpos) (hη x)) h1
    have hpt : ∀ x, Z ε * entropyDensity g τ u x - Real.log (Z ε) * (w x ^ 2 + ε) ≤ F ε x :=
      mul_entropyDensity_le g hτ hε hZpos hw
    have hd : Integrable (entropyDensity g τ u) m :=
      integrable_of_continuous g (by
        have hgc := (contMDiff_gradInner g hus hus).continuous
        exact (((continuous_const.mul ((hgc.div hus.continuous fun x =>
          (mul_pos (inv_pos.2 hZpos) (hη x)).ne').add
          ((contMDiff_scal g).continuous.mul hus.continuous))).sub
          (Real.continuous_mul_log.comp hus.continuous)).sub
          (continuous_const.mul hus.continuous)))
    have hwe : Integrable (fun x => w x ^ 2 + ε) m := hw2.add (integrable_const ε)
    calc μ * Z ε + Real.negMulLog (Z ε)
        ≤ Z ε * entropy g τ u - Real.log (Z ε) * Z ε := by
          have := mul_le_mul_of_nonneg_left h hZpos.le
          rw [Real.negMulLog]
          linarith
      _ = ∫ x, (Z ε * entropyDensity g τ u x - Real.log (Z ε) * (w x ^ 2 + ε)) ∂m := by
          rw [integral_sub (hd.const_mul _) (hwe.const_mul _),
            integral_const_mul, integral_const_mul, hint]
          rfl
      _ ≤ ∫ x, F ε x ∂m := integral_mono
          ((hd.const_mul _).sub (hwe.const_mul _))
          (integrable_of_continuous g (hFc.uncurry_left ε)) hpt
  have hZc : Continuous Z := by
    simp only [hZ]
    fun_prop
  have hl : Continuous fun ε => μ * Z ε + Real.negMulLog (Z ε) :=
    (hZc.const_mul μ).add (Real.continuous_negMulLog.comp hZc)
  have h := le_of_tendsto_of_tendsto ((hl.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    ((hI.tendsto 0).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall key)
  simpa [hZ, F, entropySq, entropySqDensity, c] using h

/-- **Large scalar curvature improves the bound at larger scales.** If `w` has entropy at least
`μ m + negMulLog m` at the scale `τ₀`, `m = ∫ w²`, and the scalar curvature is at least `K` where
`w` does not vanish, then at a scale `τ ≥ τ₀` the bound holds with
`μ + (τ - τ₀) K - n/2 log (τ/τ₀)` in place of `μ`. -/
theorem le_entropySq_of_le_scal {τ₀ τ μ K : ℝ} (hτ₀ : 0 < τ₀) (hτ : τ₀ ≤ τ) {w : M → ℝ}
    (hw : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ w) (hK : ∀ x, w x ≠ 0 → K ≤ scal g x)
    (hμ : μ * (∫ x, w x ^ 2 ∂(Riemannian.volumeMeasure g)) +
      Real.negMulLog (∫ x, w x ^ 2 ∂(Riemannian.volumeMeasure g)) ≤ entropySq g τ₀ w) :
    (μ + (τ - τ₀) * K - (n : ℝ) / 2 * Real.log (τ / τ₀)) *
        (∫ x, w x ^ 2 ∂(Riemannian.volumeMeasure g)) +
      Real.negMulLog (∫ x, w x ^ 2 ∂(Riemannian.volumeMeasure g)) ≤ entropySq g τ w := by
  set m := Riemannian.volumeMeasure g
  have hA : K * (∫ x, w x ^ 2 ∂m) ≤ ∫ x, (4 * gradInner g w w x + scal g x * w x ^ 2) ∂m := by
    rw [← integral_const_mul]
    refine integral_mono (integrable_of_continuous g (continuous_const.mul (hw.continuous.pow 2)))
      (integrable_of_continuous g ((continuous_const.mul
        (contMDiff_gradInner g hw hw).continuous).add
        ((contMDiff_scal g).continuous.mul (hw.continuous.pow 2)))) fun x => ?_
    rcases eq_or_ne (w x) 0 with h0 | h0
    · simpa [h0] using gradInner_self_nonneg g w x
    · have := mul_le_mul_of_nonneg_right (hK x h0) (sq_nonneg (w x))
      linarith [gradInner_self_nonneg g w x]
  have hA' := mul_le_mul_of_nonneg_left hA (sub_nonneg.2 hτ)
  have hpos : 0 < τ := hτ₀.trans_le hτ
  rw [entropySq_eq g _ hw] at hμ ⊢
  rw [Real.log_mul (by positivity) hτ₀.ne'] at hμ
  rw [Real.log_mul (by positivity) hpos.ne', Real.log_div hpos.ne' hτ₀.ne']
  linarith

end Riemannian.Global
