/-
Passing a lower bound of the local entropy forwards along a Ricci flow.
-/
import Canon.Lemmas.Riemannian.Entropy.LowerBound
import Canon.Lemmas.Riemannian.Entropy.Local.Monotone

/-!
# Forwards transfer of the local entropy

* `Riemannian.Global.exists_entropySq_le_transfer`: if heat that starts above `η²` is at least
  `m₀` on a region at time `T`, a function of mass one supported there with entropy at most `E`
  at the scale `τ` gives one supported in that of `η` at time `0` with mass between `1/2` and `1`
  and entropy at most `E` plus a constant of `τ + T`, the gradient of `η` and `m₀` at the scale
  `τ + T`.
-/

open scoped Manifold ContDiff Topology
open Bundle Filter Set MeasureTheory
open Parabolic (IsSolutionOnManifold)

namespace Riemannian.Global

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {G : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {T τ E m₀ K : ℝ} {η ψ : M → ℝ} {B : Set M}

/-- The entropy of positive densities of mass at most `m` is bounded below. -/
theorem exists_le_entropy_of_integral_le (g : ContMDiffRiemannianMetric (𝓡 n) ∞
    (EuclideanSpace ℝ (Fin n)) (fun x : M => TangentSpace (𝓡 n) x)) (hn : 1 ≤ n) (hτ : 0 < τ)
    (m : ℝ) :
    ∃ L, 0 ≤ L ∧ ∀ u : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u → (∀ x, 0 < u x) →
      ∫ x, u x ∂(Riemannian.volumeMeasure g) ≤ m → -L ≤ entropy g τ u := by
  obtain ⟨C, hC⟩ := exists_le_entropy g hn τ
  refine ⟨|C| * |m| + m ^ 2, by positivity, fun u hu hpos hm => ?_⟩
  have hsq : ∀ x, √(u x) ^ 2 = u x := fun x => Real.sq_sqrt (hpos x).le
  have h := le_entropySq_of_le_entropy g hτ.le
    (fun v hv hvp hv1 => hC τ ⟨hτ, le_rfl⟩ v hv hvp hv1) (contMDiff_sqrt hu hpos)
  rw [entropySq_sqrt g τ hu hpos] at h
  simp only [hsq] at h
  set Z := ∫ x, u x ∂(Riemannian.volumeMeasure g)
  have hZ : 0 ≤ Z := integral_nonneg fun x => (hpos x).le
  have h1 : Z * Real.log Z ≤ Z * Z := mul_le_mul_of_nonneg_left (Real.log_le_self hZ) hZ
  have h2 : C * Z ≤ |C| * |m| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_of_nonneg hZ]
    exact mul_le_mul_of_nonneg_left (hm.trans (le_abs_self m)) (abs_nonneg C)
  have h3 : Z * Z ≤ m ^ 2 := by rw [pow_two]; exact mul_le_mul hm hm hZ (hZ.trans hm)
  rw [Real.negMulLog] at h
  linarith

/-- A positive density of mass one whose entropy is close to that of the square root `ψ`, with
small weight off the zero set of a positive function. -/
theorem exists_density_of_entropySq_le (g : ContMDiffRiemannianMetric (𝓡 n) ∞
    (EuclideanSpace ℝ (Fin n)) (fun x : M => TangentSpace (𝓡 n) x)) (hτ : 0 < τ) (hm₀ : 0 < m₀)
    {k : M → ℝ} (hk : Continuous k) (hk0 : ∀ x, 0 < k x) (hkψ : ∀ x, ψ x ≠ 0 → m₀ ≤ k x)
    (hψ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ) (hψ1 : ∫ x, ψ x ^ 2 ∂(Riemannian.volumeMeasure g) = 1)
    (hE : entropySq g τ ψ ≤ E) :
    ∃ φ : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ ∧ (∀ x, 0 < φ x) ∧
      ∫ x, φ x ∂(Riemannian.volumeMeasure g) = 1 ∧ entropy g τ φ ≤ E + 1 ∧
      ∫ x, φ x / k x ∂(Riemannian.volumeMeasure g) ≤ 2 / m₀ := by
  set μ := Riemannian.volumeMeasure g with hμ
  have : IsFiniteMeasure μ := isFiniteMeasure_volumeMeasure g
  set c := (n : ℝ) / 2 * Real.log (4 * Real.pi * τ) + n
  set Z : ℝ → ℝ := fun ε => 1 + ε * μ.real univ
  set F : ℝ → M → ℝ := fun ε x => τ * (4 * gradInner g ψ ψ x + scal g x * (ψ x ^ 2 + ε))
    + Real.negMulLog (ψ x ^ 2 + ε) - c * (ψ x ^ 2 + ε)
  have hk1 : Continuous fun x => 1 / k x := continuous_const.div hk fun x => (hk0 x).ne'
  have hFc : Continuous (Function.uncurry F) := by
    have h1 : Continuous fun p : ℝ × M => gradInner g ψ ψ p.2 :=
      (contMDiff_gradInner g hψ hψ).continuous.comp continuous_snd
    have h2 : Continuous fun p : ℝ × M => scal g p.2 :=
      (contMDiff_scal g).continuous.comp continuous_snd
    have h3 : Continuous fun p : ℝ × M => ψ p.2 ^ 2 + p.1 :=
      ((hψ.continuous.comp continuous_snd).pow 2).add continuous_fst
    exact ((continuous_const.mul ((continuous_const.mul h1).add (h2.mul h3))).add
      (Real.continuous_negMulLog.comp h3)).sub (continuous_const.mul h3)
  have hI : Continuous fun ε => ∫ x, F ε x ∂μ := by
    have := continuous_parametric_integral_of_continuous (μ := μ) hFc isCompact_univ
    simpa only [setIntegral_univ] using this
  have hI0 : ∫ x, F 0 x ∂μ ≤ E := by
    refine le_of_eq_of_le ?_ hE
    simp only [F, add_zero, entropySq, entropySqDensity, c, μ]
  -- two functions of the error, at most `E` and `1/m₀` at `0`
  have hZc : Continuous Z := continuous_const.add (continuous_id.mul continuous_const)
  have hc1 : ContinuousAt (fun ε => (∫ x, F ε x ∂μ) / Z ε + Real.log (Z ε)) 0 :=
    (hI.continuousAt.div hZc.continuousAt (by simp [Z])).add
      (hZc.continuousAt.log (by simp [Z]))
  have hc2 : ContinuousAt (fun ε => (1 / m₀ + ε * ∫ x, 1 / k x ∂μ) / Z ε) 0 :=
    (continuous_const.add (continuous_id.mul continuous_const)).continuousAt.div
      hZc.continuousAt (by simp [Z])
  have hv1 : (∫ x, F 0 x ∂μ) / Z 0 + Real.log (Z 0) < E + 1 := by
    rw [show Z 0 = 1 by simp [Z], div_one, Real.log_one, add_zero]
    linarith
  have hv2 : (1 / m₀ + 0 * ∫ x, 1 / k x ∂μ) / Z 0 < 2 / m₀ := by
    rw [show Z 0 = 1 by simp [Z], zero_mul, add_zero, div_one]
    exact div_lt_div_of_pos_right one_lt_two hm₀
  have hev := (hc1.eventually_mem (Iio_mem_nhds hv1)).and (hc2.eventually_mem (Iio_mem_nhds hv2))
  obtain ⟨ε, ⟨hε1, hε2⟩, hε : 0 < ε⟩ :=
    ((eventually_nhdsWithin_of_eventually_nhds hev).and (self_mem_nhdsWithin (s := Ioi 0))).exists
  have hψ2 := integrable_of_continuous g (f := fun x => ψ x ^ 2) (hψ.continuous.pow 2)
  have hVn : 0 ≤ ε * μ.real univ := mul_nonneg hε.le measureReal_nonneg
  have hZ : 0 < Z ε := by simp only [Z]; linarith
  have hint : ∫ x, (ψ x ^ 2 + ε) ∂μ = Z ε := by
    rw [integral_add hψ2 (integrable_const ε), hψ1, integral_const, smul_eq_mul]
    ring
  have hs : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => (Z ε)⁻¹ * (ψ x ^ 2 + ε) :=
    contMDiff_const.mul ((hψ.pow 2).add contMDiff_const)
  have hφ0 : ∀ x, 0 < (Z ε)⁻¹ * (ψ x ^ 2 + ε) := fun x =>
    mul_pos (inv_pos.2 hZ) (add_pos_of_nonneg_of_pos (sq_nonneg _) hε)
  refine ⟨_, hs, hφ0, by rw [integral_const_mul, hint, inv_mul_cancel₀ hZ.ne'], ?_, ?_⟩
  · have hi := integrable_of_continuous g (contMDiff_entropyDensity g (τ := τ) hs hφ0).continuous
    have hi' := integrable_of_continuous g (f := fun x => ψ x ^ 2 + ε)
      ((hψ.continuous.pow 2).add continuous_const)
    have hle := integral_mono ((hi.const_mul (Z ε)).sub (hi'.const_mul (Real.log (Z ε))))
      (integrable_of_continuous g (hFc.uncurry_left ε)) fun x =>
        mul_entropyDensity_le g hτ.le hε hZ hψ x
    rw [integral_sub' (hi.const_mul _) (hi'.const_mul _), integral_const_mul, integral_const_mul,
      ← hμ, hint] at hle
    refine le_trans ?_ hε1.le
    rw [← sub_le_iff_le_add, le_div_iff₀ hZ, entropy, sub_mul]
    linarith
  · refine le_trans ?_ hε2.le
    rw [div_eq_mul_inv _ (Z ε), mul_comm _ (Z ε)⁻¹]
    simp only [mul_div_assoc]
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hZ.le)
    calc ∫ x, (ψ x ^ 2 + ε) / k x ∂μ ≤ ∫ x, (1 / m₀ * ψ x ^ 2 + ε * (1 / k x)) ∂μ := by
          refine integral_mono (integrable_of_continuous g
            (((hψ.continuous.pow 2).add continuous_const).div hk fun x => (hk0 x).ne'))
            ((hψ2.const_mul _).add ((integrable_of_continuous g hk1).const_mul ε)) fun x => ?_
          show (ψ x ^ 2 + ε) / k x ≤ _
          rw [add_div, mul_one_div]
          refine add_le_add_left ?_ _ |>.trans (le_of_eq rfl)
          rcases eq_or_ne (ψ x) 0 with h0 | h0
          · simp [h0]
          · rw [div_mul_eq_mul_div, one_mul]
            exact div_le_div_of_nonneg_left (sq_nonneg _) hm₀ (hkψ x h0)
      _ = 1 / m₀ + ε * ∫ x, 1 / k x ∂μ := by
          rw [integral_add (hψ2.const_mul _) ((integrable_of_continuous g hk1).const_mul ε),
            integral_const_mul, integral_const_mul, hψ1, mul_one]

/-- **Forwards transfer of the local entropy.** -/
theorem exists_entropySq_le_transfer (hn : 1 ≤ n) (hT : 0 < T) (hG : IsRicciFlowOn G (Icc 0 T))
    (hη : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ η) (hη1 : ∀ x, η x ^ 2 ≤ 1 / 2) (hK0 : 0 ≤ K)
    (hK : ∀ x, gradInner (G 0) η η x ≤ K) (hm₀ : 0 < m₀)
    (hB : ∀ h, IsSolutionOnManifold n (fun s => lap (G s)) 0 T h → (∀ x, η x ^ 2 ≤ h 0 x) →
      (∀ x, 0 < h 0 x) → (∀ x, h 0 x ≤ 1) → ∀ y ∈ B, m₀ ≤ h T y)
    (hτ : 0 < τ) (hψ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ) (hψB : ∀ x ∉ B, ψ x = 0)
    (hψ1 : ∫ x, ψ x ^ 2 ∂(Riemannian.volumeMeasure (G T)) = 1)
    (hE : entropySq (G T) τ ψ ≤ E) :
    ∃ w : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ w ∧ tsupport w ⊆ tsupport η ∧
      ∫ x, w x ^ 2 ∂(Riemannian.volumeMeasure (G 0)) ∈ Icc (1 / 2 : ℝ) 1 ∧
      entropySq (G 0) (τ + T) w ≤ E + (4 * (τ + T) * K + 1) * (2 / m₀) + 2 := by
  set a := τ + T with ha_def
  have ha : T < a := by linarith
  have ha0 : 0 < a := hT.trans ha
  obtain ⟨L, hL0, hL⟩ := exists_le_entropy_of_integral_le (G 0) hn ha0 (2 / m₀)
  set c : ℝ := min (1 / 2) (min (m₀ / 4) (1 / (L + 1)))
  have hc : 0 < c := lt_min (by norm_num) (lt_min (by linarith) (by positivity))
  have hc2 : c ≤ m₀ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hcL : c * L ≤ 1 := by
    have := (min_le_right (1 / 2 : ℝ) _).trans (min_le_right (m₀ / 4) (1 / (L + 1)))
    rw [le_div_iff₀ (by linarith)] at this
    linarith
  obtain ⟨h, hh, hh0⟩ := exists_heat hG subset_rfl hT (h₀s := (hη.pow 2).add contMDiff_const)
    (h₀ := fun x => η x ^ 2 + c)
  have h0c : ∀ x, c ≤ h 0 x := fun x => by rw [hh0]; exact le_add_of_nonneg_left (sq_nonneg _)
  have h01 : ∀ x, h 0 x ≤ 1 := fun x => by
    rw [hh0]
    linarith [hη1 x, min_le_left (1 / 2 : ℝ) (min (m₀ / 4) (1 / (L + 1)))]
  have hTI : T ∈ Icc 0 T := right_mem_Icc.2 hT.le
  have h0I : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT.le
  have hTs := hh.contMDiff hTI
  have hTpos : ∀ x, 0 < h T x := fun x => hc.trans_le (le_of_le_heat hh h0c hTI x)
  have hmem : ∀ y ∈ B, m₀ ≤ h T y := hB h hh
    (fun x => by rw [hh0]; exact le_add_of_nonneg_right hc.le) (fun x => hc.trans_le (h0c x)) h01
  obtain ⟨φ, hφ, hφ0, hφ1, hφE, hφk⟩ := exists_density_of_entropySq_le (G T) hτ hm₀
    hTs.continuous hTpos (fun x hx => hmem x (by_contra fun hB' => hx (hψB x hB'))) hψ hψ1 hE
  have huT : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => φ x / h T x := hφ.div₀ hTs fun x => (hTpos x).ne'
  obtain ⟨u, huT', hupos, hus, hueq⟩ := exists_conjugateHeat hG subset_rfl hT.le huT
    (fun x => div_pos (hφ0 x) (hTpos x))
  obtain ⟨hmass, -⟩ := entropy_le_of_conjugateHeat (a := a) hT.le hG hus hupos ha hueq
  obtain ⟨hcons, hmono⟩ := localEntropy_le (a := a) hT.le hG hus hupos hueq hh
    (fun x => hc.le.trans (h0c x)) ha
  have huh : ∀ x, u T x * h T x = φ x := fun x => by
    rw [huT']; exact div_mul_cancel₀ _ (hTpos x).ne'
  have hu0 := contMDiff_of_jointly hus h0I
  have hM : ∫ x, u 0 x ∂(Riemannian.volumeMeasure (G 0)) ≤ 2 / m₀ := by
    rw [hmass, huT']; exact hφk
  have hM0 : 0 ≤ ∫ x, u 0 x ∂(Riemannian.volumeMeasure (G 0)) :=
    integral_nonneg fun x => (hupos 0 h0I x).le
  refine ⟨fun x => √(u 0 x) * η x, (contMDiff_sqrt hu0 (hupos 0 h0I)).mul hη,
    tsupport_mul_subset_right, ?_, ?_⟩
  · have e : ∫ x, (√(u 0 x) * η x) ^ 2 ∂(Riemannian.volumeMeasure (G 0)) =
        1 - c * ∫ x, u 0 x ∂(Riemannian.volumeMeasure (G 0)) := by
      simp only [mul_pow, Real.sq_sqrt (hupos 0 h0I _).le]
      rw [eq_sub_iff_add_eq, ← integral_const_mul, ← integral_add
        (integrable_of_continuous _ (f := fun x => u 0 x * η x ^ 2)
          (hu0.continuous.mul (hη.continuous.pow 2)))
        (integrable_of_continuous _ (f := fun x => c * u 0 x)
          (continuous_const.mul hu0.continuous)), ← hφ1]
      simp only [← huh]
      rw [← hcons]
      exact integral_congr_ae (Eventually.of_forall fun x => by
        show u 0 x * η x ^ 2 + c * u 0 x = u 0 x * h 0 x
        rw [hh0]; ring)
    rw [e]
    have h1 : c * ∫ x, u 0 x ∂(Riemannian.volumeMeasure (G 0)) ≤ m₀ / 4 * (2 / m₀) :=
      mul_le_mul hc2 hM hM0 (by linarith)
    rw [show m₀ / 4 * (2 / m₀) = (1 : ℝ) / 2 by field_simp; norm_num] at h1
    constructor <;> linarith [mul_nonneg hc.le hM0]
  · have hup : ∫ x, entropyV (G T) (a - T) (u T) x * h T x ∂(Riemannian.volumeMeasure (G T)) ≤
        E + 1 := by
      refine (integral_entropyV_mul_le (G T) (contMDiff_of_jointly hus hTI) (hupos T hTI) hTs
        hTpos (le_of_heat hh h01 hTI) (by linarith)).trans ?_
      rw [show (fun z => u T z * h T z) = φ from funext huh, show a - T = τ by linarith]
      exact hφE
    have hlow : ∫ x, entropyV (G 0) a (u 0) x * h 0 x ∂(Riemannian.volumeMeasure (G 0)) =
        ∫ x, entropyV (G 0) a (u 0) x * η x ^ 2 ∂(Riemannian.volumeMeasure (G 0)) +
          c * entropy (G 0) a (u 0) := by
      have hV := (contMDiff_entropyV (G 0) (τ := a) hu0 (hupos 0 h0I)).continuous
      rw [← integral_entropyV (G 0) hu0 (hupos 0 h0I) a, ← integral_const_mul, ← integral_add
        (integrable_of_continuous _ (f := fun x => entropyV (G 0) a (u 0) x * η x ^ 2)
          (hV.mul (hη.continuous.pow 2)))
        (integrable_of_continuous _ (f := fun x => c * entropyV (G 0) a (u 0) x)
          (continuous_const.mul hV))]
      exact integral_congr_ae (Eventually.of_forall fun x => by
        show entropyV (G 0) a (u 0) x * h 0 x = _
        rw [hh0]; ring)
    rw [integral_entropyV_mul_sq (G 0) hu0 (hupos 0 h0I) hη a] at hlow
    have herr : ∫ x, (4 * a * gradInner (G 0) η η x + Real.negMulLog (η x ^ 2)) * u 0 x
        ∂(Riemannian.volumeMeasure (G 0)) ≤ (4 * a * K + 1) * (2 / m₀) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hM (by positivity))
      rw [← integral_const_mul]
      refine integral_mono (integrable_of_continuous _ (((continuous_const.mul
        (contMDiff_gradInner _ hη hη).continuous).add (Real.continuous_negMulLog.comp
          (hη.continuous.pow 2))).mul hu0.continuous))
        (integrable_of_continuous _ (continuous_const.mul hu0.continuous)) fun x => ?_
      refine mul_le_mul_of_nonneg_right (add_le_add
        (mul_le_mul_of_nonneg_left (hK x) (by positivity)) ?_) (hupos 0 h0I x).le
      linarith [Real.negMulLog_le_one_sub_self (sq_nonneg (η x)), sq_nonneg (η x)]
    have hg := mul_le_mul_of_nonneg_left (hL (u 0) hu0 (hupos 0 h0I) hM) hc.le
    linarith

end Riemannian.Global
