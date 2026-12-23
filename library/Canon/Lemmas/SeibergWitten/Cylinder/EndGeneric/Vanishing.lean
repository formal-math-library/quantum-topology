/-
A gauge direction orthogonal to all compactly supported ones vanishes on a manifold with an end.
-/
import Canon.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Lemmas.Manifold.JetCutoff
import Canon.Lemmas.SeibergWitten.Cylinder.EndGeneric.GaugeKernel

/-!
# Square integrable gauge parameters

Let `τ` be an exhaustion of a framed three-manifold with bounded derivatives, as the coordinate
of a cylindrical end.  If the gauge direction of a square integrable smooth function `k` is
orthogonal to those of all smooth functions with compact support, testing with `θ² k` for
cut-offs `θ` far along the end shows that it vanishes: the error is at most `∫ k² |dθ|²`, which
tends to zero.

## Main results

* `SeibergWitten.Cylinder.exists_cutoff_seq`: cut-offs along an exhaustion.
* `SeibergWitten.Cylinder.gaugeDirectionField_eq_zero_of_orthogonal`: the vanishing.
-/

open Set Filter Topology MeasureTheory Quaternion Manifold Real
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

omit [IsManifold I ∞ M] in
/-- **Cut-offs along an exhaustion with bounded derivatives**: they increase to one, have compact
support and uniformly bounded derivatives, which vanish eventually at every point. -/
theorem exists_cutoff_seq {τ : M → ℝ} (hτ : ContMDiff I 𝓘(ℝ) ∞ τ)
    (hτc : ∀ T, IsCompact {x | τ x ≤ T}) {B : ℝ} (hB : ∀ x i, |frameDeriv e i τ x| ≤ B) :
    ∃ θ : ℕ → M → ℝ, (∀ n, ContMDiff I 𝓘(ℝ) ∞ (θ n) ∧ HasCompactSupport (θ n)) ∧
      (∀ n x, θ n x ∈ Icc (0 : ℝ) 1) ∧ (∀ x, Monotone fun n => θ n x) ∧
      (∀ n i x, |frameDeriv e i (θ n) x| ≤ 2 * B) ∧
      ∀ x, ∀ᶠ n in atTop, θ n x = 1 ∧ ∀ i, frameDeriv e i (θ n) x = 0 := by
  refine ⟨fun n x => smoothTransition (n - τ x), fun n => ⟨?_, ?_⟩,
    fun n x => ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩,
    fun x m n h => smoothTransition.monotone (by simpa using (Nat.cast_le (α := ℝ)).2 h),
    fun n i x => ?_, fun x => ?_⟩
  · exact (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).comp_contMDiff hτ
  · refine (hτc n).of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun x hx => ?_) (isClosed_le hτ.continuous continuous_const))
    by_contra hn
    exact hx (smoothTransition.zero_of_nonpos
      (sub_nonpos.2 (le_of_lt (not_le.1 hn : (n : ℝ) < τ x))))
  all_goals
    have hd : ∀ (n : ℕ) (i : Fin 3) (x : M),
        frameDeriv e i (fun y => smoothTransition (n - τ y)) x =
          -deriv smoothTransition (n - τ x) * frameDeriv e i τ x := fun n i x => by
      have h1 : HasDerivAt (fun t : ℝ => smoothTransition (n - t))
          (-deriv smoothTransition (n - τ x)) (τ x) := by
        simpa [Function.comp_def] using
          (((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero) _).hasDerivAt.comp (τ x)
            ((hasDerivAt_id (τ x)).const_sub (n : ℝ))
      have h2 := ((hasMFDerivAt_iff_hasFDerivAt.mpr h1.hasFDerivAt).comp x
        (hτ.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt).mfderiv
      refine (congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e i x)) h2).trans ?_
      exact mul_comm _ _
  · rw [hd, abs_mul, abs_neg]
    refine mul_le_mul ?_ (hB x i) (abs_nonneg _) zero_le_two
    rw [abs_of_nonneg smoothTransition.monotone.deriv_nonneg]
    exact deriv_smoothTransition_le_two _
  · obtain ⟨N, hN⟩ := exists_nat_ge (τ x + 1)
    filter_upwards [eventually_ge_atTop N] with n hn
    have h1 : (1 : ℝ) ≤ n - τ x := by
      have : (N : ℝ) ≤ n := Nat.cast_le.2 hn
      linarith
    exact ⟨smoothTransition.one_of_one_le h1,
      fun i => by rw [hd, deriv_smoothTransition_of_one_le h1]; simp⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  (he : IsLocalFrameOn I E ∞ e univ) {u : (x : M) → TangentSpace I x}
  (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
  {τ : M → ℝ} (hτ : ContMDiff I 𝓘(ℝ) ∞ τ) (hτc : ∀ T, IsCompact {x | τ x ≤ T}) {B : ℝ}
  (hB : ∀ x i, |frameDeriv e i τ x| ≤ B)

include hu hτ hτc hB in
/-- **A square integrable gauge parameter whose direction is orthogonal to those of all compactly
supported functions has vanishing direction.** -/
theorem gaugeDirectionField_eq_zero_of_orthogonal {f : M → C₇} (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f)
    {k : M → ℝ} (hk : ContMDiff I 𝓘(ℝ) ∞ k) (hk2 : MemLp k 2 (frameVolume e))
    (horth : ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
      ∫ x, configurationPairing (gaugeDirectionField he u f k x)
        (gaugeDirectionField he u f φ x) ∂frameVolume e = 0) (x : M) :
    gaugeDirectionField he u f k x = 0 := by
  have := isOpenPosMeasure_frameVolume he
  have := isLocallyFiniteMeasure_frameVolume he
  obtain ⟨θ, hθ, hθI, hθm, hθd, hθev⟩ := exists_cutoff_seq hτ hτc hB
  set G := gaugeDirectionField he u f k
  have hG : Continuous G := (contMDiff_gaugeDirectionField he hu hf hk).continuous
  set S : M → ℝ := fun y => configurationPairing (G y) (G y)
  have hS : Continuous S := by
    simp only [S, ← inner_tripleEquiv_pairToTriple]
    fun_prop
  have hSnn : ∀ y, 0 ≤ S y := fun y => by
    simp only [S, ← inner_tripleEquiv_pairToTriple]
    exact real_inner_self_nonneg
  have hdθ : ∀ n l, Continuous (frameDeriv e l (θ n)) := fun n l =>
    continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he l).continuous (hθ n).1
      (by simp)
  set R : ℕ → M → ℝ := fun n y => 16 * (k y ^ 2 * ∑ l, frameDeriv e l (θ n) y ^ 2)
  set φ : ℕ → M → ℝ := fun n y => θ n y * θ n y * k y
  have hφ : ∀ n, ContMDiff I 𝓘(ℝ) ∞ (φ n) := fun n => ((hθ n).1.mul (hθ n).1).mul hk
  have hφs : ∀ n, HasCompactSupport (φ n) := fun n => ((hθ n).2.mul_right).mul_right
  set P : ℕ → M → ℝ := fun n y => configurationPairing (G y) (gaugeDirectionField he u f (φ n) y)
  -- the pointwise inequality
  have hpt : ∀ n y, θ n y * θ n y * S y ≤ 2 * P n y + R n y := fun n y => by
    have hd : ∀ l, frameDeriv e l (φ n) y =
        θ n y * θ n y * frameDeriv e l k y + 2 * θ n y * k y * frameDeriv e l (θ n) y := fun l => by
      have hm := ((hθ n).1.mdifferentiableAt (x := y) (by simp))
      have h1 := frameDeriv_fun_smul e l (hm.mul hm) (hk.mdifferentiableAt (x := y) (by simp))
      have h2 := frameDeriv_fun_smul e l hm hm
      simp only [smul_eq_mul, Pi.mul_apply] at h1 h2
      refine h1.trans ?_
      rw [show frameDeriv e l (θ n * θ n) y = _ from h2]
      ring
    have hψ : 0 ≤ ((G y).1 * star (G y).1).re := by
      rw [Quaternion.self_mul_star]
      exact Quaternion.normSq_nonneg
    have hspin : ((G y).1 * star (gaugeDirectionField he u f (φ n) y).1).re =
        θ n y * θ n y * ((G y).1 * star (G y).1).re := by
      have : (gaugeDirectionField he u f (φ n) y).1 = (θ n y * θ n y) • (G y).1 := by
        simp [G, gaugeDirectionField, φ, smul_smul]
      rw [this, Quaternion.star_smul, mul_smul_comm, Quaternion.re_smul, smul_eq_mul]
    simp only [P, S, R, configurationPairing, hspin]
    simp only [G, gaugeDirectionField, dotProduct, Fin.sum_univ_three, hd, Pi.smul_apply,
      smul_eq_mul] at hψ ⊢
    nlinarith [sq_nonneg (θ n y * frameDeriv e 0 k y + 2 * k y * frameDeriv e 0 (θ n) y),
      sq_nonneg (θ n y * frameDeriv e 1 k y + 2 * k y * frameDeriv e 1 (θ n) y),
      sq_nonneg (θ n y * frameDeriv e 2 k y + 2 * k y * frameDeriv e 2 (θ n) y),
      mul_nonneg (mul_self_nonneg (θ n y)) hψ]
  -- integrability
  have iA : ∀ n, Integrable (fun y => θ n y * θ n y * S y) (frameVolume e) := fun n =>
    (((hθ n).1.continuous.mul (hθ n).1.continuous).mul hS).integrable_of_hasCompactSupport
      ((hθ n).2.mul_right).mul_right
  have iP : ∀ n, Integrable (P n) (frameVolume e) := fun n => by
    refine Continuous.integrable_of_hasCompactSupport ?_ ((hφs n).mono' fun y hy => ?_)
    · have h2 : Continuous (gaugeDirectionField he u f (φ n)) :=
        (contMDiff_gaugeDirectionField he hu hf (hφ n)).continuous
      simp only [P, ← inner_tripleEquiv_pairToTriple]
      fun_prop
    · by_contra hn
      refine hy ?_
      have h0 : gaugeDirectionField he u f (φ n) y = 0 := by
        simp only [gaugeDirectionField, image_eq_zero_of_notMem_tsupport hn,
          frameDeriv_eq_zero_of_notMem_tsupport e _ hn, zero_smul]
        exact Prod.ext rfl (funext fun _ => mul_zero _)
      simp [P, h0, configurationPairing]
  have hRc : ∀ n, Continuous (R n) := fun n => continuous_const.mul
    ((hk.continuous.pow 2).mul (continuous_finsetSum _ fun l _ => (hdθ n l).pow 2))
  have hRb : ∀ n y, ‖R n y‖ ≤ 16 * (k y ^ 2 * (3 * (2 * B) ^ 2)) := fun n y => by
    rw [Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (by norm_num)
    refine (Finset.sum_le_card_nsmul _ _ ((2 * B) ^ 2) fun l _ => ?_).trans (by simp)
    exact sq_le_sq' (abs_le.1 (hθd n l y)).1 (abs_le.1 (hθd n l y)).2
  have hbd : Integrable (fun y => 16 * (k y ^ 2 * (3 * (2 * B) ^ 2))) (frameVolume e) :=
    (hk2.integrable_sq.mul_const _).const_mul _
  have iR : ∀ n, Integrable (R n) (frameVolume e) := fun n =>
    hbd.mono' (hRc n).aestronglyMeasurable (ae_of_all _ (hRb n))
  have hlim : Tendsto (fun n => ∫ y, R n y ∂frameVolume e) atTop (𝓝 0) := by
    rw [← integral_zero M ℝ (μ := frameVolume e)]
    refine tendsto_integral_of_dominated_convergence _ (fun n => (hRc n).aestronglyMeasurable) hbd
      (fun n => ae_of_all _ (hRb n)) (ae_of_all _ fun y => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hθev y] with n hn
    simp [R, hn.2]
  -- each weighted integral vanishes
  have hle : ∀ m n, m ≤ n →
      ∫ y, θ m y * θ m y * S y ∂frameVolume e ≤ ∫ y, R n y ∂frameVolume e := fun m n hmn => by
    refine (integral_mono (iA m) (((iP n).const_mul 2).add (iR n))
      fun y => (mul_le_mul_of_nonneg_right ?_ (hSnn y)).trans (hpt n y)).trans_eq ?_
    · exact mul_le_mul (hθm y hmn) (hθm y hmn) (hθI m y).1 (hθI n y).1
    · rw [Pi.add_def, integral_add ((iP n).const_mul 2) (iR n), integral_const_mul,
        horth _ (hφ n) (hφs n), mul_zero, zero_add]
  obtain ⟨m, hm⟩ := (hθev x).exists
  have hnn : ∀ y, 0 ≤ θ m y * θ m y * S y := fun y =>
    mul_nonneg (mul_self_nonneg _) (hSnn y)
  have h0 : ∫ y, θ m y * θ m y * S y ∂frameVolume e = 0 :=
    le_antisymm (ge_of_tendsto hlim ((eventually_ge_atTop m).mono (hle m))) (integral_nonneg hnn)
  have hz := congrFun ((((hθ m).1.continuous.mul (hθ m).1.continuous).mul hS).ae_eq_iff_eq
    (frameVolume e) continuous_const |>.1
      ((integral_eq_zero_iff_of_nonneg hnn (iA m)).1 h0)) x
  replace hz : θ m x * θ m x * S x = 0 := hz
  simp only [hm.1, one_mul, S, ← inner_tripleEquiv_pairToTriple] at hz
  have h := congrArg tripleToPair
    (tripleEquiv.injective ((inner_self_eq_zero.1 hz).trans (map_zero tripleEquiv).symm))
  rwa [map_zero, pairToTriple_apply, tripleToPair_apply] at h

end SeibergWitten.Cylinder
