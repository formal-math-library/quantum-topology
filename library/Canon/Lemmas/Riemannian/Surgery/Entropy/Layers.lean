/-
The loss of entropy across nested layers of large scalar curvature.
-/
import Canon.Lemmas.Riemannian.Entropy.Localization

/-!
# Entropy across nested layers

The analytic core of non-collapsing across surgeries, after Zhang, without minimisers. Let
cutoffs `φ_j² + ψ_j² = 1`, `j ≤ N`, go down a neck, with `ψ_{j+1}` supported where `ψ_j = 1`,
suppose that functions supported where `φ_j ≠ 0` have entropy at least `μ` (they live on the
manifold before surgery) and that those supported where `ψ_j ≠ 0` have entropy at least `μ + B_j`
(large curvature), with an error at most `A_j` of each localisation. If a density had entropy
below `μ`, its mass past the layers would decay by `A_j / (A_j + B_j)` at each step. So the
entropy is at least `μ - A_N ∏_{j<N} A_j / (A_j + B_j)`.

* `Riemannian.Surgery.mass_le_prod`, `le_of_localisations`: the decay.
* `Riemannian.Surgery.le_entropySq_of_layers`, `le_entropy_of_layers`: the bound.
-/

open scoped Manifold ContDiff Topology
open Bundle MeasureTheory Filter Set

namespace Riemannian.Surgery

/-- Iterating `(A_j + B_j) a_{j+1} ≤ A_j a_j` gives the product of the ratios. -/
theorem mass_le_prod {A B a : ℕ → ℝ} {N : ℕ} (hA : ∀ j < N, 0 < A j) (hB : ∀ j < N, 0 ≤ B j)
    (h0 : a 0 ≤ 1) (hstep : ∀ j < N, (A j + B j) * a (j + 1) ≤ A j * a j) :
    a N ≤ ∏ j ∈ Finset.range N, A j / (A j + B j) := by
  induction N with
  | zero => simpa using h0
  | succ N ih =>
    have hN := Nat.lt_succ_self N
    have hpos : 0 < A N + B N := add_pos_of_pos_of_nonneg (hA N hN) (hB N hN)
    have ih' := ih (fun j hj => hA j (hj.trans hN)) (fun j hj => hB j (hj.trans hN))
      fun j hj => hstep j (hj.trans hN)
    rw [Finset.prod_range_succ]
    calc a (N + 1) ≤ A N * a N / (A N + B N) := by
          rw [le_div_iff₀ hpos, mul_comm]
          exact hstep N hN
      _ = a N * (A N / (A N + B N)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ih' (div_nonneg (hA N hN).le hpos.le)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

/-- One localisation: with bounds `μ` on the outer and `μ + B` on the inner piece, `E(w)` is at
least `μ + B ∫ ψ² w²` less `A` times the mass of the transition. -/
theorem le_entropySq_of_localisation {τ μ A B : ℝ} {φ ψ w : M → ℝ}
    (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ) (hψ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ)
    (hw : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ w) (h1 : ∀ x, φ x ^ 2 + ψ x ^ 2 = 1)
    (hφ0 : ∀ x, 0 ≤ φ x) (hψ0 : ∀ x, 0 ≤ ψ x)
    (hone : ∫ x, w x ^ 2 ∂(Riemannian.volumeMeasure g) = 1)
    (hA : ∀ x, φ x ≠ 0 → ψ x ≠ 0 → 4 * τ * (Global.gradInner g φ φ x + Global.gradInner g ψ ψ x) +
      (Real.negMulLog (φ x ^ 2) + Real.negMulLog (ψ x ^ 2)) ≤ A)
    (hout : ∀ v : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ v → (∀ x, φ x = 0 → v x = 0) →
      μ * (∫ x, v x ^ 2 ∂(Riemannian.volumeMeasure g)) +
        Real.negMulLog (∫ x, v x ^ 2 ∂(Riemannian.volumeMeasure g)) ≤ Global.entropySq g τ v)
    (hin : ∀ v : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ v → (∀ x, ψ x = 0 → v x = 0) →
      (μ + B) * (∫ x, v x ^ 2 ∂(Riemannian.volumeMeasure g)) +
        Real.negMulLog (∫ x, v x ^ 2 ∂(Riemannian.volumeMeasure g)) ≤ Global.entropySq g τ v) :
    μ + B * (∫ x, (ψ x * w x) ^ 2 ∂(Riemannian.volumeMeasure g)) ≤ Global.entropySq g τ w +
      A * ∫ x in {x | φ x ≠ 0 ∧ ψ x ≠ 0}, w x ^ 2 ∂(Riemannian.volumeMeasure g) := by
  set m := Riemannian.volumeMeasure g
  have hφw : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => φ x * w x := hφ.smul hw
  have hψw : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => ψ x * w x := hψ.smul hw
  have h := Global.entropySq_mul_add_entropySq_mul_le g τ hφ hψ hw h1 hφ0 hψ0 hA
  have ho := hout _ hφw fun x hx => by simp [hx]
  have hi := hin _ hψw fun x hx => by simp [hx]
  have hIφ := Global.integrable_of_continuous g (f := fun x => (φ x * w x) ^ 2)
    (hφw.continuous.pow 2)
  have hIψ := Global.integrable_of_continuous g (f := fun x => (ψ x * w x) ^ 2)
    (hψw.continuous.pow 2)
  have hsum : (∫ x, (φ x * w x) ^ 2 ∂m) + ∫ x, (ψ x * w x) ^ 2 ∂m = 1 := by
    rw [← integral_add hIφ hIψ, ← hone]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    linear_combination w x ^ 2 * h1 x
  set a := ∫ x, (φ x * w x) ^ 2 ∂m
  set b := ∫ x, (ψ x * w x) ^ 2 ∂m
  have ha : 0 ≤ a := integral_nonneg fun x => sq_nonneg _
  have hb : 0 ≤ b := integral_nonneg fun x => sq_nonneg _
  have hna := Real.negMulLog_nonneg ha (by linarith)
  have hnb := Real.negMulLog_nonneg hb (by linarith)
  have hμ : μ * a + μ * b = μ := by rw [← mul_add, hsum, mul_one]
  linarith

/-- **Decay across nested layers.** If each localisation of a quantity `F` gains `B_j` times the
mass of `ψ_j w` and costs at most `A_j` times that of the transition, then `F` is at least `μ`
less `A_N ∏_{j<N} A_j / (A_j + B_j)`. -/
theorem le_of_localisations {F μ : ℝ} {N : ℕ} {φ ψ : ℕ → M → ℝ} {A B : ℕ → ℝ}
    (hψ : ∀ j ≤ N, Continuous (ψ j)) (h1 : ∀ j ≤ N, ∀ x, φ j x ^ 2 + ψ j x ^ 2 = 1)
    (hnest : ∀ j < N, ∀ x, ψ (j + 1) x ≠ 0 → ψ j x = 1)
    (hA0 : ∀ j ≤ N, 0 < A j) (hB0 : ∀ j ≤ N, 0 ≤ B j) {w : M → ℝ} (hw : Continuous w)
    (hone : ∫ x, w x ^ 2 ∂(Riemannian.volumeMeasure g) = 1)
    (hkey : ∀ j ≤ N, μ + B j * (∫ x, (ψ j x * w x) ^ 2 ∂(Riemannian.volumeMeasure g)) ≤
      F + A j * ∫ x in {x | φ j x ≠ 0 ∧ ψ j x ≠ 0}, w x ^ 2 ∂(Riemannian.volumeMeasure g)) :
    μ - A N * ∏ j ∈ Finset.range N, A j / (A j + B j) ≤ F := by
  set m := Riemannian.volumeMeasure g
  set P := ∏ j ∈ Finset.range N, A j / (A j + B j) with hP
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun j hj =>
    div_nonneg (hA0 j (Finset.mem_range.1 hj).le).le
      (add_nonneg (hA0 j (Finset.mem_range.1 hj).le).le (hB0 j (Finset.mem_range.1 hj).le))
  by_contra hcon
  rw [not_le] at hcon
  have hlow : F < μ := by
    linarith [mul_nonneg (hA0 N le_rfl).le hP0]
  have hint : Integrable (fun x => w x ^ 2) m :=
    Global.integrable_of_continuous g (hw.pow 2)
  have hSm : ∀ j ≤ N, MeasurableSet {x | ψ j x ≠ 0} := fun j hj =>
    (isOpen_ne_fun (hψ j hj) continuous_const).measurableSet
  set a : ℕ → ℝ := fun j => ∫ x in {x | ψ j x ≠ 0}, w x ^ 2 ∂m with ha
  have ha0 : a 0 ≤ 1 :=
    (setIntegral_le_integral hint (Eventually.of_forall fun x => sq_nonneg _)).trans_eq hone
  set T : ℕ → ℝ := fun j => ∫ x in {x | φ j x ≠ 0 ∧ ψ j x ≠ 0}, w x ^ 2 ∂m with hT
  have hTa : T N ≤ a N := setIntegral_mono_set hint.integrableOn
    (Eventually.of_forall fun x => sq_nonneg _) (LE.le.eventuallyLE fun x hx => hx.2)
  have hstep : ∀ j < N, (A j + B j) * a (j + 1) ≤ A j * a j := by
    intro j hj
    have hmass : a (j + 1) ≤ ∫ x, (ψ j x * w x) ^ 2 ∂m := by
      simp only [ha]
      rw [← integral_indicator (hSm (j + 1) hj)]
      refine integral_mono (hint.indicator (hSm (j + 1) hj))
        (Global.integrable_of_continuous g (f := fun x => (ψ j x * w x) ^ 2)
          (((hψ j hj.le).mul hw).pow 2)) fun x => ?_
      by_cases hx : ψ (j + 1) x ≠ 0
      · rw [indicator_of_mem (show x ∈ {x | ψ (j + 1) x ≠ 0} from hx), hnest j hj x hx, one_mul]
      · rw [indicator_of_notMem (show x ∉ {x | ψ (j + 1) x ≠ 0} from hx)]
        exact sq_nonneg _
    have hdisj : T j + a (j + 1) ≤ a j := by
      simp only [ha, hT]
      rw [← setIntegral_union ?_ (hSm (j + 1) hj) hint.integrableOn hint.integrableOn]
      · refine setIntegral_mono_set hint.integrableOn
          (Eventually.of_forall fun x => sq_nonneg _) (LE.le.eventuallyLE ?_)
        rintro x (hx | hx)
        · exact hx.2
        · show ψ j x ≠ 0
          rw [hnest j hj x hx]
          exact one_ne_zero
      · refine disjoint_left.2 fun x hx hx' => hx.1 ?_
        have h := h1 j hj.le x
        rw [hnest j hj x hx'] at h
        exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    have hk := hkey j hj.le
    have hB' := mul_le_mul_of_nonneg_left hmass (hB0 j hj.le)
    have hA' := mul_le_mul_of_nonneg_left hdisj (hA0 j hj.le).le
    linarith
  have hdecay : a N ≤ P :=
    mass_le_prod (fun j hj => hA0 j hj.le) (fun j hj => hB0 j hj.le) ha0 hstep
  have hk := hkey N le_rfl
  have hB' : 0 ≤ B N * ∫ x, (ψ N x * w x) ^ 2 ∂m :=
    mul_nonneg (hB0 N le_rfl) (integral_nonneg fun x => sq_nonneg _)
  have hA' := mul_le_mul_of_nonneg_left (hTa.trans hdecay) (hA0 N le_rfl).le
  linarith

/-- **Entropy across nested layers.** -/
theorem le_entropySq_of_layers {τ μ : ℝ} {N : ℕ} {φ ψ : ℕ → M → ℝ} {A B : ℕ → ℝ}
    (hφ : ∀ j ≤ N, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (φ j))
    (hψ : ∀ j ≤ N, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (ψ j))
    (h1 : ∀ j ≤ N, ∀ x, φ j x ^ 2 + ψ j x ^ 2 = 1)
    (hφ0 : ∀ j ≤ N, ∀ x, 0 ≤ φ j x) (hψ0 : ∀ j ≤ N, ∀ x, 0 ≤ ψ j x)
    (hnest : ∀ j < N, ∀ x, ψ (j + 1) x ≠ 0 → ψ j x = 1)
    (hA0 : ∀ j ≤ N, 0 < A j) (hB0 : ∀ j ≤ N, 0 ≤ B j)
    (hA : ∀ j ≤ N, ∀ x, φ j x ≠ 0 → ψ j x ≠ 0 →
      4 * τ * (Global.gradInner g (φ j) (φ j) x + Global.gradInner g (ψ j) (ψ j) x) +
        (Real.negMulLog (φ j x ^ 2) + Real.negMulLog (ψ j x ^ 2)) ≤ A j)
    (hout : ∀ j ≤ N, ∀ v : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ v →
      (∀ x, φ j x = 0 → v x = 0) → μ * (∫ x, v x ^ 2 ∂(Riemannian.volumeMeasure g)) +
        Real.negMulLog (∫ x, v x ^ 2 ∂(Riemannian.volumeMeasure g)) ≤ Global.entropySq g τ v)
    (hin : ∀ j ≤ N, ∀ v : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ v →
      (∀ x, ψ j x = 0 → v x = 0) → (μ + B j) * (∫ x, v x ^ 2 ∂(Riemannian.volumeMeasure g)) +
        Real.negMulLog (∫ x, v x ^ 2 ∂(Riemannian.volumeMeasure g)) ≤ Global.entropySq g τ v)
    {w : M → ℝ} (hw : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ w)
    (hone : ∫ x, w x ^ 2 ∂(Riemannian.volumeMeasure g) = 1) :
    μ - A N * ∏ j ∈ Finset.range N, A j / (A j + B j) ≤ Global.entropySq g τ w := by
  refine le_of_localisations g (fun j hj => (hψ j hj).continuous) h1 hnest hA0 hB0 hw.continuous
    hone fun j hj => ?_
  exact le_entropySq_of_localisation g (hφ j hj) (hψ j hj) hw (h1 j hj) (hφ0 j hj) (hψ0 j hj) hone
    (hA j hj) (hout j hj) (hin j hj)

/-- Entropy across nested layers, for positive densities. -/
theorem le_entropy_of_layers {τ μ : ℝ} {N : ℕ} {φ ψ : ℕ → M → ℝ} {A B : ℕ → ℝ}
    (hφ : ∀ j ≤ N, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (φ j))
    (hψ : ∀ j ≤ N, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (ψ j))
    (h1 : ∀ j ≤ N, ∀ x, φ j x ^ 2 + ψ j x ^ 2 = 1)
    (hφ0 : ∀ j ≤ N, ∀ x, 0 ≤ φ j x) (hψ0 : ∀ j ≤ N, ∀ x, 0 ≤ ψ j x)
    (hnest : ∀ j < N, ∀ x, ψ (j + 1) x ≠ 0 → ψ j x = 1)
    (hA0 : ∀ j ≤ N, 0 < A j) (hB0 : ∀ j ≤ N, 0 ≤ B j)
    (hA : ∀ j ≤ N, ∀ x, φ j x ≠ 0 → ψ j x ≠ 0 →
      4 * τ * (Global.gradInner g (φ j) (φ j) x + Global.gradInner g (ψ j) (ψ j) x) +
        (Real.negMulLog (φ j x ^ 2) + Real.negMulLog (ψ j x ^ 2)) ≤ A j)
    (hout : ∀ j ≤ N, ∀ v : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ v →
      (∀ x, φ j x = 0 → v x = 0) → μ * (∫ x, v x ^ 2 ∂(Riemannian.volumeMeasure g)) +
        Real.negMulLog (∫ x, v x ^ 2 ∂(Riemannian.volumeMeasure g)) ≤ Global.entropySq g τ v)
    (hin : ∀ j ≤ N, ∀ v : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ v →
      (∀ x, ψ j x = 0 → v x = 0) → (μ + B j) * (∫ x, v x ^ 2 ∂(Riemannian.volumeMeasure g)) +
        Real.negMulLog (∫ x, v x ^ 2 ∂(Riemannian.volumeMeasure g)) ≤ Global.entropySq g τ v)
    {u : M → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u) (hpos : ∀ x, 0 < u x)
    (hone : ∫ x, u x ∂(Riemannian.volumeMeasure g) = 1) :
    μ - A N * ∏ j ∈ Finset.range N, A j / (A j + B j) ≤ Global.entropy g τ u := by
  rw [← Global.entropySq_sqrt g τ hu hpos]
  refine le_entropySq_of_layers g hφ hψ h1 hφ0 hψ0 hnest hA0 hB0 hA hout hin
    (Global.contMDiff_sqrt hu hpos) ?_
  rw [← hone]
  exact integral_congr_ae (Eventually.of_forall fun x => Real.sq_sqrt (hpos x).le)

end Riemannian.Surgery
