/-
The derivative of a connection in the time, in the mean.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.Decay
import Canon.Lemmas.SeibergWitten.MovingPath.FieldLength
import Canon.Lemmas.SeibergWitten.MovingPath.InteriorSizes
import Canon.Lemmas.SeibergWitten.MovingPath.PathParts

/-!
# The derivative in the time, in the mean

If the energy of the derivative in the time of a solution is at most a multiple of `r`, then the
derivative of its connection has small integrals against smooth one-forms: they are at most the root
of the mass.

## Main results

* `SeibergWitten.MovingPath.deriv_phaseDeriv_sub`: the curvature in the time and the phase.
* `SeibergWitten.MovingPath.exists_abs_integral_deriv_le`: the derivative in the time, in the mean.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.MovingPath

/-- The inequality of Cauchy and Schwarz for the terms of the curvature in the time. -/
theorem abs_sum_sub_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {x a : Fin 3 → ℝ}
    {P : Fin 3 → V} {q : V} {d τ r G : ℝ} (hτ : 0 < τ) (hr : 0 < r) (hG : ∑ k, ‖P k‖ ^ 2 ≤ G ^ 2) :
    |∑ k, (d * x k * a k - 4 * (x k * ⟪P k, q⟫))| ≤ 6 * τ / r * (∑ k, a k ^ 2 + r * ‖q‖ ^ 2) +
      2 / τ * ((∑ k, x k ^ 2) * (G ^ 2 + r * d ^ 2)) := by
  have h1 (k : Fin 3) : |d * x k * a k - 4 * (x k * ⟪P k, q⟫)| ≤ τ / r * a k ^ 2 +
      1 / τ * (x k ^ 2 * (r * d ^ 2)) + (2 * τ * ‖q‖ ^ 2 + 2 / τ * (x k ^ 2 * ‖P k‖ ^ 2)) := by
    have h2 : |d * x k * a k| ≤ τ / r * a k ^ 2 + 1 / τ * (x k ^ 2 * (r * d ^ 2)) := by
      have h3 : τ / r * a k ^ 2 + 1 / τ * (x k ^ 2 * (r * d ^ 2)) - 2 * |d * x k * a k| =
          r / τ * (|d * x k| - τ / r * |a k|) ^ 2 := by
        rw [abs_mul (d * x k), sub_sq, mul_pow, sq_abs, sq_abs]
        field_simp
        ring
      have h4 : 0 ≤ r / τ * (|d * x k| - τ / r * |a k|) ^ 2 := by positivity
      linarith [abs_nonneg (d * x k * a k)]
    have h5 : |4 * (x k * ⟪P k, q⟫)| ≤ 2 * τ * ‖q‖ ^ 2 + 2 / τ * (x k ^ 2 * ‖P k‖ ^ 2) := by
      have h3 : 2 * τ * ‖q‖ ^ 2 + 2 / τ * (x k ^ 2 * ‖P k‖ ^ 2) - 4 * (|x k| * (‖P k‖ * ‖q‖)) =
          2 / τ * (|x k| * ‖P k‖ - τ * ‖q‖) ^ 2 := by
        rw [sub_sq, mul_pow, sq_abs]
        field_simp
        ring
      have h4 : 0 ≤ 2 / τ * (|x k| * ‖P k‖ - τ * ‖q‖) ^ 2 := by positivity
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith [mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (P k) q) (abs_nonneg (x k))]
    exact (abs_sub _ _).trans (add_le_add h2 h5)
  have h2 : ∑ k, x k ^ 2 * ‖P k‖ ^ 2 ≤ (∑ k, x k ^ 2) * G ^ 2 := by
    refine (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (Finset.single_le_sum
      (f := fun k => x k ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ k)) (sq_nonneg _)).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hG (Finset.sum_nonneg fun k _ => sq_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => h1 k).trans ?_)
  have h3 : 0 ≤ τ / r * ∑ k, a k ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => sq_nonneg _)
  have h4 : 0 ≤ 1 / τ * ((∑ k, x k ^ 2) * (r * d ^ 2)) :=
    mul_nonneg (by positivity) (mul_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg _)
      (by positivity))
  have h5 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 / τ)
  have h6 : 6 * τ / r * (∑ k, a k ^ 2 + r * ‖q‖ ^ 2) =
      6 * (τ / r * ∑ k, a k ^ 2) + 6 * τ * ‖q‖ ^ 2 := by
    field_simp
  have h7 : 2 / τ * ((∑ k, x k ^ 2) * (G ^ 2 + r * d ^ 2)) =
      2 / τ * ((∑ k, x k ^ 2) * G ^ 2) + 2 * (1 / τ * ((∑ k, x k ^ 2) * (r * d ^ 2))) := by ring
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [h6, h7]
  push_cast
  linarith

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {A B : Set (ℝ × Y)}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hdir hn

/-- **The curvature in the time and the phase** of a path of spinors. -/
theorem deriv_phaseDeriv_sub {a : ℝ → Y → Fin 3 → ℝ} {f : ℝ → Y → ℍ[ℝ]}
    (ha : IsSmoothFunctionFamily a) (hf : IsSmoothFunctionFamily f) (k : Fin 3) (t : ℝ) (y : Y) :
    deriv (fun s => phaseDeriv he u a f (some k) s y) t -
        frameDeriv e k (phaseDeriv he u a f none t) y =
      deriv (fun s => a s y k) t / 2 * ‖f t y‖ ^ 2 +
        2 * ⟪covariantPath he u a (some k) f t y * imQ (direction he u y),
          covariantPath he u a none f t y⟫ := by
  have h1 : deriv (fun s => phaseDeriv he u a f (some k) s y) t = _ :=
    pathDeriv_phaseDeriv hdir hn ha hf none (some k) t y
  have h2 : frameDeriv e k (phaseDeriv he u a f none t) y = _ :=
    pathDeriv_phaseDeriv hdir hn ha hf (some k) none t y
  have h3 : ⟪covariantPath he u a none f t y * imQ (direction he u y),
      covariantPath he u a (some k) f t y⟫ =
      -⟪covariantPath he u a (some k) f t y * imQ (direction he u y),
        covariantPath he u a none f t y⟫ := by
    rw [inner_mul_imQ, real_inner_comm]
  have h4 : imQ (direction he u y) * imQ (direction he u y) = -1 :=
    imQ_mul_self_of_dotProduct_self (hn y)
  rw [h1, h2, h3, covariantPath_sub_comm_time ha k hf t y, sub_mul, inner_sub_left, smul_mul_assoc,
    mul_assoc, h4, mul_neg_one, real_inner_smul_left, inner_neg_left, real_inner_self_eq_norm_sq]
  ring

/-- **The derivative in the time and the phase**, at a point where the vacuum has the length `l`. -/
theorem abs_sum_mul_deriv_sub_le {a : ℝ → Y → Fin 3 → ℝ} {f : ℝ → Y → ℍ[ℝ]}
    (ha : IsSmoothFunctionFamily a) (hf : IsSmoothFunctionFamily f) {τ r : ℝ} (hτ : 0 < τ)
    (hr : 0 < r) (l : ℝ) (x : Fin 3 → ℝ) (t : ℝ) (y : Y) :
    |∑ k, l * x k * deriv (fun s => a s y k) t - 2 * ∑ k, x k *
      (deriv (fun s => phaseDeriv he u a f (some k) s y) t -
        frameDeriv e k (phaseDeriv he u a f none t) y)| ≤
      6 * τ / r * (∑ k, deriv (fun s => a s y k) t ^ 2 + r * ‖deriv (fun s => f s y) t‖ ^ 2) +
        2 / τ * ((∑ k, x k ^ 2) *
          (gradientNorm he u a f t y ^ 2 + r * (l - ‖f t y‖ ^ 2) ^ 2)) := by
  have h1 : ∑ k, ‖covariantPath he u a (some k) f t y * imQ (direction he u y)‖ ^ 2 ≤
      gradientNorm he u a f t y ^ 2 := by
    simp only [gradientNorm_sq, Fintype.sum_option, norm_mul, norm_imQ (hn y), mul_one]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have h2 := abs_sum_sub_le (x := x) (a := fun k => deriv (fun s => a s y k) t)
    (q := covariantPath he u a none f t y) (d := l - ‖f t y‖ ^ 2) hτ hr h1
  rw [covariantPath_none] at h2
  refine (congrArg _ ?_).trans_le h2
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [deriv_phaseDeriv_sub hdir hn ha hf k t y, covariantPath_none]
  ring

variable [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The derivatives of the phase of a solution have bounded integrals against smooth one-forms. -/
theorem exists_abs_integral_phaseDeriv_le (D : ℝ) (hA : IsCompact A) : ∃ C, 0 ≤ C ∧
    ∀ l v r z, ∀ Z : ℝ → Y → Fin 3 → ℝ, IsSmoothFamily z → IsSmoothFunctionFamily Z →
      (∀ p ∉ A, Z p.1 p.2 = 0) → (∀ p ∈ A, IsPathAt he u l v r z p.1 p.2 ∧
        ‖(z p.1).2 p.2‖ ^ 2 ≤ D ∧ derivSize e 2 Z p.1 p.2 ≤ D) →
      |∫ p : ℝ × Y, ∑ k, Z p.1 p.2 k *
        (deriv (fun s => phaseDeriv he u (fun t => (z t).1) (fun t => (z t).2) (some k) s p.2) p.1 -
          frameDeriv e k (phaseDeriv he u (fun t => (z t).1) (fun t => (z t).2) none p.1) p.2)
            ∂(volume.prod (frameVolume e))| ≤ C := by
  obtain ⟨C, hC, h1⟩ := exists_derivSize_pathCurl_le he 1
  obtain ⟨C', hC', h1'⟩ := exists_derivSize_pathCurl_le he 0
  have := isFiniteMeasure_frameVolume he
  refine ⟨3 * ((C' + 2 + C) * |D| * |D|) / 2 * (volume.prod (frameVolume e)).real A,
    by positivity, fun l v r z Z hz hZ h0 h => ?_⟩
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.1
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.2
  set j := phaseDeriv he u (fun t => (z t).1) (fun t => (z t).2)
  have hj (i : Option (Fin 3)) : IsSmoothFunctionFamily (j i) :=
    isSmoothFunctionFamily_phaseDeriv hdir ha hφ i
  set P : ℝ → Y → Fin 3 → ℝ := fun t y => spinorVector (direction he u y) ((z t).2 y)
  have hP : IsSmoothFunctionFamily P :=
    contMDiff_pi_space.2 fun k => isSmoothFunctionFamily_spinorVector hdir hφ k
  set c : ℝ → Y → Fin 3 → ℝ := pathDeriv e none Z
  have hc : IsSmoothFunctionFamily c := hZ.pathDeriv he none
  set g : ℝ → Y → ℝ := fun t => FrameHodge.codifferential he fun i y => Z t y i
  have hg : IsSmoothFunctionFamily g := isSmoothFunctionFamily_codifferential hZ
  have hZk (k : Fin 3) := isSmoothFunctionFamily_apply hZ k
  have hck (k : Fin 3) := isSmoothFunctionFamily_apply hc k
  have hPk (k : Fin 3) := isSmoothFunctionFamily_apply hP k
  have hd {w : ℝ → Y → Fin 3 → ℝ} (hw : IsSmoothFunctionFamily w) (p : ℝ × Y) (k : Fin 3) :
      deriv (fun s => w s p.2 k) p.1 = pathDeriv e none w p.1 p.2 k :=
    congrFun (deriv_pi fun i =>
      (isSmoothFunctionFamily_apply hw i).differentiableAt p.2 p.1).symm k
  have hcZ (p : ℝ × Y) (k : Fin 3) : c p.1 p.2 k = deriv (fun s => Z s p.2 k) p.1 :=
    (hd hZ p k).symm
  have hc0 (p : ℝ × Y) (hp : p ∉ A) : c p.1 p.2 = 0 :=
    pathDeriv_eq_zero (e := e) hA.isClosed h0 none hp
  have hg0 (p : ℝ × Y) (hp : p ∉ A) : g p.1 p.2 = 0 := codifferential_eq_zero hA.isClosed h0 hp
  obtain ⟨a, b, -, -, hI⟩ := exists_integral_eq (he := he) hA
  have hs (p : ℝ × Y) (hp : p ∈ A) :
      FrameHodge.codifferential he (fun i y => P p.1 y i) p.2 = 2 * j none p.1 p.2 ∧
        ∀ k, pathCurl he P p.1 p.2 k = 2 * j (some k) p.1 p.2 :=
    spinorVector_system hdir hn (h p hp).1
  have hi (k : Fin 3) : Integrable (fun p : ℝ × Y => Z p.1 p.2 k *
      deriv (fun s => j (some k) s p.2) p.1) (volume.prod (frameVolume e)) :=
    (hI _ ((hZk k).continuous.mul (hj (some k)).deriv.continuous) fun p hp => by
      simp [h0 p hp]).1
  have hi' : Integrable (fun p : ℝ × Y => ∑ k, Z p.1 p.2 k * frameDeriv e k (j none p.1) p.2)
      (volume.prod (frameVolume e)) :=
    (hI _ (continuous_finsetSum _ fun k _ => (hZk k).continuous.mul
      ((hj none).pathDeriv he (some k)).continuous) fun p hp => by simp [h0 p hp]).1
  have hi'' (k : Fin 3) : Integrable (fun p : ℝ × Y => deriv (fun s => Z s p.2 k) p.1 *
      j (some k) p.1 p.2) (volume.prod (frameVolume e)) :=
    (hI _ ((hZk k).deriv.continuous.mul (hj (some k)).continuous) fun p hp => by
      simp [← hcZ, hc0 p hp]).1
  have h2 : ∫ p : ℝ × Y, ∑ k, Z p.1 p.2 k * deriv (fun s => j (some k) s p.2) p.1
      ∂(volume.prod (frameVolume e)) = -((1 / 2) * ∫ p : ℝ × Y, ∑ k,
        (pathCurl he c p.1 p.2 k - 2 * deriv (fun s => c s p.2 k) p.1) * P p.1 p.2 k
          ∂(volume.prod (frameVolume e))) := by
    rw [← integral_sum_mul_pathCurl hA hc hP hc0, integral_finsetSum _ fun k _ => hi k,
      ← integral_const_mul, Finset.sum_congr rfl fun k _ =>
        integral_mul_deriv (he := he) hA (hZk k) (hj (some k)) fun p hp => congrFun (h0 p hp) k,
      Finset.sum_neg_distrib, ← integral_finsetSum _ fun k _ => hi'' k]
    refine congrArg _ (integral_congr_ae (.of_forall fun p => ?_))
    by_cases hp : p ∈ A
    · simp only [(hs p hp).2, ← hcZ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    · simp [hc0 p hp, ← hcZ]
  have h3 : ∫ p : ℝ × Y, ∑ k, Z p.1 p.2 k * frameDeriv e k (j none p.1) p.2
      ∂(volume.prod (frameVolume e)) = (1 / 2) * ∫ p : ℝ × Y, ∑ k,
        P p.1 p.2 k * frameDeriv e k (g p.1) p.2 ∂(volume.prod (frameVolume e)) := by
    rw [integral_sum_mul_frameDeriv (he := he) hA hP hg (.inr hg0),
      integral_sum_mul_frameDeriv (he := he) hA hZ (hj none) (.inl h0), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun p => ?_)
    by_cases hp : p ∈ A
    · simp only [(hs p hp).1, g]
      ring
    · simp [g, hg0 p hp]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [integral_sub (integrable_finsetSum _ fun k _ => hi k) hi', h2, h3]
  have hb {f : Fin 3 → ℝ × Y → ℝ} {K : ℝ} (h0 : ∀ p ∉ A, ∀ k, f k p = 0)
      (h : ∀ p ∈ A, ∀ k, |f k p| ≤ K * |D|) : |∫ p, ∑ k, f k p ∂(volume.prod (frameVolume e))| ≤
        3 * (K * |D|) * (volume.prod (frameVolume e)).real A :=
    abs_integral_le (he := he) hA (fun p hp => Finset.sum_eq_zero fun k _ => h0 p hp k) fun p hp =>
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun k _ => h p hp k).trans_eq (by simp))
  have hPD (p : ℝ × Y) (hp : p ∈ A) (k : Fin 3) : |P p.1 p.2 k| ≤ |D| :=
    (abs_spinorVector_le (hn _) _ k).trans ((h p hp).2.1.trans (le_abs_self D))
  have hZD (p : ℝ × Y) (hp : p ∈ A) : derivSize e 2 Z p.1 p.2 ≤ |D| :=
    (h p hp).2.2.trans (le_abs_self D)
  have hcD (p : ℝ × Y) (hp : p ∈ A) : derivSize e 1 c p.1 p.2 ≤ |D| :=
    (derivSize_pathDeriv_le 1 Z none _ _).trans (hZD p hp)
  have h4 := hb (K := (C' + 2) * |D|) (f := fun k p => (pathCurl he c p.1 p.2 k -
    2 * deriv (fun s => c s p.2 k) p.1) * P p.1 p.2 k) (fun p hp k => by
      rw [pathCurl_eq_zero hA.isClosed hc0 hp, hd hc, pathDeriv_eq_zero hA.isClosed hc0 none hp]
      simp) fun p hp k => by
      rw [abs_mul, hd hc]
      refine mul_le_mul ?_ (hPD p hp k) (abs_nonneg _) (by positivity)
      have h6 : |pathCurl he c p.1 p.2 k| ≤ C' * |D| :=
        ((h1' c hc p.1 p.2).1 k).trans (mul_le_mul_of_nonneg_left (hcD p hp) hC')
      have h7 : |pathDeriv e none c p.1 p.2 k| ≤ |D| :=
        (norm_le_pi_norm (pathDeriv e none c p.1 p.2) k).trans
          ((derivSize_pathDeriv_le 0 c none p.1 p.2).trans (hcD p hp))
      exact (abs_sub _ _).trans (by rw [abs_mul, abs_two]; linarith)
  have h5 := hb (K := C * |D|) (f := fun k p => P p.1 p.2 k * frameDeriv e k (g p.1) p.2)
    (fun p hp k => mul_eq_zero_of_right _
      (pathDeriv_eq_zero (e := e) hA.isClosed hg0 (some k) hp)) fun p hp k => by
      rw [abs_mul, mul_comm]
      refine mul_le_mul ?_ (hPD p hp k) (abs_nonneg _) (by positivity)
      exact (derivSize_pathDeriv_le 0 g (some k) _ _).trans ((h1 Z hZ _ _).2.trans
        (mul_le_mul_of_nonneg_left (hZD p hp) hC))
  rw [abs_le] at h4 h5 ⊢
  constructor <;> linarith

/-- **The derivatives of the spinor, in the mean**, where the spinor is not near the vacuum. -/
theorem exists_integral_mul_gradientNorm_sq_le (D : ℝ) (hA : IsCompact A) : ∃ C, 0 ≤ C ∧
    ∀ l v r z, ∀ f : ℝ → Y → ℝ, 0 ≤ r → IsSmoothFunctionFamily l → IsSmoothFamily z →
      IsSmoothFunctionFamily f → (∀ p ∉ A, f p.1 p.2 = 0) →
      (∀ p ∈ A, IsPathAt he u l v r z p.1 p.2 ∧ v p.1 p.2 ⬝ᵥ v p.1 p.2 = 1 ∧ 0 ≤ l p.1 p.2 ∧
        ‖(z p.1).2 p.2‖ ^ 2 ≤ D ∧ 0 ≤ f p.1 p.2 ∧ derivSize e 2 f p.1 p.2 ≤ D) →
      2 * ∫ p : ℝ × Y, f p.1 p.2 *
          gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) p.1 p.2 ^ 2
            ∂(volume.prod (frameVolume e)) ≤
        C + D * ∫ p : ℝ × Y, f p.1 p.2 * (r * |defect l z p.1 p.2|)
          ∂(volume.prod (frameVolume e)) := by
  obtain ⟨C, hC, h1⟩ := exists_abs_metricLaplacian_norm_sq_sub_le (he := he) hdir hn
  obtain ⟨C', hC', h2⟩ := exists_abs_metricLaplacian_le he
  refine ⟨(C + C') * |D| * |D| * (volume.prod (frameVolume e)).real A, by positivity,
    fun l v r z f hr hl hz hf h0 h => ?_⟩
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.1
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.2
  have hN := isSmoothFunctionFamily_norm_sq hφ
  obtain ⟨a, b, -, -, hI⟩ := exists_integral_eq (he := he) hA
  have hG : Continuous fun p : ℝ × Y =>
      gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) p.1 p.2 ^ 2 :=
    (isSmoothFunctionFamily_gradientNorm_sq hdir ha hφ).continuous
  have h3 := hI (fun p => f p.1 p.2 *
    gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) p.1 p.2 ^ 2)
    (hf.continuous.mul hG) fun p hp => by simp [h0 p hp]
  have h4 := hI (fun p => f p.1 p.2 * metricLaplacian he (fun t y => ‖(z t).2 y‖ ^ 2) p.1 p.2)
    (hf.continuous.mul (continuous_metricLaplacian he hN)) fun p hp => by simp [h0 p hp]
  have h5 := hI (fun p => C * |D| * f p.1 p.2) (continuous_const.mul hf.continuous)
    fun p hp => by simp [h0 p hp]
  have h6 := hI (fun p => f p.1 p.2 * (r * |defect l z p.1 p.2|))
    (hf.continuous.mul (continuous_const.mul (hl.continuous.sub hN.continuous).abs))
    fun p hp => by simp [h0 p hp]
  have h7 : ∫ p : ℝ × Y, f p.1 p.2 * metricLaplacian he (fun t y => ‖(z t).2 y‖ ^ 2) p.1 p.2
      ∂(volume.prod (frameVolume e)) ≤ C' * |D| * |D| * (volume.prod (frameVolume e)).real A := by
    rw [integral_mul_metricLaplacian hA hf hN h0]
    refine (le_abs_self _).trans (abs_integral_le (he := he) hA (fun p hp =>
      mul_eq_zero_of_right _ (metricLaplacian_eq_zero hA.isClosed h0 hp)) fun p hp => ?_)
    obtain ⟨-, -, -, h8, -, h9⟩ := h p hp
    rw [abs_mul, mul_comm, abs_of_nonneg (sq_nonneg ‖(z p.1).2 p.2‖)]
    exact mul_le_mul ((h2 f _ _).2.trans (mul_le_mul_of_nonneg_left (h9.trans (le_abs_self D)) hC'))
      (h8.trans (le_abs_self D)) (sq_nonneg _) (by positivity)
  have h8 : ∫ p : ℝ × Y, C * |D| * f p.1 p.2 ∂(volume.prod (frameVolume e)) ≤
      C * |D| * |D| * (volume.prod (frameVolume e)).real A := by
    refine (le_abs_self _).trans (abs_integral_le (he := he) hA (fun p hp => by simp [h0 p hp])
      fun p hp => ?_)
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ C * |D|)]
    exact mul_le_mul_of_nonneg_left ((norm_le_derivSize (e := e) 2 f _ _).trans
      ((h p hp).2.2.2.2.2.trans (le_abs_self D))) (by positivity)
  have h9 := integral_mono (h3.1.const_mul 2) ((h4.1.add h5.1).add (h6.1.const_mul D)) fun p => ?_
  · rw [integral_const_mul, integral_add' (h4.1.add h5.1) (h6.1.const_mul D),
      integral_add' h4.1 h5.1, integral_const_mul D] at h9
    linarith
  · by_cases hp : p ∈ A
    · obtain ⟨h10, h11, hl0, h12, h13, -⟩ := h p hp
      have h14 := (abs_le.1 (h1 l v r z _ _ h10 h11)).1
      have h15 : ‖(z p.1).2 p.2‖ ^ 2 * (r * defect l z p.1 p.2) ≤
          D * (r * |defect l z p.1 p.2|) :=
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_abs_self _) hr)
          (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right h12 (by positivity))
      have h16 : 0 ≤ 2 * r * l p.1 p.2 * ‖betaField he u v z p.1 p.2‖ ^ 2 := by positivity
      have h17 : C * ‖(z p.1).2 p.2‖ ^ 2 ≤ C * |D| :=
        mul_le_mul_of_nonneg_left (h12.trans (le_abs_self D)) hC
      have h18 := mul_le_mul_of_nonneg_left (by linarith : 2 * gradientNorm he u (fun t => (z t).1)
        (fun t => (z t).2) p.1 p.2 ^ 2 ≤ metricLaplacian he (fun t y => ‖(z t).2 y‖ ^ 2) p.1 p.2 +
          C * |D| + D * (r * |defect l z p.1 p.2|)) h13
      simp only [Pi.add_apply]
      linarith
    · simp [h0 p hp]

/-- **The derivative in the time, in the mean.** -/
theorem exists_abs_integral_deriv_le (D E : ℝ) (hB : IsCompact B) (hA : IsCompact A)
    (hAB : A ⊆ interior B) : ∃ C, 1 ≤ C ∧ ∀ l v r z, ∀ X : ℝ → Y → Fin 3 → ℝ, C ≤ r →
      (∀ p ∈ B, IsFieldAt e D l v p.1 p.2 ∧ IsPathAt he u l v r z p.1 p.2) →
      ∫ p in B, (∑ k, deriv (fun s => (z s).1 p.2 k) p.1 ^ 2 +
        r * ‖deriv (fun s => (z s).2 p.2) p.1‖ ^ 2) ∂(volume.prod (frameVolume e)) ≤ E * r →
      IsSmoothFunctionFamily X → (∀ t y, derivSize e 2 X t y ≤ D) → (∀ p ∉ A, X p.1 p.2 = 0) →
      |∫ p : ℝ × Y, ∑ k, X p.1 p.2 k * deriv (fun s => (z s).1 p.2 k) p.1
        ∂(volume.prod (frameVolume e))| ≤
        C * √(1 + ∫ p : ℝ × Y, ‖X p.1 p.2‖ ^ 2 * (r * |defect l z p.1 p.2|)
          ∂(volume.prod (frameVolume e))) := by
  obtain ⟨κ, hκ, hsize⟩ := exists_sizes_inside (he := he) hdir hn D hB hA hAB
  obtain ⟨k, hk, E', -, hkl⟩ := exists_inv_length he D
  obtain ⟨C₀, hC₀, hkD⟩ := exists_derivSize_comp_le he hk 2 D
  set D₁ := 7 * ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))‖ *
    (C₀ * |D|)
  set D₂ := 7 * ‖(innerSL ℝ : ℍ[ℝ] →L⋆[ℝ] ℍ[ℝ] →L[ℝ] ℝ)‖ * ((‖imQCLM‖ * D₁) * (‖imQCLM‖ * D₁))
  have hD₁ : 0 ≤ D₁ := by positivity
  have hD₂ : 0 ≤ D₂ := by positivity
  obtain ⟨C₁, hC₁, h₁⟩ := exists_abs_integral_phaseDeriv_le (he := he) hdir hn
    (|D| + 1 + D₁ + D₂) hA
  obtain ⟨C₂, hC₂, h₂⟩ := exists_integral_mul_gradientNorm_sq_le (he := he) hdir hn
    (|D| + 1 + D₁ + D₂) hA
  have hC₃ : 0 ≤ 2 * C₁ + 6 * |E| + C₂ +
      (|D| + 1 + D₁ + D₂ + 2 * (|D| + 1)) * (3 * |D| ^ 2) := by positivity
  refine ⟨κ + (2 * C₁ + 6 * |E| + C₂ + (|D| + 1 + D₁ + D₂ + 2 * (|D| + 1)) * (3 * |D| ^ 2)),
    by linarith, fun l v r z X hr h hE hX hXD hX0 => ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simp only [hX0 _ (notMem_empty _), Pi.zero_apply, zero_mul, Finset.sum_const_zero,
      integral_zero, abs_zero]
    positivity
  have hA' (p : ℝ × Y) (hp : p ∈ A) := h p (interior_subset (hAB hp))
  obtain ⟨hD, -, -⟩ := (hA' p₀ hp₀).1.length_bounds
  have hl := (hA' p₀ hp₀).1.smooth_length
  have hz := (hA' p₀ hp₀).2.smooth
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.1
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.2
  have hr0 : 0 < r := by linarith
  have hD' : |D| = D := abs_of_nonneg (zero_le_one.trans hD)
  have hd (p : ℝ × Y) (hp : p ∈ A) :
      ‖(z p.1).2 p.2‖ ^ 2 ≤ D + 1 ∧ |defect l z p.1 p.2| ≤ D + 1 := by
    obtain ⟨-, -, h3⟩ := (hA' p hp).1.length_bounds
    have h4 := (hsize l v r z (by linarith) h p hp).1
    have h5 : κ / r ≤ 1 := (div_le_one hr0).2 (by linarith)
    have h6 : defect l z p.1 p.2 = l p.1 p.2 - ‖(z p.1).2 p.2‖ ^ 2 := rfl
    have h7 := sq_nonneg ‖(z p.1).2 p.2‖
    exact ⟨by linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩
  set Z : ℝ → Y → Fin 3 → ℝ := fun t y => k (l t y) • X t y
  have hkl' : IsSmoothFunctionFamily fun t y => k (l t y) := hk.contMDiff.comp hl
  have hZ : IsSmoothFunctionFamily Z :=
    isSmoothFunctionFamily_bilin (ContinuousLinearMap.lsmul ℝ ℝ) hkl' hX
  set f : ℝ → Y → ℝ := fun t y => ‖imQ (Z t y)‖ ^ 2
  have hf : IsSmoothFunctionFamily f :=
    isSmoothFunctionFamily_norm_sq (imQCLM.contMDiff.comp hZ)
  have h7 : (2 : ℝ) ^ (2 + 1) - 1 = 7 := by norm_num
  have hZA (p : ℝ × Y) (hp : p ∉ A) : Z p.1 p.2 = 0 := by simp [Z, hX0 p hp]
  have hZD (p : ℝ × Y) (hp : p ∈ A) : derivSize e 2 Z p.1 p.2 ≤ D₁ := by
    refine (derivSize_bilin_le he (ContinuousLinearMap.lsmul ℝ ℝ) 2 hkl' hX p.1 p.2).trans ?_
    have h3 := mul_le_mul (hkD l hl p.1 p.2 ((derivSize_mono (by norm_num) l _ _).trans
      (hA' p hp).1.derivSize_length_le)) ((hXD p.1 p.2).trans (le_abs_self D))
        (derivSize_nonneg _ _ _ _) hC₀
    rw [h7]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have hfD (p : ℝ × Y) (hp : p ∈ A) : derivSize e 2 f p.1 p.2 ≤ D₂ := by
    have h3 : IsSmoothFunctionFamily fun t y => imQ (Z t y) := imQCLM.contMDiff.comp hZ
    have h4 : f = fun t y => innerSL ℝ (imQ (Z t y)) (imQ (Z t y)) :=
      funext fun t => funext fun y => (real_inner_self_eq_norm_sq _).symm
    have h5 := (derivSize_clm_le he imQCLM 2 hZ p.1 p.2).trans
      (mul_le_mul_of_nonneg_left (hZD p hp) (norm_nonneg _))
    rw [h4]
    refine (derivSize_bilin_le he (innerSL ℝ) 2 h3 h3 p.1 p.2).trans ?_
    rw [h7]
    exact mul_le_mul_of_nonneg_left (mul_self_le_mul_self (derivSize_nonneg _ _ _ _) h5)
      (by positivity)
  have hfX (p : ℝ × Y) (hp : p ∈ A) : f p.1 p.2 ≤ 3 * D ^ 2 * ‖X p.1 p.2‖ ^ 2 := by
    have h3 : k (l p.1 p.2) ^ 2 ≤ D ^ 2 := by
      obtain ⟨-, h4, -⟩ := (hA' p hp).1.length_bounds
      rw [(hkl l v p.1 p.2 (hA' p hp).1).1]
      exact pow_le_pow_left₀ (by positivity) ((inv_le_iff_one_le_mul₀ h4).2 (hA' p hp).1.one_le) 2
    have h5 (i : Fin 3) : X p.1 p.2 i ^ 2 ≤ ‖X p.1 p.2‖ ^ 2 := by
      simpa using pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (X p.1 p.2) i) 2
    have h6 : f p.1 p.2 = k (l p.1 p.2) ^ 2 *
        (X p.1 p.2 0 ^ 2 + X p.1 p.2 1 ^ 2 + X p.1 p.2 2 ^ 2) := by
      simp only [f, norm_imQ_sq, Z, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h6]
    refine (mul_le_mul h3 (by linarith [h5 0, h5 1, h5 2] : _ ≤ 3 * ‖X p.1 p.2‖ ^ 2)
      (by positivity) (by positivity)).trans_eq (by ring)
  have h3 := h₁ l v r z Z hz hZ hZA fun p hp => ⟨(hA' p hp).2, by linarith [(hd p hp).1],
    by linarith [hZD p hp]⟩
  have h4 := h₂ l v r z f hr0.le hl hz hf (fun p hp => by simp [f, hZA p hp, ← imQCLM_apply])
    fun p hp => ⟨(hA' p hp).2, (hA' p hp).1.eventually_dotProduct_self.self_of_nhds,
      (hA' p hp).1.length_bounds.2.1.le, by linarith [(hd p hp).1], sq_nonneg _,
        by linarith [hfD p hp]⟩
  obtain ⟨a, b, -, -, hI⟩ := exists_integral_eq (he := he) hA
  set G : ℝ × Y → ℝ := fun p => gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) p.1 p.2
  set M := ∫ p : ℝ × Y, ‖X p.1 p.2‖ ^ 2 * (r * |defect l z p.1 p.2|) ∂(volume.prod (frameVolume e))
  have hM : 0 ≤ M := integral_nonneg fun p => by positivity
  set τ := √(1 + M)
  have hτ : 1 ≤ τ := Real.one_le_sqrt.2 (by linarith)
  have hτ2 : τ ^ 2 = 1 + M := Real.sq_sqrt (by linarith)
  have hdc : Continuous fun p : ℝ × Y => r * |defect l z p.1 p.2| :=
    continuous_const.mul (hl.continuous.sub (isSmoothFunctionFamily_norm_sq hφ).continuous).abs
  have hfd := (hI (fun p => f p.1 p.2 * (r * |defect l z p.1 p.2|)) (hf.continuous.mul hdc)
    fun p hp => by simp [f, hZA p hp, ← imQCLM_apply]).1
  have h5 : ∫ p : ℝ × Y, f p.1 p.2 * (r * |defect l z p.1 p.2|) ∂(volume.prod (frameVolume e)) ≤
      3 * D ^ 2 * M := by
    rw [← integral_const_mul]
    refine integral_mono hfd ((hI (fun p => ‖X p.1 p.2‖ ^ 2 * (r * |defect l z p.1 p.2|))
      ((hX.continuous.norm.pow 2).mul hdc) fun p hp => by simp [hX0 p hp]).1.const_mul _)
        fun p => ?_
    by_cases hp : p ∈ A
    · exact (mul_le_mul_of_nonneg_right (hfX p hp) (by positivity)).trans_eq (by ring)
    · simp [f, hZA p hp, ← imQCLM_apply, hX0 p hp]
  set j := phaseDeriv he u (fun t => (z t).1) (fun t => (z t).2)
  have hj (i : Option (Fin 3)) : IsSmoothFunctionFamily (j i) :=
    isSmoothFunctionFamily_phaseDeriv hdir ha hφ i
  have hak (k : Fin 3) := isSmoothFunctionFamily_apply ha k
  have hi₁ := (hI (fun p => ∑ k, X p.1 p.2 k * deriv (fun s => (z s).1 p.2 k) p.1)
    (continuous_finsetSum _ fun k _ => (isSmoothFunctionFamily_apply hX k).continuous.mul
      (hak k).deriv.continuous) fun p hp => by simp [hX0 p hp]).1
  have hi₂ := (hI (fun p => ∑ k, Z p.1 p.2 k * (deriv (fun s => j (some k) s p.2) p.1 -
    frameDeriv e k (j none p.1) p.2)) (continuous_finsetSum _ fun k _ =>
      (isSmoothFunctionFamily_apply hZ k).continuous.mul ((hj (some k)).deriv.continuous.sub
        ((hj none).pathDeriv he (some k)).continuous)) fun p hp => by simp [hZA p hp]).1
  have h6 : |(∫ p : ℝ × Y, ∑ k, X p.1 p.2 k * deriv (fun s => (z s).1 p.2 k) p.1
      ∂(volume.prod (frameVolume e))) - 2 * ∫ p : ℝ × Y, ∑ k, Z p.1 p.2 k *
        (deriv (fun s => j (some k) s p.2) p.1 - frameDeriv e k (j none p.1) p.2)
          ∂(volume.prod (frameVolume e))| ≤
      6 * τ * |E| + 2 / τ * ((∫ p : ℝ × Y, f p.1 p.2 * G p ^ 2 ∂(volume.prod (frameVolume e))) +
        (D + 1) * ∫ p : ℝ × Y, f p.1 p.2 * (r * |defect l z p.1 p.2|)
          ∂(volume.prod (frameVolume e))) := by
    rw [← integral_const_mul, ← integral_sub hi₁ (hi₂.const_mul 2),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := A) fun p hp => by
        simp [hX0 p hp, hZA p hp]]
    have hfin := isFiniteMeasure_frameVolume he
    set E₀ : ℝ × Y → ℝ := fun p => ∑ k, deriv (fun s => (z s).1 p.2 k) p.1 ^ 2 +
      r * ‖deriv (fun s => (z s).2 p.2) p.1‖ ^ 2
    have hE₀ : IntegrableOn E₀ B (volume.prod (frameVolume e)) :=
      ((continuous_finsetSum _ fun k _ => (hak k).deriv.continuous.pow 2).add (continuous_const.mul
        (hφ.deriv.continuous.norm.pow 2))).continuousOn.integrableOn_compact hB
    have hfG := (hI (fun p => f p.1 p.2 * G p ^ 2) (hf.continuous.mul
      (isSmoothFunctionFamily_gradientNorm_sq hdir ha hφ).continuous) fun p hp => by
        simp [f, hZA p hp, ← imQCLM_apply]).1
    have hi₃ := ((hE₀.mono_set (hAB.trans interior_subset)).const_mul (6 * τ / r)).add
      ((hfG.add (hfd.const_mul (D + 1))).const_mul (2 / τ)).integrableOn
    refine abs_integral_le_integral_abs.trans ((setIntegral_mono_on
      (hi₁.sub (hi₂.const_mul 2)).abs.integrableOn hi₃ hA.measurableSet fun p hp => ?_).trans ?_)
    · have e1 (k' : Fin 3) : X p.1 p.2 k' = l p.1 p.2 * Z p.1 p.2 k' := by
        have h8 := (hA' p hp).1.length_bounds.2.1.ne'
        simp only [Z, Pi.smul_apply, smul_eq_mul, (hkl l v p.1 p.2 (hA' p hp).1).1]
        field_simp
      have e2 := abs_sum_mul_deriv_sub_le (he := he) hdir hn ha hφ (zero_lt_one.trans_le hτ) hr0
        (l p.1 p.2) (Z p.1 p.2) p.1 p.2
      have e3 : f p.1 p.2 = ∑ k, Z p.1 p.2 k ^ 2 :=
        (norm_imQ_sq _).trans (Finset.sum_congr rfl fun k _ => (sq _).symm)
      have e4 : r * defect l z p.1 p.2 ^ 2 ≤ (D + 1) * (r * |defect l z p.1 p.2|) := by
        rw [← sq_abs, sq, mul_left_comm]
        exact mul_le_mul_of_nonneg_right (hd p hp).2 (by positivity)
      have e5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (add_le_add_right e4 (G p ^ 2)) (sq_nonneg ‖imQ (Z p.1 p.2)‖)) (by positivity : 0 ≤ 2 / τ)
      rw [← e3] at e2
      simp only [Pi.add_apply, Pi.sub_apply, e1]
      exact e2.trans (add_le_add le_rfl (e5.trans_eq (by ring)))
    · rw [integral_add' ((hE₀.mono_set (hAB.trans interior_subset)).const_mul (6 * τ / r))
        ((hfG.add (hfd.const_mul (D + 1))).const_mul (2 / τ)).integrableOn, integral_const_mul,
        integral_const_mul]
      refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (by positivity))
      · refine (mul_le_mul_of_nonneg_left ((setIntegral_mono_set hE₀ (.of_forall fun p => ?_)
          (hAB.trans interior_subset).eventuallyLE).trans hE) (by positivity)).trans ?_
        · exact add_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg _) (by positivity)
        · rw [div_mul_eq_mul_div, ← mul_assoc, mul_div_assoc, div_self hr0.ne', mul_one]
          exact mul_le_mul_of_nonneg_left (le_abs_self E) (by positivity)
      · rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
          simp [f, hZA p hp, ← imQCLM_apply], integral_add' hfG (hfd.const_mul (D + 1)),
          integral_const_mul]
  have h8 : M ≤ τ ^ 2 := by linarith
  have h9 : 0 ≤ 3 * D ^ 2 * M := by positivity
  have h10 : 2 / τ * ((∫ p : ℝ × Y, f p.1 p.2 * G p ^ 2 ∂(volume.prod (frameVolume e))) +
      (D + 1) * ∫ p : ℝ × Y, f p.1 p.2 * (r * |defect l z p.1 p.2|)
        ∂(volume.prod (frameVolume e))) ≤
      τ * (C₂ + (|D| + 1 + D₁ + D₂ + 2 * (|D| + 1)) * (3 * |D| ^ 2)) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    have h11 := mul_le_mul_of_nonneg_left (h5.trans (mul_le_mul_of_nonneg_left h8 (by positivity)))
      (by positivity : 0 ≤ |D| + 1 + D₁ + D₂ + 2 * (D + 1))
    have h12 : C₂ ≤ C₂ * τ ^ 2 := le_mul_of_one_le_right hC₂ (one_le_pow₀ hτ)
    rw [hD'] at h4 h11 ⊢
    linarith
  have h11 : 0 ≤ κ * τ := by positivity
  have h12 : 2 * C₁ ≤ 2 * C₁ * τ := le_mul_of_one_le_right (by positivity) hτ
  rw [abs_le] at h3 h6 ⊢
  constructor <;> linarith


end SeibergWitten.MovingPath
