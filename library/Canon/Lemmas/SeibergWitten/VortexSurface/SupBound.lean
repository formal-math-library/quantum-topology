/-
The supremum of solutions of the Seiberg-Witten equations that are small in the mean.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.MeanValue
import Canon.Lemmas.Manifold.FrameHodge.SupBound
import Canon.Lemmas.SeibergWitten.VortexSurface.Estimates
import Canon.Lemmas.SeibergWitten.VortexSurface.Symbol

/-!
# The supremum of a solution

The fourth power of the length of a function on the product of the line with a closed framed
three-manifold is nearly subharmonic, up to the divergence of its product with a Dirac operator. So
the mean value inequality bounds the function at a point by its integral near the point and the
supremum of the Dirac operator.

## Main results

* `SeibergWitten.VortexSurface.exists_norm_pow_four_le`: the mean value inequality for Dirac
  operators.
* `SeibergWitten.VortexSurface.exists_norm_le_of_windowFour_le`: solutions of the Seiberg-Witten
  equations near an approximate solution are small when they are small in the mean.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine
open FarTopology.InstantonClosed (exists_mean_value frameDiv frameLaplacian)
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

section Algebra

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {c : Fin 4 → W →L[ℝ] W}

variable (hc : ∀ j k x y, ⟪c j x, c k y⟫ + ⟪c k x, c j y⟫ = (if j = k then 2 else 0) * ⟪x, y⟫)

include hc

theorem norm_clifford (k : Fin 4) (x : W) : ‖c k x‖ = ‖x‖ := by
  have h := hc k k x x
  rw [if_pos rfl, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)

/-- The Laplacian from the derivatives of the Dirac operator, up to commutators. -/
theorem sum_inner_clifford (x : W) (Z : Fin 4 → Fin 4 → W) :
    2 * ∑ k, ⟪∑ j, c j (Z k j), c k x⟫ = 2 * ∑ k, ⟪Z k k, x⟫ +
      ∑ k, ∑ j, ⟪c j (Z k j - Z j k), c k x⟫ := by
  have h1 : ∑ k, ∑ j, (⟪c j (Z k j), c k x⟫ + ⟪c k (Z k j), c j x⟫) = 2 * ∑ k, ⟪Z k k, x⟫ := by
    simp only [hc, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum]
  have h2 : ∑ k, ∑ j, ⟪c k (Z k j), c j x⟫ = ∑ k, ∑ j, ⟪c j (Z j k), c k x⟫ := Finset.sum_comm
  simp only [Finset.sum_add_distrib, h2] at h1
  simp only [sum_inner, map_sub, inner_sub_left, Finset.sum_sub_distrib]
  linarith

/-- **The inequality at a point**: the fourth power of the length of a function `x` with the
derivatives `X` and `Z` is nearly subharmonic, up to the divergence of its product with the Dirac
operator. -/
theorem clifford_inequality {x : W} {X : Fin 4 → W} {Z : Fin 4 → Fin 4 → W} {d : Fin 4 → ℝ}
    {C δ : ℝ} (hZ : ∀ j k, ‖Z j k - Z k j‖ ≤ C * ∑ l, ‖X l‖)
    (hd : ∀ k, |d k| ≤ δ) {D : W} (hD : ∑ j, c j (X j) = D) :
    ∑ k, (8 * (⟪X k, x⟫ * ⟪D, c k x⟫) + 4 * ‖x‖ ^ 2 * (⟪∑ j, c j (Z k j), c k x⟫ +
        ⟪D, c k (X k)⟫) + d k * (4 * (‖x‖ ^ 2 * ⟪D, c k x⟫))) - 13 * ‖x‖ ^ 2 * ‖D‖ ^ 2 -
        ((16 * C + 2 * δ) ^ 2 + 64 * δ ^ 2) * ‖x‖ ^ 4 ≤
      ∑ k, (8 * ⟪X k, x⟫ ^ 2 + 4 * ‖x‖ ^ 2 * (⟪Z k k, x⟫ + ‖X k‖ ^ 2) +
        d k * (4 * (‖x‖ ^ 2 * ⟪X k, x⟫))) := by
  set P := ∑ l, ‖X l‖ with hP
  have hP0 : 0 ≤ P := by positivity
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hd 0)
  have h1 := sum_inner_clifford hc x Z
  have h2 : |∑ k, ∑ j, ⟪c j (Z k j - Z j k), c k x⟫| ≤ 16 * (C * P * ‖x‖) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)).trans_eq
        (b := ∑ _k : Fin 4, ∑ _j : Fin 4, C * P * ‖x‖) (by simp; ring))
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_clifford hc, norm_clifford hc]
    gcongr
    exact hZ k j
  have h3 : ∑ k, ⟪D, c k (X k)⟫ = ‖D‖ ^ 2 := by
    rw [← inner_sum, hD, real_inner_self_eq_norm_sq]
  have h4 : P ^ 2 ≤ 4 * ∑ k, ‖X k‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun l => ‖X l‖)
    simpa using this
  have h5 (k : Fin 4) : |⟪D, c k x⟫| ≤ ‖D‖ * ‖x‖ := by
    simpa only [norm_clifford hc] using abs_real_inner_le_norm D (c k x)
  have h6 (k : Fin 4) : |⟪X k, x⟫| ≤ ‖X k‖ * ‖x‖ := abs_real_inner_le_norm _ _
  have h7 (k : Fin 4) : -(2 * (‖D‖ ^ 2 * ‖x‖ ^ 2)) ≤
      8 * ⟪X k, x⟫ ^ 2 - 8 * (⟪X k, x⟫ * ⟪D, c k x⟫) := by
    have e1 := pow_le_pow_left₀ (abs_nonneg _) (h5 k) 2
    rw [sq_abs, mul_pow] at e1
    nlinarith [sq_nonneg (2 * ⟪X k, x⟫ - ⟪D, c k x⟫)]
  have h8 (k : Fin 4) : -(δ * (‖X k‖ * ‖x‖ + ‖D‖ * ‖x‖)) ≤
      d k * (⟪X k, x⟫ - ⟪D, c k x⟫) := by
    have e1 : |d k * (⟪X k, x⟫ - ⟪D, c k x⟫)| ≤ δ * (‖X k‖ * ‖x‖ + ‖D‖ * ‖x‖) := by
      rw [abs_mul]
      exact mul_le_mul (hd k) ((abs_sub _ _).trans (add_le_add (h6 k) (h5 k))) (abs_nonneg _) hδ
    exact (abs_le.1 e1).1
  have k7 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h7 k
  have k8 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h8 k
  have e7 : ∑ _k : Fin 4, -(2 * (‖D‖ ^ 2 * ‖x‖ ^ 2)) = -(8 * (‖D‖ ^ 2 * ‖x‖ ^ 2)) := by
    simp
    ring
  have e8 : ∑ k : Fin 4, -(δ * (‖X k‖ * ‖x‖ + ‖D‖ * ‖x‖)) =
      -(δ * (P * ‖x‖ + 4 * (‖D‖ * ‖x‖))) := by
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
    simp [P]
  rw [e7] at k7
  rw [e8] at k8
  have key : ∑ k, (8 * ⟪X k, x⟫ ^ 2 + 4 * ‖x‖ ^ 2 * (⟪Z k k, x⟫ + ‖X k‖ ^ 2) +
        d k * (4 * (‖x‖ ^ 2 * ⟪X k, x⟫))) -
      ∑ k, (8 * (⟪X k, x⟫ * ⟪D, c k x⟫) + 4 * ‖x‖ ^ 2 * (⟪∑ j, c j (Z k j), c k x⟫ +
        ⟪D, c k (X k)⟫) + d k * (4 * (‖x‖ ^ 2 * ⟪D, c k x⟫))) =
      ∑ k, (8 * ⟪X k, x⟫ ^ 2 - 8 * (⟪X k, x⟫ * ⟪D, c k x⟫)) +
        4 * ‖x‖ ^ 2 * (∑ k, ‖X k‖ ^ 2) + 4 * ‖x‖ ^ 2 * (∑ k, ⟪Z k k, x⟫) -
        4 * ‖x‖ ^ 2 * (∑ k, ⟪∑ j, c j (Z k j), c k x⟫) - 4 * ‖x‖ ^ 2 * (∑ k, ⟪D, c k (X k)⟫) +
        4 * ‖x‖ ^ 2 * ∑ k, d k * (⟪X k, x⟫ - ⟪D, c k x⟫) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hN : 0 ≤ ‖x‖ ^ 2 := by positivity
  have p1 := mul_le_mul_of_nonneg_left h4 hN
  have p2 := mul_le_mul_of_nonneg_left (abs_le.1 h2).2 hN
  have p3 := mul_le_mul_of_nonneg_left k8 hN
  have p4 := mul_nonneg hN (sq_nonneg (P - (16 * C + 2 * δ) * ‖x‖))
  have p5 := mul_nonneg hN (sq_nonneg (‖D‖ - 8 * δ * ‖x‖))
  have p6 := congrArg (‖x‖ ^ 2 * ·) h1
  rw [h3] at key
  linarith

end Algebra

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {W : Type*} [NormedAddCommGroup W]
  [InnerProductSpace ℝ W]

/-- The derivative of a linear combination. -/
theorem pathDeriv_sum_clm {ι Z : Type*} [Fintype ι] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (c : ι → W →L[ℝ] Z) {f : ι → ℝ → Y → W}
    (hf : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun p : ℝ × Y => f i p.1 p.2) (t : ℝ)
    (y : Y) (h : ℍ[ℝ]) : pathDeriv e (fun t y => ∑ i, c i (f i t y)) t y h =
      ∑ i, c i (pathDeriv e (f i) t y h) := by
  have h1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ι → W)
      (fun p : ℝ × Y => fun i => f i p.1 p.2) (t, y) :=
    (contMDiff_pi_space.2 hf).mdifferentiableAt (by simp)
  have h2 (i : ι) := pathDeriv_comp (e := e) (f := fun t y i => f i t y) h1
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => W) i).differentiableAt h
  have h3 := pathDeriv_comp (e := e) (f := fun t y i => f i t y) h1
    (∑ i, c i ∘L ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => W) i).differentiableAt h
  simp only [ContinuousLinearMap.fderiv, ContinuousLinearMap.proj_apply] at h2 h3
  simpa [h2] using h3

/-- The derivative of the product of a square length and an inner product. -/
theorem pathDeriv_norm_sq_mul_inner {V f g : ℝ → Y → W}
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun p : ℝ × Y => V p.1 p.2)
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun p : ℝ × Y => f p.1 p.2)
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun p : ℝ × Y => g p.1 p.2) (t : ℝ) (y : Y)
    (h : ℍ[ℝ]) : pathDeriv e (fun t y => 4 * (‖V t y‖ ^ 2 * ⟪f t y, g t y⟫)) t y h =
      8 * (⟪pathDeriv e V t y h, V t y⟫ * ⟪f t y, g t y⟫) +
        4 * ‖V t y‖ ^ 2 * (⟪pathDeriv e f t y h, g t y⟫ + ⟪f t y, pathDeriv e g t y h⟫) := by
  have hs {f g : ℝ → Y → W}
      (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun p : ℝ × Y => f p.1 p.2)
      (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun p : ℝ × Y => g p.1 p.2) :
      MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun p : ℝ × Y => ⟪f p.1 p.2, g p.1 p.2⟫)
        (t, y) ∧ pathDeriv e (fun t y => ⟪f t y, g t y⟫) t y h =
          ⟪pathDeriv e f t y h, g t y⟫ + ⟪f t y, pathDeriv e g t y h⟫ :=
    ⟨(isSmoothFunctionFamily_bilin (innerSL ℝ) hf hg).mdifferentiableAt (by simp),
      pathDeriv_bilin (innerSL ℝ) (hf.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))
        h⟩
  have h1 := pathDeriv_bilin (e := e) ((4 : ℝ) • ContinuousLinearMap.mul ℝ ℝ)
    (f := fun t y => ⟪V t y, V t y⟫) (g := fun t y => ⟪f t y, g t y⟫) (hs hV hV).1 (hs hf hg).1 h
  have h2 := (hs hV hV).2
  simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.mul_apply', real_inner_self_eq_norm_sq]
    at h1 h2
  rw [h1, h2, (hs hf hg).2, real_inner_comm (V t y)]
  ring

variable [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **The mean value inequality for Dirac operators** on the product. -/
theorem exists_norm_pow_four_le
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ) {c : Fin 4 → W →L[ℝ] W}
    (hc : ∀ j k x y, ⟪c j x, c k y⟫ + ⟪c k x, c j y⟫ = (if j = k then 2 else 0) * ⟪x, y⟫) :
    ∃ C s₀ : ℝ, 0 < C ∧ 0 < s₀ ∧ ∀ (V : ℝ → Y → W) (M G s : ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ (fun p : ℝ × Y => V p.1 p.2) → 0 < s → s ≤ s₀ →
      (∀ t y, ‖V t y‖ ≤ M ∧ ‖∑ k, c k (pathDeriv e V t y (unit k))‖ ≤ G) → ∀ t y,
      ‖V t y‖ ^ 4 ≤ C * ((s ^ 4)⁻¹ * (∫ t in (t - s)..(t + s), ∫ y, ‖V t y‖ ^ 4 ∂frameVolume e) +
        s * (M ^ 3 * G) + s ^ 2 * (M ^ 2 * G ^ 2)) := by
  obtain ⟨o, F, rfl⟩ := FrameHodge.exists_orientedFrame he
  obtain ⟨C₀, r₀, hC₀, hr₀, H⟩ := exists_mean_value F
  obtain ⟨C₁, hC₁, h1⟩ := exists_norm_pathDerivs_sub_le he W
  have hB (k : Fin 3) := isCompact_univ.exists_bound_of_continuousOn
    (contMDiff_frameDivergence he k).continuous.continuousOn
  choose B hB using hB
  set δ := ∑ k, |B k|
  set K := (16 * C₁ + 2 * δ) ^ 2 + 64 * δ ^ 2
  have hK : 0 ≤ K := by positivity
  refine ⟨C₀ * (13 + K ^ 2), min r₀ 1, by positivity, by positivity,
    fun V M G s hV hs hs0 hVG t₀ y₀ => ?_⟩
  have hM : 0 ≤ M := (norm_nonneg _).trans (hVG t₀ y₀).1
  have hG : 0 ≤ G := (norm_nonneg _).trans (hVG t₀ y₀).2
  have hX (k : Fin 4) := contMDiff_pathDeriv he hV (unit k)
  set D : ℝ → Y → W := fun t y => ∑ k, c k (pathDeriv F.toFun V t y (unit k))
  have hD : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun p : ℝ × Y => D p.1 p.2 :=
    ContMDiff.sum fun k _ => (c k).contMDiff.comp (hX k)
  have hcV (k : Fin 4) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞
      fun p : ℝ × Y => c k (V p.1 p.2) := (c k).contMDiff.comp hV
  -- the fourth power of the length, its derivatives, and the vector field
  set u : ℝ → Y → ℝ := fun t y => ‖V t y‖ ^ 4
  set q : Fin 4 → ℝ → Y → ℝ := fun k t y => 4 * (‖V t y‖ ^ 2 * ⟪D t y, c k (V t y)⟫)
  have hN : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => ‖V p.1 p.2‖ ^ 2 := by
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y =>
        ⟪V p.1 p.2, V p.1 p.2⟫ := isSmoothFunctionFamily_bilin (innerSL ℝ) hV hV
    simpa only [real_inner_self_eq_norm_sq] using h2
  have hu : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => u p.1 p.2 :=
    (hN.mul hN).congr fun p => show ‖V p.1 p.2‖ ^ 4 = ‖V p.1 p.2‖ ^ 2 * ‖V p.1 p.2‖ ^ 2 by ring
  have hq (k : Fin 4) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => q k p.1 p.2 :=
    contMDiff_const.mul (hN.mul (isSmoothFunctionFamily_bilin (innerSL ℝ)
      (g := fun t y => c k (V t y)) hD (hcV k)))
  have hu1 (k : Fin 4) (t : ℝ) (y : Y) : pathDeriv F.toFun u t y (unit k) =
      4 * (‖V t y‖ ^ 2 * ⟪pathDeriv F.toFun V t y (unit k), V t y⟫) := by
    have h2 := pathDeriv_bilin (e := F.toFun) (ContinuousLinearMap.mul ℝ ℝ)
      (f := fun t y => ‖V t y‖ ^ 2) (g := fun t y => ‖V t y‖ ^ 2)
      (hN.mdifferentiableAt (x := (t, y)) (by simp)) (hN.mdifferentiableAt (x := (t, y)) (by simp))
      (unit k)
    have h3 : pathDeriv F.toFun (fun t y => ⟪V t y, V t y⟫) t y (unit k) =
        ⟪pathDeriv F.toFun V t y (unit k), V t y⟫ + ⟪V t y, pathDeriv F.toFun V t y (unit k)⟫ :=
      pathDeriv_bilin (innerSL ℝ) (hV.mdifferentiableAt (by simp)) (hV.mdifferentiableAt (by simp))
        (unit k)
    have h4 : u = fun t y => ‖V t y‖ ^ 2 * ‖V t y‖ ^ 2 := by
      funext t y
      simp only [u]
      ring
    simp only [ContinuousLinearMap.mul_apply', real_inner_self_eq_norm_sq] at h2 h3
    rw [h4, h2, h3, real_inner_comm (V t y)]
    ring
  have hineq (t : ℝ) (y : Y) : deriv (fun s => q 0 s y) t + frameDiv F (fun b => q b.succ t) y -
      13 * (M ^ 2 * G ^ 2) - K * u t y ≤
        deriv (deriv fun s => u s y) t + frameLaplacian F (u t) y := by
    let d : Fin 4 → ℝ := Fin.cons 0 fun k => frameDivergence F.isFrame k y
    have hd (k : Fin 4) : |d k| ≤ δ := by
      cases k using Fin.cases with
      | zero => simpa [d] using by positivity
      | succ k =>
        exact ((hB k y trivial).trans (le_abs_self _)).trans
          (Finset.single_le_sum (f := fun k => |B k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k))
    have h2 := clifford_inequality hc (x := V t y)
      (X := fun k => pathDeriv F.toFun V t y (unit k))
      (Z := fun j k => pathDerivs F.toFun V [j, k] t y) (fun j k => h1 V j k hV t y) hd rfl
    have h3 : deriv (fun s => q 0 s y) t + frameDiv F (fun b => q b.succ t) y =
        ∑ k, (pathDeriv F.toFun (q k) t y (unit k) + d k * q k t y) := by
      rw [Fin.sum_univ_succ, pathDeriv_unit_zero]
      simp only [pathDeriv_unit_succ]
      simp [d, frameDiv]
    have h4 : deriv (deriv fun s => u s y) t + frameLaplacian F (u t) y =
        ∑ k, (pathDeriv F.toFun (fun t y => pathDeriv F.toFun u t y (unit k)) t y (unit k) +
          d k * pathDeriv F.toFun u t y (unit k)) := by
      rw [Fin.sum_univ_succ, pathDeriv_unit_zero]
      simp only [pathDeriv_unit_succ, pathDeriv_unit_zero]
      simp [d, frameLaplacian]
    have h5 (k : Fin 4) : pathDeriv F.toFun (q k) t y (unit k) =
        8 * (⟪pathDeriv F.toFun V t y (unit k), V t y⟫ * ⟪D t y, c k (V t y)⟫) +
          4 * ‖V t y‖ ^ 2 * (⟪∑ j, c j (pathDerivs F.toFun V [k, j] t y), c k (V t y)⟫ +
            ⟪D t y, c k (pathDeriv F.toFun V t y (unit k))⟫) := by
      have h6 : pathDeriv F.toFun D t y (unit k) = ∑ j, c j (pathDerivs F.toFun V [k, j] t y) :=
        pathDeriv_sum_clm c hX t y (unit k)
      have h7 : pathDeriv F.toFun (fun t y => c k (V t y)) t y (unit k) =
          c k (pathDeriv F.toFun V t y (unit k)) := by
        simpa using pathDeriv_comp (e := F.toFun) (hV.mdifferentiableAt (x := (t, y)) (by simp))
          (c k).differentiableAt (unit k)
      rw [← h6, ← h7]
      exact pathDeriv_norm_sq_mul_inner hV hD (hcV k) t y (unit k)
    have h6 (k : Fin 4) :
        pathDeriv F.toFun (fun t y => pathDeriv F.toFun u t y (unit k)) t y (unit k) =
          8 * ⟪pathDeriv F.toFun V t y (unit k), V t y⟫ ^ 2 + 4 * ‖V t y‖ ^ 2 *
            (⟪pathDerivs F.toFun V [k, k] t y, V t y⟫ +
              ‖pathDeriv F.toFun V t y (unit k)‖ ^ 2) := by
      simp only [hu1]
      refine (pathDeriv_norm_sq_mul_inner hV (hX k) hV t y (unit k)).trans ?_
      rw [real_inner_self_eq_norm_sq, ← sq]
      rfl
    have h7 : ‖V t y‖ ^ 2 * ‖D t y‖ ^ 2 ≤ M ^ 2 * G ^ 2 := by
      gcongr
      exacts [(hVG t y).1, (hVG t y).2]
    rw [h3, h4]
    simp only [h6]
    simp only [h5, hu1]
    change _ - _ - K * ‖V t y‖ ^ 4 ≤ _ at h2
    linarith
  have hqA (k : Fin 4) (t : ℝ) (y : Y) : |q k t y| ≤ 4 * (M ^ 3 * G) := by
    have h2 := abs_real_inner_le_norm (D t y) (c k (V t y))
    rw [norm_clifford hc] at h2
    have h3 : ‖V t y‖ ^ 2 * |⟪D t y, c k (V t y)⟫| ≤ M ^ 2 * (G * M) := by
      gcongr
      · exact (hVG t y).1
      · exact h2.trans (mul_le_mul (hVG t y).2 (hVG t y).1 (norm_nonneg _) hG)
    rw [abs_mul, abs_mul, abs_of_pos (four_pos (α := ℝ)), abs_of_nonneg (sq_nonneg ‖V t y‖)]
    linarith
  have key := H u (q 0) (fun t b => q b.succ t) hu (hq 0) (fun b => hq b.succ)
    (fun t y => by positivity) t₀ (4 * (M ^ 3 * G)) (13 * (M ^ 2 * G ^ 2)) K s (by positivity)
    (by positivity) hK hs (hs0.trans (min_le_left _ _))
    (fun t _ y => ⟨hqA 0 t y, fun k => hqA k.succ t y, hineq t y⟩) y₀
  have hI : 0 ≤ ∫ t in (t₀ - s)..(t₀ + s), ∫ y, u t y ∂frameVolume F.toFun :=
    intervalIntegral.integral_nonneg (by linarith) fun t _ => integral_nonneg fun y => by positivity
  refine key.trans ?_
  rw [mul_assoc]
  gcongr
  have h2 : K ^ 2 * 1 ≤ K ^ 2 * (s ^ 4)⁻¹ := by
    gcongr
    exact (one_le_inv₀ (by positivity)).2 (pow_le_one₀ hs.le (hs0.trans (min_le_right _ _)))
  have h3 := mul_le_mul_of_nonneg_right h2 hI
  have h4 : 0 ≤ 12 * ((s ^ 4)⁻¹ * ∫ t in (t₀ - s)..(t₀ + s), ∫ y, u t y ∂frameVolume F.toFun) := by
    positivity
  have h5 : 0 ≤ (9 + K ^ 2) * (s * (M ^ 3 * G)) := by positivity
  have h6 : 0 ≤ K ^ 2 * (s ^ 2 * (M ^ 2 * G ^ 2)) := by positivity
  linarith

omit [InnerProductSpace ℝ W] in
/-- The integral over an interval of unit length. -/
theorem integral_eq_windowFour (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    {V : ℝ → Y → W} (hV : Continuous fun p : ℝ × Y => V p.1 p.2) (s : ℝ) :
    ∫ t in s..(s + 1), ∫ y, ‖V t y‖ ^ 4 ∂frameVolume e = windowFour e V s ^ 4 := by
  have := isFiniteMeasure_frameVolume he
  have h1 : windowFour e V s ^ 4 = ∫ p in Set.Icc s (s + 1) ×ˢ Set.univ, ‖V p.1 p.2‖ ^ 4
      ∂(volume.prod (frameVolume e)) := by
    rw [windowFour, show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (integral_nonneg fun p => by positivity)]
  rw [h1, setIntegral_prod, Measure.restrict_univ, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (by linarith)]
  exact (hV.norm.pow 4).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)

/-- The size of the quadratic terms. -/
theorem norm_pathQuadratic_le {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (V : SpinorPair) :
    ‖pathQuadratic n V V‖ ≤ 2 * (‖V.snd‖ * ‖V‖) := by
  have h0 (a b : ℍ[ℝ]) : ‖(WithLp.toLp 2 (a, b) : SpinorPair)‖ ≤ ‖a‖ + ‖b‖ := by
    have h := norm_add_le (WithLp.toLp 2 (a, 0) : SpinorPair) (WithLp.toLp 2 (0, b))
    rwa [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd, ← WithLp.toLp_add, Prod.mk_add_mk, add_zero,
      zero_add] at h
  have h1 := norm_add_le (V.snd * imQ n * star V.snd) (V.snd * imQ n * star V.snd)
  have h2 := norm_add_le (V.fst * V.snd) (V.fst * V.snd)
  have h3 := mul_le_mul_of_nonneg_left (WithLp.norm_snd_le _ V) (norm_nonneg V.snd)
  have h4 := mul_le_mul_of_nonneg_left (WithLp.norm_fst_le _ V) (norm_nonneg V.snd)
  have h5 : ‖(-(1 / 4) : ℝ)‖ = 1 / 4 ∧ ‖(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
  have h6 : 0 ≤ ‖V.snd‖ * ‖V‖ := by positivity
  rw [norm_mul, norm_mul, norm_star, norm_imQ hn] at h1
  rw [norm_mul] at h2
  refine (h0 _ _).trans ?_
  rw [norm_smul, norm_smul, norm_mul, norm_imQ hn, h5.1, h5.2]
  linarith

/-- **Solutions that are small in the mean are small**: the supremum of a solution near an
approximate one, from the norm with exponent four. -/
theorem exists_norm_le_of_windowFour_le
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    {u : (y : Y) → TangentSpace (𝓡 3) y}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {τ : ℝ} (hτ : 0 < τ) (hτ' : τ < 1 / 2) :
    ∃ ρ₀ : ℝ, ∀ (ρ : ℝ) (w : ℝ → Y → Fin 3 → ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair),
      ρ₀ ≤ ρ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ (fun p : ℝ × Y => V p.1 p.2) →
      (∃ B, ∀ t y, ‖V t y‖ ≤ B) →
      (∀ t y, ‖A t y‖ ≤ ρ ^ (1 + τ) ∧ ‖φ t y‖ ≤ ρ ^ (1 + τ) ∧
        ‖pathError he u w A φ t y‖ ≤ ρ ^ (1 + τ)) →
      (∀ t y, pathError he u w A φ t y + pathHessian he u 1 A φ V t y +
        pathQuadratic (direction he u y) (V t y) (V t y) = 0) →
      (∀ s, windowFour e V s ≤ ρ ^ (τ - 1 / 2)) → ∀ t y, ‖V t y‖ ≤ ρ ^ (1 / 2 + 3 * τ) := by
  obtain ⟨C, s₀, hC, hs₀, H⟩ := exists_norm_pow_four_le he (c := fun k => symbolBilin 1 (unit k))
    fun j k x y => (inner_pathSymbol (.inl rfl) _ _ x y).trans
      (by rw [inner_unit, mul_ite, mul_one, mul_zero])
  obtain ⟨z, hz⟩ := isCompact_univ.exists_bound_of_continuousOn (f := sliceTerm u 0 he)
    (contMDiff_sliceTerm_of_direction hn ⟨contMDiff_const, contMDiff_const⟩).continuous.continuousOn
  set L := 7 + |z|
  have hL : 7 ≤ L := le_add_of_nonneg_right (abs_nonneg z)
  set ε := 1 / (4 * (C + 1) * L) with hε
  have hε0 : 0 < ε := by positivity
  have hεL : ε * L * (C + 1) = 1 / 4 := by
    rw [hε]
    field_simp
  set P := C / ε ^ 4
  set Q := 4 * P + 2
  have hQ : 0 ≤ Q := by positivity
  refine ⟨4 + ε / s₀ + Q ^ (1 / τ) + (2 * Q) ^ (1 / (2 - 4 * τ)),
    fun ρ w A φ V hρ hV hB hA hE hw t₀ y₀ => ?_⟩
  have hQτ : 0 ≤ Q ^ (1 / τ) := Real.rpow_nonneg hQ _
  have hQτ' : 0 ≤ (2 * Q) ^ (1 / (2 - 4 * τ)) := Real.rpow_nonneg (by positivity) _
  have hεs : 0 ≤ ε / s₀ := by positivity
  have hρ1 : 1 ≤ ρ := by linarith
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨B, hB⟩ := hB
  set M := max (⨆ p : ℝ × Y, ‖V p.1 p.2‖) 1
  set κ := max (ρ ^ (1 + τ)) M
  have hκρ : ρ ≤ κ := le_max_of_le_left <| by
    simpa using Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith : 1 ≤ 1 + τ)
  have hκ : 1 ≤ κ := hρ1.trans hκρ
  have hbdd : BddAbove (Set.range fun p : ℝ × Y => ‖V p.1 p.2‖) :=
    ⟨B, by rintro _ ⟨p, rfl⟩; exact hB p.1 p.2⟩
  have hM1 : 1 ≤ M := le_max_right _ _
  have hVM (t : ℝ) (y : Y) : ‖V t y‖ ≤ M := (le_ciSup hbdd (t, y)).trans (le_max_left _ _)
  -- the first-order operator on `V`
  have hG (t : ℝ) (y : Y) : ‖∑ k, symbolBilin 1 (unit k) (pathDeriv e V t y (unit k))‖ ≤
      κ * (L * M) := by
    obtain ⟨hA1, hφ1, hE1⟩ := hA t y
    replace hA1 : ‖A t y‖ ≤ κ := le_max_of_le_left hA1
    replace hφ1 : ‖φ t y‖ ≤ κ := le_max_of_le_left hφ1
    replace hE1 : ‖pathError he u w A φ t y‖ ≤ κ := le_max_of_le_left hE1
    have h2 : ∑ k, symbolBilin 1 (unit k) (pathDeriv e V t y (unit k)) =
        -(pathError he u w A φ t y + sliceTerm u 0 he y (V t y) +
          fieldTerm 1 (direction he u y) (A t y) (φ t y) (V t y) +
            pathQuadratic (direction he u y) (V t y) (V t y)) := by
      rw [eq_neg_iff_add_eq_zero, ← hE t y, pathHessian]
      simp only [symbolBilin_apply]
      abel
    have h3 : ‖sliceTerm u 0 he y (V t y)‖ ≤ |z| * M :=
      ((sliceTerm u 0 he y).le_of_opNorm_le ((hz y trivial).trans (le_abs_self z)) _).trans
        (by gcongr; exact hVM t y)
    have h4 : ‖fieldTerm 1 (direction he u y) (A t y) (φ t y) (V t y)‖ ≤ (κ + κ) * M :=
      (norm_fieldTerm_le (.inl rfl) (hn1 y) _ _ _).trans (by gcongr; exact hVM t y)
    have h5 : ‖(V t y).snd‖ ≤ κ :=
      (WithLp.norm_snd_le _ _).trans ((hVM t y).trans (le_max_right _ _))
    have h6 : ‖pathQuadratic (direction he u y) (V t y) (V t y)‖ ≤ 2 * (κ * M) :=
      (norm_pathQuadratic_le (hn1 y) _).trans (by gcongr; exact hVM t y)
    rw [h2, norm_neg]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add₃_le).trans (add_le_add_three hE1 h3 h4))
      h6).trans ?_)
    have h7 : κ * 1 ≤ κ * M := by gcongr
    have h8 : 1 * (|z| * M) ≤ κ * (|z| * M) := by gcongr
    simp only [L]
    linarith
  -- the inequality on the scale `ε / κ`
  obtain ⟨b, hκb⟩ : ∃ b, κ * ρ ^ (τ - 1 / 2) = b := ⟨_, rfl⟩
  have hεL1 : ε * L ≤ 1 / 4 := by
    rw [← hεL]
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  have hκ0 : 0 < κ := by linarith
  have hs1 : ε / κ ≤ 1 := by
    rw [div_le_one hκ0]
    nlinarith
  have hss : ε / κ ≤ s₀ := by
    rw [div_le_iff₀ hκ0, mul_comm, ← div_le_iff₀ hs₀]
    linarith
  have key (t : ℝ) (y : Y) : ‖V t y‖ ^ 4 ≤ 2 * P * b ^ 4 + M ^ 4 / 2 := by
    have h1 := H V M (κ * (L * M)) (ε / κ) hV (by positivity) hss
      (fun t y => ⟨hVM t y, hG t y⟩) t y
    have h2 : ∫ t in (t - ε / κ)..(t + ε / κ), ∫ y, ‖V t y‖ ^ 4 ∂frameVolume e ≤
        2 * (ρ ^ (τ - 1 / 2)) ^ 4 := by
      have hc : Continuous fun t => ∫ y, ‖V t y‖ ^ 4 ∂frameVolume e := by
        have := isFiniteMeasure_frameVolume he
        have h3 : Continuous fun p : ℝ × Y => ‖V p.1 p.2‖ ^ 4 := hV.continuous.norm.pow 4
        simpa using continuous_parametric_integral_of_continuous (μ := frameVolume e)
          (f := fun t y => ‖V t y‖ ^ 4) h3 isCompact_univ
      have hI (a b : ℝ) := hc.intervalIntegrable (μ := volume) a b
      have h3 (s : ℝ) := (integral_eq_windowFour he hV.continuous s).trans_le
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hw s) 4)
      have hs : 0 < ε / κ := by positivity
      refine (intervalIntegral.integral_mono_interval (c := t - 1) (d := t + 1) (by linarith)
        (by linarith) (by linarith) (.of_forall fun t => integral_nonneg fun y => by positivity)
        (hI _ _)).trans ?_
      have h4 := h3 (t - 1)
      rw [sub_add_cancel] at h4
      rw [← intervalIntegral.integral_add_adjacent_intervals (hI (t - 1) t) (hI t (t + 1))]
      linarith [h3 t]
    have h3 : ε / κ * (M ^ 3 * (κ * (L * M))) = ε * L * M ^ 4 := by
      field_simp
    have h4 : (ε / κ) ^ 2 * (M ^ 2 * (κ * (L * M)) ^ 2) = (ε * L) ^ 2 * M ^ 4 := by
      field_simp
    rw [h3, h4] at h1
    have h5 : ((ε / κ) ^ 4)⁻¹ * (2 * (ρ ^ (τ - 1 / 2)) ^ 4) = 2 / ε ^ 4 * b ^ 4 := by
      rw [← hκb]
      field_simp
    have h6 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ ((ε / κ) ^ 4)⁻¹)
    have h7 := mul_le_mul_of_nonneg_left (h6.trans_eq h5) hC.le
    have h8 : C * (ε * L + (ε * L) ^ 2) * M ^ 4 ≤ 1 / 2 * M ^ 4 := by
      gcongr
      nlinarith [mul_pos hε0 (by linarith : 0 < L)]
    have h9 : 2 * P * b ^ 4 = C * (2 / ε ^ 4 * b ^ 4) := by
      simp only [P]
      ring
    rw [h9]
    linarith
  have hX : M ^ 4 ≤ 2 * P * b ^ 4 + M ^ 4 / 2 + 1 := by
    set X := 2 * P * b ^ 4 + M ^ 4 / 2 + 1
    have hX1 : 1 ≤ X := le_add_of_nonneg_left (by positivity)
    have h1 : M ≤ √√X := by
      have : Nonempty (ℝ × Y) := ⟨(t₀, y₀)⟩
      refine max_le (ciSup_le fun p => Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le ?_)) ?_
      · rw [← pow_mul]
        exact (key p.1 p.2).trans (le_add_of_nonneg_right zero_le_one)
      · simpa using hX1
    refine (pow_le_pow_left₀ (by positivity) h1 4).trans_eq ?_
    rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (by linarith)]
  -- the solution is not larger than `ρ ^ (1 + τ)`
  have hMκ : κ = ρ ^ (1 + τ) := by
    refine max_eq_left (le_of_not_gt fun h => ?_)
    have h1 : κ = M := max_eq_right h.le
    have h2 : 2 * Q ≤ ρ ^ (2 - 4 * τ) := by
      have := Real.rpow_le_rpow hQτ' (by linarith : (2 * Q) ^ (1 / (2 - 4 * τ)) ≤ ρ)
        (by linarith : 0 ≤ 2 - 4 * τ)
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one] at this
    have h3 : (ρ ^ (τ - 1 / 2)) ^ 4 * ρ ^ (2 - 4 * τ) = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le, ← Real.rpow_add hρ0,
        show (τ - 1 / 2) * (4 : ℕ) + (2 - 4 * τ) = 0 by push_cast; ring, Real.rpow_zero]
    have h4 : 2 * Q * b ^ 4 ≤ M ^ 4 := by
      rw [← hκb, h1, mul_pow]
      calc 2 * Q * (M ^ 4 * (ρ ^ (τ - 1 / 2)) ^ 4) = M ^ 4 * ((ρ ^ (τ - 1 / 2)) ^ 4 * (2 * Q)) := by
            ring
        _ ≤ M ^ 4 * ((ρ ^ (τ - 1 / 2)) ^ 4 * ρ ^ (2 - 4 * τ)) := by gcongr
        _ = _ := by rw [h3, mul_one]
    have h5 : 4 ≤ M := by
      have : ρ ^ (1 : ℝ) ≤ ρ ^ (1 + τ) := Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith)
      rw [Real.rpow_one] at this
      linarith
    have h6 : 4 ^ 4 ≤ M ^ 4 := pow_le_pow_left₀ (by norm_num) h5 4
    have h7 : 0 ≤ b ^ 4 := by positivity
    simp only [Q] at h4
    linarith
  replace hκb : b = ρ ^ (1 / 2 + 2 * τ) := by
    rw [← hκb, hMκ, ← Real.rpow_add hρ0]
    congr 1
    ring
  have hb : 1 ≤ b := hκb ▸ Real.one_le_rpow hρ1 (by positivity)
  have hQρ : Q ≤ ρ ^ τ := by
    have := Real.rpow_le_rpow hQτ (by linarith : Q ^ (1 / τ) ≤ ρ) hτ.le
    rwa [← Real.rpow_mul hQ, one_div_mul_cancel hτ.ne', Real.rpow_one] at this
  have hρτ : 1 ≤ ρ ^ τ := Real.one_le_rpow hρ1 hτ.le
  have h1 : ρ ^ (1 / 2 + 3 * τ) = ρ ^ τ * b := by
    rw [hκb, ← Real.rpow_add hρ0]
    congr 1
    ring
  rw [h1]
  refine (hVM t₀ y₀).trans (le_of_pow_le_pow_left₀ four_ne_zero (by positivity) ?_)
  have h2 : M ^ 4 ≤ Q * b ^ 4 := by
    have := one_le_pow₀ hb (n := 4)
    simp only [Q]
    linarith
  refine h2.trans ?_
  rw [mul_pow]
  gcongr
  exact hQρ.trans (le_self_pow₀ hρτ four_ne_zero)

end SeibergWitten.VortexSurface
