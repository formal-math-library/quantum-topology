/-
The derivative in the time of the connection of a solution with a large perturbation.
-/
import Canon.Lemmas.SeibergWitten.LargeField.AntiSelfDual

/-!
# The derivative of the connection in the time

Let `(a, φ)` be a solution with the perturbation `r v - b`, where `v` and `b` are coclosed.  The
derivative `A` of `a` in the time solves equations of first order.  So up to terms of lower order
the Laplacian of the length of `A` is at least `r |φ|² |A| - 12 r |∇ φ| |∂ φ / ∂ t|`.  The
Laplacian of `|φ|²` controls the gradient of `φ`.

## Main definition

* `SeibergWitten.LargeField.connectionDeriv z`: the derivative of the connections of the path `z`.

## Main results

* `SeibergWitten.LargeField.exists_gradientNorm_sq_le_metricLaplacian`: the gradient of the spinor.
* `SeibergWitten.LargeField.connectionDeriv_system`: the equations of first order.
* `SeibergWitten.LargeField.exists_mul_norm_sub_one_le`: the inequality for the length.
-/

open scoped Manifold ContDiff RealInnerProductSpace Matrix Topology
open Set Quaternion Manifold MeasureTheory FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

/-- A component of an imaginary quaternion is at most its length. -/
theorem abs_apply_le_norm_imQ (w : Fin 3 → ℝ) (k : Fin 3) : |w k| ≤ ‖imQ w‖ := by
  have h := inner_imQ w w
  rw [real_inner_self_eq_norm_sq] at h
  refine abs_le_of_sq_le_sq' (b := ‖imQ w‖) ?_ (norm_nonneg _) |>.2
  rw [h, sq_abs, sq]
  exact Finset.single_le_sum (f := fun k => w k * w k) (fun _ _ => mul_self_nonneg _)
    (Finset.mem_univ k)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ} [CompactSpace Y]
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)

include hdir hn hb in
/-- **The gradient of the spinor** and the Laplacian of the square of its length. -/
theorem exists_gradientNorm_sq_le_metricLaplacian : ∃ K, 0 ≤ K ∧ ∀ r, 0 ≤ r → ∀ z t y,
    IsPathAt he u v b r z t y → v y ⬝ᵥ v y = 1 →
      2 * gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y ^ 2 ≤
        metricLaplacian he (fun t y => ‖(z t).2 y‖ ^ 2) t y +
          (r * (1 - ‖(z t).2 y‖ ^ 2) + K) * ‖(z t).2 y‖ ^ 2 := by
  obtain ⟨K₁, hK₁, h₁⟩ := exists_norm_le_of_continuous
    fun k => (contMDiff_leftCurvature (he := he) k).continuous
  obtain ⟨K₂, hK₂, h₂⟩ := exists_norm_le_of_continuous
    fun _ : Fin 1 => (imQCLM.contMDiff.comp hb).continuous
  refine ⟨6 * K₁ + K₂, by positivity, fun r hr z t y hz hv1 => ?_⟩
  have h3 := metricLaplacian_norm_sq (he := he) (a := fun t => (z t).1) (f := fun t => (z t).2) hdir
    hn hz.smooth.1 hz.smooth.2 t y
  have h4 := covariantLaplacian_eq hdir hn hz
  rw [laplacianRemainder_eq] at h4
  set φ := (z t).2 y
  set N := imQ (direction he u y)
  set Z₁ := ∑ k : Fin 3, imQ (Pi.single k 1) * (leftCurvature
    (fun i j m => structureFunction he i j m y) (fun i => spinCoeff he i y)
      (fun i j => frameDeriv e i (spinCoeff he j) y) k * φ)
  set Z₂ := (-1 / 2 : ℝ) • (imQ (b y) * φ * N)
  have hN : ‖N‖ = 1 := norm_imQ (hn y)
  have h5 : ‖Z₁‖ ≤ 3 * (K₁ * ‖φ‖) := by
    refine (norm_sum_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ (K₁ * ‖φ‖) fun k _ => ?_).trans_eq (by simp))
    rw [norm_mul, norm_imQ (by simp), one_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (h₁ k y) (norm_nonneg _)
  have h6 : ‖Z₂‖ ≤ K₂ / 2 * ‖φ‖ := by
    rw [norm_smul, norm_mul, norm_mul, hN, mul_one, Real.norm_eq_abs, abs_div, abs_neg, abs_one,
      abs_two]
    have h : ‖imQ (b y)‖ ≤ K₂ := h₂ 0 y
    linarith [mul_le_mul_of_nonneg_right h (norm_nonneg φ)]
  have h7 := (abs_le.1 (abs_real_inner_le_norm φ (imQ (v y) * φ * N))).1
  rw [norm_mul, norm_mul, norm_imQ hv1, hN, one_mul, mul_one] at h7
  have h8 := (abs_le.1 (abs_real_inner_le_norm φ Z₁)).1
  have h9 := (abs_le.1 (abs_real_inner_le_norm φ Z₂)).1
  have h10 := mul_le_mul_of_nonneg_left h5 (norm_nonneg φ)
  have h11 := mul_le_mul_of_nonneg_left h6 (norm_nonneg φ)
  have h12 := mul_le_mul_of_nonneg_left h7 hr
  rw [h3, h4]
  simp only [inner_add_right, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  linarith

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [TopologicalSpace Y]
  [CompactSpace Y] in
/-- The derivative in the time of the connections of a path. -/
def connectionDeriv (z : ℝ → MonopoleFloer.Field Y) (t : ℝ) (y : Y) (k : Fin 3) : ℝ :=
  deriv (fun s => (z s).1 y k) t

omit [CompactSpace Y] in
theorem isSmoothFunctionFamily_connectionDeriv {z : ℝ → MonopoleFloer.Field Y}
    (hz : MonopoleFloer.IsSmoothFamily z) : IsSmoothFunctionFamily (connectionDeriv z) :=
  contMDiff_pi_space.2 fun k =>
    have h : IsSmoothFunctionFamily fun t y => (z t).1 y k := hz.form_apply k
    h.deriv

variable (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) [T2Space Y]

include hdir hn hv hb in
/-- **The equations of first order for the derivative of the connection** in the time. -/
theorem connectionDeriv_system {r : ℝ} {z : ℝ → MonopoleFloer.Field Y} {t : ℝ} {y : Y}
    (hz : IsPathAt he u v b r z t y) :
    FrameHodge.codifferential he (fun i y => connectionDeriv z t y i) y =
        FrameHodge.codifferential he (fun i y => b y i) y +
          r * (2 * phaseDeriv he u (fun t => (z t).1) (fun t => (z t).2) none t y -
            FrameHodge.codifferential he (fun i y => v y i) y) ∧
      ∀ k, deriv (fun s => connectionDeriv z s y k) t +
          frameCurl he (fun i y => connectionDeriv z t y i) k y =
        r * deriv (fun s => spinorVector (direction he u y) ((z s).2 y) k) t := by
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.smooth.1
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.smooth.2
  set s : ℝ → Y → Fin 3 → ℝ := fun t y => spinorVector (direction he u y) ((z t).2 y)
  have hs (k : Fin 3) : IsSmoothFunctionFamily fun t y => s t y k :=
    isSmoothFunctionFamily_spinorVector hdir hφ k
  have hs' : IsSmoothFunctionFamily s := contMDiff_pi_space.2 hs
  have hF (k : Fin 3) : IsSmoothFunctionFamily
      fun t y => MonopoleFloer.starCurvature he u (z t).1 y k :=
    isSmoothFunctionFamily_starCurvature hdir ha k
  have h1 (i : Fin 3) : ∀ᶠ p in 𝓝 (t, y), connectionDeriv z p.1 p.2 i = b p.2 i +
      r * (s p.1 p.2 i + -1 * v p.2 i) + -1 * MonopoleFloer.starCurvature he u (z p.1).1 p.2 i :=
    hz.deriv_form.mono fun p hp => by
      refine (hp i).trans ?_
      simp only [s]
      ring
  have h2 (i : Fin 3) (j : Option (Fin 3)) :
      pathDeriv e j (fun t y => connectionDeriv z t y i) t y = pathDeriv e j (fun t y => b y i +
        r * (s t y i + -1 * v y i) + -1 * MonopoleFloer.starCurvature he u (z t).1 y i) t y :=
    pathDeriv_congr (h1 i) j
  constructor
  · have h3 : FrameHodge.codifferential he (fun i y => connectionDeriv z t y i) y =
        FrameHodge.codifferential he (fun i y => b y i + r * (s t y i + -1 * v y i) +
          -1 * MonopoleFloer.starCurvature he u (z t).1 y i) y :=
      congrArg Neg.neg (Finset.sum_congr rfl fun i _ =>
        congrArg₂ (· + ·) (h2 i (some i)) (congrArg _ (h1 i).self_of_nhds))
    have h6 : FrameHodge.codifferential he
        (fun i y => MonopoleFloer.starCurvature he u (z t).1 y i) y = 0 :=
      neg_eq_zero.2 (sum_frameDeriv_starCurvature hdir hn (ha.contMDiff t) y)
    have h7 : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y i => s t y i + -1 * v y i :=
      contMDiff_pi_space.2 fun i => ((hs i).contMDiff t).add
        (contMDiff_const.mul (contMDiff_pi_space.1 hv i))
    have h8 : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y i => b y i + r * (s t y i + -1 * v y i) :=
      contMDiff_pi_space.2 fun i => (contMDiff_pi_space.1 hb i).add
        (contMDiff_const.mul (contMDiff_pi_space.1 h7 i))
    rw [h3, codifferential_add_mul h8 (contMDiff_pi_space.2 fun i => (hF i).contMDiff t),
      codifferential_add_mul hb h7, codifferential_add_mul (hs'.contMDiff t) hv,
      (spinorVector_system hdir hn hz).1, h6]
    ring
  · intro k
    have h5 := ((hs k).differentiableAt y t).hasDerivAt
    have h6 := ((hF k).differentiableAt y t).hasDerivAt
    have h7 : deriv (fun s => connectionDeriv z s y k) t = _ := (h2 k none).trans
      ((((h5.add_const _).const_mul r).const_add _).add (h6.const_mul (-1))).deriv
    have h8 := deriv_starCurvature (he := he) (u := u) ha k t y
    rw [h7, h8]
    simp only [connectionDeriv]
    ring

include hdir hn hv hb in
/-- **The Laplacian of the derivative of the connection** in the time. -/
theorem exists_mul_norm_sq_le_smoothNorm_mul : ∃ C, 0 ≤ C ∧ ∀ r z t y,
    IsPathAt he u v b r z t y →
    (∀ᶠ x in 𝓝 y, FrameHodge.codifferential he (fun k x => v x k) x = 0) →
    (∀ᶠ x in 𝓝 y, FrameHodge.codifferential he (fun k x => b x k) x = 0) →
      r * ‖(z t).2 y‖ ^ 2 * ‖imQ (connectionDeriv z t y)‖ ^ 2 +
        4 * r * ∑ k, connectionDeriv z t y k *
          ⟪covariantPath he u (fun t => (z t).1) (some k) (fun t => (z t).2) t y *
            imQ (direction he u y), deriv (fun s => (z s).2 y) t⟫ ≤
      smoothNorm (fun t y => imQ (connectionDeriv z t y)) t y *
        metricLaplacian he (smoothNorm fun t y => imQ (connectionDeriv z t y)) t y +
          C * ‖imQ (connectionDeriv z t y)‖ ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_sum_mul_le_smoothNorm_mul (he := he)
  refine ⟨C, hC, fun r z t y hz hv0 hb0 => ?_⟩
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.smooth.1
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.smooth.2
  set s : ℝ → Y → Fin 3 → ℝ := fun t y => spinorVector (direction he u y) ((z t).2 y)
  have hs (k : Fin 3) : IsSmoothFunctionFamily fun t y => s t y k :=
    isSmoothFunctionFamily_spinorVector hdir hφ k
  have hs' : IsSmoothFunctionFamily s := contMDiff_pi_space.2 hs
  set A := connectionDeriv z
  have hA : IsSmoothFunctionFamily A := isSmoothFunctionFamily_connectionDeriv hz.smooth
  set p := phaseDeriv he u (fun t => (z t).1) fun t => (z t).2
  have hp (i : Option (Fin 3)) : IsSmoothFunctionFamily (p i) :=
    isSmoothFunctionFamily_phaseDeriv hdir ha hφ i
  set U : ℝ → Y → Fin 3 → ℝ := fun t y k =>
    deriv (fun s => A s y k) t + frameCurl he (fun i y => A t y i) k y
  have hU : IsSmoothFunctionFamily U := IsSmoothFunctionFamily.add (contMDiff_pi_space.2 fun k =>
    (hA.clm_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k)).deriv)
      (isSmoothFunctionFamily_frameCurl hA)
  have h1 := h A U hA hU (fun t y k => (add_sub_cancel_right _ _).symm) t y
  have hUs (k : Fin 3) : ∀ᶠ q in 𝓝 (t, y), U q.1 q.2 k =
      0 + r * deriv (fun s' => s s' q.2 k) q.1 := hz.eventually.mono fun q hq =>
    ((connectionDeriv_system hdir hn hb hv hq).2 k).trans (zero_add _).symm
  have h2 (k : Fin 3) : deriv (fun s => U s y k) t - frameCurl he (fun i y => U t y i) k y =
      2 * r * deriv (fun s => p (some k) s y) t := by
    have h3 : frameCurl he (fun _ _ => (0 : ℝ)) k y = 0 := by simp [frameCurl, frameDeriv_fun_const]
    have h4 := frameCurl_add_mul (he := he) (c := fun _ _ => 0) contMDiff_const
      (contMDiff_pi_space.2 fun i => (hs i).deriv.contMDiff t) r k y
    have h6 := ((hs k).deriv.differentiableAt y t).hasDerivAt
    have h7 := ((hp (some k)).differentiableAt y t).hasDerivAt
    have h8 : deriv (fun s' => frameCurl he (fun i y => s s' y i) k y) t = _ :=
      (pathDeriv_congr (e := e) (f := fun t y => frameCurl he (fun i y => s t y i) k y)
        (g := fun t y => deriv (fun s' => s s' y k) t - 2 * p (some k) t y)
        (hz.eventually.mono fun q hq => (spinorVector_system hdir hn hq).2 k) none).trans
        (h6.sub (h7.const_mul 2)).deriv
    have h9 : deriv (fun s => U s y k) t = _ :=
      (pathDeriv_congr (e := e) (f := fun t y => U t y k)
        (g := fun t y => 0 + r * deriv (fun s' => s s' y k) t) (hUs k) none).trans
        ((h6.const_mul r).const_add 0).deriv
    rw [← deriv_frameCurl hs', h8, h3, zero_add] at h4
    rw [h9, frameCurl_congr he (fun i => (hUs i).curry_nhds.self_of_nhds), h4]
    ring
  have h3 (k : Fin 3) : frameDeriv e k (FrameHodge.codifferential he fun i y => A t y i) y =
      2 * r * frameDeriv e k (p none t) y := by
    refine (pathDeriv_congr (e := e) (f := fun t => FrameHodge.codifferential he fun i y => A t y i)
      (g := fun t y => 2 * r * p none t y) ((hz.eventually.and
        ((hv0.and hb0).prod_inr_nhds t)).mono fun q hq => ?_) (some k)).trans
      (frameDeriv_clm_apply e k ((2 * r) • ContinuousLinearMap.id ℝ ℝ)
        (((hp none).contMDiff t).mdifferentiableAt (x := y) (by simp)))
    rw [(connectionDeriv_system hdir hn hb hv hq.1).1, hq.2.1, hq.2.2]
    ring
  have h4 (k : Fin 3) : 2 * (deriv (fun s => p (some k) s y) t - frameDeriv e k (p none t) y) =
      A t y k * ‖(z t).2 y‖ ^ 2 +
        4 * ⟪covariantPath he u (fun t => (z t).1) (some k) (fun t => (z t).2) t y *
          imQ (direction he u y), deriv (fun s => (z s).2 y) t⟫ := by
    have h5 : deriv (fun s => p (some k) s y) t = _ :=
      pathDeriv_phaseDeriv hdir hn ha hφ none (some k) t y
    have h6 : frameDeriv e k (p none t) y = _ :=
      pathDeriv_phaseDeriv hdir hn ha hφ (some k) none t y
    have h7 (X Z : ℍ[ℝ]) : ⟪X * imQ (direction he u y), Z⟫ = -⟪Z * imQ (direction he u y), X⟫ := by
      rw [inner_mul_imQ, real_inner_comm]
    have h8 : imQ (direction he u y) * imQ (direction he u y) = -1 :=
      imQ_mul_self_of_dotProduct_self (hn y)
    rw [h5, h6, covariantPath_sub_comm_time (he := he) (u := u) ha k hφ t y]
    simp only [sub_mul, inner_sub_left, smul_mul_assoc, real_inner_smul_left, mul_assoc _ _ (imQ _),
      h8, mul_neg_one, inner_neg_left, real_inner_self_eq_norm_sq]
    rw [h7 (covariantPath he u (fun t => (z t).1) none (fun t => (z t).2) t y), covariantPath_none]
    simp only [A, connectionDeriv]
    ring
  refine Eq.trans_le ?_ h1
  have h5 := inner_imQ (A t y) (A t y)
  rw [real_inner_self_eq_norm_sq] at h5
  rw [h5, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h2, h3]
  linear_combination -r * A t y k * h4 k

include hdir hn hv hb in
/-- **The derivative of the connection** in the time and the Laplacian of its length. -/
theorem exists_mul_norm_sub_one_le : ∃ C, 0 ≤ C ∧ ∀ r, 0 ≤ r → ∀ z t y,
    IsPathAt he u v b r z t y →
    (∀ᶠ x in 𝓝 y, FrameHodge.codifferential he (fun k x => v x k) x = 0) →
    (∀ᶠ x in 𝓝 y, FrameHodge.codifferential he (fun k x => b x k) x = 0) →
      r * ‖(z t).2 y‖ ^ 2 * (‖imQ (connectionDeriv z t y)‖ - 1) ≤
        metricLaplacian he (smoothNorm fun t y => imQ (connectionDeriv z t y)) t y +
          12 * r * gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y *
            ‖deriv (fun s => (z s).2 y) t‖ + C * ‖imQ (connectionDeriv z t y)‖ := by
  obtain ⟨C, hC, h⟩ := exists_mul_norm_sq_le_smoothNorm_mul (he := he) hdir hn hb hv
  refine ⟨C, hC, fun r hr z t y hz hv0 hb0 => ?_⟩
  have h1 := h r z t y hz hv0 hb0
  set A := connectionDeriv z t y
  set G := gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y
  set N := smoothNorm (fun t y => imQ (connectionDeriv z t y)) t y
  set ψ := deriv (fun s => (z s).2 y) t
  have hN : 0 < N := smoothNorm_pos _ t y
  have hN2 : N ^ 2 = 1 + ‖imQ A‖ ^ 2 := smoothNorm_sq _ t y
  have hx := norm_nonneg (imQ A)
  have hG : 0 ≤ G := gradientNorm_nonneg t y
  have hN3 : ‖imQ A‖ ≤ N := abs_le_of_sq_le_sq' (by linarith) hN.le |>.2
  have hN4 : N * (‖imQ A‖ - 1) ≤ ‖imQ A‖ ^ 2 := by
    have h2 : N ≤ 1 + ‖imQ A‖ := abs_le_of_sq_le_sq' (by nlinarith) (by positivity) |>.2
    nlinarith
  have h2 (k : Fin 3) : -(‖imQ A‖ * (G * ‖ψ‖)) ≤ A k *
      ⟪covariantPath he u (fun t => (z t).1) (some k) (fun t => (z t).2) t y *
        imQ (direction he u y), ψ⟫ := by
    have h4 := abs_real_inner_le_norm (covariantPath he u (fun t => (z t).1) (some k)
      (fun t => (z t).2) t y * imQ (direction he u y)) ψ
    rw [norm_mul, norm_imQ (hn y), mul_one] at h4
    have h5 := mul_le_mul_of_nonneg_right (norm_covariantPath_le (he := he) (u := u)
      (a := fun t => (z t).1) (f := fun t => (z t).2) (some k) t y) (norm_nonneg ψ)
    refine (abs_le.1 ?_).1
    rw [abs_mul]
    exact mul_le_mul (abs_apply_le_norm_imQ A k) (h4.trans h5) (abs_nonneg _) hx
  have h3 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h2 k
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 4 * r)
  have h5 := mul_le_mul_of_nonneg_right hN3 (by positivity : 0 ≤ 12 * r * (G * ‖ψ‖))
  have h6 := mul_le_mul_of_nonneg_right hN3 (by positivity : 0 ≤ C * ‖imQ A‖)
  have h7 := mul_le_mul_of_nonneg_left hN4 (by positivity : 0 ≤ r * ‖(z t).2 y‖ ^ 2)
  push_cast at h4
  refine le_of_mul_le_mul_left ?_ hN
  linarith

end SeibergWitten.LargeField
