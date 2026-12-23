/-
The operators that orient reducible critical points have no imaginary eigenvalues.
-/
import Canon.Lemmas.MonopoleFloer.Tower.CurlFlow
import Canon.Lemmas.MonopoleFloer.Tower.ExtendedHessian
import Canon.Lemmas.SeibergWitten.Generic.UniqueContinuation

/-!
# No imaginary eigenvalues

The extended Hessian at a critical point over a flat connection is not symmetric.  But on the line
between it and the operator without the terms that mix forms and spinors, no operator has an
imaginary eigenvalue.

The form of an eigenvector is the differential of a function.  An infinitesimal gauge transformation
with this function takes the terms that mix forms and spinors away from the equation of the spinor,
which then is a multiple of the spinor at the critical point.  There remains an equation between
functions and numbers.

## Main result

* `MonopoleFloer.HasOneZero.eq_zero_of_eigenvector`: the eigenvectors are zero.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory
open SeibergWitten (direction spinorSMul contMDiff_direction)
open Manifold.FrameHodge (codifferential)
open FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed (FrameFields)

noncomputable section

namespace MonopoleFloer

/-- Two vectors that a symmetric operator turns into each other, up to multiples of orthogonal
eigenvectors, lie in the eigenspace of these. -/
private theorem apply_eq_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : Module.End ℝ H} (hT : T.IsSymmetric) {p j x x' : H} {μ κ σ σ' τ : ℝ} (hκ : κ ≠ 0)
    (hp : T p = μ • p) (hj : T j = μ • j) (hp1 : ⟪p, p⟫ = 1) (hj1 : ⟪j, j⟫ = 1) (hpj : ⟪p, j⟫ = 0)
    (hx : T x - μ • x + (κ * ⟪p, x⟫) • p + σ • j = -τ • x')
    (hx' : T x' - μ • x' + (κ * ⟪p, x'⟫) • p + σ' • j = τ • x) :
    ⟪p, x⟫ = 0 ∧ ⟪p, x'⟫ = 0 ∧ σ = -τ * ⟪j, x'⟫ ∧ σ' = τ * ⟪j, x⟫ ∧
      T x = μ • x ∧ T x' = μ • x' := by
  have hpT (z : H) : ⟪p, T z⟫ = μ * ⟪p, z⟫ := by rw [← hT, hp, real_inner_smul_left]
  have hjT (z : H) : ⟪j, T z⟫ = μ * ⟪j, z⟫ := by rw [← hT, hj, real_inner_smul_left]
  have hjp : ⟪j, p⟫ = 0 := by rw [real_inner_comm, hpj]
  have e1 := congrArg (⟪p, ·⟫) hx
  have e2 := congrArg (⟪p, ·⟫) hx'
  have e3 := congrArg (⟪j, ·⟫) hx
  have e4 := congrArg (⟪j, ·⟫) hx'
  simp only [inner_add_right, inner_sub_right, real_inner_smul_right, hpT, hjT, hp1, hj1, hpj, hjp,
    mul_one, mul_zero, add_zero, sub_self, zero_add] at e1 e2 e3 e4
  have h1 : ⟪p, x⟫ = 0 ∧ ⟪p, x'⟫ = 0 := by
    have h2 : κ * (⟪p, x⟫ ^ 2 + ⟪p, x'⟫ ^ 2) = 0 := by linear_combination ⟪p, x⟫ * e1 + ⟪p, x'⟫ * e2
    have h3 := (mul_eq_zero.1 h2).resolve_left hκ
    constructor <;> nlinarith [sq_nonneg ⟪p, x⟫, sq_nonneg ⟪p, x'⟫]
  rw [h1.1, mul_zero, zero_smul, add_zero] at hx
  rw [h1.2, mul_zero, zero_smul, add_zero] at hx'
  have f1 : T x - μ • x = -τ • (x' - ⟪j, x'⟫ • j) := by
    rw [smul_sub, ← hx, e3]
    module
  have f2 : T x' - μ • x' = τ • (x - ⟪j, x⟫ • j) := by
    rw [smul_sub, ← hx', e4]
    module
  have f3 : ⟪T x - μ • x, x' - ⟪j, x'⟫ • j⟫ = ⟪x - ⟪j, x⟫ • j, T x' - μ • x'⟫ := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hT x,
      map_smul, hj, hjT]
    rw [real_inner_comm j x]
    ring
  rw [f1, f2, real_inner_smul_left, real_inner_smul_right] at f3
  have f4 : τ = 0 ∨ (x - ⟪j, x⟫ • j = 0 ∧ x' - ⟪j, x'⟫ • j = 0) := by
    refine or_iff_not_imp_left.2 fun h0 => ?_
    have f5 := mul_left_cancel₀ h0 ((neg_mul_comm _ _).symm.trans f3)
    have f6 := real_inner_self_nonneg (x := x - ⟪j, x⟫ • j)
    have f7 := real_inner_self_nonneg (x := x' - ⟪j, x'⟫ • j)
    exact ⟨(inner_self_eq_zero (𝕜 := ℝ)).1 (by linarith),
      (inner_self_eq_zero (𝕜 := ℝ)).1 (by linarith)⟩
  refine ⟨h1.1, h1.2, e3, e4, sub_eq_zero.1 (f1.trans ?_), sub_eq_zero.1 (f2.trans ?_)⟩
  · rcases f4 with h0 | h0 <;> simp [h0]
  · rcases f4 with h0 | h0 <;> simp [h0]

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

/-- The divergence is adjoint to the differential. -/
private theorem integral_mul_codifferential {b : Y → Fin 3 → ℝ}
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) {g : Y → ℝ} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) :
    ∫ y, g y * codifferential he (fun i z => b z i) y ∂frameVolume e =
      ∫ y, ∑ k, frameDeriv e k g y * b y k ∂frameVolume e := by
  rw [(integral_sum_frameDeriv_mul_eq_neg he (c := b) (fun k => (contMDiff_pi_space.1 hb k).of_le
    (by simp)) hg (.of_compactSpace g)).2, ← integral_neg]
  simp only [codifferential, mul_neg]

/-- The norm of the curl of a form in terms of another form that is equal to it up to a
differential. -/
private theorem integral_frameCurl_sq {ξ : Y → ℝ} {b c : Y → Fin 3 → ℝ}
    (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ξ) (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
    (hc : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ c) {τ : ℝ}
    (h : ∀ y k, frameCurl he (fun i z => b z i) k y - 2 * frameDeriv e k ξ y = τ * c y k) :
    ∫ y, ∑ k, frameCurl he (fun i z => b z i) k y ^ 2 ∂frameVolume e =
      τ * ∫ y, ∑ k, c y k * frameCurl he (fun i z => b z i) k y ∂frameVolume e := by
  have hC := FrameHodge.contMDiff_frameCurl_pi he hb
  have hd := FrameHodge.contMDiff_frameDeriv_pi he hξ
  have hi {x z : Y → Fin 3 → ℝ} (hx : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ x)
      (hz : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ z) :
      Integrable (fun y => ∑ k, x y k * z y k) (frameVolume e) :=
    integrable_frameVolume he (continuous_finsetSum _ fun k _ =>
      (contMDiff_pi_space.1 hx k).continuous.mul (contMDiff_pi_space.1 hz k).continuous)
  have h1 := FrameHodge.integral_sum_frameCurl_mul_eq_zero he hb hd
    fun k y => frameCurl_frameDeriv he hξ k y
  have h2 (y : Y) : ∑ k, frameCurl he (fun i z => b z i) k y ^ 2 =
      2 * (∑ k, frameCurl he (fun i z => b z i) k y * frameDeriv e k ξ y) +
        τ * ∑ k, c y k * frameCurl he (fun i z => b z i) k y := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by
      linear_combination frameCurl he (fun i z => b z i) k y * h y k
  simp only [h2]
  rw [integral_add ((hi hC hd).const_mul 2) ((hi hc hC).const_mul τ), integral_const_mul,
    integral_const_mul, h1, mul_zero, zero_add]

/-- The forms of an eigenvector are closed. -/
private theorem frameCurl_eq_zero {ξ ξ' : Y → ℝ} {b b' : Y → Fin 3 → ℝ}
    (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ξ) (hξ' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ξ')
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) (hb' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b') {τ : ℝ}
    (h : ∀ y k, frameCurl he (fun i z => b z i) k y - 2 * frameDeriv e k ξ y = -τ * b' y k)
    (h' : ∀ y k, frameCurl he (fun i z => b' z i) k y - 2 * frameDeriv e k ξ' y = τ * b y k) :
    (∀ y k, frameCurl he (fun i z => b z i) k y = 0) ∧
      ∀ y k, frameCurl he (fun i z => b' z i) k y = 0 := by
  have h1 := integral_frameCurl_sq he hξ hb hb' h
  have h2 := integral_frameCurl_sq he hξ' hb' hb h'
  rw [FrameHodge.integral_sum_mul_frameCurl_comm he hb hb'] at h2
  have h0 (c : Y → Fin 3 → ℝ) (y : Y) : 0 ≤ ∑ k, frameCurl he (fun i z => c z i) k y ^ 2 :=
    Finset.sum_nonneg fun k _ => sq_nonneg _
  have h3 (c : Y → Fin 3 → ℝ) : 0 ≤ ∫ y, ∑ k, frameCurl he (fun i z => c z i) k y ^ 2
      ∂frameVolume e := integral_nonneg (h0 c)
  have key {c : Y → Fin 3 → ℝ} (hc : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ c)
      (hc0 : ∫ y, ∑ k, frameCurl he (fun i z => c z i) k y ^ 2 ∂frameVolume e ≤ 0) (y : Y)
      (k : Fin 3) : frameCurl he (fun i z => c z i) k y = 0 := by
    have h4 := eq_zero_of_integral_le_zero he (continuous_finsetSum _ fun k _ =>
      (contMDiff_pi_space.1 (FrameHodge.contMDiff_frameCurl_pi he hc) k).continuous.pow 2) (h0 c)
        hc0 y
    exact pow_eq_zero_iff two_ne_zero |>.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).1 h4 k (Finset.mem_univ k))
  exact ⟨key hb (by linarith [h3 b']), key hb' (by linarith [h3 b])⟩

variable {he} {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {a : Y → Fin 3 → ℝ}

/-- The forms of an eigenvector are exact.  Their potentials are multiples of the functions of the
other part, up to constants. -/
private theorem HasOneZero.exists_potential [ConnectedSpace Y] (h : HasOneZero he u q a)
    {ξ ξ' : Y → ℝ} {b b' : Y → Fin 3 → ℝ} (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ξ)
    (hξ' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ξ') (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
    (hb' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b') {τ : ℝ}
    (h1 : ∀ y k, frameCurl he (fun i z => b z i) k y - 2 * frameDeriv e k ξ y = -τ * b' y k)
    (h2 : ∀ y k, frameCurl he (fun i z => b' z i) k y - 2 * frameDeriv e k ξ' y = τ * b y k) :
    ∃ (f f' : Y → ℝ) (c c' : ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f' ∧
      (b = fun y k => -2 * frameDeriv e k f y) ∧ (b' = fun y k => -2 * frameDeriv e k f' y) ∧
        (∀ y, ξ y = c - τ * f' y) ∧ (∀ y, ξ' y = c' + τ * f y) ∧ τ * c = 0 ∧ τ * c' = 0 := by
  obtain ⟨hc, hc'⟩ := frameCurl_eq_zero he hξ hξ' hb hb' h1 h2
  simp only [hc, zero_sub] at h1
  simp only [hc', zero_sub] at h2
  rcases eq_or_ne τ 0 with rfl | hτ
  · obtain ⟨f, hf, rfl⟩ := h.exists_eq_frameDeriv hb hc
    obtain ⟨f', hf', rfl⟩ := h.exists_eq_frameDeriv hb' hc'
    obtain ⟨y₀⟩ := (inferInstance : Nonempty Y)
    refine ⟨f, f', ξ y₀, ξ' y₀, hf, hf', rfl, rfl, fun y => ?_, fun y => ?_, zero_mul _,
      zero_mul _⟩
    · rw [zero_mul, sub_zero]
      exact eq_of_frameDeriv_eq_zero he (hξ.mdifferentiable (by simp))
        (fun k y => by linarith [h1 y k]) y y₀
    · rw [zero_mul, add_zero]
      exact eq_of_frameDeriv_eq_zero he (hξ'.mdifferentiable (by simp))
        (fun k y => by linarith [h2 y k]) y y₀
  · have hs (r : ℝ) {g : Y → ℝ} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) :
        ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (r • g) := (r • ContinuousLinearMap.id ℝ ℝ).contMDiff.comp hg
    have hd (r : ℝ) {g : Y → ℝ} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (y : Y) (k : Fin 3) :
        frameDeriv e k (r • g) y = r * frameDeriv e k g y :=
      frameDeriv_const_smul k r (hg.mdifferentiableAt (by simp))
    refine ⟨τ⁻¹ • ξ', -τ⁻¹ • ξ, 0, 0, hs _ hξ', hs _ hξ, funext fun y => funext fun k => ?_,
      funext fun y => funext fun k => ?_, fun y => ?_, fun y => ?_, mul_zero _, mul_zero _⟩
    · rw [hd _ hξ']
      field_simp
      linarith [h2 y k]
    · rw [hd _ hξ]
      field_simp
      linarith [h1 y k]
    · simp [hτ]
    · simp [hτ]

/-- The equation of the functions of an eigenvector, multiplied by a function and integrated. -/
private theorem integral_potential {f g : Y → ℝ} {ψ : Y → ℍ[ℝ]}
    (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) {r s t : ℝ}
    (h : ∀ y, -(1 / 2) * codifferential he (fun i z => -2 * frameDeriv e i f z) y - r +
      s * ‖ψ y‖ ^ 2 = -t * f y) :
    ∫ y, ∑ k, frameDeriv e k g y * frameDeriv e k f y ∂frameVolume e =
      r * ∫ y, g y ∂frameVolume e - s * ∫ y, g y * ‖ψ y‖ ^ 2 ∂frameVolume e -
        t * ∫ y, g y * f y ∂frameVolume e := by
  have hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y k => -2 * frameDeriv e k f y :=
    ((-2 : ℝ) • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp
      (FrameHodge.contMDiff_frameDeriv_pi he hf)
  have h1 := integral_mul_codifferential he hb hg
  have h2 (y : Y) : g y * codifferential he (fun i z => -2 * frameDeriv e i f z) y =
      -2 * (r * g y - s * (g y * ‖ψ y‖ ^ 2) - t * (g y * f y)) := by
    linear_combination -2 * g y * h y
  have h3 (y : Y) : ∑ k, frameDeriv e k g y * (-2 * frameDeriv e k f y) =
      -2 * ∑ k, frameDeriv e k g y * frameDeriv e k f y := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have i1 : Integrable (fun y => r * g y) (frameVolume e) :=
    integrable_frameVolume he (continuous_const.mul hg.continuous)
  have i2 : Integrable (fun y => s * (g y * ‖ψ y‖ ^ 2)) (frameVolume e) :=
    integrable_frameVolume he (continuous_const.mul (hg.continuous.mul (hψ.continuous.norm.pow 2)))
  have i3 : Integrable (fun y => t * (g y * f y)) (frameVolume e) :=
    integrable_frameVolume he (continuous_const.mul (hg.continuous.mul hf.continuous))
  have i4 : ∫ y, (r * g y - s * (g y * ‖ψ y‖ ^ 2) - t * (g y * f y)) ∂frameVolume e = _ :=
    integral_sub (i1.sub i2) i3
  simp only [h2, h3, integral_const_mul, i4] at h1
  rw [integral_sub i1 i2] at h1
  simp only [integral_const_mul] at h1
  linarith

/-- The operators on the line between the model and the extended Hessian. -/
private theorem HasOneZero.line_eq (h : HasOneZero he u q a) {ψ : Y → ℍ[ℝ]}
    (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) (h1 : ∫ y, ‖ψ y‖ ^ 2 ∂frameVolume e = 1) {μ : ℝ}
    (hD : reducibleDirac he u q a ψ = μ • ψ) (ν l : ℝ) {v : Extended Y} (hv : IsSmoothExtended v) :
    (1 - l) • modelHessian he u q a ψ μ ν v + l • extendedHessian he u q ⟨a, 0, ψ⟩ v =
      (fun y => -(1 / 2) * codifferential he (fun i z => v.2.1 z i) y -
          (1 - l) * ∫ z, v.1 z ∂frameVolume e + l * (∫ z, ⟪spinorSMul (direction he u z) Complex.I
            (ψ z), v.2.2 z⟫ ∂frameVolume e) * ‖ψ y‖ ^ 2,
        (fun y k => frameCurl he (fun i z => v.2.1 z i) k y - 2 * frameDeriv e k v.1 y,
          fun y => reducibleDirac he u q a v.2.2 y - μ • v.2.2 y +
            l • diracVariation he u q a v.2.1 ψ y +
            (((1 - l) * ν + l * μ) * (∫ z, ⟪ψ z, v.2.2 z⟫ ∂frameVolume e) -
              l * ∫ z, ⟪ψ z, diracVariation he u q a v.2.1 ψ z⟫ ∂frameVolume e) • ψ y +
            ((1 - l) * ν * (∫ z, ⟪spinorSMul (direction he u z) Complex.I (ψ z), v.2.2 z⟫
              ∂frameVolume e) + l * v.1 y) • spinorSMul (direction he u y) Complex.I (ψ y))) := by
  have h2 : rate he u q ⟨a, 0, ψ⟩ = μ := by
    simp [rate, spinorGradient_reducible, hD, real_inner_smul_right, integral_const_mul, h1]
  have h3 : ∫ z, ⟪reducibleDirac he u q a ψ z, v.2.2 z⟫ ∂frameVolume e =
      μ * ∫ z, ⟪ψ z, v.2.2 z⟫ ∂frameVolume e := by
    simp [hD, real_inner_smul_left, integral_const_mul]
  rw [h.extendedHessian_eq hψ hv, h2, h3]
  refine Prod.ext (funext fun y => ?_) (Prod.ext (funext fun y => funext fun k => ?_)
    (funext fun y => ?_))
  · simp [modelHessian]
    ring
  · simp [modelHessian]
    ring
  · simp only [modelHessian, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply]
    module

/-- The spinors of an eigenvector. -/
private theorem HasOneZero.exists_spinor_eq (h : HasOneZero he u q a) {ψ Φ Φ' : Y → ℍ[ℝ]}
    (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) (h1 : ∫ y, ‖ψ y‖ ^ 2 ∂frameVolume e = 1) {μ : ℝ}
    (hD : reducibleDirac he u q a ψ = μ • ψ) (hΦ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ Φ)
    (hΦ' : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ Φ') {f f' : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hf' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f') {κ l τ r r' c c' : ℝ} (hκ : κ ≠ 0)
    (e1 : ∀ y, reducibleDirac he u q a Φ y - μ • Φ y +
      l • diracVariation he u q a (fun y k => -2 * frameDeriv e k f y) ψ y +
      (κ * (∫ z, ⟪ψ z, Φ z⟫ ∂frameVolume e) - l * ∫ z, ⟪ψ z, diracVariation he u q a
        (fun y k => -2 * frameDeriv e k f y) ψ z⟫ ∂frameVolume e) • ψ y +
      (r + l * (c - τ * f' y)) • spinorSMul (direction he u y) Complex.I (ψ y) = -τ • Φ' y)
    (e2 : ∀ y, reducibleDirac he u q a Φ' y - μ • Φ' y +
      l • diracVariation he u q a (fun y k => -2 * frameDeriv e k f' y) ψ y +
      (κ * (∫ z, ⟪ψ z, Φ' z⟫ ∂frameVolume e) - l * ∫ z, ⟪ψ z, diracVariation he u q a
        (fun y k => -2 * frameDeriv e k f' y) ψ z⟫ ∂frameVolume e) • ψ y +
      (r' + l * (c' + τ * f y)) • spinorSMul (direction he u y) Complex.I (ψ y) = τ • Φ y) :
    ∃ s s' : ℝ, (∀ y, Φ y = (s + l * f y) • spinorSMul (direction he u y) Complex.I (ψ y)) ∧
      (∀ y, Φ' y = (s' + l * f' y) • spinorSMul (direction he u y) Complex.I (ψ y)) ∧
        r + l * c = -τ * s' ∧ r' + l * c' = τ * s := by
  have hu := h.contMDiff_field
  have hu0 := h.field_ne_zero
  have hn := contMDiff_direction he u hu hu0
  set I : Y → ℍ[ℝ] := fun y => spinorSMul (direction he u y) Complex.I (ψ y) with hI
  have hIs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ I := contMDiff_spinorSMul hn contMDiff_const hψ
  have hsD {φ : Y → ℍ[ℝ]} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) :=
    contMDiff_reducibleDirac hu hu0 h.isTame h.contMDiff hφ
  let T : Module.End ℝ (FrameFields he ℍ[ℝ]) :=
    { toFun φ := .mk he _ (hsD φ.contMDiff)
      map_add' φ φ' := FrameFields.ext' (reducibleDirac_add hu hu0 h.isTame h.contMDiff
        φ.contMDiff φ'.contMDiff)
      map_smul' r φ := FrameFields.ext' (reducibleDirac_smul hu hu0 h.isTame h.contMDiff
        φ.contMDiff r) }
  have hT : T.IsSymmetric := fun φ φ' =>
    integral_inner_reducibleDirac hu hu0 h.isTame h.contMDiff φ.contMDiff φ'.contMDiff
  let p : FrameFields he ℍ[ℝ] := .mk he ψ hψ
  let j : FrameFields he ℍ[ℝ] := .mk he I hIs
  have hp : T p = μ • p := FrameFields.ext' hD
  have hj : T j = μ • j := FrameFields.ext' (by
    refine (reducibleDirac_spinorSMul hu hu0 h.isTame h.contMDiff hψ Complex.I).trans ?_
    rw [hD]
    exact funext fun y => SeibergWitten.spinorSMul_smul _ _ _ _)
  have hp1 : ⟪p, p⟫ = 1 := (FrameFields.inner_def p p).trans (by
    simpa only [p, FrameFields.coe_mk, real_inner_self_eq_norm_sq] using h1)
  have hI1 (y : Y) : ‖I y‖ = ‖ψ y‖ := SeibergWitten.norm_spinorSMul
    (SeibergWitten.direction_sq_add_sq_add_sq he u (hu0 y)) Complex.norm_I _
  have hj1 : ⟪j, j⟫ = 1 := (FrameFields.inner_def j j).trans (by
    simpa only [j, FrameFields.coe_mk, real_inner_self_eq_norm_sq, hI1] using h1)
  have hpI (g : Y → ℝ) : ∫ y, ⟪ψ y, g y • I y⟫ ∂frameVolume e = 0 := by
    simp only [real_inner_smul_right, hI, inner_spinorSMul_I, mul_zero, integral_zero]
  have hpj : ⟪p, j⟫ = 0 := (FrameFields.inner_def p j).trans (by simpa [p, j] using hpI 1)
  have hF {g : Y → ℝ} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => g y • I y := hg.smul hIs
  have hW {g : Y → ℝ} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (y : Y) :
      diracVariation he u q a (fun y k => -2 * frameDeriv e k g y) ψ y =
        μ • g y • I y - reducibleDirac he u q a (fun y => g y • I y) y := by
    rw [eq_sub_iff_add_eq, diracVariation_add_reducibleDirac hu hu0 h.isTame h.contMDiff hψ hg, hD,
      Pi.smul_apply, SeibergWitten.spinorSMul_smul, smul_comm]
  have hpW {g : Y → ℝ} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) : ∫ y, ⟪ψ y, diracVariation he u q a
      (fun y k => -2 * frameDeriv e k g y) ψ y⟫ ∂frameVolume e = 0 := by
    have h2 : ⟪p, FrameFields.mk he _ (hF hg)⟫ = 0 := hpI g
    simp only [hW hg]
    change ⟪p, μ • FrameFields.mk he _ (hF hg) - T (.mk he _ (hF hg))⟫ = 0
    rw [inner_sub_right, ← hT, hp, real_inner_smul_left, real_inner_smul_right, h2, sub_self]
  rw [hpW hf] at e1
  rw [hpW hf'] at e2
  have hpx (φ : FrameFields he ℍ[ℝ]) {g : Y → ℝ} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) :
      ⟪p, φ - l • FrameFields.mk he _ (hF hg)⟫ = ∫ z, ⟪ψ z, φ z⟫ ∂frameVolume e := by
    have h2 : ⟪p, FrameFields.mk he _ (hF hg)⟫ = 0 := hpI g
    rw [inner_sub_right, real_inner_smul_right, h2, mul_zero, sub_zero]
    rfl
  let x : FrameFields he ℍ[ℝ] := .mk he Φ hΦ - l • .mk he _ (hF hf)
  let x' : FrameFields he ℍ[ℝ] := .mk he Φ' hΦ' - l • .mk he _ (hF hf')
  have hx : T x - μ • x + (κ * ⟪p, x⟫) • p + (r + l * c) • j = -τ • x' := by
    rw [hpx _ hf, map_sub, map_smul]
    refine FrameFields.ext' (funext fun y => ?_)
    have e3 := e1 y
    rw [hW hf] at e3
    change reducibleDirac he u q a Φ y - l • reducibleDirac he u q a (fun y => f y • I y) y -
      μ • (Φ y - l • f y • I y) + (κ * ∫ z, ⟪ψ z, Φ z⟫ ∂frameVolume e) • ψ y + (r + l * c) • I y =
        -τ • (Φ' y - l • f' y • I y)
    linear_combination (norm := module) e3
  have hx' : T x' - μ • x' + (κ * ⟪p, x'⟫) • p + (r' + l * c') • j = τ • x := by
    rw [hpx _ hf', map_sub, map_smul]
    refine FrameFields.ext' (funext fun y => ?_)
    have e3 := e2 y
    rw [hW hf'] at e3
    change reducibleDirac he u q a Φ' y - l • reducibleDirac he u q a (fun y => f' y • I y) y -
      μ • (Φ' y - l • f' y • I y) + (κ * ∫ z, ⟪ψ z, Φ' z⟫ ∂frameVolume e) • ψ y +
        (r' + l * c') • I y = τ • (Φ y - l • f y • I y)
    linear_combination (norm := module) e3
  obtain ⟨h2, h2', h3, h3', h4, h4'⟩ := apply_eq_smul hT hκ hp hj hp1 hj1 hpj hx hx'
  have hψ0 : ψ ≠ 0 := fun h0 => by simp [h0] at h1
  have key (φ : FrameFields he ℍ[ℝ]) (hφ : T φ = μ • φ) (hφ0 : ⟪p, φ⟫ = 0) :
      φ = ⟪j, φ⟫ • j := by
    obtain ⟨-, z, hz⟩ := h.hasSimpleSpectrum μ ψ φ hψ φ.contMDiff hψ0 hD (congrArg DFunLike.coe hφ)
    have h5 : φ = z.re • p + z.im • j := FrameFields.ext' (hz.trans (funext fun y =>
      spinorSMul_re_add_im _ _ _))
    have h6 : z.re = 0 := by
      rwa [h5, inner_add_right, real_inner_smul_right, real_inner_smul_right, hp1, hpj, mul_one,
        mul_zero, add_zero] at hφ0
    rw [h6, zero_smul, zero_add] at h5
    rw [h5, real_inner_smul_right, hj1, mul_one]
  refine ⟨⟪j, x⟫, ⟪j, x'⟫, fun y => ?_, fun y => ?_, h3, h3'⟩
  · have h5 : Φ y - l • f y • I y = ⟪j, x⟫ • I y := congrArg (fun φ : FrameFields he ℍ[ℝ] => φ y)
      (key x h4 h2)
    linear_combination (norm := module) h5
  · have h5 : Φ' y - l • f' y • I y = ⟪j, x'⟫ • I y :=
      congrArg (fun φ : FrameFields he ℍ[ℝ] => φ y) (key x' h4' h2')
    linear_combination (norm := module) h5

/-- The kernels of the operators on the line. -/
private theorem eq_zero_of_kernel [ConnectedSpace Y] {ψ : Y → ℍ[ℝ]}
    (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) (h1 : ∫ y, ‖ψ y‖ ^ 2 ∂frameVolume e = 1) {f : Y → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {ν l c r s : ℝ} (hν : 0 < ν) (hl : l ∈ Icc (0 : ℝ) 1)
    (h2 : ∀ y, -(1 / 2) * codifferential he (fun i z => -2 * frameDeriv e i f z) y -
      (1 - l) * ∫ _ : Y, c ∂frameVolume e + l * r * ‖ψ y‖ ^ 2 = 0)
    (h3 : (1 - l) * ν * r + l * c = 0) (h4 : r = s + l * ∫ y, f y * ‖ψ y‖ ^ 2 ∂frameVolume e) :
    c = 0 ∧ (∀ k y, frameDeriv e k f y = 0) ∧ ∀ y, s + l * f y = 0 := by
  have := SeibergWitten.isFiniteMeasure_frameVolume he
  have := isOpenPosMeasure_frameVolume he
  have hV : 0 < (frameVolume e).real univ :=
    ENNReal.toReal_pos (isOpen_univ.measure_pos _ univ_nonempty).ne' (measure_ne_top _ _)
  have h5 {g : Y → ℝ} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) := integral_potential (he := he) hψ hf hg
    (r := (1 - l) * ∫ _ : Y, c ∂frameVolume e) (s := l * r) (t := 0) (by simpa using h2)
  have h6 := h5 (g := fun _ => 1) contMDiff_const
  simp only [FrameHodge.frameDeriv_constant, zero_mul, Finset.sum_const_zero, integral_zero,
    integral_const, smul_eq_mul, one_mul, mul_one, h1, sub_zero] at h6
  set V := (frameVolume e).real univ
  have h7 : 0 < (1 - l) ^ 2 * ν * V ^ 2 + l ^ 2 := by
    rcases hl.1.eq_or_lt with rfl | h8
    · simpa using by positivity
    · have := hl.2
      positivity
  have hc : c = 0 := (mul_eq_zero.1 (by linear_combination l * h3 - (1 - l) * ν * h6 :
    ((1 - l) ^ 2 * ν * V ^ 2 + l ^ 2) * c = 0)).resolve_left h7.ne'
  have hr : r = 0 := (mul_eq_zero.1 (by linear_combination (1 - l) * V ^ 2 * h3 + l * h6 :
    ((1 - l) ^ 2 * ν * V ^ 2 + l ^ 2) * r = 0)).resolve_left h7.ne'
  have h8 := h5 hf
  simp only [hc, hr, integral_zero, mul_zero, zero_mul, sub_zero] at h8
  have hd := fun k => (contMDiff_pi_space.1 (FrameHodge.contMDiff_frameDeriv_pi he hf) k).continuous
  have h9 (k : Fin 3) (y : Y) : frameDeriv e k f y = 0 := by
    have h10 := eq_zero_of_integral_le_zero he (continuous_finsetSum _ fun k _ => (hd k).mul (hd k))
      (fun y => Finset.sum_nonneg fun k _ => mul_self_nonneg _) h8.le y
    exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_self_nonneg _).1 h10
      k (Finset.mem_univ k))
  refine ⟨hc, h9, fun y => ?_⟩
  have h10 (z : Y) : f z = f y :=
    eq_of_frameDeriv_eq_zero he (hf.mdifferentiable (by simp)) h9 z y
  simp only [h10, integral_const_mul, h1, mul_one] at h4
  exact h4.symm.trans hr

/-- **No imaginary eigenvalues** on the line from the model to the extended Hessian. -/
theorem HasOneZero.eq_zero_of_eigenvector [ConnectedSpace Y] (h : HasOneZero he u q a)
    {ψ : Y → ℍ[ℝ]} (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) (h1 : ∫ y, ‖ψ y‖ ^ 2 ∂frameVolume e = 1)
    {μ ν l τ : ℝ} (hD : reducibleDirac he u q a ψ = μ • ψ) (hν : 0 < ν) (hl : l ∈ Icc (0 : ℝ) 1)
    (h0 : (1 - l) * ν + l * μ ≠ 0) {v w : Extended Y} (hv : IsSmoothExtended v)
    (hw : IsSmoothExtended w)
    (hvw : (1 - l) • modelHessian he u q a ψ μ ν v + l • extendedHessian he u q ⟨a, 0, ψ⟩ v =
      -τ • w)
    (hwv : (1 - l) • modelHessian he u q a ψ μ ν w + l • extendedHessian he u q ⟨a, 0, ψ⟩ w =
      τ • v) : v = 0 ∧ w = 0 := by
  obtain ⟨ξ, b, Φ⟩ := v
  obtain ⟨ξ', b', Φ'⟩ := w
  rw [h.line_eq hψ h1 hD _ _ hv] at hvw
  rw [h.line_eq hψ h1 hD _ _ hw] at hwv
  obtain ⟨f, f', c, c', hf, hf', rfl, rfl, hξ, hξ', hc, hc'⟩ := h.exists_potential hv.1 hw.1
    hv.2.1 hw.2.1 (τ := τ)
    (fun y k => congrFun (congrFun (congrArg (fun v : Extended Y => v.2.1) hvw) y) k)
    (fun y k => congrFun (congrFun (congrArg (fun v : Extended Y => v.2.1) hwv) y) k)
  obtain rfl : ξ = fun y => c - τ * f' y := funext hξ
  obtain rfl : ξ' = fun y => c' + τ * f y := funext hξ'
  obtain ⟨s, s', hΦ, hΦ', hs, hs'⟩ := h.exists_spinor_eq (Φ := Φ) (Φ' := Φ') hψ h1 hD
    hv.2.2 hw.2.2 hf hf' h0
    (fun y => congrFun (congrArg (fun v : Extended Y => v.2.2) hvw) y)
    (fun y => congrFun (congrArg (fun v : Extended Y => v.2.2) hwv) y)
  have e1 (y : Y) := congrFun (congrArg Prod.fst hvw) y
  have e2 (y : Y) := congrFun (congrArg Prod.fst hwv) y
  have hS {g : Y → ℝ} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) {φ : Y → ℍ[ℝ]} {r : ℝ}
      (hφ : ∀ y, φ y = (r + l * g y) • spinorSMul (direction he u y) Complex.I (ψ y)) :
      ∫ y, ⟪spinorSMul (direction he u y) Complex.I (ψ y), φ y⟫ ∂frameVolume e =
        r + l * ∫ y, g y * ‖ψ y‖ ^ 2 ∂frameVolume e := by
    have h2 (y : Y) : ⟪spinorSMul (direction he u y) Complex.I (ψ y), φ y⟫ =
        r * ‖ψ y‖ ^ 2 + l * (g y * ‖ψ y‖ ^ 2) := by
      rw [hφ, real_inner_smul_right, real_inner_self_eq_norm_sq, SeibergWitten.norm_spinorSMul
        (SeibergWitten.direction_sq_add_sq_add_sq he u (h.field_ne_zero y)) Complex.norm_I]
      ring
    have i1 : Integrable (fun y => ‖ψ y‖ ^ 2) (frameVolume e) :=
      integrable_frameVolume he (hψ.continuous.norm.pow 2)
    have i2 : Integrable (fun y => g y * ‖ψ y‖ ^ 2) (frameVolume e) :=
      integrable_frameVolume he (hg.continuous.mul (hψ.continuous.norm.pow 2))
    simp only [h2]
    rw [integral_add (i1.const_mul r) (i2.const_mul l), integral_const_mul, integral_const_mul, h1,
      mul_one]
  have hr := hS hf hΦ
  have hr' := hS hf' hΦ'
  simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul] at e1 e2
  set r := ∫ y, ⟪spinorSMul (direction he u y) Complex.I (ψ y), Φ y⟫ ∂frameVolume e
  set r' := ∫ y, ⟪spinorSMul (direction he u y) Complex.I (ψ y), Φ' y⟫ ∂frameVolume e
  have key : (∀ y, c - τ * f' y = 0) ∧ (∀ y, c' + τ * f y = 0) ∧ (∀ k y, frameDeriv e k f y = 0) ∧
      (∀ k y, frameDeriv e k f' y = 0) ∧ (∀ y, s + l * f y = 0) ∧ ∀ y, s' + l * f' y = 0 := by
    rcases eq_or_ne τ 0 with rfl | hτ
    · simp only [zero_mul, neg_zero, sub_zero, add_zero] at e1 e2 hs hs' ⊢
      obtain ⟨h2, h3, h4⟩ := eq_zero_of_kernel hψ h1 hf hν hl e1 hs hr
      obtain ⟨h2', h3', h4'⟩ := eq_zero_of_kernel hψ h1 hf' hν hl e2 hs' hr'
      exact ⟨fun _ => h2, fun _ => h2', h3, h3', h4, h4'⟩
    obtain rfl := (mul_eq_zero.1 hc).resolve_left hτ
    obtain rfl := (mul_eq_zero.1 hc').resolve_left hτ
    rw [mul_zero, add_zero] at hs hs'
    have h2 := integral_potential hψ hf hf (t := τ ^ 2) fun y => (e1 y).trans (by ring)
    have h3 := integral_potential hψ hf' hf' (t := τ ^ 2) fun y => (e2 y).trans (by ring)
    simp only [zero_sub, zero_add, integral_neg, integral_const_mul] at h2 h3
    have h4 (g : Y → ℝ) : 0 ≤ ∫ y, ∑ k, frameDeriv e k g y * frameDeriv e k g y ∂frameVolume e :=
      integral_nonneg fun y => Finset.sum_nonneg fun k _ => mul_self_nonneg _
    have h5 (g : Y → ℝ) : 0 ≤ τ ^ 2 * ∫ y, g y * g y ∂frameVolume e :=
      mul_nonneg (sq_nonneg τ) (integral_nonneg fun y => mul_self_nonneg _)
    have h6 : r * s + r' * s' = 0 := (mul_eq_zero.1 (by linear_combination r' * hs - r * hs' :
      τ * (r * s + r' * s') = 0)).resolve_left hτ
    have h7 : τ ^ 2 * ∫ y, f y * f y ∂frameVolume e + τ ^ 2 * ∫ y, f' y * f' y ∂frameVolume e +
        r ^ 2 + r' ^ 2 ≤ 0 := by
      linear_combination h4 f + h4 f' + h2 + h3 + h6 + r * hr + r' * hr'
    have h8 {g : Y → ℝ} (hg : Continuous g) (h : τ ^ 2 * ∫ y, g y * g y ∂frameVolume e ≤ 0)
        (y : Y) : g y = 0 := mul_self_eq_zero.1 (eq_zero_of_integral_le_zero he (hg.mul hg)
      (fun y => mul_self_nonneg _) (nonpos_of_mul_nonpos_right h (by positivity)) y)
    have hr0 : r = 0 := pow_eq_zero_iff two_ne_zero |>.1
      (by linarith [h5 f, h5 f', sq_nonneg r, sq_nonneg r'])
    have hr0' : r' = 0 := pow_eq_zero_iff two_ne_zero |>.1
      (by linarith [h5 f, h5 f', sq_nonneg r, sq_nonneg r'])
    obtain rfl : f = fun _ => 0 := funext (h8 hf.continuous
      (by linarith [h5 f', sq_nonneg r, sq_nonneg r']))
    obtain rfl : f' = fun _ => 0 := funext (h8 hf'.continuous
      (by linarith [h5 fun _ => 0, sq_nonneg r, sq_nonneg r']))
    obtain rfl : s = 0 := by simpa [hr0', hτ] using hs'
    obtain rfl : s' = 0 := by simpa [hr0, hτ] using hs
    simp [FrameHodge.frameDeriv_constant]
  obtain ⟨h2, h2', h3, h3', h4, h4'⟩ := key
  exact ⟨Prod.ext (funext h2) (Prod.ext (funext fun y => funext fun k => by simp [h3])
      (funext fun y => by simp [hΦ, h4])),
    Prod.ext (funext h2') (Prod.ext (funext fun y => funext fun k => by simp [h3'])
      (funext fun y => by simp [hΦ', h4']))⟩

end MonopoleFloer
