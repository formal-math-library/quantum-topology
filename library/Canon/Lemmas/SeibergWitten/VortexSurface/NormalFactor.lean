/-
Holomorphic functions in the flat plane as normal coordinates of their zeros.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ComplexQuotient
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Normal coordinates of complex curves in the plane

Let `G` be a holomorphic function on `ℂ × ℂ` with simple zeros. A complex function is a normal
coordinate of the zeros if its differential is an isometry on the orthogonal complement of its
kernel, up to terms of second order. Its derivatives of second order along two normal vectors
vanish, so two normal coordinates with the same first derivative agree up to terms of third order.
There is one that is a multiple of `G`, and the factor is a formula in the derivatives of `G`.

## Main definition

* `SeibergWitten.VortexSurface.normalFactor`: the factor.

## Main result

* `SeibergWitten.VortexSurface.isBigO_planeFactor_mul_sub`: normal coordinates are multiples of `G`
  by this factor, up to terms of third order.
-/

open Asymptotics Complex Filter Metric Set Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.VortexSurface

section General

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {G : E → ℂ} {M : E →L[ℝ] ℂ} {x : E} {H : E → V}

/-- A function that vanishes to second order at the zeros of `G` is bounded by the square of `G`. -/
theorem isBigO_sq_of_forall_eq_zero (hG : HasStrictFDerivAt G M x) (hM : Function.Surjective M)
    (h0 : G x = 0) (hH : ContDiffAt ℝ 2 H x)
    (h : ∀ᶠ a in 𝓝 x, G a = 0 → H a = 0 ∧ fderiv ℝ H a = 0) :
    H =O[𝓝 x] fun a => ‖G a‖ ^ 2 := by
  obtain ⟨b, hb, hb0, hbG⟩ := exists_tendsto_isBigO hG hM h0
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ H) x := hH.fderiv_right (by norm_num)
  obtain ⟨K, t, ht, hK⟩ := h1.exists_lipschitzOnWith
  have h2 : ∀ᶠ a in 𝓝 x, DifferentiableAt ℝ H a :=
    (hH.eventually (by simp)).mono fun a ha => ha.differentiableAt (by simp)
  obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.1 (inter_mem ht h2)
  have h3 : H =O[𝓝 x] fun a => ‖a - b a‖ ^ 2 := by
    refine .of_bound K ?_
    filter_upwards [ball_mem_nhds x hε, hb.eventually (ball_mem_nhds x hε), hb0, hb.eventually h]
      with a ha ha' ha0 ha1
    obtain ⟨h4, h5⟩ := ha1 ha0
    have h6 : segment ℝ (b a) a ⊆ ball x ε := (convex_ball x ε).segment_subset ha' ha
    have h7 := (convex_segment (b a) a).norm_image_sub_le_of_norm_fderiv_le' (f := H) (𝕜 := ℝ)
      (φ := fderiv ℝ H (b a)) (C := K * ‖a - b a‖) (fun z hz => (hεt (h6 hz)).2) (fun z hz => ?_)
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    · rw [h4, h5] at h7
      simp only [sub_zero, zero_apply] at h7
      rw [norm_pow, norm_norm, sq, ← mul_assoc]
      exact h7
    · have h8 := hK.dist_le_mul z (hεt (h6 hz)).1 (b a) (hεt ha').1
      rw [dist_eq_norm, dist_eq_norm] at h8
      have h9 := segment_subset_closedBall_left (b a) a hz
      rw [mem_closedBall, dist_eq_norm, dist_comm, dist_eq_norm] at h9
      exact h8.trans (mul_le_mul_of_nonneg_left h9 K.2)
  exact h3.trans (hbG.norm_norm.pow 2)

omit [CompleteSpace E] in
/-- The second derivative of a product where one factor vanishes. -/
theorem fderiv_fderiv_mul {F G : E → ℂ} (hF : ContDiffAt ℝ 2 F x) (hG : ContDiffAt ℝ 2 G x)
    (h0 : G x = 0) (w : E) : fderiv ℝ (fderiv ℝ fun y => F y * G y) x w w =
      2 * (fderiv ℝ F x w * fderiv ℝ G x w) + F x * fderiv ℝ (fderiv ℝ G) x w w := by
  have h1 : fderiv ℝ (fun y => F y * G y) =ᶠ[𝓝 x]
      fun y => F y • fderiv ℝ G y + G y • fderiv ℝ F y := by
    filter_upwards [hF.eventually (by simp), hG.eventually (by simp)] with y hF hG
    exact fderiv_fun_mul (hF.differentiableAt (by simp)) (hG.differentiableAt (by simp))
  have h2 {F : E → ℂ} (hF : ContDiffAt ℝ 2 F x) : HasFDerivAt (fderiv ℝ F) _ x :=
    ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have h3 {F : E → ℂ} (hF : ContDiffAt ℝ 2 F x) := (hF.differentiableAt (by simp)).hasFDerivAt
  have h4 := ((h3 hF).fun_smul (h2 hG)).fun_add ((h3 hG).fun_smul (h2 hF))
  rw [h1.fderiv_eq, h4.fderiv]
  simp [h0]
  ring

end General

/-- The four unit vectors of `ℂ × ℂ`. -/
def planeUnit : Fin 4 → ℂ × ℂ := ![(1, 0), (I, 0), (0, 1), (0, I)]

/-- **The second derivatives of normal coordinates** along two normal vectors vanish. -/
theorem fderiv_fderiv_normal {Ψ : ℂ × ℂ → ℂ} {c : ℂ × ℂ} {C : ℝ} (hΨ : ContDiffAt ℝ 2 Ψ c)
    (h0 : Ψ c = 0) (h : ∀ᶠ x in 𝓝 c, ∀ ζ : ℂ,
      |∑ k, (conj ζ * fderiv ℝ Ψ x (planeUnit k)).re ^ 2 - ‖ζ‖ ^ 2| ≤ C * ‖Ψ x‖ ^ 2 * ‖ζ‖ ^ 2)
    {N : ℂ → ℂ × ℂ}
    (hN : N = fun a => ∑ k, (conj a * fderiv ℝ Ψ c (planeUnit k)).re • planeUnit k) (a : ℂ) :
    fderiv ℝ (fderiv ℝ Ψ) c (N a) (N a) = 0 := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ Ψ) c :=
    (hΨ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h2 : IsSymmSndFDerivAt ℝ Ψ c := hΨ.isSymmSndFDerivAt (by simp)
  set S := fderiv ℝ (fderiv ℝ Ψ) c with hS
  have h3 (w : ℂ × ℂ) : HasDerivAt (fun t : ℝ => c + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add c
  have h4 (w : ℂ × ℂ) (ζ : ℂ) : (conj ζ * S w (N ζ)).re = 0 := by
    have h5 (k : Fin 4) :
        HasDerivAt (fun t : ℝ => (conj ζ * fderiv ℝ Ψ (c + t • w) (planeUnit k)).re)
          (conj ζ * S w (planeUnit k)).re 0 := by
      have h6 : HasDerivAt (fun t : ℝ => fderiv ℝ Ψ (c + t • w)) (S w) 0 :=
        h1.hasFDerivAt.comp_hasDerivAt_of_eq 0 (h3 w) (by simp)
      exact reCLM.hasFDerivAt.comp_hasDerivAt 0
        (((ContinuousLinearMap.apply ℝ ℂ (planeUnit k)).hasFDerivAt.comp_hasDerivAt 0 h6).const_mul
          (conj ζ))
    have h6 := (HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) => (h5 k).pow 2).sub_const (‖ζ‖ ^ 2)
    have h7 : HasDerivAt (fun t : ℝ =>
        ∑ k, (conj ζ * fderiv ℝ Ψ (c + t • w) (planeUnit k)).re ^ 2 - ‖ζ‖ ^ 2) 0 0 := by
      have h8 : (fun t : ℝ => Ψ (c + t • w)) =O[𝓝 0] fun t : ℝ => t := by
        simpa [h0] using ((hΨ.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (h3 w)
          (by simp)).hasFDerivAt.isBigO_sub
      have h9 : (fun t : ℝ => ∑ k, (conj ζ * fderiv ℝ Ψ (c + t • w) (planeUnit k)).re ^ 2 -
          ‖ζ‖ ^ 2) =O[𝓝 0] fun t : ℝ => t ^ 2 := by
        refine IsBigO.trans (.of_bound (C * ‖ζ‖ ^ 2) ?_) (h8.norm_left.pow 2)
        have h10 : Tendsto (fun t : ℝ => c + t • w) (𝓝 0) (𝓝 c) :=
          Continuous.tendsto' (by fun_prop) _ _ (by simp)
        filter_upwards [h10.eventually h] with t ht
        rw [Real.norm_eq_abs, norm_pow, norm_norm]
        exact (ht ζ).trans (le_of_eq (by ring))
      have h10 : ∑ k, (conj ζ * fderiv ℝ Ψ (c + (0 : ℝ) • w) (planeUnit k)).re ^ 2 - ‖ζ‖ ^ 2 =
          0 := by
        have h11 := h.self_of_nhds ζ
        rw [h0] at h11
        simpa using h11
      refine .of_isLittleO ?_
      simp only [h10, sub_zero, smul_zero]
      exact h9.trans_isLittleO (isLittleO_pow_id one_lt_two)
    have h8 := h6.unique h7
    have h9 : (conj ζ * S w (N ζ)).re = ∑ k, (conj ζ * fderiv ℝ Ψ c (planeUnit k)).re *
        (conj ζ * S w (planeUnit k)).re := by
      rw [hN, map_sum, Finset.mul_sum, re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, real_smul, mul_left_comm, re_ofReal_mul]
    rw [h9]
    simp only [Nat.cast_ofNat, zero_smul, add_zero] at h8
    rw [← mul_eq_zero_iff_left (two_ne_zero' ℝ), Finset.mul_sum, ← h8]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h5 (a b : ℂ) : N (a + b) = N a + N b := by
    simp only [hN, map_add, add_mul, add_re, add_smul, Finset.sum_add_distrib]
  have h6 (a b d : ℂ) : (conj d * S (N a) (N b)).re = -(conj b * S (N a) (N d)).re := by
    have h7 := h4 (N a) (b + d)
    simp only [h5, map_add, add_mul, mul_add, add_re, h4] at h7
    linarith
  have h7 (d : ℂ) : (conj d * S (N a) (N a)).re = 0 := by
    rw [h6, show S (N a) (N d) = S (N d) (N a) from h2 _ _, h4, neg_zero]
  have h8 := h7 (S (N a) (N a))
  rwa [← normSq_eq_conj_mul_self, ofReal_re, normSq_eq_zero] at h8

/-- The factor that makes a holomorphic function `g` on `ℂ × ℂ` a normal coordinate of its zeros, in
terms of the first derivatives `a`, `b` and the second derivatives `p`, `q`, `r`. -/
def normalFactor (g a b p q r : ℂ) : ℂ :=
  ((√(‖a‖ ^ 2 + ‖b‖ ^ 2))⁻¹ : ℝ) * (1 + conj (g * (p * conj a ^ 2 + 2 * (q * (conj a * conj b)) +
    r * conj b ^ 2)) * ((2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) ^ 2)⁻¹ : ℝ))

/-- The factor is a smooth function of the derivatives. -/
theorem contDiffAt_normalFactor {j : ℂ × ℂ × ℂ × ℂ × ℂ × ℂ} (h : j.2.1 ≠ 0 ∨ j.2.2.1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun j : ℂ × ℂ × ℂ × ℂ × ℂ × ℂ =>
      normalFactor j.1 j.2.1 j.2.2.1 j.2.2.2.1 j.2.2.2.2.1 j.2.2.2.2.2) j := by
  have h1 : 0 < ‖j.2.1‖ ^ 2 + ‖j.2.2.1‖ ^ 2 := by
    rcases h with h | h <;> have := norm_pos_iff.2 h <;> positivity
  have h2 : ContDiffAt ℝ ∞ (fun j : ℂ × ℂ × ℂ × ℂ × ℂ × ℂ => ‖j.2.1‖ ^ 2 + ‖j.2.2.1‖ ^ 2) j :=
    (contDiffAt_snd.fst.norm_sq ℝ).add (contDiffAt_snd.snd.fst.norm_sq ℝ)
  have h3 : ContDiff ℝ ∞ (conj : ℂ → ℂ) := conjCLE.contDiff
  have h4 : ContDiffAt ℝ ∞ (fun j : ℂ × ℂ × ℂ × ℂ × ℂ × ℂ => conj (j.1 * (j.2.2.2.1 *
      conj j.2.1 ^ 2 + 2 * (j.2.2.2.2.1 * (conj j.2.1 * conj j.2.2.1)) +
        j.2.2.2.2.2 * conj j.2.2.1 ^ 2))) j := by
    refine (h3.comp ?_).contDiffAt
    have h5 := h3.comp (contDiff_snd.fst : ContDiff ℝ ∞ fun j : ℂ × ℂ × ℂ × ℂ × ℂ × ℂ => j.2.1)
    have h6 := h3.comp
      (contDiff_snd.snd.fst : ContDiff ℝ ∞ fun j : ℂ × ℂ × ℂ × ℂ × ℂ × ℂ => j.2.2.1)
    exact contDiff_fst.mul (((contDiff_snd.snd.snd.fst.mul (h5.pow 2)).add (contDiff_const.mul
      (contDiff_snd.snd.snd.snd.fst.mul (h5.mul h6)))).add
        (contDiff_snd.snd.snd.snd.snd.mul (h6.pow 2)))
  exact (ofRealCLM.contDiff.contDiffAt.comp j ((h2.sqrt h1.ne').inv (by positivity))).mul
    (contDiffAt_const.add (h4.mul (ofRealCLM.contDiff.contDiffAt.comp j
      ((contDiffAt_const.mul (h2.pow 2)).inv (by positivity)))))

/-- The derivative of the factor at a zero. -/
theorem hasDerivAt_normalFactor {g a b p q r : ℝ → ℂ} {g' a' b' : ℂ} {t : ℝ}
    (hg : HasDerivAt g g' t) (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t)
    (hp : DifferentiableAt ℝ p t) (hq : DifferentiableAt ℝ q t) (hr : DifferentiableAt ℝ r t)
    (h0 : g t = 0) (h : a t ≠ 0 ∨ b t ≠ 0) :
    HasDerivAt (fun t => normalFactor (g t) (a t) (b t) (p t) (q t) (r t))
      (((√(‖a t‖ ^ 2 + ‖b t‖ ^ 2))⁻¹ : ℝ) * (conj (g' * (p t * conj (a t) ^ 2 +
        2 * (q t * (conj (a t) * conj (b t))) + r t * conj (b t) ^ 2)) *
          ((2 * (‖a t‖ ^ 2 + ‖b t‖ ^ 2) ^ 2)⁻¹ : ℝ) -
        ((conj (a t) * a' + conj (b t) * b').re / (‖a t‖ ^ 2 + ‖b t‖ ^ 2) : ℝ))) t := by
  have h1 : 0 < ‖a t‖ ^ 2 + ‖b t‖ ^ 2 := by
    rcases h with h | h <;> have := norm_pos_iff.2 h <;> positivity
  have h2 := ha.norm_sq.fun_add hb.norm_sq
  have h3 := ((h2.sqrt h1.ne').inv (Real.sqrt_pos.2 h1).ne').ofReal_comp
  have h4 := ((((hp.hasDerivAt.fun_mul (ha.star.fun_pow 2)).fun_add ((hq.hasDerivAt.fun_mul
    (ha.star.fun_mul hb.star)).const_mul 2)).fun_add (hr.hasDerivAt.fun_mul (hb.star.fun_pow 2))))
  have h5 := ((((h2.fun_pow 2).const_mul 2).fun_inv (by positivity)).ofReal_comp)
  have h6 := h3.fun_mul ((((hg.fun_mul h4).star).fun_mul h5).const_add 1)
  refine h6.congr_deriv ?_
  have h7 : (‖a t‖ ^ 2 + ‖b t‖ ^ 2 : ℂ) = (√(‖a t‖ ^ 2 + ‖b t‖ ^ 2) : ℂ) ^ 2 := by
    exact_mod_cast (Real.sq_sqrt h1.le).symm
  have h8 : (√(‖a t‖ ^ 2 + ‖b t‖ ^ 2) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 h1).ne'
  simp [h0, h7, map_ofNat]
  field_simp
  ring

/-- The factor for the function `G`. -/
def planeFactor (G : ℂ × ℂ → ℂ) (x : ℂ × ℂ) : ℂ :=
  normalFactor (G x) (fderiv ℂ G x (1, 0)) (fderiv ℂ G x (0, 1))
    (fderiv ℂ (fderiv ℂ G) x (1, 0) (1, 0)) (fderiv ℂ (fderiv ℂ G) x (1, 0) (0, 1))
    (fderiv ℂ (fderiv ℂ G) x (0, 1) (0, 1))

section Factor

variable {G : ℂ × ℂ → ℂ} {x : ℂ × ℂ} (hG : ContDiffAt ℂ ∞ G x)
  (h : fderiv ℂ G x (1, 0) ≠ 0 ∨ fderiv ℂ G x (0, 1) ≠ 0)

include hG h

/-- The factor is smooth. -/
theorem contDiffAt_planeFactor : ContDiffAt ℝ ∞ (planeFactor G) x := by
  have h1 : ContDiffAt ℂ ∞ (fderiv ℂ G) x := hG.fderiv_right (by simp)
  have h2 : ContDiffAt ℂ ∞ (fderiv ℂ (fderiv ℂ G)) x := h1.fderiv_right (by simp)
  have h3 (v : ℂ × ℂ) : ContDiffAt ℂ ∞ (fun x => fderiv ℂ G x v) x := h1.clm_apply contDiffAt_const
  have h4 (v w : ℂ × ℂ) : ContDiffAt ℂ ∞ (fun x => fderiv ℂ (fderiv ℂ G) x v w) x :=
    (h2.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have h5 := (hG.prodMk ((h3 (1, 0)).prodMk ((h3 (0, 1)).prodMk ((h4 (1, 0) (1, 0)).prodMk
    ((h4 (1, 0) (0, 1)).prodMk (h4 (0, 1) (0, 1))))))).restrict_scalars ℝ
  set F := fun x => (G x, fderiv ℂ G x (1, 0), fderiv ℂ G x (0, 1),
    fderiv ℂ (fderiv ℂ G) x (1, 0) (1, 0), fderiv ℂ (fderiv ℂ G) x (1, 0) (0, 1),
    fderiv ℂ (fderiv ℂ G) x (0, 1) (0, 1))
  exact (contDiffAt_normalFactor (j := F x) h).comp x h5

/-- The derivative of the factor along a normal vector at a zero. -/
theorem fderiv_planeFactor_apply (h0 : G x = 0) (z : ℂ) :
    let a := fderiv ℂ G x (1, 0)
    let b := fderiv ℂ G x (0, 1)
    let n : ℂ × ℂ := (z * conj a, z * conj b)
    2 * (fderiv ℝ (planeFactor G) x n * fderiv ℂ G x n) +
      planeFactor G x * fderiv ℂ (fderiv ℂ G) x n n = 0 := by
  intro a b n
  have h1 : DifferentiableAt ℂ (fderiv ℂ G) x :=
    (hG.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℂ (fderiv ℂ (fderiv ℂ G)) x :=
    ((hG.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).differentiableAt
      (by simp)
  have h3 : IsSymmSndFDerivAt ℂ G x :=
    (contDiffAt_infty.1 hG 2).isSymmSndFDerivAt (by simp)
  set S := fderiv ℂ (fderiv ℂ G) x with hS
  set p := S (1, 0) (1, 0)
  set q := S (1, 0) (0, 1)
  set r := S (0, 1) (0, 1)
  have h4 (v : ℂ × ℂ) : v = v.1 • ((1, 0) : ℂ × ℂ) + v.2 • ((0, 1) : ℂ × ℂ) := by simp
  have h5 (v w : ℂ × ℂ) : S v w = v.1 * w.1 * p + (v.1 * w.2 + v.2 * w.1) * q + v.2 * w.2 * r := by
    rw [h4 v, h4 w]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    rw [show S (0, 1) (1, 0) = q from h3 _ _]
    simp
    ring
  have h6 (v : ℂ × ℂ) : fderiv ℂ G x v = v.1 * a + v.2 * b :=
    (congrArg (fderiv ℂ G x) (h4 v)).trans (by rw [map_add, map_smul, map_smul]; rfl)
  have h7 : HasDerivAt (fun t : ℝ => x + t • n) n 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const n).const_add x
  have h8 {F : ℂ × ℂ → ℂ} {F' : ℂ × ℂ →L[ℂ] ℂ} (hF : HasFDerivAt F F' x) :
      HasDerivAt (fun t : ℝ => F (x + t • n)) (F' n) 0 :=
    (hF.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 h7 (by simp)
  have h9 (v : ℂ × ℂ) : HasDerivAt (fun t : ℝ => fderiv ℂ G (x + t • n) v) (S n v) 0 :=
    h8 ((ContinuousLinearMap.apply ℂ ℂ v).hasFDerivAt.comp x h1.hasFDerivAt)
  have h10 (v w : ℂ × ℂ) : DifferentiableAt ℝ
      (fun t : ℝ => fderiv ℂ (fderiv ℂ G) (x + t • n) v w) 0 :=
    (h8 ((h2.clm_apply (differentiableAt_const v)).clm_apply
      (differentiableAt_const w)).hasFDerivAt).differentiableAt
  have h11 := h8 (hG.differentiableAt (by simp)).hasFDerivAt
  have h12 := hasDerivAt_normalFactor h11 (h9 (1, 0)) (h9 (0, 1)) (h10 (1, 0) (1, 0))
    (h10 (1, 0) (0, 1)) (h10 (0, 1) (0, 1)) (by simpa using h0) (by simpa using h)
  have h13 := ((contDiffAt_planeFactor hG h).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 h7 (by simp)
  have h14 : 0 < ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    rcases h with h | h <;> have := norm_pos_iff.2 h <;> positivity
  rw [h13.unique h12, h6, h5, h5, h5]
  have h15 : (‖a‖ ^ 2 + ‖b‖ ^ 2 : ℂ) ≠ 0 := by exact_mod_cast h14.ne'
  have h16 : n.1 * a + n.2 * b = z * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    rw [← conj_mul', ← conj_mul']
    ring
  have h17 (w : ℂ) : (w.re : ℂ) = (w + conj w) / 2 := re_eq_add_conj w
  have h18 : fderiv ℂ G x (1, 0) = a ∧ fderiv ℂ G x (0, 1) = b ∧ S (1, 0) (1, 0) = p ∧
    S (1, 0) (0, 1) = q ∧ S (0, 1) (0, 1) = r := ⟨rfl, rfl, rfl, rfl, rfl⟩
  simp only [zero_smul, add_zero, planeFactor, normalFactor, h0, zero_mul, map_zero, h16, ← hS, h18,
    ofReal_div, h17]
  generalize ((√(‖a‖ ^ 2 + ‖b‖ ^ 2))⁻¹ : ℝ) = K
  push_cast
  simp only [map_mul, map_add, map_pow, conj_conj, conj_ofReal, map_ofNat, map_one, map_zero, n]
  field_simp
  ring

end Factor

/-- **The derivative of a multiple** at a common zero, up to terms of second order. -/
theorem exists_fderiv_eq_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} {f' g' : E →L[ℝ] F} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (h0 : g x = 0) {C d : ℝ}
    (h : ∀ᶠ y in 𝓝 x, ∃ c ∈ Icc d C, ‖f y - c • g y‖ ≤ C * ‖g y‖ ^ 2) (v : E) :
    ∃ c ∈ Icc d C, f' v = c • g' v := by
  have h1 (k : E → F) (k' : E →L[ℝ] F) (hk : HasFDerivAt k k' x) (hk0 : k x = 0) :
      Tendsto (fun t : ℝ => t⁻¹ • k (x + t • v)) (𝓝[≠] 0) (𝓝 (k' v)) := by
    have h2 := hasDerivAt_iff_tendsto_slope_zero.1 (hk.hasLineDerivAt v)
    simpa [hk0] using h2
  have hf1 := h1 f f' hf <| by
    obtain ⟨c, -, hc⟩ := h.self_of_nhds
    simpa [h0] using hc
  have hg1 := h1 g g' hg h0
  have h2 : Tendsto (fun t : ℝ => x + t • v) (𝓝[≠] 0) (𝓝 x) :=
    (Continuous.tendsto' (by fun_prop) 0 x (by simp)).mono_left nhdsWithin_le_nhds
  have h3 := h2.eventually h
  have h4 : ∃ c : ℝ → ℝ, ∀ᶠ t in 𝓝[≠] (0 : ℝ), c t ∈ Icc d C ∧
      ‖f (x + t • v) - c t • g (x + t • v)‖ ≤ C * ‖g (x + t • v)‖ ^ 2 :=
    h3.choice
  obtain ⟨c, hc⟩ := h4
  have h5 : IsCompact ((fun c : ℝ => c • g' v) '' Icc d C) :=
    isCompact_Icc.image (by fun_prop)
  have h6 : Tendsto (fun t => c t • g' v) (𝓝[≠] 0) (𝓝 (f' v)) := by
    have h7 : Tendsto (fun t : ℝ => t⁻¹ • f (x + t • v) -
        t⁻¹ • (f (x + t • v) - c t • g (x + t • v)) -
          c t • (t⁻¹ • g (x + t • v) - g' v)) (𝓝[≠] 0) (𝓝 (f' v - 0 - 0)) := by
      refine (hf1.sub ?_).sub ?_
      · have h8 : Tendsto (fun t : ℝ => C * (|t| * ‖t⁻¹ • g (x + t • v)‖ ^ 2)) (𝓝[≠] 0)
            (𝓝 (C * (0 * ‖g' v‖ ^ 2))) := by
          refine Tendsto.const_mul _ (Tendsto.mul ?_ (hg1.norm.pow 2))
          exact (continuous_abs.tendsto' 0 0 abs_zero).mono_left nhdsWithin_le_nhds
        rw [zero_mul, mul_zero] at h8
        refine squeeze_zero_norm' ?_ h8
        filter_upwards [hc, self_mem_nhdsWithin] with t ht ht0
        have ht0' : 0 < |t| := abs_pos.2 ht0
        rw [norm_smul, norm_smul, norm_inv, Real.norm_eq_abs]
        refine (mul_le_mul_of_nonneg_left ht.2 (by positivity)).trans_eq ?_
        field_simp
      · refine squeeze_zero_norm' (a := fun t => max |d| |C| * ‖t⁻¹ • g (x + t • v) - g' v‖) ?_ ?_
        · filter_upwards [hc] with t ht
          rw [norm_smul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact abs_le_max_abs_abs ht.1.1 ht.1.2
        · simpa using (hg1.sub_const (g' v)).norm.const_mul (max |d| |C|)
    rw [sub_zero, sub_zero] at h7
    refine h7.congr fun t => ?_
    module
  obtain ⟨c', hc', h7⟩ := h5.isClosed.mem_of_tendsto h6 (hc.mono fun t ht => ⟨c t, ht.1, rfl⟩)
  exact ⟨c', hc', h7.symm⟩

/-- At a zero the derivative of a normal coordinate is that of `G`, scaled to length one. -/
theorem fderiv_normalCoordinate {G Ψ : ℂ × ℂ → ℂ} {x : ℂ × ℂ} {C d : ℝ}
    (hG : DifferentiableAt ℂ G x) (hΨ : DifferentiableAt ℝ Ψ x) (h0 : G x = 0) (hd : 0 < d)
    (hp : ∀ᶠ y in 𝓝 x, ∃ f ∈ Icc d C, ‖Ψ y - f • G y‖ ≤ C * ‖G y‖ ^ 2)
    (hn : ∑ k, (fderiv ℝ Ψ x (planeUnit k)).re ^ 2 = 1) :
    (fderiv ℂ G x (1, 0) ≠ 0 ∨ fderiv ℂ G x (0, 1) ≠ 0) ∧ ∀ w, fderiv ℝ Ψ x w =
      ((√(‖fderiv ℂ G x (1, 0)‖ ^ 2 + ‖fderiv ℂ G x (0, 1)‖ ^ 2))⁻¹ : ℝ) * fderiv ℂ G x w := by
  have h1 := exists_fderiv_eq_smul hΨ.hasFDerivAt (hG.restrictScalars ℝ).hasFDerivAt h0 hp
  rw [hG.fderiv_restrictScalars ℝ] at h1
  set L := fderiv ℂ G x
  set M := fderiv ℝ Ψ x
  replace h1 (w : ℂ × ℂ) : ∃ f : ℝ, d ≤ f ∧ M w = f • L w := by
    obtain ⟨f, hf, hf'⟩ := h1 w
    exact ⟨f, hf.1, hf'⟩
  have h2 : ∃ w, L w = 1 := by
    by_contra! h
    have h2 (w : ℂ × ℂ) : L w = 0 := by
      by_contra h3
      exact h ((L w)⁻¹ • w) (by simp [h3])
    have h3 (w : ℂ × ℂ) : M w = 0 := by
      obtain ⟨f, -, hf⟩ := h1 w
      rw [hf, h2, smul_zero]
    simp [h3] at hn
  obtain ⟨w, hw⟩ := h2
  obtain ⟨f, hf, hf1⟩ := h1 w
  have h3 (z : ℂ) : M (z • w) = f * z := by
    obtain ⟨f₂, -, h2⟩ := h1 (I • w)
    obtain ⟨f₃, -, h3⟩ := h1 (w + I • w)
    have h4 (v : ℂ × ℂ) : L (I • v) = I * L v := L.map_smul I v
    rw [map_add, map_add, h2, hf1, h4, hw] at h3
    have h5 := congrArg re h3
    have h6 := congrArg im h3
    simp at h5 h6
    have h7 : z • w = z.re • w + z.im • I • w := by
      conv_lhs => rw [← re_add_im z, add_smul, mul_smul]
      rfl
    rw [h7, map_add, map_smul, map_smul, h2, hf1, h4, hw, h6, ← h5]
    simp only [real_smul, mul_one]
    linear_combination (f : ℂ) * re_add_im z
  have h4 (v : ℂ × ℂ) : M v = f * L v := by
    obtain ⟨g, -, hg⟩ := h1 (v - L v • w)
    rw [map_sub, map_sub, show L (L v • w) = L v * L w from L.map_smul _ _, hw, h3] at hg
    simpa [sub_eq_zero] using hg
  have h5 : L (I, 0) = I * L (1, 0) ∧ L (0, I) = I * L (0, 1) := by
    constructor
    · simpa using L.map_smul I (1, 0)
    · simpa using L.map_smul I (0, 1)
  have h6 : f ^ 2 * (‖L (1, 0)‖ ^ 2 + ‖L (0, 1)‖ ^ 2) = 1 := by
    rw [← hn]
    simp only [Fin.sum_univ_four, planeUnit, h4]
    simp [h5, Complex.sq_norm, normSq_apply]
    ring
  have h7 : 0 < ‖L (1, 0)‖ ^ 2 + ‖L (0, 1)‖ ^ 2 := by
    by_contra! h7
    nlinarith [mul_nonneg (sq_nonneg f) (sub_nonneg.2 h7)]
  have h8 : f = (√(‖L (1, 0)‖ ^ 2 + ‖L (0, 1)‖ ^ 2))⁻¹ := by
    rw [← Real.sqrt_inv, eq_comm, Real.sqrt_eq_iff_eq_sq (by positivity) (hd.le.trans hf)]
    exact (eq_inv_of_mul_eq_one_left h6).symm
  refine ⟨?_, fun v => by rw [h4, h8]⟩
  by_contra! h9
  simp [h9] at h7

/-- The real second derivative of a holomorphic function. -/
theorem fderiv_fderiv_eq_complex {G : ℂ × ℂ → ℂ} {x : ℂ × ℂ} (hG : ∀ᶠ y in 𝓝 x, ContDiffAt ℂ ∞ G y)
    (v w : ℂ × ℂ) : fderiv ℝ (fderiv ℝ G) x v w = fderiv ℂ (fderiv ℂ G) x v w := by
  have h1 : DifferentiableAt ℂ (fderiv ℂ G) x :=
    (hG.self_of_nhds.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (fderiv ℝ G) x :=
    (((hG.self_of_nhds.restrict_scalars ℝ).fderiv_right (m := ∞) (by simp)).differentiableAt
      (by simp))
  have h3 : (fun y => fderiv ℝ G y w) =ᶠ[𝓝 x] fun y => fderiv ℂ G y w := by
    filter_upwards [hG] with y hG
    rw [(hG.differentiableAt (by simp)).fderiv_restrictScalars ℝ]
    rfl
  have h4 := ((ContinuousLinearMap.apply ℝ ℂ w).hasFDerivAt.comp x h2.hasFDerivAt).fderiv
  have h5 := (((ContinuousLinearMap.apply ℂ ℂ w).hasFDerivAt.comp x
    h1.hasFDerivAt).restrictScalars ℝ).fderiv
  have h6 := h3.fderiv_eq (𝕜 := ℝ)
  exact congrArg (fun L : ℂ × ℂ →L[ℝ] ℂ => L v) (h4.symm.trans (h6.trans h5))

/-- **Normal coordinates are multiples** of the holomorphic function `G` by this factor, up to terms
of third order. -/
theorem isBigO_planeFactor_mul_sub {G Ψ : ℂ × ℂ → ℂ} {x : ℂ × ℂ} {C d : ℝ} (hd : 0 < d)
    (hG : ∀ᶠ y in 𝓝 x, ContDiffAt ℂ ∞ G y) (hΨ : ContDiffAt ℝ ∞ Ψ x) (h0 : G x = 0)
    (hp : ∀ᶠ y in 𝓝 x, ∃ f ∈ Icc d C, ‖Ψ y - f • G y‖ ≤ C * ‖G y‖ ^ 2)
    (hn : ∀ᶠ y in 𝓝 x, ∀ ζ : ℂ,
      |∑ k, (conj ζ * fderiv ℝ Ψ y (planeUnit k)).re ^ 2 - ‖ζ‖ ^ 2| ≤ C * ‖Ψ y‖ ^ 2 * ‖ζ‖ ^ 2) :
    (fderiv ℂ G x (1, 0) ≠ 0 ∨ fderiv ℂ G x (0, 1) ≠ 0) ∧
    (fun y => planeFactor G y * G y - Ψ y) =O[𝓝 x] (fun y => ‖G y‖ ^ 2) ∧
      fderiv ℝ (fun y => planeFactor G y * G y - Ψ y) =O[𝓝 x] fun y => ‖G y‖ ^ 2 := by
  have h1 : ∀ᶠ y in 𝓝 x, G y = 0 → Ψ y = 0 ∧
      (fderiv ℂ G y (1, 0) ≠ 0 ∨ fderiv ℂ G y (0, 1) ≠ 0) ∧ ∀ w,
        fderiv ℝ Ψ y w = planeFactor G y * fderiv ℂ G y w := by
    filter_upwards [hG, (contDiffAt_infty.1 hΨ 3).eventually (by simp), hn,
      eventually_eventually_nhds.2 hp] with y hG hΨ hn hp h0
    have h1 : Ψ y = 0 := by
      obtain ⟨f, -, hf⟩ := hp.self_of_nhds
      simpa [h0] using hf
    have h2 := fderiv_normalCoordinate (hG.differentiableAt (by simp))
      (hΨ.differentiableAt (by simp)) h0 hd hp (by
        have h3 := hn 1
        simp only [map_one, one_mul, h1, norm_zero, norm_one] at h3
        norm_num at h3
        linarith)
    refine ⟨h1, h2.1, fun w => (h2.2 w).trans ?_⟩
    simp [planeFactor, normalFactor, h0]
  have h2 := h1.self_of_nhds h0
  set Δ := fun y => planeFactor G y * G y - Ψ y with hΔ
  have h3 : ContDiffAt ℝ 3 Δ x := contDiffAt_infty.1
    (((contDiffAt_planeFactor hG.self_of_nhds h2.2.1).mul
      (hG.self_of_nhds.restrict_scalars ℝ)).sub hΨ) 3
  have h4 : ∀ᶠ y in 𝓝 x, G y = 0 → Δ y = 0 ∧ fderiv ℝ Δ y = 0 := by
    filter_upwards [h1, hG, (contDiffAt_infty.1 hΨ 3).eventually (by simp)] with y h1 hG hΨ h0
    obtain ⟨h1, h2, h4⟩ := h1 h0
    refine ⟨by simp [hΔ, h0, h1], ContinuousLinearMap.ext fun w => ?_⟩
    have h5 := (((contDiffAt_planeFactor hG h2).differentiableAt (by simp)).hasFDerivAt.fun_mul
      ((hG.differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ)).fun_sub
        (hΨ.differentiableAt (by simp)).hasFDerivAt
    rw [hΔ, h5.fderiv]
    simp [h0, h4]
  have h5 (y : ℂ × ℂ) (hG : ContDiffAt ℂ ∞ G y)
      (h : fderiv ℂ G y (1, 0) ≠ 0 ∨ fderiv ℂ G y (0, 1) ≠ 0) :
      HasStrictFDerivAt G ((fderiv ℂ G y).restrictScalars ℝ) y ∧
        Function.Surjective ((fderiv ℂ G y).restrictScalars ℝ) := by
    refine ⟨(hG.hasStrictFDerivAt (by simp)).restrictScalars ℝ, fun z => ?_⟩
    obtain ⟨w, hw⟩ : ∃ w, fderiv ℂ G y w ≠ 0 := h.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
    exact ⟨(z / fderiv ℂ G y w) • w, by simp [hw]⟩
  obtain ⟨h6, h7⟩ := h5 x hG.self_of_nhds h2.2.1
  have h8 : ∀ᶠ y in 𝓝 x, G y = 0 → fderiv ℝ (fderiv ℝ Δ) y = 0 := by
    filter_upwards [h1, eventually_eventually_nhds.2 hG, (contDiffAt_infty.1 hΨ 3).eventually
      (by simp), eventually_eventually_nhds.2 hn, eventually_eventually_nhds.2 h4,
      h3.eventually (by simp)] with y h1 hG' hΨ hn h4 h3 h0
    have hG := hG'.self_of_nhds
    obtain ⟨h1, h2, h9⟩ := h1 h0
    obtain ⟨h6, h7⟩ := h5 y hG h2
    have h10 : DifferentiableAt ℝ (fderiv ℝ Δ) y :=
      (h3.fderiv_right (m := 2) (by norm_num)).differentiableAt (by simp)
    have h11 : IsSymmSndFDerivAt ℝ Δ y := h3.isSymmSndFDerivAt (by norm_num)
    set S := fderiv ℝ (fderiv ℝ Δ) y with hS
    have h12 (τ w : ℂ × ℂ) (hτ : fderiv ℂ G y τ = 0) : S τ w = 0 :=
      apply_eq_zero_of_forall_eq_zero h6 h7 h0 (F := fun c => fderiv ℝ Δ c w)
        (h4.mono fun c hc hc0 => by simp [(hc hc0).2])
        ((ContinuousLinearMap.apply ℝ ℂ w).hasStrictFDerivAt.comp y
          ((h3.fderiv_right (m := 2) (by norm_num)).hasStrictFDerivAt (by simp))) hτ
    set N : ℂ → ℂ × ℂ := fun z => (z * conj (fderiv ℂ G y (1, 0)), z * conj (fderiv ℂ G y (0, 1)))
      with hN
    have h13 (z : ℂ) : S (N z) (N z) = 0 := by
      have h14 : ContDiffAt ℝ ∞ (planeFactor G) y := contDiffAt_planeFactor hG h2
      have h15 : ContDiffAt ℝ ∞ G y := hG.restrict_scalars ℝ
      have h16 : fderiv ℝ Δ =ᶠ[𝓝 y] fun c => fderiv ℝ (fun c => planeFactor G c * G c) c -
          fderiv ℝ Ψ c := by
        filter_upwards [(contDiffAt_infty.1 (h14.mul h15) 1).eventually (by simp),
          hΨ.eventually (by simp)] with c h16 h17
        exact fderiv_fun_sub (h16.differentiableAt (by simp)) (h17.differentiableAt (by simp))
      have h17 := fderiv_fderiv_mul (contDiffAt_infty.1 h14 2) (contDiffAt_infty.1 h15 2) h0 (N z)
      have h18 := fderiv_planeFactor_apply hG h2 h0 z
      have h19 := fderiv_fderiv_normal (hΨ.of_le (by norm_num)) h1 hn rfl (z / planeFactor G y)
      rw [fderiv_fderiv_eq_complex hG', (hG.differentiableAt (by simp)).fderiv_restrictScalars ℝ]
        at h17
      have h20 : ∑ k, (conj (z / planeFactor G y) * fderiv ℝ Ψ y (planeUnit k)).re • planeUnit k =
          N z := by
        obtain ⟨K, hK, hK'⟩ : ∃ K : ℝ, K ≠ 0 ∧ planeFactor G y = K := by
          refine ⟨(√(‖fderiv ℂ G y (1, 0)‖ ^ 2 + ‖fderiv ℂ G y (0, 1)‖ ^ 2))⁻¹, ?_, ?_⟩
          · rcases h2 with h | h <;> have := norm_pos_iff.2 h <;> positivity
          · simp [planeFactor, normalFactor, h0]
        have h21 (w : ℂ) : conj (z / K) * (K * w) = conj z * w := by
          have h22 : (K : ℂ) ≠ 0 := ofReal_ne_zero.2 hK
          rw [map_div₀, conj_ofReal]
          field_simp
        have h22 : fderiv ℂ G y (I, 0) = I * fderiv ℂ G y (1, 0) ∧
            fderiv ℂ G y (0, I) = I * fderiv ℂ G y (0, 1) := by
          constructor
          · simpa using (fderiv ℂ G y).map_smul I (1, 0)
          · simpa using (fderiv ℂ G y).map_smul I (0, 1)
        simp only [h9, hK', h21, Fin.sum_univ_four, planeUnit, hN]
        refine Prod.ext ?_ ?_ <;> apply Complex.ext <;> simp [h22]
      rw [hS, h16.fderiv_eq, fderiv_fun_sub]
      · rw [h20] at h19
        rw [sub_apply, sub_apply, h19, sub_zero, h17]
        exact h18
      · exact ((contDiffAt_infty.1 (h14.mul h15) 2).fderiv_right (m := 1)
          (by norm_num)).differentiableAt (by simp)
      · exact (hΨ.fderiv_right (m := 2) (by norm_num)).differentiableAt (by simp)
    have h14 (v : ℂ × ℂ) : ∃ z, fderiv ℂ G y (v - N z) = 0 := by
      have h15 : (‖fderiv ℂ G y (1, 0)‖ ^ 2 + ‖fderiv ℂ G y (0, 1)‖ ^ 2 : ℂ) ≠ 0 := by
        norm_cast
        rcases h2 with h | h <;> have := norm_pos_iff.2 h <;> positivity
      have h16 (z : ℂ) : fderiv ℂ G y (N z) =
          z * (‖fderiv ℂ G y (1, 0)‖ ^ 2 + ‖fderiv ℂ G y (0, 1)‖ ^ 2) := by
        have h17 : N z = (z * conj (fderiv ℂ G y (1, 0))) • ((1, 0) : ℂ × ℂ) +
            (z * conj (fderiv ℂ G y (0, 1))) • ((0, 1) : ℂ × ℂ) := by simp [hN]
        rw [h17, map_add, map_smul, map_smul, ← conj_mul', ← conj_mul', smul_eq_mul, smul_eq_mul]
        ring
      refine ⟨fderiv ℂ G y v / (‖fderiv ℂ G y (1, 0)‖ ^ 2 + ‖fderiv ℂ G y (0, 1)‖ ^ 2), ?_⟩
      rw [map_sub, h16, div_mul_cancel₀ _ h15, sub_self]
    have h15 (v w : ℂ) : S (N v) (N w) = 0 := by
      have h16 := h13 (v + w)
      rw [show N (v + w) = N v + N w from Prod.ext (add_mul _ _ _) (add_mul _ _ _)] at h16
      simp only [map_add, add_apply, h13, zero_add, add_zero] at h16
      rw [show S (N w) (N v) = S (N v) (N w) from h11 _ _] at h16
      simpa using h16
    refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
    obtain ⟨z, hz⟩ := h14 v
    obtain ⟨z', hz'⟩ := h14 w
    have h16 := h12 _ w hz
    have h17 := h12 _ (N z) hz'
    rw [map_sub, sub_apply, sub_eq_zero] at h16 h17
    rw [h16, show S (N z) w = S w (N z) from h11 _ _, h17, h15]
    rfl
  exact ⟨h2.2.1, isBigO_sq_of_forall_eq_zero h6 h7 h0 (h3.of_le (by norm_num)) h4,
    isBigO_sq_of_forall_eq_zero h6 h7 h0 (h3.fderiv_right (by norm_num))
      (by filter_upwards [h4, h8] with y h4 h8 h0 using ⟨(h4 h0).2, h8 h0⟩)⟩

end SeibergWitten.VortexSurface
