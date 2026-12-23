/-
Pushing a compact regular level set along the gradient of its equation.
-/
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The gradient push of a compact regular level set

Let `G` be a function of class `C²` on a finite-dimensional real inner product space `E`, and
`S` a compact set on which `G` vanishes and its derivative does not.  Moving the points of `S`
a short way along the gradient of `G` sweeps out a two-sided collar of `S`: for small `δ > 0`
the map

`(x, t) ↦ x + δ arctan t • ∇ G x`

is injective on `S × ℝ`, and its derivative is injective on the pairs `(w, τ)` with `w`
orthogonal to the gradient at `x`, that is, on the tangent vectors of the hypersurface `S × ℝ`.

## Main definitions and statements

* `Manifold.gradientPush G δ`: the map `(x, t) ↦ x + δ arctan t • ∇ G x` of `E × ℝ` to `E`.
* `Manifold.contDiff_gradientPush`: it is smooth when `G` is.
* `Manifold.fderiv_gradientPush_apply`: its derivative.
* `Manifold.exists_pos_forall_add_smul_gradient`: the two estimates, for pushes `x + s • ∇ G x`
  with `|s| ≤ ε`.
* `Manifold.exists_pos_injOn_gradientPush`: for some `δ > 0` the gradient push is injective on
  `S × ℝ` and its derivative is injective on vectors tangent to `S × ℝ`.
-/

open scoped ContDiff Gradient
open Set

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {G : E → ℝ}

/-- The gradient of a function of class `C^(m+1)` is of class `C^m`. -/
theorem contDiff_gradient {n m : WithTop ℕ∞} (hG : ContDiff ℝ n G) (hm : m + 1 ≤ n) :
    ContDiff ℝ m (∇ G) :=
  (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hG.fderiv_right hm)

/-- The inner product with the gradient is the derivative. -/
theorem inner_gradient_left (G : E → ℝ) (x v : E) : inner ℝ (∇ G x) v = fderiv ℝ G x v :=
  InnerProductSpace.toDual_symm_apply

/-- The derivative of a differentiable function is the inner product with its gradient. -/
theorem fderiv_eq_innerSL_gradient (G : E → ℝ) (x : E) : fderiv ℝ G x = innerSL ℝ (∇ G x) := by
  ext v
  rw [innerSL_apply_apply, inner_gradient_left]

/-- **Pushing a compact regular level set along the gradient.**  Let `G` be of class `C²`, and
`S` a compact set on which `G` vanishes and its derivative does not.  There is `ε > 0` such
that: two points of `S` pushed along the gradient by at most `ε` to the same point are the same
point, pushed by the same amount; and for a point `x` of `S`, a number `s` with `|s| ≤ ε` and
`c ≠ 0`, the linear map `(w, τ) ↦ w + s • D(∇ G)(x) w + c τ • ∇ G x` is injective on the `w`
orthogonal to the gradient at `x`. -/
theorem exists_pos_forall_add_smul_gradient {S : Set E} (hG : ContDiff ℝ 2 G)
    (hS : IsCompact S) (h0 : ∀ x ∈ S, G x = 0) (hne : ∀ x ∈ S, fderiv ℝ G x ≠ 0) :
    ∃ ε > 0,
      (∀ x ∈ S, ∀ y ∈ S, ∀ s t : ℝ, |s| ≤ ε → |t| ≤ ε → x + s • ∇ G x = y + t • ∇ G y →
        x = y ∧ s = t) ∧
      ∀ x ∈ S, ∀ (s c : ℝ) (w : E) (τ : ℝ), |s| ≤ ε → c ≠ 0 → inner ℝ (∇ G x) w = 0 →
        w + s • fderiv ℝ (∇ G) x w + (c * τ) • ∇ G x = 0 → w = 0 ∧ τ = 0 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨1, one_pos, fun x hx => absurd hx (notMem_empty x),
      fun x hx => absurd hx (notMem_empty x)⟩
  set N : E → E := ∇ G with hNdef
  have hN : ContDiff ℝ 1 N := contDiff_gradient hG (by norm_num)
  have hNne : ∀ x ∈ S, N x ≠ 0 := by
    intro x hx h
    apply hne x hx
    rw [fderiv_eq_innerSL_gradient, ← hNdef, h, map_zero]
  -- a ball containing `S`, and the constants
  obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall (0 : E)
  set K : Set E := Metric.closedBall (0 : E) R with hKdef
  have hK : IsCompact K := isCompact_closedBall 0 R
  have hKc : Convex ℝ K := convex_closedBall 0 R
  obtain ⟨L, hL⟩ := hK.exists_bound_of_continuousOn
    (f := fun z => fderiv ℝ N z) (hN.continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn (f := N) hN.continuous.continuousOn
  obtain ⟨xm, hxm, hmin⟩ := hS.exists_isMinOn ⟨x₀, hx₀⟩
    (continuous_norm.comp hN.continuous).continuousOn
  set m : ℝ := ‖N xm‖ with hmdef
  have hm : 0 < m := norm_pos_iff.2 (hNne xm hxm)
  have hmle : ∀ x ∈ S, m ≤ ‖N x‖ := fun x hx => hmin hx
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL x₀ (hR hx₀))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x₀ hx₀)
  -- the gradient is Lipschitz on the ball
  have hLip : ∀ x ∈ K, ∀ y ∈ K, ‖N x - N y‖ ≤ L * ‖x - y‖ := fun x hx y hy =>
    hKc.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (hN.differentiable one_ne_zero z)) (fun z hz => hL z hz) hy hx
  -- the first order Taylor estimate on the ball
  have hT : ∀ x ∈ K, ∀ y ∈ K, |G x - G y - inner ℝ (N y) (x - y)| ≤ L * ‖x - y‖ * ‖x - y‖ := by
    intro x hx y hy
    set T : Set E := K ∩ Metric.closedBall y ‖x - y‖ with hTdef
    have hTc : Convex ℝ T := hKc.inter (convex_closedBall y _)
    have hxT : x ∈ T := ⟨hx, by rw [Metric.mem_closedBall, dist_eq_norm]⟩
    have hyT : y ∈ T := ⟨hy, by simp⟩
    have hder : ∀ z ∈ T, HasFDerivWithinAt (fun z => G z - inner ℝ (N y) z)
        (innerSL ℝ (N z - N y)) T z := by
      intro z _
      have h1 : HasFDerivAt G (innerSL ℝ (N z)) z := by
        rw [hNdef, ← fderiv_eq_innerSL_gradient]
        exact (hG.differentiable (by norm_num) z).hasFDerivAt
      have h2 : HasFDerivAt (fun z => inner ℝ (N y) z) (innerSL ℝ (N y)) z :=
        (innerSL ℝ (N y)).hasFDerivAt
      have h3 := h1.sub h2
      rw [← map_sub] at h3
      exact h3.hasFDerivWithinAt
    have hbound : ∀ z ∈ T, ‖innerSL ℝ (N z - N y)‖ ≤ L * ‖x - y‖ := by
      intro z hz
      rw [innerSL_apply_norm]
      refine (hLip z hz.1 y hy).trans (mul_le_mul_of_nonneg_left ?_ hL0)
      have := hz.2
      rwa [Metric.mem_closedBall, dist_eq_norm] at this
    have h := hTc.norm_image_sub_le_of_norm_hasFDerivWithin_le hder hbound hyT hxT
    rw [Real.norm_eq_abs] at h
    have e : G x - inner ℝ (N y) x - (G y - inner ℝ (N y) y) =
        G x - G y - inner ℝ (N y) (x - y) := by
      rw [inner_sub_right]
      ring
    rw [← e]
    exact h
  -- the size of the push
  set ε : ℝ := min (1 / (2 * L + 1)) (m ^ 2 / (6 * L * M ^ 2 + 1)) with hεdef
  have hden1 : 0 < 2 * L + 1 := by linarith
  have hden2 : 0 < 6 * L * M ^ 2 + 1 := by positivity
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hεL : 2 * (ε * L) < 1 := by
    have h1 : ε ≤ 1 / (2 * L + 1) := min_le_left _ _
    have h2 : ε * (2 * L + 1) ≤ 1 := by
      rw [le_div_iff₀ hden1] at h1
      exact h1
    nlinarith
  have hεm : 6 * ε * L * M ^ 2 < m ^ 2 := by
    have h1 : ε ≤ m ^ 2 / (6 * L * M ^ 2 + 1) := min_le_right _ _
    have h2 : ε * (6 * L * M ^ 2 + 1) ≤ m ^ 2 := by
      rw [le_div_iff₀ hden2] at h1
      exact h1
    nlinarith
  refine ⟨ε, hε, ?_, ?_⟩
  · -- injectivity
    intro x hx y hy s t hs ht h
    have hd1 : x - y = t • N y - s • N x := by
      rw [sub_eq_sub_iff_add_eq_add, h, add_comm]
    have hd2 : x - y = (t - s) • N y - s • (N x - N y) := by
      rw [hd1, sub_smul, smul_sub]
      abel
    set d : E := x - y with hddef
    have hNx : ‖N x‖ ≤ M := hM x hx
    have hNy : ‖N y‖ ≤ M := hM y hy
    have hNxy : ‖N x - N y‖ ≤ L * ‖d‖ := hLip x (hR hx) y (hR hy)
    -- the three bounds
    have b3 : ‖d‖ ≤ 2 * ε * M := by
      rw [hd1]
      calc ‖t • N y - s • N x‖ ≤ ‖t • N y‖ + ‖s • N x‖ := norm_sub_le _ _
        _ = |t| * ‖N y‖ + |s| * ‖N x‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs,
            Real.norm_eq_abs]
        _ ≤ ε * M + ε * M := add_le_add (mul_le_mul ht hNy (norm_nonneg _) hε.le)
            (mul_le_mul hs hNx (norm_nonneg _) hε.le)
        _ = 2 * ε * M := by ring
    have b1 : ‖d‖ ≤ |t - s| * M + ε * (L * ‖d‖) := by
      calc ‖d‖ = ‖(t - s) • N y - s • (N x - N y)‖ := by rw [← hd2]
        _ ≤ ‖(t - s) • N y‖ + ‖s • (N x - N y)‖ := norm_sub_le _ _
        _ = |t - s| * ‖N y‖ + |s| * ‖N x - N y‖ := by rw [norm_smul, norm_smul,
            Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ |t - s| * M + ε * (L * ‖d‖) := add_le_add
            (mul_le_mul_of_nonneg_left hNy (abs_nonneg _))
            (mul_le_mul hs hNxy (norm_nonneg _) hε.le)
    have b1' : ‖d‖ ≤ 2 * M * |t - s| := by
      have : ε * (L * ‖d‖) = (ε * L) * ‖d‖ := by ring
      nlinarith [norm_nonneg d]
    have hin : inner ℝ (N y) d = (t - s) * ‖N y‖ ^ 2 - s * inner ℝ (N y) (N x - N y) := by
      rw [hd2, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
    have hTd : |inner ℝ (N y) d| ≤ L * ‖d‖ * ‖d‖ := by
      have := hT x (hR hx) y (hR hy)
      rwa [h0 x hx, h0 y hy, sub_zero, zero_sub, abs_neg] at this
    have hcs : |inner ℝ (N y) (N x - N y)| ≤ M * (L * ‖d‖) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul hNy hNxy (norm_nonneg _) hM0)
    have b2 : |t - s| * m ^ 2 ≤ L * ‖d‖ * ‖d‖ + ε * (M * (L * ‖d‖)) := by
      have hmy : m ^ 2 ≤ ‖N y‖ ^ 2 := pow_le_pow_left₀ hm.le (hmle y hy) 2
      have e : (t - s) * ‖N y‖ ^ 2 = inner ℝ (N y) d + s * inner ℝ (N y) (N x - N y) := by
        rw [hin]
        ring
      calc |t - s| * m ^ 2 ≤ |t - s| * ‖N y‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hmy (abs_nonneg _)
        _ = |(t - s) * ‖N y‖ ^ 2| := by rw [abs_mul, abs_of_nonneg (sq_nonneg ‖N y‖)]
        _ = |inner ℝ (N y) d + s * inner ℝ (N y) (N x - N y)| := by rw [e]
        _ ≤ |inner ℝ (N y) d| + |s * inner ℝ (N y) (N x - N y)| := abs_add_le _ _
        _ = |inner ℝ (N y) d| + |s| * |inner ℝ (N y) (N x - N y)| := by rw [abs_mul]
        _ ≤ L * ‖d‖ * ‖d‖ + ε * (M * (L * ‖d‖)) := add_le_add hTd
            (mul_le_mul hs hcs (abs_nonneg _) hε.le)
    have key : |t - s| * m ^ 2 ≤ 6 * ε * L * M ^ 2 * |t - s| := by
      have hd0 : 0 ≤ ‖d‖ := norm_nonneg d
      have h1 : L * ‖d‖ * ‖d‖ ≤ L * (2 * ε * M) * ‖d‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b3 hL0) hd0
      have h2 : L * (2 * ε * M) * ‖d‖ + ε * (M * (L * ‖d‖)) = 3 * ε * L * M * ‖d‖ := by ring
      have h3 : 3 * ε * L * M * ‖d‖ ≤ 3 * ε * L * M * (2 * M * |t - s|) :=
        mul_le_mul_of_nonneg_left b1' (by positivity)
      have h4 : 3 * ε * L * M * (2 * M * |t - s|) = 6 * ε * L * M ^ 2 * |t - s| := by ring
      linarith
    have hts : |t - s| = 0 := by
      by_contra hne'
      have hpos : 0 < |t - s| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne')
      nlinarith
    have hst : s = t := by
      have := abs_eq_zero.1 hts
      linarith
    have hd : ‖d‖ ≤ 0 := by
      rw [hts, mul_zero] at b1'
      exact b1'
    exact ⟨sub_eq_zero.1 (norm_le_zero_iff.1 hd), hst⟩
  · -- injectivity of the derivative
    intro x hx s c w τ hs hc hw h
    have hA : ‖fderiv ℝ N x w‖ ≤ L * ‖w‖ :=
      ((fderiv ℝ N x).le_opNorm w).trans (mul_le_mul_of_nonneg_right (hL x (hR hx)) (norm_nonneg _))
    have hNx0 : 0 < ‖N x‖ := norm_pos_iff.2 (hNne x hx)
    have hin : s * inner ℝ (N x) (fderiv ℝ N x w) + c * τ * ‖N x‖ ^ 2 = 0 := by
      have := congrArg (fun v => inner ℝ (N x) v) h
      simp only [inner_add_right, real_inner_smul_right, inner_zero_right,
        real_inner_self_eq_norm_sq, hw, zero_add] at this
      exact this
    have h1 : |c * τ| * ‖N x‖ ≤ ε * (L * ‖w‖) := by
      have e : c * τ * ‖N x‖ ^ 2 = -(s * inner ℝ (N x) (fderiv ℝ N x w)) := by linarith
      have h2 : |c * τ| * ‖N x‖ ^ 2 ≤ ε * (‖N x‖ * (L * ‖w‖)) := by
        calc |c * τ| * ‖N x‖ ^ 2 = |c * τ * ‖N x‖ ^ 2| := by
              rw [abs_mul (c * τ) (‖N x‖ ^ 2), abs_of_nonneg (sq_nonneg ‖N x‖)]
          _ = |s| * |inner ℝ (N x) (fderiv ℝ N x w)| := by rw [e, abs_neg, abs_mul]
          _ ≤ ε * (‖N x‖ * (L * ‖w‖)) := mul_le_mul hs
              ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hA (norm_nonneg _)))
              (abs_nonneg _) hε.le
      have h3 : (|c * τ| * ‖N x‖) * ‖N x‖ ≤ (ε * (L * ‖w‖)) * ‖N x‖ := by
        calc (|c * τ| * ‖N x‖) * ‖N x‖ = |c * τ| * ‖N x‖ ^ 2 := by ring
          _ ≤ ε * (‖N x‖ * (L * ‖w‖)) := h2
          _ = (ε * (L * ‖w‖)) * ‖N x‖ := by ring
      exact le_of_mul_le_mul_right h3 hNx0
    have hw' : w = -(s • fderiv ℝ N x w) - (c * τ) • N x := by
      rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero, ← h]
      abel
    have h2 : ‖w‖ ≤ ε * (L * ‖w‖) + ε * (L * ‖w‖) := by
      calc ‖w‖ = ‖-(s • fderiv ℝ N x w) - (c * τ) • N x‖ := by rw [← hw']
        _ ≤ ‖-(s • fderiv ℝ N x w)‖ + ‖(c * τ) • N x‖ := norm_sub_le _ _
        _ = |s| * ‖fderiv ℝ N x w‖ + |c * τ| * ‖N x‖ := by
            rw [norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ ε * (L * ‖w‖) + ε * (L * ‖w‖) := add_le_add
            (mul_le_mul hs hA (norm_nonneg _) hε.le) h1
    have hw0 : w = 0 := by
      have h3 : ‖w‖ ≤ 0 := by nlinarith [norm_nonneg w]
      exact norm_le_zero_iff.1 h3
    refine ⟨hw0, ?_⟩
    rw [hw0, map_zero, smul_zero, zero_add, zero_add, smul_eq_zero] at h
    rcases h with h | h
    · exact (mul_eq_zero.1 h).resolve_left hc
    · exact absurd h (hNne x hx)

/-- The gradient push of `E × ℝ` to `E` along the gradient of `G`: the point `(x, t)` goes to
`x + δ arctan t • ∇ G x`, the point `x` moved by the multiple `δ arctan t` of the gradient at
`x`; the multiple stays below `δ π / 2` in absolute value. -/
def gradientPush (G : E → ℝ) (δ : ℝ) (q : E × ℝ) : E :=
  q.1 + (δ * Real.arctan q.2) • ∇ G q.1

/-- The gradient push along the gradient of a smooth function is smooth. -/
theorem contDiff_gradientPush (hG : ContDiff ℝ ∞ G) (δ : ℝ) :
    ContDiff ℝ ∞ (gradientPush G δ) :=
  contDiff_fst.add ((contDiff_const.mul (Real.contDiff_arctan.comp contDiff_snd)).smul
    ((contDiff_gradient hG (m := ∞) le_rfl).comp contDiff_fst))

/-- The derivative of the gradient push at `(x, t)` sends `(w, τ)` to
`w + δ arctan t • D(∇ G)(x) w + (δ / (1 + t²)) τ • ∇ G x`. -/
theorem fderiv_gradientPush_apply (hG : ContDiff ℝ 2 G) (δ : ℝ) (x : E) (t : ℝ) (w : E)
    (τ : ℝ) :
    fderiv ℝ (gradientPush G δ) (x, t) (w, τ) =
      w + (δ * Real.arctan t) • fderiv ℝ (∇ G) x w + (δ / (1 + t ^ 2) * τ) • ∇ G x := by
  have hN : ContDiff ℝ 1 (∇ G) := contDiff_gradient hG (by norm_num)
  have h1 : HasFDerivAt (fun q : E × ℝ => q.1) (ContinuousLinearMap.fst ℝ E ℝ) (x, t) :=
    hasFDerivAt_fst
  have h2a : HasFDerivAt (fun q : E × ℝ => q.2) (ContinuousLinearMap.snd ℝ E ℝ) (x, t) :=
    hasFDerivAt_snd
  have h2b : HasFDerivAt (Real.arctan ∘ fun q : E × ℝ => q.2)
      ((1 / (1 + t ^ 2)) • ContinuousLinearMap.snd ℝ E ℝ) (x, t) :=
    HasDerivAt.comp_hasFDerivAt (x, t) (Real.hasDerivAt_arctan t) h2a
  have h2 : HasFDerivAt (fun q : E × ℝ => δ * Real.arctan q.2)
      (δ • ((1 / (1 + t ^ 2)) • ContinuousLinearMap.snd ℝ E ℝ)) (x, t) :=
    h2b.const_mul δ
  have h3 : HasFDerivAt ((∇ G) ∘ fun q : E × ℝ => q.1)
      ((fderiv ℝ (∇ G) x).comp (ContinuousLinearMap.fst ℝ E ℝ)) (x, t) :=
    HasFDerivAt.comp (x, t) (hN.differentiable one_ne_zero x).hasFDerivAt h1
  have h4 : HasFDerivAt (gradientPush G δ)
      (ContinuousLinearMap.fst ℝ E ℝ +
        ((δ * Real.arctan t) • (fderiv ℝ (∇ G) x).comp (ContinuousLinearMap.fst ℝ E ℝ) +
          (δ • ((1 / (1 + t ^ 2)) • ContinuousLinearMap.snd ℝ E ℝ)).smulRight (∇ G x)))
      (x, t) :=
    h1.add (h2.smul h3)
  rw [h4.fderiv]
  have e : δ * (1 / (1 + t ^ 2) * τ) = δ / (1 + t ^ 2) * τ := by ring
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  rw [e, add_assoc]

/-- **The gradient push is a two-sided collar.**  Let `G` be of class `C²`, and `S` a compact
set on which `G` vanishes and its derivative does not.  For some `δ > 0` the gradient push
`(x, t) ↦ x + δ arctan t • ∇ G x` is injective on `S × ℝ`, and at every point of `S × ℝ` its
derivative is injective on the vectors `(w, τ)` with `w` orthogonal to the gradient. -/
theorem exists_pos_injOn_gradientPush {S : Set E} (hG : ContDiff ℝ 2 G) (hS : IsCompact S)
    (h0 : ∀ x ∈ S, G x = 0) (hne : ∀ x ∈ S, fderiv ℝ G x ≠ 0) :
    ∃ δ > 0, InjOn (gradientPush G δ) (S ×ˢ (univ : Set ℝ)) ∧
      ∀ x ∈ S, ∀ (t : ℝ) (w : E) (τ : ℝ), inner ℝ (∇ G x) w = 0 →
        fderiv ℝ (gradientPush G δ) (x, t) (w, τ) = 0 → w = 0 ∧ τ = 0 := by
  obtain ⟨ε, hε, hinj, hder⟩ := exists_pos_forall_add_smul_gradient hG hS h0 hne
  have hsmall : ∀ t : ℝ, |ε / 2 * Real.arctan t| ≤ ε := by
    intro t
    have h1 : |Real.arctan t| ≤ 2 := by
      rw [abs_le]
      have := Real.arctan_lt_pi_div_two t
      have := Real.neg_pi_div_two_lt_arctan t
      have := Real.pi_le_four
      constructor <;> linarith
    rw [abs_mul, abs_of_pos (half_pos hε)]
    nlinarith
  refine ⟨ε / 2, half_pos hε, ?_, ?_⟩
  · rintro ⟨x, t⟩ ⟨hx, -⟩ ⟨y, u⟩ ⟨hy, -⟩ h
    obtain ⟨hxy, htu⟩ := hinj x hx y hy _ _ (hsmall t) (hsmall u) h
    have h2 : Real.arctan t = Real.arctan u :=
      mul_left_cancel₀ (half_pos hε).ne' htu
    rw [hxy, Real.arctan_injective h2]
  · intro x hx t w τ hw h
    rw [fderiv_gradientPush_apply hG] at h
    exact hder x hx _ _ w τ (hsmall t) (div_pos (half_pos hε) (by positivity)).ne' hw h

end Manifold
