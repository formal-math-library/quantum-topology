/-
Transports and variations with a parallel imaginary unit.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Span.Primitive
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Span.TransportLimit

/-!
# Transports with a parallel imaginary unit

Let the imaginary unit `n` be parallel for `A`, `d n = n A - A n`.  The transports of `A` carry it
along, so those round loops at a point commute with its value there.  The variations along forms
which commute or anticommute with `n` do so with that value, and multiplying the form by `n`
multiplies the variation by it.

## Main results

* `FarTopology.InstantonClosed.parallel_mul_curveTransport`: the transports carry `n`.
* `FarTopology.InstantonClosed.parallel_mul_curveVariation`: the parts of the variations.
* `FarTopology.InstantonClosed.curveVariation_parallel_mul`: the variation along `n b`.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

/-- A quaternion that commutes with an imaginary unit is a combination of `1` and the unit. -/
theorem eq_coe_re_add_inner_smul_of_commute {q n : ℍ[ℝ]} (hn : n.re = 0) (hn1 : ‖n‖ = 1)
    (h : q * n = n * q) : q = (q.re : ℍ[ℝ]) + ⟪q, n⟫ • n := by
  have h1 := congrArg (fun q : ℍ[ℝ] => q.imI) h
  have h2 := congrArg (fun q : ℍ[ℝ] => q.imJ) h
  have h3 := congrArg (fun q : ℍ[ℝ] => q.imK) h
  simp only [Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, hn] at h1 h2 h3
  have hN := Quaternion.normSq_eq_norm_mul_self n
  rw [Quaternion.normSq_def', hn1, hn] at hN
  have hi : ⟪q, n⟫ = q.imI * n.imI + q.imJ * n.imJ + q.imK * n.imK := by
    simp [Quaternion.inner_def, hn]
  rw [hi]
  ext
  · simp [hn]
  · simp; linear_combination (-q.imI) * hN + (n.imJ / 2) * h3 - (n.imK / 2) * h2
  · simp; linear_combination (-q.imJ) * hN + (n.imK / 2) * h1 - (n.imI / 2) * h3
  · simp; linear_combination (-q.imK) * hN + (n.imI / 2) * h2 - (n.imJ / 2) * h1

/-- An imaginary unit squares to `-1`. -/
theorem unit_mul_self {n : ℍ[ℝ]} (hn : n.re = 0) (hn1 : ‖n‖ = 1) : n * n = -1 := by
  rw [← (LinearTransport.star_mul_self_of_norm_eq_one hn1).1, Quaternion.star_eq_neg.2 hn, neg_mul,
    neg_neg]

/-- The real part of a product does not see the order. -/
theorem re_mul_swap (p q : ℍ[ℝ]) : (p * q).re = (q * p).re := by
  rw [Quaternion.re_mul, Quaternion.re_mul]
  ring

/-- An element anticommuting with an imaginary unit `n` which is orthogonal to `x` and `n x`, for
one such `x ≠ 0`, vanishes. -/
theorem eq_zero_of_anticommute_orthogonal {n x d : ℍ[ℝ]} (hn : n.re = 0) (hn1 : ‖n‖ = 1)
    (hx : n * x = -(x * n)) (hd : n * d = -(d * n)) (hx0 : x ≠ 0) (h1 : ⟪d, x⟫ = 0)
    (h2 : ⟪d, n * x⟫ = 0) : d = 0 := by
  have hsn : star n = -n := Quaternion.star_eq_neg.2 hn
  have hxs : n * star x = -(star x * n) := by
    have h := congrArg star hx
    simp only [StarMul.star_mul, star_neg, hsn, mul_neg, neg_mul, neg_neg] at h
    exact h.symm
  have hc : d * star x * n = n * (d * star x) := by
    rw [mul_assoc, ← mul_assoc n d, hd, neg_mul, mul_assoc d n, hxs, mul_neg, neg_neg]
  have hq := eq_coe_re_add_inner_smul_of_commute hn hn1 hc
  have hre : (d * star x).re = 0 := by simpa [Quaternion.inner_def] using h1
  have hin : ⟪d * star x, n⟫ = 0 := by
    have h3 : (d * star (n * x)).re = 0 := by simpa [Quaternion.inner_def] using h2
    simpa [Quaternion.inner_def, StarMul.star_mul, mul_assoc] using h3
  rw [hre, hin, zero_smul, add_zero, Quaternion.coe_zero, mul_eq_zero, star_eq_zero] at hq
  exact hq.resolve_right hx0

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)
  {A b : Form M} {n : M → ℍ[ℝ]} {c : ℝ → M}

/-- The derivative of a function along a curve by its derivatives along the frame. -/
theorem hasDerivAt_comp_frameSpeed {f : M → ℍ[ℝ]} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f)
    (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c) (τ : ℝ) :
    HasDerivAt (fun r => f (c r)) (∑ a, frameSpeed e c τ 1 a • e.deriv a f (c τ)) τ := by
  have hd : DifferentiableAt ℝ (fun r => f (c r)) τ :=
    ((contMDiff_iff_contDiff.1 (hf.comp hc)).differentiable (by simp)) τ
  refine hd.hasDerivAt.congr_deriv ?_
  rw [← fderiv_apply_one_eq_deriv]
  exact Manifold.fderiv_comp_eq_sum_coeff e.isFrame ((hc τ).mdifferentiableAt (by simp))
    ((hf (c τ)).mdifferentiableAt (by simp)) 1

variable (hA : IsConnection A) (hn : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ n)
  (hd : ∀ k x, e.deriv k n x = n x * A k x - A k x * n x)
  (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c)

include hA hn hd hc

/-- **The transports carry a parallel field along.** -/
theorem parallel_mul_curveTransport (τ : ℝ) :
    n (c τ) * curveTransport e A c τ = curveTransport e A c τ * n (c 0) := by
  have h := eq_curveTransport_mul e hc hA convex_univ (mem_univ 0)
    (u := fun r => n (c r) * curveTransport e A c r) (fun r _ => by
      refine (((hasDerivAt_comp_frameSpeed e hn hc r).mul
        (hasDerivAt_curveTransport e hc hA r)).congr_deriv ?_).hasDerivWithinAt
      have hs : ∑ a, frameSpeed e c r 1 a • e.deriv a n (c r) =
          n (c r) * alongCurve e A c r - alongCurve e A c r * n (c r) := by
        simp only [alongCurve_eq_frameSpeed, hd, smul_sub, Finset.sum_sub_distrib, Finset.mul_sum,
          Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
      rw [hs]
      noncomm_ring) (mem_univ τ)
  simpa [curveTransport_zero e hc hA] using h

variable (hn0 : ∀ x, (n x).re = 0)

include hn0

/-- The conjugate transports carry it back. -/
theorem star_curveTransport_mul_parallel (τ : ℝ) :
    star (curveTransport e A c τ) * n (c τ) = n (c 0) * star (curveTransport e A c τ) := by
  have h := congrArg star (parallel_mul_curveTransport e hA hn hd hc τ)
  simpa [StarMul.star_mul, Quaternion.star_eq_neg.2 (hn0 _)] using h

/-- A form commuting or anticommuting with a parallel unit has such variations. -/
theorem parallel_mul_curveVariation (hb' : IsConnection b) {s : ℝ}
    (hb : ∀ a x, n x * b a x = s • (b a x * n x))
    (τ : ℝ) : n (c 0) * curveVariation e A b c τ = s • (curveVariation e A b c τ * n (c 0)) := by
  have hal : ∀ σ, n (c σ) * alongCurve e b c σ = s • (alongCurve e b c σ * n (c σ)) := fun σ => by
    simp only [alongCurve_eq_frameSpeed, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum,
      mul_smul_comm, smul_mul_assoc, hb, smul_comm s]
  simp only [curveVariation]
  rw [← intervalIntegral.integral_const_mul, show (∫ σ in (0 : ℝ)..τ,
      star (curveTransport e A c σ) * alongCurve e b c σ * curveTransport e A c σ) * n (c 0) =
    ∫ σ in (0 : ℝ)..τ, star (curveTransport e A c σ) * alongCurve e b c σ *
      curveTransport e A c σ * n (c 0) from (((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip
        (n (c 0))).intervalIntegral_comp_comm
          ((continuous_variationIntegrand e hc hA hb').intervalIntegrable _ _)).symm,
    ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun σ _ => ?_
  rw [← mul_assoc, ← mul_assoc, ← star_curveTransport_mul_parallel e hA hn hd hc hn0 σ,
    mul_assoc (star _) (n (c σ)), hal σ]
  simp only [mul_smul_comm, smul_mul_assoc, mul_assoc,
    parallel_mul_curveTransport e hA hn hd hc σ]

/-- **The variation along `n b`.** -/
theorem curveVariation_parallel_mul (τ : ℝ) :
    curveVariation e A (fun a x => n x * b a x) c τ = n (c 0) * curveVariation e A b c τ := by
  simp only [curveVariation]
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun σ _ => ?_
  have hal : alongCurve e (fun a x => n x * b a x) c σ = n (c σ) * alongCurve e b c σ := by
    simp only [alongCurve_eq_frameSpeed, Finset.mul_sum, mul_smul_comm]
  rw [hal, ← mul_assoc, star_curveTransport_mul_parallel e hA hn hd hc hn0 σ]
  simp only [mul_assoc]

end FarTopology.InstantonClosed
