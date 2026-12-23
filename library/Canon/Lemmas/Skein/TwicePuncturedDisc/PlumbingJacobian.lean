/-
The Jacobian of the folded elliptic map of the cylinder onto the plane, and of the two formulas of
the plumbing immersion of the punctured torus written with it.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlumbingDescent

/-!
# The Jacobian of the folded map of the cylinder

The plumbing embedding of the thickened punctured torus in the thickened twice-punctured disc is
written with the map of the cylinder onto the plane

`(μ, θ) ↦ (10/3 · N μ · sin θ / N (sin θ), 10/3 · N μ · μ · cos θ / N (sin θ))`,
`N x = √(1 + 16/9 x²)`,

which sends the curve `μ = sin θ` to the figure-eight curve.  This file computes its Jacobian,
which is negative away from the two branch points `μ = 0`, `cos θ = 0`, and deduces that the two
formulas of the immersion have positive Jacobian in the coordinates `(u, v)` of the plane:

* on the band around the figure-eight curve, `θ = 2πu + b + π sh (v - v₀)` and
  `μ = sin θ + a sin (π (v - v₀))`, for any shear `sh`;
* on the bridge, `θ = (2πu + b) T v` and `μ = sin (2πu + b) - a cos (π (v - v₁))`, for a turning
  function `T`.

The statements are in coordinates: the folded map is any map `G` to the Euclidean plane with the
two coordinate functions above, and the immersion any map that agrees near the point with `G` in
the coordinates of the band or of the bridge.

## Main results

* `Skein.TwicePuncturedDisc.Plumbing.det_fderiv_fold`: the Jacobian of the folded map.
* `Skein.TwicePuncturedDisc.Plumbing.det_fderiv_fold_neg`: it is negative away from the branch
  points.
* `Skein.TwicePuncturedDisc.Plumbing.det_fderiv_band_pos`,
  `Skein.TwicePuncturedDisc.Plumbing.det_fderiv_bridge_pos`: the Jacobian of the immersion is
  positive on the band and on the bridge.
-/

open Real Filter
open scoped Topology

noncomputable section

namespace Skein.TwicePuncturedDisc.Plumbing

/-- The derivative of `x ↦ √(1 + 16/9 x²)`. -/
theorem hasDerivAt_sqrt_one_add_sq (x : ℝ) :
    HasDerivAt (fun x : ℝ => √(1 + 16 / 9 * x ^ 2)) (16 / 9 * x / √(1 + 16 / 9 * x ^ 2)) x := by
  have h0 : (1 : ℝ) + 16 / 9 * x ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun x : ℝ => 1 + 16 / 9 * x ^ 2) (16 / 9 * (2 * x)) x := by
    simpa using ((hasDerivAt_pow 2 x).const_mul (16 / 9 : ℝ)).const_add 1
  refine (h1.sqrt h0).congr_deriv ?_
  ring

/-- The derivative of `θ ↦ sin θ / √(1 + 16/9 sin² θ)`. -/
theorem hasDerivAt_sin_div_sqrt (θ : ℝ) :
    HasDerivAt (fun θ : ℝ => sin θ / √(1 + 16 / 9 * sin θ ^ 2))
      (cos θ / √(1 + 16 / 9 * sin θ ^ 2) ^ 3) θ := by
  have h0 : (0 : ℝ) < 1 + 16 / 9 * sin θ ^ 2 := by positivity
  have hn : √(1 + 16 / 9 * sin θ ^ 2) ≠ 0 := (sqrt_pos.2 h0).ne'
  have hsq : √(1 + 16 / 9 * sin θ ^ 2) ^ 2 = 1 + 16 / 9 * sin θ ^ 2 := sq_sqrt h0.le
  have h1 : HasDerivAt (fun θ : ℝ => √(1 + 16 / 9 * sin θ ^ 2))
      (16 / 9 * sin θ / √(1 + 16 / 9 * sin θ ^ 2) * cos θ) θ :=
    (hasDerivAt_sqrt_one_add_sq (sin θ)).comp θ (hasDerivAt_sin θ)
  have h2 : HasDerivAt (fun θ : ℝ => sin θ / √(1 + 16 / 9 * sin θ ^ 2)) _ θ :=
    (hasDerivAt_sin θ).div h1 hn
  refine h2.congr_deriv ?_
  generalize √(1 + 16 / 9 * sin θ ^ 2) = n at hn hsq
  field_simp
  linear_combination 9 * cos θ * hsq

/-- The derivative of `θ ↦ cos θ / √(1 + 16/9 sin² θ)`. -/
theorem hasDerivAt_cos_div_sqrt (θ : ℝ) :
    HasDerivAt (fun θ : ℝ => cos θ / √(1 + 16 / 9 * sin θ ^ 2))
      (-(25 / 9 * sin θ) / √(1 + 16 / 9 * sin θ ^ 2) ^ 3) θ := by
  have h0 : (0 : ℝ) < 1 + 16 / 9 * sin θ ^ 2 := by positivity
  have hn : √(1 + 16 / 9 * sin θ ^ 2) ≠ 0 := (sqrt_pos.2 h0).ne'
  have hsq : √(1 + 16 / 9 * sin θ ^ 2) ^ 2 = 1 + 16 / 9 * sin θ ^ 2 := sq_sqrt h0.le
  have h1 : HasDerivAt (fun θ : ℝ => √(1 + 16 / 9 * sin θ ^ 2))
      (16 / 9 * sin θ / √(1 + 16 / 9 * sin θ ^ 2) * cos θ) θ :=
    (hasDerivAt_sqrt_one_add_sq (sin θ)).comp θ (hasDerivAt_sin θ)
  have h2 : HasDerivAt (fun θ : ℝ => cos θ / √(1 + 16 / 9 * sin θ ^ 2)) _ θ :=
    (hasDerivAt_cos θ).div h1 hn
  refine h2.congr_deriv ?_
  generalize √(1 + 16 / 9 * sin θ ^ 2) = n at hn hsq
  field_simp
  linear_combination (-9 * sin θ) * hsq - 16 * sin θ * cos_sq_add_sin_sq θ

/-- The derivative of a product of a function of the first coordinate and a function of the
second. -/
theorem hasFDerivAt_mul_fst_snd {A B : ℝ → ℝ} {A' B' : ℝ} {p : ℝ × ℝ}
    (hA : HasDerivAt A A' p.1) (hB : HasDerivAt B B' p.2) :
    HasFDerivAt (fun q : ℝ × ℝ => A q.1 * B q.2)
      (A p.1 • B' • ContinuousLinearMap.snd ℝ ℝ ℝ + B p.2 • A' • ContinuousLinearMap.fst ℝ ℝ ℝ)
      p :=
  (hA.comp_hasFDerivAt p hasFDerivAt_fst).mul (hB.comp_hasFDerivAt p hasFDerivAt_snd)


/-- The algebraic identity behind the Jacobian of the folded map: with `N² = 1 + 16/9 μ²`,
`n² = 1 + 16/9 s²` and `c² + s² = 1`, the determinant of the four partial derivatives is
`-100/9 (16/9 μ² n² + N² c²) / n⁴`. -/
theorem jacobian_identity {N n μ s c : ℝ} (hN0 : N ≠ 0) (hn0 : n ≠ 0)
    (hN : N ^ 2 = 1 + 16 / 9 * μ ^ 2) (hn : n ^ 2 = 1 + 16 / 9 * s ^ 2) (hsc : c ^ 2 + s ^ 2 = 1) :
    s / n * (10 / 3 * (16 / 9 * μ / N)) * (10 / 3 * N * μ * (-(25 / 9 * s) / n ^ 3)) -
        c / n * (10 / 3 * (16 / 9 * μ / N) * μ + 10 / 3 * N * 1) * (10 / 3 * N * (c / n ^ 3)) =
      -(100 / 9 * (16 / 9 * μ ^ 2 * (1 + 16 / 9 * s ^ 2) + (1 + 16 / 9 * μ ^ 2) * c ^ 2) /
        (1 + 16 / 9 * s ^ 2) ^ 2) := by
  rw [← hn, ← hN]
  field_simp
  linear_combination 14400 * μ ^ 2 * hn - 14400 * μ ^ 2 * hsc

/-- A coordinate of the derivative of a differentiable map to the Euclidean plane is the
derivative of the coordinate. -/
theorem fderiv_apply_coord {G : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {p : ℝ × ℝ}
    (hG : DifferentiableAt ℝ G p) (v : ℝ × ℝ) (i : Fin 2) :
    fderiv ℝ G p v i = fderiv ℝ (fun q => G q i) p v := by
  have h := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp p hG.hasFDerivAt).fderiv
  have h' : (fun q => G q i) = ⇑(EuclideanSpace.proj (𝕜 := ℝ) i) ∘ G := rfl
  rw [h', h]
  rfl

/-- **The Jacobian of the folded map.**  The map
`(μ, θ) ↦ (10/3 · N μ · sin θ / N (sin θ), 10/3 · N μ · μ · cos θ / N (sin θ))`,
`N x = √(1 + 16/9 x²)`, is differentiable and its Jacobian at `(μ, θ)` is
`-100/9 (16/9 μ² N (sin θ)² + N μ² cos² θ) / N (sin θ)⁴`. -/
theorem det_fderiv_fold {G : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)}
    (h0 : ∀ p, G p 0 =
      10 / 3 * √(1 + 16 / 9 * p.1 ^ 2) * sin p.2 / √(1 + 16 / 9 * sin p.2 ^ 2))
    (h1 : ∀ p, G p 1 =
      10 / 3 * √(1 + 16 / 9 * p.1 ^ 2) * p.1 * cos p.2 / √(1 + 16 / 9 * sin p.2 ^ 2))
    (p : ℝ × ℝ) :
    DifferentiableAt ℝ G p ∧
      fderiv ℝ G p (1, 0) 0 * fderiv ℝ G p (0, 1) 1 -
          fderiv ℝ G p (1, 0) 1 * fderiv ℝ G p (0, 1) 0 =
        -(100 / 9 * (16 / 9 * p.1 ^ 2 * (1 + 16 / 9 * sin p.2 ^ 2) +
            (1 + 16 / 9 * p.1 ^ 2) * cos p.2 ^ 2) / (1 + 16 / 9 * sin p.2 ^ 2) ^ 2) := by
  obtain ⟨μ, θ⟩ := p
  have hA0 : HasDerivAt (fun x : ℝ => 10 / 3 * √(1 + 16 / 9 * x ^ 2))
      (10 / 3 * (16 / 9 * μ / √(1 + 16 / 9 * μ ^ 2))) μ :=
    (hasDerivAt_sqrt_one_add_sq μ).const_mul _
  have hA1 : HasDerivAt (fun x : ℝ => 10 / 3 * √(1 + 16 / 9 * x ^ 2) * x)
      (10 / 3 * (16 / 9 * μ / √(1 + 16 / 9 * μ ^ 2)) * μ + 10 / 3 * √(1 + 16 / 9 * μ ^ 2) * 1) μ :=
    hA0.mul (hasDerivAt_id μ)
  have hX' := hasFDerivAt_mul_fst_snd (p := (μ, θ)) hA0 (hasDerivAt_sin_div_sqrt θ)
  have hY' := hasFDerivAt_mul_fst_snd (p := (μ, θ)) hA1 (hasDerivAt_cos_div_sqrt θ)
  have hX := hX'.congr_of_eventuallyEq (f₁ := fun q : ℝ × ℝ => (G q 0 : ℝ))
    (Eventually.of_forall fun q => by simp only [h0]; ring)
  have hY := hY'.congr_of_eventuallyEq (f₁ := fun q : ℝ × ℝ => (G q 1 : ℝ))
    (Eventually.of_forall fun q => by simp only [h1]; ring)
  have hG : DifferentiableAt ℝ G (μ, θ) := by
    refine differentiableAt_euclidean.2 fun i => ?_
    fin_cases i
    · exact hX.differentiableAt
    · exact hY.differentiableAt
  refine ⟨hG, ?_⟩
  rw [fderiv_apply_coord hG, fderiv_apply_coord hG, fderiv_apply_coord hG, fderiv_apply_coord hG,
    hX.fderiv, hY.fderiv]
  have hN0 : √(1 + 16 / 9 * μ ^ 2) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
  have hn0 : √(1 + 16 / 9 * sin θ ^ 2) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
  have hN : √(1 + 16 / 9 * μ ^ 2) ^ 2 = 1 + 16 / 9 * μ ^ 2 := sq_sqrt (by positivity)
  have hn : √(1 + 16 / 9 * sin θ ^ 2) ^ 2 = 1 + 16 / 9 * sin θ ^ 2 := sq_sqrt (by positivity)
  simp only [_root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, mul_zero, mul_one,
    zero_add, add_zero]
  rw [← jacobian_identity hN0 hn0 hN hn (cos_sq_add_sin_sq θ)]
  ring

/-- The coordinates `(μ, θ)` on the band around the figure-eight curve, as functions of the
coordinates `(u, v)` of the plane: `θ = 2πu + b + π sh (v - v₀)` and
`μ = sin θ + a sin (π (v - v₀))`.  The determinant of the derivative is
`-2π² a cos (π (v - v₀))`, whatever the shear `sh`. -/
theorem exists_hasFDerivAt_bandChart {sh : ℝ → ℝ} {sh' : ℝ} (a b v₀ : ℝ) (q : ℝ × ℝ)
    (hsh : HasDerivAt sh sh' (q.2 - v₀)) :
    ∃ D : ℝ × ℝ →L[ℝ] ℝ × ℝ,
      HasFDerivAt (fun q : ℝ × ℝ => (sin (2 * π * q.1 + b + π * sh (q.2 - v₀)) +
        a * sin (π * (q.2 - v₀)), 2 * π * q.1 + b + π * sh (q.2 - v₀))) D q ∧
      LinearMap.det (D : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = -(2 * π ^ 2 * a * cos (π * (q.2 - v₀))) := by
  have hv : HasFDerivAt (fun q : ℝ × ℝ => q.2 - v₀) (ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    hasFDerivAt_snd.sub_const v₀
  have hθ : HasFDerivAt (fun q : ℝ × ℝ => 2 * π * q.1 + b + π * sh (q.2 - v₀))
      ((2 * π) • ContinuousLinearMap.fst ℝ ℝ ℝ + π • sh' • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    ((hasFDerivAt_fst.const_mul (2 * π)).add_const b).add
      ((hsh.comp_hasFDerivAt q hv).const_mul π)
  have hμ := ((hasDerivAt_sin _).comp_hasFDerivAt q hθ).add
    (((hasDerivAt_sin _).comp_hasFDerivAt q (hv.const_mul π)).const_mul a)
  refine ⟨_, hμ.prodMk hθ, ?_⟩
  rw [det_plane]
  simp only [ContinuousLinearMap.prod_apply, _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, mul_zero, mul_one,
    zero_add, add_zero]
  ring

/-- The coordinates `(μ, θ)` on the bridge, as functions of the coordinates `(u, v)` of the
plane: `θ = (2πu + b) T v` and `μ = sin (2πu + b) - a cos (π (v - v₁))`, with the determinant of
the derivative. -/
theorem exists_hasFDerivAt_bridgeChart {T : ℝ → ℝ} {T' : ℝ} (a b v₁ : ℝ) (q : ℝ × ℝ)
    (hT : HasDerivAt T T' q.2) :
    ∃ D : ℝ × ℝ →L[ℝ] ℝ × ℝ,
      HasFDerivAt (fun q : ℝ × ℝ => (sin (2 * π * q.1 + b) - a * cos (π * (q.2 - v₁)),
        (2 * π * q.1 + b) * T q.2)) D q ∧
      LinearMap.det (D : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) =
        2 * π * cos (2 * π * q.1 + b) * ((2 * π * q.1 + b) * T') -
          2 * π ^ 2 * a * (T q.2 * sin (π * (q.2 - v₁))) := by
  have hv : HasFDerivAt (fun q : ℝ × ℝ => q.2 - v₁) (ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    hasFDerivAt_snd.sub_const v₁
  have hb : HasFDerivAt (fun q : ℝ × ℝ => 2 * π * q.1 + b)
      ((2 * π) • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    (hasFDerivAt_fst.const_mul (2 * π)).add_const b
  have hθ := hb.mul (hT.comp_hasFDerivAt q hasFDerivAt_snd)
  have hμ := ((hasDerivAt_sin _).comp_hasFDerivAt q hb).sub
    (((hasDerivAt_cos _).comp_hasFDerivAt q (hv.const_mul π)).const_mul a)
  refine ⟨_, hμ.prodMk hθ, ?_⟩
  rw [det_plane]
  simp only [ContinuousLinearMap.prod_apply, _root_.add_apply, _root_.smul_apply,
    _root_.sub_apply, Function.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, mul_zero, mul_one,
    zero_add, add_zero]
  ring

/-- The Jacobian of the folded map is negative away from the two branch points `μ = 0`,
`cos θ = 0`. -/
theorem det_fderiv_fold_neg {G : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)}
    (h0 : ∀ p, G p 0 =
      10 / 3 * √(1 + 16 / 9 * p.1 ^ 2) * sin p.2 / √(1 + 16 / 9 * sin p.2 ^ 2))
    (h1 : ∀ p, G p 1 =
      10 / 3 * √(1 + 16 / 9 * p.1 ^ 2) * p.1 * cos p.2 / √(1 + 16 / 9 * sin p.2 ^ 2))
    {p : ℝ × ℝ} (hp : p.1 ≠ 0 ∨ cos p.2 ≠ 0) :
    fderiv ℝ G p (1, 0) 0 * fderiv ℝ G p (0, 1) 1 -
      fderiv ℝ G p (1, 0) 1 * fderiv ℝ G p (0, 1) 0 < 0 := by
  rw [(det_fderiv_fold h0 h1 p).2, neg_neg_iff_pos]
  have h2 : (0 : ℝ) < 1 + 16 / 9 * sin p.2 ^ 2 := by positivity
  have h3 : (0 : ℝ) < 1 + 16 / 9 * p.1 ^ 2 := by positivity
  have h4 : 0 < 16 / 9 * p.1 ^ 2 * (1 + 16 / 9 * sin p.2 ^ 2) +
      (1 + 16 / 9 * p.1 ^ 2) * cos p.2 ^ 2 := by
    rcases hp with hp | hp
    · have : 0 < p.1 ^ 2 := by positivity
      positivity
    · have : 0 < cos p.2 ^ 2 := by positivity
      positivity
  positivity

/-- **The Jacobian on the band.**  A map which near the point `(u, v)` of the plane is the folded
map in the coordinates `θ = 2πu + b + π sh (v - v₀)`, `μ = sin θ + a sin (π (v - v₀))`, with
`0 < a < 1`, has positive Jacobian at `(u, v)` when `cos (π (v - v₀)) > 0`. -/
theorem det_fderiv_band_pos {F G : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)}
    (h0 : ∀ p, G p 0 =
      10 / 3 * √(1 + 16 / 9 * p.1 ^ 2) * sin p.2 / √(1 + 16 / 9 * sin p.2 ^ 2))
    (h1 : ∀ p, G p 1 =
      10 / 3 * √(1 + 16 / 9 * p.1 ^ 2) * p.1 * cos p.2 / √(1 + 16 / 9 * sin p.2 ^ 2))
    {sh : ℝ → ℝ} {sh' a b v₀ : ℝ} {q : ℝ × ℝ} (hsh : HasDerivAt sh sh' (q.2 - v₀))
    (ha : 0 < a) (ha1 : a < 1) (hv : 0 < cos (π * (q.2 - v₀)))
    (hF : F =ᶠ[𝓝 q] fun q => G (sin (2 * π * q.1 + b + π * sh (q.2 - v₀)) +
      a * sin (π * (q.2 - v₀)), 2 * π * q.1 + b + π * sh (q.2 - v₀))) :
    0 < fderiv ℝ F q (1, 0) 0 * fderiv ℝ F q (0, 1) 1 -
      fderiv ℝ F q (1, 0) 1 * fderiv ℝ F q (0, 1) 0 := by
  obtain ⟨D, hD, hdet⟩ := exists_hasFDerivAt_bandChart a b v₀ q hsh
  rw [hF.fderiv_eq]
  have h := det_fderiv_comp (G := G) (det_fderiv_fold h0 h1 _).1 hD
  rw [Function.comp_def] at h
  rw [h, hdet]
  refine mul_pos_of_neg_of_neg (det_fderiv_fold_neg h0 h1 ?_) ?_
  · -- not a branch point: where the cosine vanishes the sine is `±1` and `μ ≠ 0`
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    obtain ⟨hμ, hc⟩ := hcon
    simp only at hμ hc
    have hs := sin_sq_add_cos_sq (2 * π * q.1 + b + π * sh (q.2 - v₀))
    rw [hc] at hs
    have hs1 : sin (π * (q.2 - v₀)) ^ 2 ≤ 1 := sin_sq_le_one _
    have ha2 : a ^ 2 < 1 := by nlinarith
    have hx : (a * sin (π * (q.2 - v₀))) ^ 2 < 1 := by
      rw [mul_pow]
      nlinarith [sq_nonneg a, sq_nonneg (sin (π * (q.2 - v₀)))]
    have hS : sin (2 * π * q.1 + b + π * sh (q.2 - v₀)) = -(a * sin (π * (q.2 - v₀))) := by
      linarith
    rw [hS] at hs
    nlinarith
  · have := pi_pos
    rw [neg_neg_iff_pos]
    positivity

/-- **The Jacobian on the bridge.**  A map which near the point `(u, v)` of the plane is the
folded map in the coordinates `θ = (2πu + b) T v`, `μ = sin (2πu + b) - a cos (π (v - v₁))`,
with `a > 0` and `0 < 2πu + b < π / 2`, has positive Jacobian at `(u, v)` when
`cos (π (v - v₁)) ≤ 0`, the derivative of `T` at `v` is at most `0`,
`T v sin (π (v - v₁)) ≥ 0`, and one of the last two inequalities is strict. -/
theorem det_fderiv_bridge_pos {F G : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)}
    (h0 : ∀ p, G p 0 =
      10 / 3 * √(1 + 16 / 9 * p.1 ^ 2) * sin p.2 / √(1 + 16 / 9 * sin p.2 ^ 2))
    (h1 : ∀ p, G p 1 =
      10 / 3 * √(1 + 16 / 9 * p.1 ^ 2) * p.1 * cos p.2 / √(1 + 16 / 9 * sin p.2 ^ 2))
    {T : ℝ → ℝ} {T' a b v₁ : ℝ} {q : ℝ × ℝ} (hT : HasDerivAt T T' q.2) (ha : 0 < a)
    (hb0 : 0 < 2 * π * q.1 + b) (hb1 : 2 * π * q.1 + b < π / 2)
    (hcos : cos (π * (q.2 - v₁)) ≤ 0) (hT' : T' ≤ 0)
    (hTs : 0 ≤ T q.2 * sin (π * (q.2 - v₁)))
    (hne : T' < 0 ∨ 0 < T q.2 * sin (π * (q.2 - v₁)))
    (hF : F =ᶠ[𝓝 q] fun q => G (sin (2 * π * q.1 + b) - a * cos (π * (q.2 - v₁)),
      (2 * π * q.1 + b) * T q.2)) :
    0 < fderiv ℝ F q (1, 0) 0 * fderiv ℝ F q (0, 1) 1 -
      fderiv ℝ F q (1, 0) 1 * fderiv ℝ F q (0, 1) 0 := by
  obtain ⟨D, hD, hdet⟩ := exists_hasFDerivAt_bridgeChart a b v₁ q hT
  have hpi := pi_pos
  have hsin : 0 < sin (2 * π * q.1 + b) := sin_pos_of_pos_of_lt_pi hb0 (by linarith)
  have hcos' : 0 < cos (2 * π * q.1 + b) := cos_pos_of_mem_Ioo ⟨by linarith, hb1⟩
  rw [hF.fderiv_eq]
  have h := det_fderiv_comp (G := G) (det_fderiv_fold h0 h1 _).1 hD
  rw [Function.comp_def] at h
  rw [h, hdet]
  refine mul_pos_of_neg_of_neg (det_fderiv_fold_neg h0 h1 (Or.inl ?_)) ?_
  · have : 0 ≤ a * -cos (π * (q.2 - v₁)) := mul_nonneg ha.le (by linarith)
    simp only
    linarith
  · have h5 : 0 < 2 * π * cos (2 * π * q.1 + b) * (2 * π * q.1 + b) := by positivity
    have h6 : 0 < 2 * π ^ 2 * a := by positivity
    rcases hne with hne | hne
    · nlinarith [mul_pos h5 (neg_pos.2 hne), mul_nonneg h6.le hTs]
    · nlinarith [mul_nonneg h5.le (neg_nonneg.2 hT'), mul_pos h6 hne]

end Skein.TwicePuncturedDisc.Plumbing
