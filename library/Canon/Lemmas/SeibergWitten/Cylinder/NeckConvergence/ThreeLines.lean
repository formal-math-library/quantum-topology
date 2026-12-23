/-
A logarithmic three lines bound for `|α|²` on a flat neck.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.NeckConvergence.GradientBounds

/-!
# A three lines bound on a flat neck

Where `β` vanishes the function `log |α|` has Laplacian at least `-r / 2` as `α` is then
holomorphic across the first axis.  With a small `β` this holds for `log (|α|² + κ)` up to an
error.  So `|α|²` stays small on a long interval after a slice on which it is very small, and
away from such slices a minimum of `|α|²` below `4 r` is impossible.

## Main definitions and results

* `SeibergWitten.Cylinder.IsNeckMonopole.le_laplacian_alphaSq_log`: the inequality.
* `SeibergWitten.Cylinder.IsNeckMonopole.alphaSq_add_le_of_small_slice`: the bound after a slice.
* `SeibergWitten.Cylinder.IsNeckMonopole.laplacian_alphaSq_neg`: minima below `4 r`.
-/

open scoped Topology ContDiff ComplexConjugate Quaternion
open Set Filter Complex

noncomputable section

namespace SeibergWitten.Cylinder

variable {r ℓ M R : ℝ} {Lat : Set (Fin 3 → ℝ)} {ψ : (Fin 3 → ℝ) → ℍ[ℝ]}
  {a : (Fin 3 → ℝ) → Fin 3 → ℝ}

/-- The derivatives of a logarithm. -/
theorem axisDeriv2_log {f : (Fin 3 → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hpos : ∀ y, 0 < f y)
    (k : Fin 3) (y : Fin 3 → ℝ) :
    axisDeriv k (axisDeriv k fun z => Real.log (f z)) y =
      (f y * axisDeriv k (axisDeriv k f) y - axisDeriv k f y ^ 2) / f y ^ 2 := by
  have hd := hf.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have h1 : axisDeriv k (fun z => Real.log (f z)) = fun z => axisDeriv k f z * (f z)⁻¹ := by
    funext z
    simp [axisDeriv, fderiv.log (hd z) (hpos z).ne', mul_comm]
  have hi : axisDeriv k (fun z => (f z)⁻¹) y = -axisDeriv k f y / f y ^ 2 := by
    have hc := (hasDerivAt_inv (hpos y).ne').comp_hasFDerivAt y (hd y).hasFDerivAt
    rw [axisDeriv, show (fun z => (f z)⁻¹) = Inv.inv ∘ f from rfl, hc.fderiv]
    simp only [smul_apply, smul_eq_mul, axisDeriv]
    ring
  have hk := (contDiff_axisDeriv (m := 1) hf (by norm_num) k).differentiable
    (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  have hinv : Differentiable ℝ fun z => (f z)⁻¹ := hd.inv fun z => (hpos z).ne'
  rw [h1, axisDeriv_mul hk hinv k]
  beta_reduce
  rw [hi]
  field_simp [(hpos y).ne']
  ring

/-- The Dirac equation at a point in the products with `α`. -/
theorem cauchy_defect_le {A₁ A₂ B₀ u : ℂ} (h : A₁ = I * A₂ + I * B₀) {s g : ℝ}
    (hA : ‖A₂‖ ≤ s) (hB : ‖B₀‖ ≤ g) :
    2 * ((conj u * A₁).re ^ 2 + (conj u * A₂).re ^ 2) -
        normSq u * (normSq A₁ + normSq A₂) ≤ normSq u * (4 * s * g + g ^ 2) := by
  set c := conj u * A₂
  set X := conj u * B₀
  have h1 : conj u * A₁ = I * c + I * X := by rw [h]; simp only [c, X]; ring
  have hn : normSq u * (normSq A₁ + normSq A₂) =
      normSq (conj u * A₁) + normSq c := by
    simp only [c, normSq_mul, normSq_conj]; ring
  rw [hn, h1]
  generalize hN : normSq u = N
  simp only [normSq_apply, add_re, mul_re, I_re, I_im, add_im, mul_im]
  have hs : 0 ≤ s := (norm_nonneg _).trans hA
  have hu : 0 ≤ ‖u‖ := norm_nonneg u
  have hcn : ‖c‖ ≤ ‖u‖ * s := by
    simp only [c, norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left hA hu
  have hXn : ‖X‖ ≤ ‖u‖ * g := by
    simp only [X, norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left hB hu
  have hprod : ∀ {p q : ℝ}, |p| ≤ ‖u‖ * s → |q| ≤ ‖u‖ * g → |p * q| ≤ normSq u * (s * g) := by
    intro p q hp hq
    rw [abs_mul, normSq_eq_norm_sq]
    exact (mul_le_mul hp hq (abs_nonneg _) (mul_nonneg hu hs)).trans_eq (by ring)
  have t1 := abs_le.1 (hprod ((Complex.abs_re_le_norm c).trans hcn)
    ((Complex.abs_re_le_norm X).trans hXn))
  have t2 := abs_le.1 (hprod ((Complex.abs_im_le_norm c).trans hcn)
    ((Complex.abs_im_le_norm X).trans hXn))
  have t3 : X.im * X.im ≤ normSq u * g ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_im_le_norm X).trans hXn) 2
    rw [sq_abs] at this
    rw [normSq_eq_norm_sq]
    linarith
  rw [hN] at t1 t2 t3
  ring_nf at t1 t2 t3 ⊢
  linarith [mul_self_nonneg X.re]

namespace IsNeckMonopole

variable (h : IsNeckMonopole r ℓ Lat ψ a)
include h

/-- **The inequality for the logarithm.** -/
theorem le_laplacian_alphaSq_log {y : Fin 3 → ℝ} (hy : |y 2| < ℓ) {κ C g : ℝ} (hκ : 0 < κ)
    (hr : 0 ≤ r) (hC : covSq (halfForm a) (fun z => spinorAlpha (ψ z)) y ≤ C)
    (hg : covSq (halfForm a) (fun z => spinorBeta (ψ z)) y ≤ g)
    (hT : 4 * Real.sqrt C * Real.sqrt g + 5 * g ≤ κ) :
    -(r + 2) ≤ ∑ k, axisDeriv k (axisDeriv k fun z => Real.log (alphaSq (ψ z) + κ)) y := by
  set A := halfForm a
  set u : (Fin 3 → ℝ) → ℂ := fun z => spinorAlpha (ψ z)
  obtain ⟨hw2, -⟩ := h.contDiff_two_squares
  have hu : Differentiable ℝ u := h.smooth_alpha.differentiable (by simp)
  have hpos : ∀ z, 0 < alphaSq (ψ z) + κ := fun z => by
    have : 0 ≤ alphaSq (ψ z) := by unfold alphaSq; positivity
    linarith
  have hw0 : 0 ≤ alphaSq (ψ y) := by unfold alphaSq; positivity
  have hb0 : 0 ≤ betaSq (ψ y) := by unfold betaSq; positivity
  set w := alphaSq (ψ y)
  have hd1 : ∀ k, axisDeriv k (fun z => alphaSq (ψ z) + κ) =
      axisDeriv k fun z => alphaSq (ψ z) := fun k => by
    rw [axisDeriv_add (hw2.differentiable (by norm_num)) (differentiable_const _) k,
      axisDeriv_const]
    simp
  rw [Finset.sum_congr rfl fun k _ => axisDeriv2_log (hw2.add contDiff_const) hpos k y,
    ← Finset.sum_div, le_div_iff₀ (pow_pos (hpos y) 2), Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [hd1]
  rw [h.laplacian_alphaSq hy]
  have hdk : ∀ k, axisDeriv k (fun z => alphaSq (ψ z)) y =
      2 * (conj (u y) * covAxis A k u y).re := fun k => by
    rw [show (fun z => alphaSq (ψ z)) = fun z => normSq (u z) from
      funext fun z => (normSq_spinorAlpha _).symm, congrFun (axisDeriv_normSq (A := A) hu k) y]
  simp only [hdk, Fin.sum_univ_three]
  obtain ⟨d0, d1⟩ := h.dirac_parts hy
  have hbn := fun k => (norm_covAxis_le (A := A) (u := fun z => spinorBeta (ψ z)) k y).trans
    (Real.sqrt_le_sqrt hg)
  have hG : covSq A u y = normSq (covAxis A 0 u y) + normSq (covAxis A 1 u y) +
      normSq (covAxis A 2 u y) := by rw [covSq, Fin.sum_univ_three]
  have hsC := (norm_covAxis_le (A := A) (u := u) 2 y).trans (Real.sqrt_le_sqrt hC)
  have hnu : normSq (u y) = w := normSq_spinorAlpha _
  have k12 := cauchy_defect_le (u := u y) d1 hsC (hbn 0)
  have hg0 : 0 ≤ g := (covSq_nonneg y).trans hg
  have hA0 : normSq (covAxis A 0 u y) ≤ 4 * g := by
    rw [normSq_eq_norm_sq]
    have h2 : ‖covAxis A 0 u y‖ ≤ 2 * Real.sqrt g := by
      rw [d0, two_mul]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> simpa using hbn _
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt hg0]
    ring
  have k0 : 2 * (conj (u y) * covAxis A 0 u y).re ^ 2 - w * normSq (covAxis A 0 u y) ≤
      w * (4 * g) := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _)
      (Complex.abs_re_le_norm (conj (u y) * covAxis A 0 u y)) 2
    rw [sq_abs, ← normSq_eq_norm_sq, normSq_mul, normSq_conj, hnu] at h1
    linarith [mul_le_mul_of_nonneg_left hA0 hw0]
  rw [hnu, Real.sq_sqrt hg0] at k12
  have hκG : 0 ≤ κ * covSq A u y := mul_nonneg hκ.le (covSq_nonneg y)
  have hTw : w * (4 * Real.sqrt C * Real.sqrt g + 5 * g) ≤ (w + κ) * (w + κ) :=
    mul_le_mul (by linarith) (hT.trans (by linarith)) (by positivity) (by positivity)
  have hr' : r * ((w + κ) * w) ≤ r * ((w + κ) * (w + κ)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hr
  have hN : 0 ≤ (w + κ) * ((w + betaSq (ψ y)) * w) := by positivity
  rw [hG] at hκG ⊢
  linarith

/-- **After a slice with very small `|α|²`** it stays small on a long interval. -/
theorem alphaSq_add_le_of_small_slice
    (hbox : ∀ x : Fin 3 → ℝ, ∃ l ∈ Lat, |(x + l) 0| ≤ R ∧ |(x + l) 1| ≤ R ∧ l 2 = 0)
    (hr : 0 < r) {z d κ σ C g : ℝ} (hκ : 0 < κ) (hd : 0 < d)
    (hz : ∀ y : Fin 3 → ℝ, y 2 ∈ Icc z (z + d) → |y 2| < ℓ ∧ alphaSq (ψ y) ≤ M ∧
      covSq (halfForm a) (fun z => spinorAlpha (ψ z)) y ≤ C ∧
      covSq (halfForm a) (fun z => spinorBeta (ψ z)) y ≤ g)
    (hT : 4 * Real.sqrt C * Real.sqrt g + 5 * g ≤ κ) (hκ1 : κ ≤ 1)
    (hσ : σ ≤ M + 1) (hslice : ∀ y : Fin 3 → ℝ, y 2 = z → alphaSq (ψ y) + κ ≤ σ)
    (hsmall : σ * (M + 1) * Real.exp (2 * (r + 2) * d ^ 2) ≤ r ^ 2)
    {x : Fin 3 → ℝ} (hx : x 2 ∈ Icc z (z + d / 2)) : alphaSq (ψ x) + κ ≤ r := by
  set K := r + 2
  obtain ⟨hw2, -⟩ := h.contDiff_two_squares
  have hpos : ∀ z, 0 < alphaSq (ψ z) + κ := fun z => by
    have : 0 ≤ alphaSq (ψ z) := by unfold alphaSq; positivity
    linarith
  have hσ0 : 0 < σ := by
    have := hslice ![0, 0, z] (by simp)
    linarith [hpos ![0, 0, z]]
  have hM1 : 0 < M + 1 := hσ0.trans_le hσ
  set ls := Real.log σ
  set lM := Real.log (M + 1)
  have hls : ls ≤ lM := Real.log_le_log hσ0 hσ
  set q₁ := -((lM - ls) / d + K * d)
  have hlog2 : ContDiff ℝ 2 fun y => Real.log (alphaSq (ψ y) + κ) :=
    (hw2.add contDiff_const).log fun y => (hpos y).ne'
  have hxI : x 2 ∈ Icc z (z + d) := ⟨hx.1, by linarith [hx.2]⟩
  have key := le_of_slab_maximum hbox
    (F := fun y => Real.log (alphaSq (ψ y) + κ) + slabQuad z (-ls) q₁ K y)
    (hlog2.add (contDiff_slabQuad ..)) (z₀ := z) (z₁ := z + d) (B := 0)
    (fun l hl hl2 y _ => by simp [(h.periodic l hl hl2 y).1, slabQuad, hl2])
    (fun y hy => ?_) (fun y hy _ hΔ => ?_) hxI
  · set s := x 2 + -z
    have hs0 : 0 ≤ s := by linarith [hx.1]
    have hs1 : s ≤ d / 2 := by linarith [hx.2]
    have hmid : (lM - ls) / d * s ≤ (lM - ls) / 2 := by
      calc (lM - ls) / d * s ≤ (lM - ls) / d * (d / 2) :=
            mul_le_mul_of_nonneg_left hs1 (div_nonneg (by linarith) hd.le)
        _ = _ := by field_simp
    have hK : K * (s * (d - s)) ≤ K * d ^ 2 := mul_le_mul_of_nonneg_left
      ((mul_le_mul (by linarith) (by linarith) (by linarith) hd.le).trans_eq (sq d).symm)
      (by positivity)
    simp only [slabQuad] at key
    have hbound : Real.log (alphaSq (ψ x) + κ) ≤ (ls + lM) / 2 + K * d ^ 2 := by
      simp only [q₁] at key
      linarith
    have hlog := Real.log_le_log (by positivity) hsmall
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul hσ0.ne' hM1.ne',
      Real.log_exp, Real.log_pow] at hlog
    refine (Real.log_le_log_iff (hpos x) hr).1 ?_
    simp only [K] at hbound
    push_cast at hlog
    linarith
  · rcases hy with e | e
    · simp only [slabQuad, e, add_neg_cancel, mul_zero, add_zero]
      have := Real.log_le_log (hpos y) (hslice y e)
      linarith
    · have hyM := (hz y (by rw [e]; exact ⟨by linarith, le_rfl⟩)).2.1
      have := Real.log_le_log (hpos y) (show alphaSq (ψ y) + κ ≤ M + 1 by linarith)
      have hq : q₁ * d + K * (d * d) = ls - lM := by simp only [q₁]; field_simp; ring
      simp only [slabQuad, e, show z + d + -z = d by ring]
      linarith
  · obtain ⟨hyn, -, hyC, hyg⟩ := hz y ⟨le_of_lt hy.1, le_of_lt hy.2⟩
    rw [laplacian_add hlog2 (contDiff_slabQuad ..), laplacian_slabQuad] at hΔ
    have := h.le_laplacian_alphaSq_log hyn hκ hr.le hyC hyg hT
    simp only [K] at hΔ
    linarith

/-- **A critical point with `|α|²` below `4 r`, but not small, is no minimum.** -/
theorem laplacian_alphaSq_neg {y : Fin 3 → ℝ} (hy : |y 2| < ℓ) {e κ g : ℝ} (he : 0 < e)
    (hκ : 0 < κ) (hcrit : ∀ k, axisDeriv k (fun z => alphaSq (ψ z)) y = 0)
    (hlow : κ ≤ alphaSq (ψ y)) (hupp : alphaSq (ψ y) ≤ 4 * r - e / 2)
    (hb : betaSq (ψ y) ≤ e / 4) (hg : covSq (halfForm a) (fun z => spinorBeta (ψ z)) y ≤ g)
    (hsmall : 192 * g < e * κ) :
    ∑ k, axisDeriv k (axisDeriv k fun z => alphaSq (ψ z)) y < 0 := by
  set A := halfForm a
  set u : (Fin 3 → ℝ) → ℂ := fun z => spinorAlpha (ψ z)
  have hu : Differentiable ℝ u := h.smooth_alpha.differentiable (by simp)
  have hnu : normSq (u y) = alphaSq (ψ y) := normSq_spinorAlpha _
  have hre : ∀ k, (conj (u y) * covAxis A k u y).re = 0 := fun k => by
    have e1 := hcrit k
    rw [show (fun z => alphaSq (ψ z)) = fun z => normSq (u z) from
      funext fun z => (normSq_spinorAlpha _).symm,
      congrFun (axisDeriv_normSq (A := A) hu k) y] at e1
    linarith
  obtain ⟨d0, d1⟩ := h.dirac_parts hy
  set X := conj (u y) * covAxis A 0 (fun z => spinorBeta (ψ z)) y
  have hbn := fun k => (norm_covAxis_le (A := A) (u := fun z => spinorBeta (ψ z)) k y).trans
    (Real.sqrt_le_sqrt hg)
  have hg0 : 0 ≤ g := (covSq_nonneg y).trans hg
  have hX : normSq X ≤ normSq (u y) * g := by
    simp only [X, normSq_mul, normSq_conj]
    refine mul_le_mul_of_nonneg_left ?_ (normSq_nonneg _)
    rw [normSq_eq_norm_sq, ← Real.sq_sqrt hg0]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbn 0) 2
  have h12 : conj (u y) * covAxis A 1 u y = I * (conj (u y) * covAxis A 2 u y) + I * X := by
    rw [d1]; simp only [X]; ring
  have e1 := congrArg Complex.re h12
  have e2 := congrArg Complex.im h12
  simp only [hre, add_re, add_im, mul_re (z := I), mul_im (z := I), I_re, I_im] at e1 e2
  have n1 : normSq (covAxis A 1 u y) * normSq (u y) +
      normSq (covAxis A 2 u y) * normSq (u y) = normSq X := by
    have f1 : normSq (covAxis A 1 u y) * normSq (u y) =
        normSq (conj (u y) * covAxis A 1 u y) := by rw [normSq_mul, normSq_conj]; ring
    have f2 : normSq (covAxis A 2 u y) * normSq (u y) =
        normSq (conj (u y) * covAxis A 2 u y) := by rw [normSq_mul, normSq_conj]; ring
    rw [f1, f2]
    simp only [normSq_apply, hre]
    rw [show (conj (u y) * covAxis A 1 u y).im = X.re by linarith,
      show (conj (u y) * covAxis A 2 u y).im = -X.im by linarith]
    ring
  have hA0 : normSq (covAxis A 0 u y) ≤ 4 * g := by
    rw [normSq_eq_norm_sq]
    have h2 : ‖covAxis A 0 u y‖ ≤ 2 * Real.sqrt g := by
      rw [d0, two_mul]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> simpa using hbn _
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt hg0]
    ring
  have h12le : normSq (covAxis A 1 u y) + normSq (covAxis A 2 u y) ≤ g :=
    le_of_mul_le_mul_right (by rw [add_mul]; linarith) (hnu ▸ hκ.trans_le hlow)
  rw [h.laplacian_alphaSq hy, covSq, Fin.sum_univ_three]
  have hpot : ((alphaSq (ψ y) + betaSq (ψ y)) / 8 - r / 2) * alphaSq (ψ y) ≤ -(e / 32) * κ := by
    have hw0 : 0 ≤ alphaSq (ψ y) := hκ.le.trans hlow
    have h1 : ((alphaSq (ψ y) + betaSq (ψ y)) / 8 - r / 2) * alphaSq (ψ y) ≤
        -(e / 32) * alphaSq (ψ y) := mul_le_mul_of_nonneg_right (by linarith) hw0
    linarith [mul_le_mul_of_nonneg_left hlow he.le]
  linarith

end IsNeckMonopole

end SeibergWitten.Cylinder
