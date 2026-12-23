/-
Bounds of monopoles on a flat neck by maximum principles.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.NeckConvergence.NeckEquations

/-!
# Bounds on a flat neck

For a monopole with `|α|² + |β|² ≤ M` on a neck, the function `|β|²` falls off like the inverse
square of the distance to the ends, the derivatives of both parts are bounded at distance one from
them, and those of `β` are as small as `|β|²` nearby.  All constants depend only on `r` and `M`.

## Main definitions and results

* `SeibergWitten.Cylinder.le_of_slab_maximum`: the maximum principle on a periodic slab.
* `SeibergWitten.Cylinder.IsNeckMonopole.covSq_add_le`: the bound of both derivatives.
* `SeibergWitten.Cylinder.IsNeckMonopole.betaSq_le_decay`: the decay of `|β|²`.
* `SeibergWitten.Cylinder.IsNeckMonopole.covSq_beta_le`: the bound of the derivative of `β`.
-/

open scoped Topology ContDiff ComplexConjugate Quaternion
open Set Filter Complex

noncomputable section

namespace SeibergWitten.Cylinder

variable {r ℓ M R : ℝ} {Lat : Set (Fin 3 → ℝ)} {ψ : (Fin 3 → ℝ) → ℍ[ℝ]}
  {a : (Fin 3 → ℝ) → Fin 3 → ℝ}

/-- The maximum principle on a periodic slab. -/
theorem le_of_slab_maximum
    (hbox : ∀ x : Fin 3 → ℝ, ∃ l ∈ Lat, |(x + l) 0| ≤ R ∧ |(x + l) 1| ≤ R ∧ l 2 = 0)
    {F : (Fin 3 → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) {z₀ z₁ B : ℝ}
    (hper : ∀ l ∈ Lat, l 2 = 0 → ∀ y : Fin 3 → ℝ, y 2 ∈ Icc z₀ z₁ → F (y + l) = F y)
    (hedge : ∀ y : Fin 3 → ℝ, y 2 = z₀ ∨ y 2 = z₁ → F y ≤ B)
    (hint : ∀ y : Fin 3 → ℝ, y 2 ∈ Ioo z₀ z₁ → (∀ k, axisDeriv k F y = 0) →
      ∑ k, axisDeriv k (axisDeriv k F) y ≤ 0 → F y ≤ B)
    {x : Fin 3 → ℝ} (hx : x 2 ∈ Icc z₀ z₁) : F x ≤ B := by
  obtain ⟨p, hp, hmax⟩ :=
    exists_isMaxOn_slab hbox (hx.1.trans hx.2) hF.continuous.continuousOn hper
  refine (hmax x hx).trans ?_
  rcases eq_or_lt_of_le hp.1 with he | hlt
  · exact hedge p (.inl he.symm)
  rcases eq_or_lt_of_le hp.2 with he | hgt
  · exact hedge p (.inr he)
  have hloc : IsLocalMax F p :=
    ((continuous_apply 2).continuousAt.eventually_mem (isOpen_Ioo.mem_nhds ⟨hlt, hgt⟩)).mono
      fun y hy => hmax y ⟨le_of_lt hy.1, le_of_lt hy.2⟩
  exact hint p ⟨hlt, hgt⟩ (fun k => (axisDeriv_of_isLocalMax hF hloc k).1)
    (Finset.sum_nonpos fun k _ => (axisDeriv_of_isLocalMax hF hloc k).2)

/-- The derivatives of a sum. -/
theorem axisDeriv2_add {f g : (Fin 3 → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (k : Fin 3) (y : Fin 3 → ℝ) : axisDeriv k (axisDeriv k fun z => f z + g z) y =
      axisDeriv k (axisDeriv k f) y + axisDeriv k (axisDeriv k g) y := by
  have h1 := (contDiff_axisDeriv (m := 1) hf (by norm_num) k).differentiable (by norm_num)
  have h2 := (contDiff_axisDeriv (m := 1) hg (by norm_num) k).differentiable (by norm_num)
  rw [axisDeriv_add (hf.differentiable (by norm_num)) (hg.differentiable (by norm_num)) k,
    axisDeriv_add h1 h2 k]

/-- The Laplacian of a sum. -/
theorem laplacian_add {f g : (Fin 3 → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (y : Fin 3 → ℝ) : ∑ k, axisDeriv k (axisDeriv k fun z => f z + g z) y =
      ∑ k, axisDeriv k (axisDeriv k f) y + ∑ k, axisDeriv k (axisDeriv k g) y := by
  simp only [axisDeriv2_add hf hg, Finset.sum_add_distrib]

/-- A quadratic function of the third coordinate. -/
def slabQuad (z q₀ q₁ q₂ : ℝ) (y : Fin 3 → ℝ) : ℝ :=
  q₀ + (q₁ * (y 2 + -z) + q₂ * ((y 2 + -z) * (y 2 + -z)))

/-- It is smooth. -/
theorem contDiff_slabQuad (z q₀ q₁ q₂ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (slabQuad z q₀ q₁ q₂) := by
  unfold slabQuad
  fun_prop

/-- Its Laplacian. -/
theorem laplacian_slabQuad (z q₀ q₁ q₂ : ℝ) (y : Fin 3 → ℝ) :
    ∑ k, axisDeriv k (axisDeriv k (slabQuad z q₀ q₁ q₂)) y = 2 * q₂ := by
  have hs : Differentiable ℝ fun y : Fin 3 → ℝ => y 2 + -z := by fun_prop
  have hc : Differentiable ℝ fun y : Fin 3 → ℝ => y 2 := by fun_prop
  have h1 : ∀ k, axisDeriv k (fun y : Fin 3 → ℝ => y 2 + -z) =
      fun _ => if k = 2 then 1 else 0 := fun k => by
    rw [axisDeriv_add hc (differentiable_const _) k, axisDeriv_coord, axisDeriv_const]
    simp
  have h2 : ∀ k, axisDeriv k (slabQuad z q₀ q₁ q₂) = fun y =>
      (if k = 2 then (1 : ℝ) else 0) * q₁ + (if k = 2 then (1 : ℝ) else 0) * (2 * q₂) *
        (y 2 + -z) := fun k => by
    rw [show slabQuad z q₀ q₁ q₂ = fun y =>
        q₀ + (q₁ * (y 2 + -z) + q₂ * ((y 2 + -z) * (y 2 + -z))) from rfl,
      axisDeriv_add (differentiable_const _)
        ((hs.const_mul _).fun_add ((hs.fun_mul hs).const_mul _)) k,
      axisDeriv_add (hs.const_mul _) ((hs.fun_mul hs).const_mul _) k,
      axisDeriv_mul (differentiable_const _) hs k,
      axisDeriv_mul (differentiable_const _) (hs.fun_mul hs) k, axisDeriv_mul hs hs k,
      axisDeriv_const, axisDeriv_const, axisDeriv_const, h1]
    funext y
    ring
  simp only [h2, Fin.sum_univ_three]
  simp only [axisDeriv_add (differentiable_const _) (hs.const_mul _), axisDeriv_const,
    axisDeriv_mul (differentiable_const _) hs, h1]
  simp

/-- The sum of two inequalities of Cauchy and Schwarz. -/
theorem add_sq_le_four_mul {x x' p q p' q' : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hp' : 0 ≤ p')
    (hq' : 0 ≤ q') (h : x ^ 2 ≤ 4 * p * q) (h' : x' ^ 2 ≤ 4 * p' * q') :
    (x + x') ^ 2 ≤ 4 * (p + p') * (q + q') := by
  have hxx : x * x' ≤ 2 * (p * q') + 2 * (p' * q) := by
    refine le_of_abs_le (nonneg_le_nonneg_of_sq_le_sq (by positivity) ?_)
    rw [abs_mul_abs_self]
    have := mul_le_mul h h' (sq_nonneg _) (by positivity)
    linarith [sq_nonneg (p * q' - p' * q)]
  linarith

namespace IsNeckMonopole

variable (h : IsNeckMonopole r ℓ Lat ψ a)
include h

/-- The squares of the derivatives are smooth. -/
theorem contDiff_covSq_parts :
    ContDiff ℝ 2 (covSq (halfForm a) fun z => spinorAlpha (ψ z)) ∧
      ContDiff ℝ 2 (covSq (halfForm a) fun z => spinorBeta (ψ z)) :=
  ⟨(contDiff_covSq h.smooth_halfForm h.smooth_alpha).of_le
      (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)),
    (contDiff_covSq h.smooth_halfForm h.smooth_beta).of_le
      (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))⟩

/-- The squares of the parts are twice differentiable. -/
theorem contDiff_two_squares :
    ContDiff ℝ 2 (fun z => alphaSq (ψ z)) ∧ ContDiff ℝ 2 fun z => betaSq (ψ z) :=
  ⟨h.smooth_squares.1.of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)),
    h.smooth_squares.2.of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))⟩

omit h in
/-- A part is bounded by the bound of the spinor. -/
theorem norm_parts_le {y : Fin 3 → ℝ} {w b : ℝ} (hw : alphaSq (ψ y) ≤ w)
    (hb : betaSq (ψ y) ≤ b) :
    ‖spinorAlpha (ψ y)‖ ≤ Real.sqrt w ∧ ‖spinorBeta (ψ y)‖ ≤ Real.sqrt b := by
  rw [Complex.norm_def, Complex.norm_def, normSq_spinorAlpha, normSq_spinorBeta]
  exact ⟨Real.sqrt_le_sqrt hw, Real.sqrt_le_sqrt hb⟩

/-- **Both derivatives are bounded** by the variation of `|ψ|²` on a slab of width two and by the
negative part of the potential. -/
theorem covSq_add_le
    (hbox : ∀ x : Fin 3 → ℝ, ∃ l ∈ Lat, |(x + l) 0| ≤ R ∧ |(x + l) 1| ≤ R ∧ l 2 = 0)
    (hr : 0 < r) (hM : ∀ y : Fin 3 → ℝ, |y 2| < ℓ → alphaSq (ψ y) + betaSq (ψ y) ≤ M)
    {z m η μ : ℝ} (hz : |z| + 1 < ℓ) (hμ : 0 ≤ μ)
    (hN : ∀ y : Fin 3 → ℝ, y 2 ∈ Icc (z - 1) (z + 1) →
      m ≤ alphaSq (ψ y) + betaSq (ψ y) ∧ alphaSq (ψ y) + betaSq (ψ y) ≤ m + η)
    (hneg : ∀ y : Fin 3 → ℝ, y 2 ∈ Icc (z - 1) (z + 1) →
      (r / 2 - (alphaSq (ψ y) + betaSq (ψ y)) / 8) * alphaSq (ψ y) ≤ μ)
    {x : Fin 3 → ℝ} (hx : x 2 = z) :
    covSq (halfForm a) (fun z => spinorAlpha (ψ z)) x +
        covSq (halfForm a) (fun z => spinorBeta (ψ z)) x ≤
      (2 * (21 * (M / 4 + r) + 24 * M) + 41) * (η + μ) := by
  set A := halfForm a
  set u : (Fin 3 → ℝ) → ℂ := fun z => spinorAlpha (ψ z)
  set v : (Fin 3 → ℝ) → ℂ := fun z => spinorBeta (ψ z)
  obtain ⟨hu2, hv2⟩ := h.contDiff_covSq_parts
  obtain ⟨hw2, hb2⟩ := h.contDiff_two_squares
  have hin : ∀ y : Fin 3 → ℝ, y 2 ∈ Icc (z - 1) (z + 1) → |y 2| < ℓ := fun y hy =>
    abs_lt.2 ⟨by linarith [hy.1, neg_abs_le z], by linarith [hy.2, le_abs_self z]⟩
  have ha0 : ∀ p : ℍ[ℝ], 0 ≤ alphaSq p ∧ 0 ≤ betaSq p := fun p => by
    unfold alphaSq betaSq
    constructor <;> positivity
  have hzI : z ∈ Icc (z - 1) (z + 1) := ⟨by linarith, by linarith⟩
  have hM0 : 0 ≤ M := by
    have hxN := hM x (hin x (by rwa [hx]))
    linarith [(ha0 (ψ x)).1, (ha0 (ψ x)).2]
  have hη : 0 ≤ η := by linarith [(hN x (by rwa [hx])).1, (hN x (by rwa [hx])).2]
  refine le_of_bernstein hbox (G := fun y => covSq A u y + covSq A v y)
    (V := fun y => alphaSq (ψ y) + betaSq (ψ y) + -m)
    (H := fun y => ∑ k, covSq A (covAxis A k u) y + ∑ k, covSq A (covAxis A k v) y)
    (S := η + μ) (by positivity) (hu2.add hv2) ((hw2.add hb2).add contDiff_const)
    (fun y => add_nonneg (covSq_nonneg y) (covSq_nonneg y))
    (fun l hl hl2 y hy => ?_) (fun y hy => ?_) (fun y hy => ?_) hx
  · obtain ⟨e1, e2⟩ := h.covSq_periodic hl hl2 (hin y hy)
    obtain ⟨e3, e4⟩ := h.periodic l hl hl2 y
    simp only [A, u, v, e1, e2, e3, e4, and_self]
  · have hy' : y 2 ∈ Icc (z - 1) (z + 1) := ⟨le_of_lt hy.1, le_of_lt hy.2⟩
    have hyn := hin y hy'
    obtain ⟨e3, e4⟩ := ha0 (ψ y)
    have hgu := covSq_nonneg (A := A) (u := u) y
    have hgv := covSq_nonneg (A := A) (u := v) y
    refine ⟨add_nonneg (Finset.sum_nonneg fun k _ => covSq_nonneg y)
      (Finset.sum_nonneg fun k _ => covSq_nonneg y), ?_, ?_, ?_⟩
    · rw [axisDeriv_add (hu2.differentiable (by norm_num)) (hv2.differentiable (by norm_num))]
      exact add_sq_le_four_mul hgu (Finset.sum_nonneg fun k _ => covSq_nonneg y) hgv
        (Finset.sum_nonneg fun k _ => covSq_nonneg y)
        (axisDeriv_covSq_sq_le h.smooth_halfForm h.smooth_alpha 2 y)
        (axisDeriv_covSq_sq_le h.smooth_halfForm h.smooth_beta 2 y)
    · obtain ⟨nu, nv⟩ := norm_parts_le (ψ := ψ) (y := y) (w := M) (b := M)
        (by linarith [hM y hyn]) (by linarith [hM y hyn])
      set s := Real.sqrt (covSq A u y + covSq A v y)
      have hs : s * s = covSq A u y + covSq A v y := Real.mul_self_sqrt (by linarith)
      have hsM : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt hM0
      have hterm : ∀ {n g : ℝ}, 0 ≤ n → n ≤ Real.sqrt M → g ≤ covSq A u y + covSq A v y →
          12 * (Real.sqrt M * s) * n * Real.sqrt g ≤
            12 * M * (covSq A u y + covSq A v y) := by
        intro n g hn hn' hg
        calc 12 * (Real.sqrt M * s) * n * Real.sqrt g
            ≤ 12 * (Real.sqrt M * s) * Real.sqrt M * s :=
              mul_le_mul (mul_le_mul_of_nonneg_left hn' (by positivity)) (Real.sqrt_le_sqrt hg)
                (Real.sqrt_nonneg _) (by positivity)
          _ = 12 * (Real.sqrt M * Real.sqrt M) * (s * s) := by ring
          _ = _ := by rw [hsM, hs]
      have t1 := hterm (norm_nonneg _) nu (le_add_of_nonneg_right hgv)
      have t2 := hterm (norm_nonneg _) nv (le_add_of_nonneg_left hgu)
      have g1 := h.covSq_alpha_ge hr hyn (hM y hyn)
      have g2 := h.covSq_beta_ge hr hyn (hM y hyn)
      rw [laplacian_add hu2 hv2]
      linarith
    · rw [laplacian_add (hw2.add hb2) contDiff_const, laplacian_add hw2 hb2,
        h.laplacian_alphaSq hyn, h.laplacian_betaSq hyn]
      simp only [axisDeriv_const, Finset.sum_const_zero]
      have hk := hneg y hy'
      have hb' : 0 ≤ ((alphaSq (ψ y) + betaSq (ψ y)) / 8 + r / 2) * betaSq (ψ y) := by positivity
      linarith
  · obtain ⟨h1, h2⟩ := hN y hy
    constructor <;> linarith

/-- **The decay of `|β|²`** away from the ends. -/
theorem betaSq_le_decay
    (hbox : ∀ x : Fin 3 → ℝ, ∃ l ∈ Lat, |(x + l) 0| ≤ R ∧ |(x + l) 1| ≤ R ∧ l 2 = 0)
    (hr : 0 < r) (hM : ∀ y : Fin 3 → ℝ, |y 2| < ℓ → alphaSq (ψ y) + betaSq (ψ y) ≤ M)
    {x : Fin 3 → ℝ} {d : ℝ} (hd : 0 < d) (hx : |x 2| + d < ℓ) :
    betaSq (ψ x) ≤ 2 * M / (r * d ^ 2) := by
  obtain ⟨-, hb2⟩ := h.contDiff_two_squares
  set q := -(M / d ^ 2)
  have hin : ∀ y : Fin 3 → ℝ, y 2 ∈ Icc (x 2 - d) (x 2 + d) → |y 2| < ℓ := fun y hy =>
    abs_lt.2 ⟨by linarith [hy.1, neg_abs_le (x 2)], by linarith [hy.2, le_abs_self (x 2)]⟩
  have ha0 : ∀ p : ℍ[ℝ], 0 ≤ alphaSq p ∧ 0 ≤ betaSq p := fun p => by
    unfold alphaSq betaSq
    constructor <;> positivity
  have hxM := hM x (hin x ⟨by linarith, by linarith⟩)
  have hM0 : 0 ≤ M := by linarith [(ha0 (ψ x)).1, (ha0 (ψ x)).2]
  have key := le_of_slab_maximum hbox (F := fun y => betaSq (ψ y) + slabQuad (x 2) 0 0 q y)
    (hb2.add (contDiff_slabQuad ..)) (z₀ := x 2 - d) (z₁ := x 2 + d) (B := 2 * M / (r * d ^ 2))
    (fun l hl hl2 y hy => by simp [(h.periodic l hl hl2 y).2, slabQuad, hl2])
    (fun y hy => ?_) (fun y hy _ hΔ => ?_) (x := x) ⟨by linarith, by linarith⟩
  · simpa [slabQuad] using key
  · have hyM := hM y (hin y (by rcases hy with e | e <;> rw [e] <;> constructor <;> linarith))
    have hq : (y 2 + -x 2) * (y 2 + -x 2) = d * d := by
      rcases hy with e | e <;> rw [e] <;> ring
    have hqd : q * (d * d) = -M := by simp only [q]; field_simp
    have h0 : 0 ≤ 2 * M / (r * d ^ 2) := by positivity
    simp only [slabQuad, zero_mul, zero_add, hq, hqd]
    linarith [(ha0 (ψ y)).1]
  · have hyn := hin y ⟨le_of_lt hy.1, le_of_lt hy.2⟩
    rw [laplacian_add hb2 (contDiff_slabQuad ..), h.laplacian_betaSq hyn,
      laplacian_slabQuad] at hΔ
    have hg := covSq_nonneg (A := halfForm a) (u := fun z => spinorBeta (ψ z)) y
    have hN : 0 ≤ (alphaSq (ψ y) + betaSq (ψ y)) / 8 * betaSq (ψ y) := by
      have := ha0 (ψ y)
      exact mul_nonneg (div_nonneg (add_nonneg this.1 this.2) (by norm_num)) this.2
    have hrb : r * betaSq (ψ y) ≤ 2 * M / d ^ 2 := by
      have e : q = -(M / d ^ 2) := rfl
      rw [e] at hΔ
      linarith [show 2 * M / d ^ 2 = 2 * (M / d ^ 2) by ring]
    have hsq : q * ((y 2 + -x 2) * (y 2 + -x 2)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity)) (mul_self_nonneg _)
    have hle : betaSq (ψ y) ≤ 2 * M / (r * d ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      rw [le_div_iff₀ (by positivity)] at hrb
      linarith
    simp only [slabQuad, zero_mul, zero_add]
    linarith

/-- **The derivative of `β`** is as small as `|β|²` on a slab of width two. -/
theorem covSq_beta_le
    (hbox : ∀ x : Fin 3 → ℝ, ∃ l ∈ Lat, |(x + l) 0| ≤ R ∧ |(x + l) 1| ≤ R ∧ l 2 = 0)
    (hr : 0 < r) (hM : ∀ y : Fin 3 → ℝ, |y 2| < ℓ → alphaSq (ψ y) + betaSq (ψ y) ≤ M)
    {z δ C : ℝ} (hz : |z| + 1 < ℓ)
    (hC : ∀ y : Fin 3 → ℝ, y 2 ∈ Icc (z - 1) (z + 1) →
      covSq (halfForm a) (fun z => spinorAlpha (ψ z)) y +
        covSq (halfForm a) (fun z => spinorBeta (ψ z)) y ≤ C)
    (hb : ∀ y : Fin 3 → ℝ, y 2 ∈ Icc (z - 1) (z + 1) → betaSq (ψ y) ≤ δ)
    {x : Fin 3 → ℝ} (hx : x 2 = z) :
    covSq (halfForm a) (fun z => spinorBeta (ψ z)) x ≤
      (2 * (21 * (M / 4 + r) + 6 * (Real.sqrt M * Real.sqrt C)) + 41) *
        ((6 * (Real.sqrt M * Real.sqrt C) + 1) * δ) := by
  set A := halfForm a
  set v : (Fin 3 → ℝ) → ℂ := fun z => spinorBeta (ψ z)
  obtain ⟨-, hv2⟩ := h.contDiff_covSq_parts
  obtain ⟨-, hb2⟩ := h.contDiff_two_squares
  set Q := 6 * (Real.sqrt M * Real.sqrt C)
  have hQ : 0 ≤ Q := by positivity
  have hin : ∀ y : Fin 3 → ℝ, y 2 ∈ Icc (z - 1) (z + 1) → |y 2| < ℓ := fun y hy =>
    abs_lt.2 ⟨by linarith [hy.1, neg_abs_le z], by linarith [hy.2, le_abs_self z]⟩
  have hb0 : ∀ p : ℍ[ℝ], 0 ≤ betaSq p ∧ 0 ≤ alphaSq p := fun p => by
    unfold betaSq alphaSq
    constructor <;> positivity
  have hxI : x 2 ∈ Icc (z - 1) (z + 1) := ⟨by linarith, by linarith⟩
  have hδ : 0 ≤ δ := (hb0 _).1.trans (hb x hxI)
  have hM0 : 0 ≤ M := by linarith [hM x (hin x hxI), (hb0 (ψ x)).1, (hb0 (ψ x)).2]
  refine le_of_bernstein hbox (G := covSq A v) (V := fun y => betaSq (ψ y))
    (H := fun y => ∑ k, covSq A (covAxis A k v) y) (by positivity) hv2 hb2 covSq_nonneg
    (fun l hl hl2 y hy => ⟨(h.covSq_periodic hl hl2 (hin y hy)).2, (h.periodic l hl hl2 y).2⟩)
    (fun y hy => ?_) (fun y hy => ⟨(hb0 _).1, ?_⟩) hx
  · have hy' : y 2 ∈ Icc (z - 1) (z + 1) := ⟨le_of_lt hy.1, le_of_lt hy.2⟩
    have hyn := hin y hy'
    refine ⟨Finset.sum_nonneg fun k _ => covSq_nonneg y,
      axisDeriv_covSq_sq_le h.smooth_halfForm h.smooth_beta 2 y, ?_, ?_⟩
    · have nv := (norm_parts_le (ψ := ψ) (y := y) le_rfl (hb y hy')).2
      have hgv := covSq_nonneg (A := A) (u := v) y
      set g := Real.sqrt (covSq A v y)
      have hg : g * g = covSq A v y := Real.mul_self_sqrt hgv
      have hd : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt hδ
      have t : 12 * (Real.sqrt M * Real.sqrt (covSq A (fun z => spinorAlpha (ψ z)) y +
          covSq A v y)) * ‖v y‖ * g ≤ Q * (2 * Real.sqrt δ * g) := by
        calc _ ≤ 12 * (Real.sqrt M * Real.sqrt C) * Real.sqrt δ * g :=
              mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hC y hy')) (Real.sqrt_nonneg _))
                (by norm_num)) nv (norm_nonneg _) (by positivity)) (Real.sqrt_nonneg _)
          _ = _ := by simp only [Q]; ring
      have t2 : Q * (2 * Real.sqrt δ * g) ≤ Q * (δ + covSq A v y) :=
        mul_le_mul_of_nonneg_left (by linarith [two_mul_le_add_sq (Real.sqrt δ) g]) hQ
      have g2 := h.covSq_beta_ge hr hyn (hM y hyn)
      linarith
    · rw [h.laplacian_betaSq hyn]
      have := hb0 (ψ y)
      have hb' : 0 ≤ ((alphaSq (ψ y) + betaSq (ψ y)) / 8 + r / 2) * betaSq (ψ y) := by
        exact mul_nonneg (by linarith) this.1
      have hS : 0 ≤ (Q + 1) * δ := by positivity
      linarith
  · have hQd : 0 ≤ Q * δ := by positivity
    linarith [hb y hy]

end IsNeckMonopole

end SeibergWitten.Cylinder
