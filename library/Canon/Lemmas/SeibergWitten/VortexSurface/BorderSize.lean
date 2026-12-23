/-
The size of borders of the deformed Seiberg-Witten equations at vortices along a curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.DeformedHessian
import Canon.Lemmas.SeibergWitten.VortexSurface.ThinTubes

/-!
# The size of borders

To invert the deformed Seiberg-Witten equations at a vortex along a holomorphic curve we add
unknowns and equations that are given by one-forms. The variations that belong to them are
concentrated at the curve, like the vortex. We bound their norms.

## Main results

* `SeibergWitten.VortexSurface.exists_profileWeight`: the decay of a vortex.
* `SeibergWitten.VortexSurface.exists_abs_div_add_le`: the size of the spinor of a vortex.
* `SeibergWitten.VortexSurface.exists_border_le`: the one-forms near the curve.
* `SeibergWitten.VortexSurface.exists_pathMean_borderField_le`: the norm of the variations.
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {κ : ℝ} {f : ℂ → ℝ}

/-- The square of the distance of a vortex from the vacuum is a decaying weight. -/
theorem exists_profileWeight (hf : IsProfile κ f) (hκ : 0 < κ) :
    ContDiff ℝ 1 (fun x : ℝ => (1 - (x * Real.exp (f x)) ^ 2) ^ 2) ∧
      Tendsto (fun x : ℝ => (1 - (x * Real.exp (f x)) ^ 2) ^ 2) atTop (𝓝 0) ∧
      ∃ b C : ℝ, 0 < b ∧ 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → 0 ≤ 1 - (x * Real.exp (f x)) ^ 2 ∧
        (1 + x) * (1 - (x * Real.exp (f x)) ^ 2) ≤ C * Real.exp (-(b * x)) ∧
        |deriv (fun x : ℝ => (1 - (x * Real.exp (f x)) ^ 2) ^ 2) x| ≤ C * Real.exp (-(b * x)) := by
  obtain ⟨C, δ, hC⟩ := hf.exists_radialBounds hκ
  have hC0 := hC.nonneg
  have hg : ContDiff ℝ 1 fun x : ℝ => f x :=
    (hf.contDiff.comp Complex.ofRealCLM.contDiff).of_le (by simp)
  have hm (x : ℝ) (hx : 0 ≤ x) : 1 - (x * Real.exp (f x)) ^ 2 ≤ C * Real.exp (-(δ * x)) :=
    (le_mul_of_one_le_left (hC.one_sub_nonneg x hx) (one_le_pow₀ (by linarith))).trans
      (hC.mul_one_sub_le x hx)
  refine ⟨(contDiff_const.sub ((contDiff_id.mul hg.exp).pow 2)).pow 2, ?_, δ, C + 4 * C ^ 4,
    hC.pos, by positivity, fun x hx => ⟨hC.one_sub_nonneg x hx, ?_, ?_⟩⟩
  · have h1 : Tendsto (fun x : ℝ => C * Real.exp (-(δ * x))) atTop (𝓝 0) := by
      rw [← mul_zero C]
      exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hC.pos)).const_mul C
    have h2 : Tendsto (fun x : ℝ => 1 - (x * Real.exp (f x)) ^ 2) atTop (𝓝 0) :=
      squeeze_zero' ((eventually_ge_atTop 0).mono fun x hx => hC.one_sub_nonneg x hx)
        ((eventually_ge_atTop 0).mono hm) h1
    simpa using h2.pow 2
  · refine (mul_le_mul_of_nonneg_right ?_ (hC.one_sub_nonneg x hx)).trans
      ((hC.mul_one_sub_le x hx).trans ?_)
    · exact le_self_pow₀ (by linarith) four_ne_zero
    · exact mul_le_mul_of_nonneg_right (by linarith [pow_nonneg hC0 4]) (Real.exp_pos _).le
  · have h1 : HasDerivAt (fun x : ℝ => (1 - (x * Real.exp (f x)) ^ 2) ^ 2)
        (2 * (1 - (x * Real.exp (f x)) ^ 2) * -(2 * (x * Real.exp (f x)) *
          (Real.exp (f x) * (1 + x ^ 2 * slope f x)))) x := by
      have h2 := ((((hasDerivAt_id x).fun_mul
        (hg.differentiable one_ne_zero x).hasDerivAt.exp).fun_pow 2).const_sub 1).fun_pow 2
      have h3 : x ^ 2 * slope f x = x * deriv (fun x : ℝ => f x) x := by
        rw [slope]
        rcases eq_or_ne x 0 with rfl | h
        · simp
        · field_simp
      refine h2.congr_deriv ?_
      rw [h3]
      simp only [id]
      push_cast
      ring
    have h2 := mul_le_mul (hC.radius_mul_exp_le hx) (mul_le_mul (hC.exp_le hx)
      (hC.abs_one_add_le_const hx) (abs_nonneg _) hC0) (by positivity) hC0
    have h3 := mul_le_mul (hm x hx) h2 (by positivity) (by positivity)
    rw [h1.deriv]
    simp only [abs_mul, abs_neg, abs_two, Real.abs_exp, abs_of_nonneg hx,
      abs_of_nonneg (hC.one_sub_nonneg x hx)]
    linarith [mul_nonneg hC0 (Real.exp_pos (-(δ * x))).le]

/-- The size of a spinor close to a vortex. -/
theorem exists_abs_div_add_le (hf : IsProfile κ f) (hκ : 0 < κ) {Y : Type*}
    (σ : ℝ → Y → ℍ[ℝ]) {B : ℝ → Y → ℍ[ℝ]} {M : ℝ} (hB : ∀ t y, ‖B t y‖ ≤ M) : ∃ C, 0 ≤ C ∧
    ∀ (ρ t : ℝ) (y : Y) (φ : ℍ[ℝ]), 1 ≤ ρ → ‖φ - vortexSpinor κ f ρ σ B t y‖ ≤ 1 →
      |(‖φ‖ ^ 2 - 2 * κ * ρ ^ 2) / √(2 * κ * ρ ^ 2) +
        √(2 * κ) * ρ * (1 - (ρ * ‖σ t y‖ * Real.exp (f (ρ * ‖σ t y‖ : ℝ))) ^ 2)| ≤ C := by
  obtain ⟨C, δ, hC⟩ := hf.exists_radialBounds hκ
  have hC0 := hC.nonneg
  have hk : 0 < √(2 * κ) := Real.sqrt_pos.2 (by positivity)
  set M' := 1 + √(κ / 2) * C ^ 2 * |M| with hM'
  refine ⟨M' * (2 + M' / √(2 * κ)), by positivity, fun ρ t y φ hρ h => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hr : 0 ≤ ρ * ‖σ t y‖ := by positivity
  have h1 := hC.one_sub_mul_exp_neg_le_const hr
  have h2 := hC.one_sub_mul_exp_neg_nonneg hr
  have h3 := hC.one_sub_nonneg _ hr
  rw [vortexSpinor] at h
  have h4 : ‖(√(κ / 2) * (1 - (ρ * ‖σ t y‖ * Real.exp (f (ρ * ‖σ t y‖ : ℝ))) ^ 2) *
      Real.exp (-f (ρ * ‖σ t y‖ : ℝ))) • B t y‖ ≤ √(κ / 2) * C ^ 2 * |M| := by
    rw [norm_smul, mul_assoc √(κ / 2), Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) h2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _))
      ((hB t y).trans (le_abs_self M)) (norm_nonneg _) (by positivity)
  have h5 : ‖(ρ ^ 2 * √(2 * κ) * Real.exp (f (ρ * ‖σ t y‖ : ℝ))) • σ t y‖ =
      √(2 * κ) * ρ * (ρ * ‖σ t y‖ * Real.exp (f (ρ * ‖σ t y‖ : ℝ))) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    ring
  have h6 : √(2 * κ * ρ ^ 2) = √(2 * κ) * ρ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hρ0.le]
  have h7 : 2 * κ * ρ ^ 2 = (√(2 * κ) * ρ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have h8 : 0 ≤ ρ * ‖σ t y‖ * Real.exp (f (ρ * ‖σ t y‖ : ℝ)) := by positivity
  rw [h6, h7]
  generalize ρ * ‖σ t y‖ * Real.exp (f (ρ * ‖σ t y‖ : ℝ)) = x at *
  generalize (√(κ / 2) * (1 - x ^ 2) * Real.exp (-f (ρ * ‖σ t y‖ : ℝ))) • B t y = b at *
  generalize (ρ ^ 2 * √(2 * κ) * Real.exp (f (ρ * ‖σ t y‖ : ℝ))) • σ t y = a at *
  have h9 : |‖φ‖ - √(2 * κ) * ρ * x| ≤ M' := by
    rw [← h5]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    have h9 : φ - a = φ - (a + b) + b := by abel
    rw [h9]
    exact (norm_add_le _ _).trans (add_le_add h h4)
  have h10 : √(2 * κ) ≤ √(2 * κ) * ρ := le_mul_of_one_le_right hk.le hρ
  generalize √(2 * κ) * ρ = S at *
  have hS : 0 < S := hk.trans_le h10
  have hM0 : 0 ≤ M' := (abs_nonneg _).trans h9
  have hx1 : x ≤ 1 := (sq_le_one_iff₀ h8).1 (sub_nonneg.1 h3)
  have h11 : (‖φ‖ ^ 2 - S ^ 2) / S + S * (1 - x ^ 2) = (‖φ‖ - S * x) * (‖φ‖ + S * x) / S := by
    field_simp
    ring
  have h12 : ‖φ‖ + S * x ≤ 2 * S + M' := by
    nlinarith [(abs_le.1 h9).2, mul_le_mul_of_nonneg_left hx1 hS.le]
  rw [h11, abs_div, abs_mul, abs_of_pos hS, abs_of_nonneg (by positivity : 0 ≤ ‖φ‖ + S * x),
    div_le_iff₀ hS]
  refine (mul_le_mul h9 h12 (by positivity) hM0).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hM0
  have h13 : M' ≤ M' / √(2 * κ) * S := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hk]
    exact mul_le_mul_of_nonneg_left h10 hM0
  linarith

/-- The cut-off function near the curve. -/
private theorem one_sub_tubeCutoff_le {Y : Type*} (σ : ℝ → Y → ℍ[ℝ]) {d : ℝ} (hd : 0 < d) (t : ℝ)
    (y : Y) : 0 ≤ 1 - tubeCutoff σ d t y ∧ 1 - tubeCutoff σ d t y ≤ 3 / d * ‖σ t y‖ := by
  obtain ⟨h1, h2⟩ := tubeCutoff_mem_Icc (σ := σ) (a := d) (t := t) (y := y)
  refine ⟨sub_nonneg.2 h2, ?_⟩
  rcases le_or_gt (d / 3) ‖σ t y‖ with h3 | h3
  · rw [div_mul_eq_mul_div, le_div_iff₀ hd]
    nlinarith
  · rw [tubeCutoff_eq_one hd h3.le, sub_self]
    positivity

/-- A vector that is close to another one is close to multiples of it. -/
private theorem norm_sub_smul_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {a b : V}
    {χ C D K s : ℝ} (hχ : 0 ≤ 1 - χ) (hχ' : 1 - χ ≤ D * s) (hab : ‖a - b‖ ≤ C * s) (hb : ‖b‖ ≤ K) :
    ‖a - χ • b‖ ≤ (C + D * K) * s := by
  have h1 : a - χ • b = (a - b) + (1 - χ) • b := by module
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg hχ]
  have h2 := mul_le_mul hχ' hb (norm_nonneg _) (hχ.trans hχ')
  linarith

/-- The size of a border at a point. -/
private theorem sq_mul_norm_sq_le {V : Type*} [NormedAddCommGroup V]
    {κ ρ m s E A D C K ε : ℝ} {h h₀ : V} (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hm : 0 ≤ m) (hm1 : m ≤ 1)
    (hs : 0 ≤ s) (hε : ε ≤ 1) (hD0 : 0 ≤ D) (hC : 0 ≤ C) (hD : (1 + ρ * s) * m ≤ D * ε)
    (hE : |E + √(2 * κ) * ρ * m| ≤ A) (hh : ‖h‖ ≤ K) (hhh : ‖h - h₀‖ ≤ C * s) :
    E ^ 2 * ‖h‖ ^ 2 ≤ 2 * (2 * κ) * D * (ρ ^ 2 * (‖h₀‖ ^ 2 * ε)) +
      2 * (A * K + √(2 * κ) * D * C) ^ 2 := by
  have hA : 0 ≤ A := (abs_nonneg _).trans hE
  have h1 : |E| ≤ A + √(2 * κ) * ρ * m := by
    have h2 := abs_sub_abs_le_abs_sub E (-(√(2 * κ) * ρ * m))
    rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ √(2 * κ) * ρ * m), sub_neg_eq_add] at h2
    linarith
  have h2 : ‖h‖ ≤ ‖h₀‖ + C * s := by
    have h3 := norm_sub_norm_le h h₀
    linarith
  have h3 : ρ * s * m ≤ D := ((mul_le_mul_of_nonneg_right (by linarith) hm).trans hD).trans
    (mul_le_of_le_one_right hD0 hε)
  have h4 : m ≤ D * ε := (le_mul_of_one_le_left hm (by nlinarith)).trans hD
  have h5 : |E| * ‖h‖ ≤ √(2 * κ) * ρ * m * ‖h₀‖ + (A * K + √(2 * κ) * D * C) := by
    have h6 := mul_le_mul_of_nonneg_left hh hA
    have h7 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ √(2 * κ) * ρ * m)
    have h8 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ √(2 * κ) * C)
    have h9 := mul_le_mul_of_nonneg_right h1 (norm_nonneg h)
    linarith
  have h6 : (√(2 * κ) * ρ * m * ‖h₀‖) ^ 2 ≤ 2 * κ * D * (ρ ^ 2 * (‖h₀‖ ^ 2 * ε)) := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have h7 : m ^ 2 ≤ D * ε := (pow_le_of_le_one hm hm1 two_ne_zero).trans h4
    have h8 := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ 2 * κ * ρ ^ 2 * ‖h₀‖ ^ 2)
    linarith
  have h7 := pow_le_pow_left₀ (by positivity) h5 2
  rw [mul_pow, sq_abs] at h7
  have h8 := add_sq_le (a := √(2 * κ) * ρ * m * ‖h₀‖) (b := A * K + √(2 * κ) * D * C)
  linarith

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {d : ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)
  (hd : IsRetraction e σ d foot R) (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h, ‖h‖ ≤ C *
    (‖R t y h‖ + ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖))

include hn hn1 hv hv1 hσ hd hc

/-- The times at which a one-form on the curve is not zero, on the normal discs. -/
private theorem exists_spread_eq_zero (K : ℝ) : ∃ C, 0 ≤ C ∧ ∀ (h : ℝ → Y → ℍ[ℝ]) (a : ℝ),
    IsTestField Ω (spread σ d foot h) → (∀ t y, h t y ≠ 0 → t ∈ Icc a (a + K)) →
      ∀ p ∉ Icc (a - C) (a + C) ×ˢ univ, h p.1 p.2 = 0 ∧ spread σ d foot h p.1 p.2 = 0 := by
  obtain ⟨C, hC, h1⟩ := exists_abs_time_sub_le hn hn1 hv hv1 hσ hd hc
  refine ⟨C + |K|, by positivity, fun h a hS ha p hp => ⟨?_, ?_⟩⟩
  · by_contra h3
    have h4 := ha _ _ h3
    exact hp ⟨⟨by linarith [h4.1, abs_nonneg K], by linarith [h4.2, le_abs_self K]⟩, mem_univ _⟩
  · by_contra h3
    obtain ⟨-, h4, -, h5⟩ := hS.foot_mem hd h3
    have h6 := abs_le.1 (h1 p h4 h5)
    have h7 := ha _ _ (right_ne_zero_of_smul h3)
    exact hp ⟨⟨by linarith [h6.1, h7.1, abs_nonneg K], by linarith [h6.2, h7.2, le_abs_self K]⟩,
      mem_univ _⟩

variable (hΩ : ∀ p q : ℝ × Y, ‖σ p.1 p.2‖ < d → ‖σ q.1 q.2‖ < d → foot p = foot q → p ∈ Ω → q ∈ Ω)

include hΩ

/-- A one-form that is bounded with its derivatives is close to one that is constant on discs. -/
private theorem exists_norm_sub_spread_le (K : ℝ) : ∃ C, 0 ≤ C ∧ ∀ h : ℝ → Y → ℍ[ℝ],
    IsTestField Ω h → (∀ t y i, ‖h t y‖ ≤ K ∧ ‖pathDeriv e h t y (unit i)‖ ≤ K) →
      IsTestField Ω (spread σ d foot h) ∧
        ∀ t y, ‖h t y - spread σ d foot h t y‖ ≤ C * ‖σ t y‖ := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_norm_sub_foot_le hn hn1 hv hv1 hσ hd hc K
  have hd0 := hd.pos
  refine ⟨C₁ + 3 / d * |K|, by positivity, fun h hh hK => ?_⟩
  have hS : IsTestField Ω (spread σ d foot h) := isTestField_spread_of_tsupport hn hn1 hv hv1 hσ hd
    hΩ hc hh hh.1 fun p _ hp =>
      image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Y => h p.1 p.2) hp
  have hK' (t : ℝ) (y : Y) : ‖h t y‖ ≤ |K| := (hK t y 0).1.trans (le_abs_self K)
  refine ⟨hS, fun t y => ?_⟩
  obtain ⟨h3, h4⟩ := one_sub_tubeCutoff_le σ hd0 t y
  by_cases hp : (t, y) ∈ Ω
  · rcases lt_or_ge ‖σ t y‖ d with h5 | h5
    · have h6 := hd.eq_zero (t, y) h5
      have h7 : foot (t, y) ∈ Ω :=
        hΩ (t, y) (foot (t, y)) h5 (by rw [h6, norm_zero]; exact hd0) (hd.eq_self _ h6).symm hp
      exact norm_sub_smul_le h3 h4 (h1 h hh.1 (fun t y k => (hK t y k).2) (t, y) h5 h7)
        (hK' (foot (t, y)).1 (foot (t, y)).2)
    · have h6 := norm_sub_smul_le (a := h t y) (b := h t y) h3 h4 (C := C₁)
        (by rw [sub_self, norm_zero]; positivity) (hK' t y)
      rw [tubeCutoff_eq_zero hd0 (by linarith), zero_smul] at h6
      rwa [spread, tubeCutoff_eq_zero hd0 (by linarith), zero_smul]
  · have h5 : h t y = 0 := image_eq_zero_of_notMem_tsupport (x := (t, y))
      (f := fun p : ℝ × Y => h p.1 p.2) fun h5 => hp (hh.2.2 h5)
    have h6 : spread σ d foot h t y = 0 := image_eq_zero_of_notMem_tsupport (x := (t, y))
      (f := fun p : ℝ × Y => spread σ d foot h p.1 p.2) fun h5 => hp (hS.2.2 h5)
    rw [h5, h6, sub_zero, norm_zero]
    positivity

variable [MeasurableSpace Y] [BorelSpace Y]

include hvl

/-- One-forms that are bounded with their derivatives and vanish off a bounded interval of times,
and their values on the curve. -/
theorem exists_border_le (K : ℝ) : ∃ C, 0 ≤ C ∧ ∀ (h : ℝ → Y → ℍ[ℝ]) (a : ℝ), IsTestField Ω h →
    (∀ t y i, ‖h t y‖ ≤ K ∧ ‖pathDeriv e h t y (unit i)‖ ≤ K) →
    (∀ t y, h t y ≠ 0 → t ∈ Icc a (a + K)) → IsTestField Ω (spread σ d foot h) ∧
      √(curveIntegral e σ foot fun t y => ‖h t y‖ ^ 2) ≤ C ∧
      (∀ t y, ‖h t y‖ ≤ C ∧ ‖h t y - spread σ d foot h t y‖ ≤ C * ‖σ t y‖) ∧
      ∀ p ∉ Icc (a - C) (a + C) ×ˢ univ, h p.1 p.2 = 0 ∧ spread σ d foot h p.1 p.2 = 0 := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_norm_sub_spread_le hn hn1 hv hv1 hσ hd hc hΩ K
  obtain ⟨C₂, hC₂, h2⟩ := exists_spread_eq_zero hn hn1 hv hv1 hσ hd hc K
  obtain ⟨C₃, hC₃, h3⟩ := exists_sqrt_curveIntegral_le hn hn1 hv hvl hv1 hσ hd hc
  obtain ⟨C, hC⟩ : ∃ C, ∀ x ∈ ({|K|, C₁, C₂, C₃ * (|K| * √(2 * C₂ * (frameVolume e).real univ))} :
    Finset ℝ), x ≤ C := Finset.exists_le _
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hC
  obtain ⟨a1, a2, a3, a4⟩ := hC
  refine ⟨C, hC₁.trans a2, fun h a hh hK ha => ?_⟩
  obtain ⟨hH, h4⟩ := h1 h hh hK
  have hhK (t : ℝ) (y : Y) : ‖h t y‖ ≤ |K| := (hK t y 0).1.trans (le_abs_self K)
  refine ⟨hH, ((h3 h ⟨hh.1, hh.2.1, subset_univ _⟩ hH).trans (mul_le_mul_of_nonneg_left
    (pathMean_le_of_forall_eq_zero he a hC₂ (abs_nonneg K) (fun t y => ?_)
      fun p hp => (h2 h a hH ha p hp).2) hC₃)).trans a4, fun t y => ⟨(hhK t y).trans a1,
        (h4 t y).trans (mul_le_mul_of_nonneg_right a2 (norm_nonneg _))⟩, fun p hp =>
          h2 h a hH ha p fun hp' => hp ⟨Icc_subset_Icc (by linarith) (by linarith) hp'.1, hp'.2⟩⟩
  rw [spread, norm_smul, Real.norm_of_nonneg tubeCutoff_mem_Icc.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) tubeCutoff_mem_Icc.2).trans (hhK _ _)

variable (hf : IsProfile κ f) (hκ : 0 < κ)

include hf hκ

/-- The norm of a border. -/
theorem exists_pathMean_borderField_le (K : ℝ) : ∃ C : ℝ, ∀ (ρ : ℝ) (φ h : ℝ → Y → ℍ[ℝ]), 1 ≤ ρ →
      (∀ p ∈ Ω, ‖φ p.1 p.2 - vortexSpinor κ f ρ σ B p.1 p.2‖ ≤ 1) →
      IsTestField Ω h → (∀ t y i, ‖h t y‖ ≤ K ∧ ‖pathDeriv e h t y (unit i)‖ ≤ K) →
      (∃ a, ∀ t y, h t y ≠ 0 → t ∈ Icc a (a + K)) →
      pathMean e (borderField (2 * κ * ρ ^ 2) φ h) ≤ C := by
  obtain ⟨-, -, b, D, hb, hD, hm⟩ := exists_profileWeight hf hκ
  obtain ⟨C₁, hC₁, h1⟩ := exists_integral_mul_exp_le hn hn1 hv hvl hv1 hσ hd hc hb
  obtain ⟨C, hC, h2⟩ := exists_border_le hn hn1 hv hvl hv1 hσ hd hc hΩ K
  obtain ⟨M', hM'⟩ := hσ.exists_norm_le []
  obtain ⟨A, hA, h3⟩ := exists_abs_div_add_le hf hκ σ fun t y => (hM' t y).2.2
  set A' := 2 * (A * C + √(2 * κ) * D * C) ^ 2
  refine ⟨√(2 * (2 * κ) * D * (C₁ * C ^ 2) + A' * (2 * C * (frameVolume e).real univ)),
    fun ρ φ h hρ hφ hh hK ⟨a, ha⟩ => Real.sqrt_le_sqrt ?_⟩
  obtain ⟨hH, h4, h5, h6⟩ := h2 h a hh hK ha
  have h7 := h1 ρ h hρ ⟨hh.1, hh.2.1, subset_univ _⟩ hH
  have hS : MeasurableSet (Icc (a - C) (a + C) ×ˢ (univ : Set Y)) := measurableSet_Icc.prod .univ
  obtain ⟨hμ, hμ'⟩ := measure_Icc_prod_univ he a hC
  have hσc := hσ.contMDiff.continuous
  have i1 : Integrable (fun p : ℝ × Y => 2 * (2 * κ) * D * (ρ ^ 2 *
      (‖spread σ d foot h p.1 p.2‖ ^ 2 * Real.exp (-(b * (ρ * ‖σ p.1 p.2‖))))))
        (volume.prod (frameVolume e)) :=
    (((hH.integrable_mul_norm_sq he (h := fun p : ℝ × Y => Real.exp (-(b * (ρ * ‖σ p.1 p.2‖))))
      (by fun_prop)).congr (.of_forall fun p => mul_comm _ _)).const_mul _).const_mul _
  have i2 : Integrable ((Icc (a - C) (a + C) ×ˢ (univ : Set Y)).indicator fun _ => A')
      (volume.prod (frameVolume e)) :=
    (integrableOn_const hμ enorm_ne_top).integrable_indicator hS
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (i1.add i2)
    (.of_forall fun p => ?_)).trans ?_
  · have h8 : 0 ≤ 2 * (2 * κ) * D * (ρ ^ 2 * (‖spread σ d foot h p.1 p.2‖ ^ 2 *
        Real.exp (-(b * (ρ * ‖σ p.1 p.2‖))))) := by positivity
    have h9 : 0 ≤ (Icc (a - C) (a + C) ×ˢ (univ : Set Y)).indicator (fun _ => A') p :=
      indicator_nonneg (fun _ _ => by positivity) p
    simp only [Pi.add_apply]
    rw [borderField, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, norm_zero,
      zero_pow two_ne_zero, add_zero, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    by_cases h10 : h p.1 p.2 = 0
    · rw [h10, norm_zero, zero_pow two_ne_zero, mul_zero]
      exact add_nonneg h8 h9
    have h11 : p ∈ Icc (a - C) (a + C) ×ˢ (univ : Set Y) := by_contra fun h => h10 (h6 p h).1
    have hx : 0 ≤ ρ * ‖σ p.1 p.2‖ := by positivity
    rw [indicator_of_mem h11]
    exact sq_mul_norm_sq_le hκ.le (zero_le_one.trans hρ) (hm _ hx).1 (sub_le_self _ (sq_nonneg _))
      (norm_nonneg _) (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hb.le hx))) hD hC
      (hm _ hx).2.1 (h3 ρ p.1 p.2 (φ p.1 p.2) hρ (hφ p (hh.2.2 (subset_tsupport _ h10))))
      (h5 _ _).1 (h5 _ _).2
  · have h8 : ∫ p, (Icc (a - C) (a + C) ×ˢ univ).indicator (fun _ => A') p
        ∂(volume.prod (frameVolume e)) = A' * (2 * C * (frameVolume e).real univ) := by
      rw [integral_indicator_const _ hS, hμ', smul_eq_mul, mul_comm]
    rw [integral_add' i1 i2, h8, integral_const_mul, integral_const_mul]
    have h9 := mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.1 h4).2 hC₁
    exact add_le_add (mul_le_mul_of_nonneg_left (h7.trans h9) (by positivity)) le_rfl

end SeibergWitten.VortexSurface
