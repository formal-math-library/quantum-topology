/-
The energy of the fast part of a pair near the ray of vortices.
-/
import Canon.Lemmas.SeibergWitten.ZeroLine.ReducedHessian

/-!
# The energy of the fast part

On the product of two planes let a pair solve the linearised equations near the ray of vortices up
to terms that are small against the fast part. The equations for `β = 0` bound the derivatives of
the fast part by the part `β` of the solution and by multiples of the energy.

## Main results

* `SeibergWitten.ZeroLine.norm_base_sq_le`, `SeibergWitten.ZeroLine.norm_snd_sq_le`: the equations
  for the slow part at a point.
* `SeibergWitten.ZeroLine.exists_integral_energy_le`: the energy of the fast part.
-/

open Complex MeasureTheory SeibergWitten.VortexLine
open scoped ContDiff

noncomputable section

namespace SeibergWitten.ZeroLine

variable {κ : ℝ}

section Point

variable {m : ℂ} {c : ℂ → ℝ} {g : ℂ → ℂ → ℝ} {x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)} {ε : ℝ}
  {b z : ℂ} {S q : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))} (hκ : 0 ≤ κ)
  (hε1 : ε ≤ 1)
  (hS : ‖S - baseHessian κ m g x y b z‖ ≤ ε * ‖betaSection m (g b) z‖ * (‖x b z‖ + ‖y b z‖))
include hκ hε1 hS

/-- The equations with a small term, without the part `β`. -/
private theorem norm_add_sq_le_of_norm_sub_le :
    ‖baseDeriv x 1 b z + I • baseDeriv x I b z + (hessian κ 0 (g b) (x b) (y b) z).fst +
        q.fst‖ ^ 2 +
      ‖baseDeriv y 1 b z - I • baseDeriv y I b z + (hessian κ 0 (g b) (x b) (y b) z).snd +
        q.snd‖ ^ 2 ≤ 3 * ‖S + q‖ ^ 2 +
          (6 + 6 * κ) * (‖betaSection m (g b) z‖ ^ 2 * (‖x b z‖ ^ 2 + ‖y b z‖ ^ 2)) := by
  set T := WithLp.toLp 2 (baseDeriv x 1 b z + I • baseDeriv x I b z,
    baseDeriv y 1 b z - I • baseDeriv y I b z) with hT
  have h1 := WithLp.prod_norm_sq_eq_of_L2 (T + hessian κ 0 (g b) (x b) (y b) z + q)
  have h2 : T + hessian κ 0 (g b) (x b) (y b) z + q = (S + q) + -(S - baseHessian κ m g x y b z) +
      -(hessian κ m (g b) (x b) (y b) z - hessian κ 0 (g b) (x b) (y b) z) := by
    rw [baseHessian, hT]
    simp only [baseDeriv]
    abel
  have h3 := norm_add_add_sq_le (S + q) (-(S - baseHessian κ m g x y b z))
    (-(hessian κ m (g b) (x b) (y b) z - hessian κ 0 (g b) (x b) (y b) z))
  rw [← h2, norm_neg, norm_neg, norm_hessian_sub_hessian_zero_sq _ _ _ _ _ hκ, h1] at h3
  refine h3.trans ?_
  have h4 : ‖S - baseHessian κ m g x y b z‖ ^ 2 ≤
      2 * (‖betaSection m (g b) z‖ ^ 2 * (‖x b z‖ ^ 2 + ‖y b z‖ ^ 2)) := by
    have h5 : ε * ‖betaSection m (g b) z‖ * (‖x b z‖ + ‖y b z‖) ≤
        ‖betaSection m (g b) z‖ * (‖x b z‖ + ‖y b z‖) := by
      rw [mul_assoc]
      exact mul_le_of_le_one_left (by positivity) hε1
    refine (pow_le_pow_left₀ (norm_nonneg _) (hS.trans h5) 2).trans ?_
    rw [mul_pow, mul_left_comm]
    exact mul_le_mul_of_nonneg_left add_sq_le (sq_nonneg _)
  linarith

variable (hm : m ≠ 0)
include hm

/-- The derivative of the slow part along the base. -/
theorem norm_base_sq_le (hq : ‖q.fst‖ ≤ ε * √(fieldSize (c b) m z) * ‖y b z‖) :
    ‖baseDeriv x 1 b z + I • baseDeriv x I b z‖ ^ 2 ≤ 9 * ‖S + q‖ ^ 2 +
      18 * (1 + κ) * (‖betaSection m (g b) z‖ ^ 2 * (‖x b z‖ ^ 2 + ‖y b z‖ ^ 2)) +
        3 * ε ^ 2 * (fieldSize (c b) m z * ‖y b z‖ ^ 2) +
          3 * ‖(hessian κ 0 (g b) (x b) (y b) z).fst‖ ^ 2 := by
  have h1 := norm_add_sq_le_of_norm_sub_le (q := q) hκ hε1 hS
  have h2 := norm_add_add_sq_le (baseDeriv x 1 b z + I • baseDeriv x I b z +
    (hessian κ 0 (g b) (x b) (y b) z).fst + q.fst) (-(hessian κ 0 (g b) (x b) (y b) z).fst) (-q.fst)
  have h3 := pow_le_pow_left₀ (norm_nonneg _) hq 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (fieldSize_pos hm _ _).le] at h3
  rw [norm_neg, norm_neg, add_right_comm, add_neg_cancel_right, add_neg_cancel_right] at h2
  have h4 := sq_nonneg ‖baseDeriv y 1 b z - I • baseDeriv y I b z +
    (hessian κ 0 (g b) (x b) (y b) z).snd + q.snd‖
  linarith

/-- The equation for the slow part in a plane. -/
theorem norm_snd_sq_le (hε : 0 ≤ ε)
    (hq : ‖q.snd‖ ≤ ε * √(fieldSize (c b) m z) * (‖x b z‖ + ‖y b z‖)) :
    ‖(hessian κ 0 (g b) (x b) (y b) z).snd‖ ^ 2 ≤ 9 * ‖S + q‖ ^ 2 +
      18 * (1 + κ) * (‖betaSection m (g b) z‖ ^ 2 * (‖x b z‖ ^ 2 + ‖y b z‖ ^ 2)) +
        6 * (fieldSize (c b) m z * (‖x b z‖ ^ 2 + ‖y b z‖ ^ 2)) +
          12 * ‖fderiv ℝ (fun b => y b z) b‖ ^ 2 := by
  have h1 := norm_add_sq_le_of_norm_sub_le (q := q) hκ hε1 hS
  have h2 := norm_add_add_sq_le (baseDeriv y 1 b z - I • baseDeriv y I b z +
    (hessian κ 0 (g b) (x b) (y b) z).snd + q.snd)
      (-(baseDeriv y 1 b z - I • baseDeriv y I b z)) (-q.snd)
  have hF := (fieldSize_pos hm (c b) z).le
  have h3 := pow_le_pow_left₀ (norm_nonneg _) hq 2
  rw [mul_pow, mul_pow, Real.sq_sqrt hF] at h3
  have h4 : ‖baseDeriv y 1 b z - I • baseDeriv y I b z‖ ^ 2 ≤
      4 * ‖fderiv ℝ (fun b => y b z) b‖ ^ 2 := by
    have h5 (v : ℂ) (hv : ‖v‖ = 1) : ‖baseDeriv y v b z‖ ≤ ‖fderiv ℝ (fun b => y b z) b‖ :=
      ((fderiv ℝ (fun b => y b z) b).le_opNorm v).trans_eq (by rw [hv, mul_one])
    have h6 : ‖baseDeriv y 1 b z - I • baseDeriv y I b z‖ ≤ 2 * ‖fderiv ℝ (fun b => y b z) b‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_I, one_mul, two_mul]
      exact add_le_add (h5 1 norm_one) (h5 I norm_I)
    exact (pow_le_pow_left₀ (norm_nonneg _) h6 2).trans_eq (by ring)
  have h5 : ε ^ 2 * fieldSize (c b) m z * (‖x b z‖ + ‖y b z‖) ^ 2 ≤
      2 * (fieldSize (c b) m z * (‖x b z‖ ^ 2 + ‖y b z‖ ^ 2)) := by
    rw [mul_assoc]
    refine (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hε hε1)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left add_sq_le hF
  have h6 : baseDeriv y 1 b z - I • baseDeriv y I b z + (hessian κ 0 (g b) (x b) (y b) z).snd +
      q.snd + -(baseDeriv y 1 b z - I • baseDeriv y I b z) + -q.snd =
        (hessian κ 0 (g b) (x b) (y b) z).snd := by abel
  rw [norm_neg, norm_neg, h6] at h2
  have h7 := sq_nonneg ‖baseDeriv x 1 b z + I • baseDeriv x I b z +
    (hessian κ 0 (g b) (x b) (y b) z).fst + q.fst‖
  linarith

end Point

/-- Two parts of an equation from the sum of their products. -/
private theorem integral_norm_sq_le_of_mixed {P V : Type*} [TopologicalSpace P] [MeasurableSpace P]
    [OpensMeasurableSpace P] {μ : Measure P} [IsFiniteMeasureOnCompacts μ] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {A B Q X Y q q' y : P → V} {E F : P → ℝ} (hA : Continuous A)
    (hB : Continuous B) (hX : Continuous X) (hY : Continuous Y) (hq' : Continuous q')
    (hQ : Continuous Q) (hy : Continuous y) (hAc : HasCompactSupport A)
    (hYc : HasCompactSupport Y) (hyc : HasCompactSupport y) (hE : Integrable E μ)
    (hF : Integrable F μ) (hEF : ∀ p, ‖X p + A p + q p‖ * ‖A p‖ +
      ‖Y p + B p + q' p‖ * ‖Y p‖ + ‖q p‖ * ‖A p‖ + ‖Q p‖ * ‖y p‖ + |E p| ≤ F p)
    (h1 : ∫ p, ((inner ℂ (X p) (A p)).re + (inner ℂ (Y p) (B p)).re) ∂μ = ∫ p, E p ∂μ)
    (h2 : ∫ p, (inner ℂ (q' p) (Y p)).re ∂μ = -∫ p, (inner ℂ (Q p) (y p)).re ∂μ) :
    ∫ p, (‖A p‖ ^ 2 + ‖Y p‖ ^ 2) ∂μ ≤ ∫ p, F p ∂μ := by
  have hi {u v : P → V} (hu : Continuous u) (hv : Continuous v) (hvc : HasCompactSupport v) :
      Integrable (fun p => (inner ℂ (u p) (v p)).re) μ :=
    ((hu.inner (𝕜 := ℂ) hv).integrable_of_hasCompactSupport (hvc.mono fun p hp hp' => hp
      (by simp [show v p = 0 from hp']))).re
  have h6 := hi hQ hy hyc
  have h7 := hi hq' hY hYc
  have h8 : Integrable (fun p => (inner ℂ (X p) (A p)).re + (inner ℂ (Y p) (B p)).re) μ :=
    (hi hX hA hAc).add ((hY.inner (𝕜 := ℂ) hB).integrable_of_hasCompactSupport
      (hYc.mono fun p hp hp' => hp (by simp [show Y p = 0 from hp']))).re
  have h9 : Integrable (fun p => ‖A p‖ ^ 2 + ‖Y p‖ ^ 2) μ :=
    (integrable_norm_sq hA hAc).add (integrable_norm_sq hY hYc)
  have h10 := integral_mono (((h9.fun_add h7).fun_add h8).fun_add (h6.fun_add hE.fun_neg)) hF
    fun p => ?_
  · rw [integral_add ((h9.fun_add h7).fun_add h8) (h6.fun_add hE.fun_neg),
      integral_add (h9.fun_add h7) h8, integral_add h9 h7, integral_add h6 hE.fun_neg,
      integral_neg, h1, h2] at h10
    linarith
  · have h10 (u v : V) : |(inner ℂ u v).re| ≤ ‖u‖ * ‖v‖ :=
      (abs_re_le_norm _).trans (norm_inner_le_norm u v)
    have h11 := abs_le.1 (h10 (X p + A p + q p) (A p))
    have h12 := abs_le.1 (h10 (Y p + B p + q' p) (Y p))
    have h13 := abs_le.1 (h10 (q p) (A p))
    have h14 := abs_le.1 (h10 (Q p) (y p))
    have h16 := inner_self_eq_norm_sq (𝕜 := ℂ) (A p)
    have h17 := inner_self_eq_norm_sq (𝕜 := ℂ) (Y p)
    have h18 := inner_re_symm (𝕜 := ℂ) (B p) (Y p)
    simp only [RCLike.re_to_complex] at h16 h17 h18
    simp only [inner_add_left, add_re] at h11 h12
    dsimp only
    linarith [h11.2, h12.2, h13.1, h14.2, neg_abs_le (E p), hEF p]

/-- The energy of the fast part in terms of products. -/
private theorem exists_integral_le_of_mul_le (hκ : 0 < κ) : ∃ C : ℝ, 0 < C ∧ ∀ {m : ℂ} {c : ℂ → ℝ}
    {g : ℂ → ℂ → ℝ}, m ≠ 0 → ContDiff ℝ ∞ c → (∀ b, IsPotential κ (c b) m (g b)) →
      ∀ x y q q' : ℂ → ℂ → EuclideanSpace ℂ (Fin 2),
        ContDiff ℝ ∞ (fun p : ℂ × ℂ => x p.1 p.2) → ContDiff ℝ ∞ (fun p : ℂ × ℂ => y p.1 p.2) →
        HasCompactSupport (fun p : ℂ × ℂ => x p.1 p.2) →
        HasCompactSupport (fun p : ℂ × ℂ => y p.1 p.2) →
        ContDiff ℝ ∞ (fun p : ℂ × ℂ => q' p.1 p.2) → ∀ F : ℂ × ℂ → ℝ, Integrable F →
          (∀ b z, ‖baseDeriv x 1 b z + I • baseDeriv x I b z +
              (hessian κ 0 (g b) (x b) (y b) z).fst + q b z‖ *
                ‖(hessian κ 0 (g b) (x b) (y b) z).fst‖ +
              ‖baseDeriv y 1 b z - I • baseDeriv y I b z +
                (hessian κ 0 (g b) (x b) (y b) z).snd + q' b z‖ *
                  ‖baseDeriv y 1 b z - I • baseDeriv y I b z‖ +
              ‖q b z‖ * ‖(hessian κ 0 (g b) (x b) (y b) z).fst‖ +
              ‖baseDeriv q' 1 b z + I • baseDeriv q' I b z‖ * ‖y b z‖ +
              C * ‖fderiv ℝ c b‖ * (‖z‖ + (√(fieldSize (c b) m z))⁻¹) * (‖x b z‖ * ‖y b z‖) ≤
            F (b, z)) →
          ∫ p : ℂ × ℂ, (‖(hessian κ 0 (g p.1) (x p.1) (y p.1) p.2).fst‖ ^ 2 +
              ‖baseDeriv y 1 p.1 p.2 - I • baseDeriv y I p.1 p.2‖ ^ 2) ≤ ∫ p, F p := by
  obtain ⟨C, hC, h⟩ := exists_integral_mixed_eq hκ
  refine ⟨C, hC, fun {m c g} hm hc hg x y q q' hx hy hxc hyc hq' F hF hEF => ?_⟩
  obtain ⟨E, hE, h2, h3⟩ := h hm hc hg x y hx hy hxc hyc
  have hS := (contDiff_hessian_family (κ := κ) (m := 0) (contDiff_potential hκ hm hc hg) hx
    hy).continuous
  have hSc := hasCompactSupport_hessian_family (κ := κ) (m := 0) g hxc hyc
  exact integral_norm_sq_le_of_mixed ((WithLp.fstL 2 ℝ _ _).continuous.comp hS)
    ((WithLp.sndL 2 ℝ _ _).continuous.comp hS) (continuous_base hx).1 (continuous_base hy).2
    hq'.continuous (continuous_base hq').1 hy.continuous
    (hSc.mono fun p hp hp' => hp (congrArg WithLp.fst hp')) (hasCompactSupport_base hy hyc).2 hyc hE
      hF (fun p => (add_le_add_right (h3 p) _).trans (hEF p.1 p.2)) h2
        (integral_inner_base hy hyc hq')

/-- The products in the energy of the fast part. -/
private theorem sum_mul_le {a d t t' n Q x y u v h r ζ ε μ l C K : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hr : 0 < r) (hζ : 0 ≤ ζ) (hε : 0 ≤ ε) (hl : 0 < l) (hC : 0 ≤ C)
    (hn : n ≤ ε * r * y) (hQ : Q ≤ 2 * (ε * r * (u + v + h)))
    (hμ : x * y ≠ 0 → μ * l ≤ ε * K * r ^ 2) :
    t * a + t' * d + n * a + Q * y + C * μ * (ζ + r⁻¹) * (x * y) ≤
      2 * (t ^ 2 + t' ^ 2) + (1 / 8 + ε / 2) * (a ^ 2 + d ^ 2) +
        ε * (5 * (r ^ 2 * y ^ 2) + u ^ 2 + v ^ 2 + h ^ 2) +
          ε * (C * K / l) ^ 2 * (r ^ 2 * ζ ^ 2 * x ^ 2 + x ^ 2) := by
  have h1 : t * a ≤ 2 * t ^ 2 + 1 / 8 * a ^ 2 := by linarith [sq_nonneg (4 * t - a)]
  have h2 : t' * d ≤ 2 * t' ^ 2 + 1 / 8 * d ^ 2 := by linarith [sq_nonneg (4 * t' - d)]
  have h3 : n * a ≤ ε / 2 * (r ^ 2 * y ^ 2 + a ^ 2) := by
    refine (mul_le_mul_of_nonneg_right hn ha).trans ?_
    linarith [mul_nonneg hε (sq_nonneg (r * y - a))]
  have h4 : Q * y ≤ ε * (u ^ 2 + v ^ 2 + h ^ 2 + 3 * (r ^ 2 * y ^ 2)) := by
    refine (mul_le_mul_of_nonneg_right hQ hy).trans ?_
    linarith [mul_nonneg hε (sq_nonneg (r * y - u)), mul_nonneg hε (sq_nonneg (r * y - v)),
      mul_nonneg hε (sq_nonneg (r * y - h))]
  have h5 : C * μ * (ζ + r⁻¹) * (x * y) ≤
      ε * (r ^ 2 * y ^ 2) + ε * (C * K / l) ^ 2 * (r ^ 2 * ζ ^ 2 * x ^ 2 + x ^ 2) := by
    rcases eq_or_ne (x * y) 0 with h6 | h6
    · rw [h6, mul_zero]
      positivity
    · have h7 : μ ≤ ε * K * r ^ 2 / l := (le_div_iff₀ hl).2 (hμ h6)
      have h8 : C * μ * (ζ + r⁻¹) * (x * y) ≤ C * (ε * K * r ^ 2 / l) * (ζ + r⁻¹) * (x * y) := by
        gcongr
      refine h8.trans ?_
      have h9 : C * (ε * K * r ^ 2 / l) * (ζ + r⁻¹) * (x * y) =
          ε * ((C * K / l) * ((r * ζ + 1) * x) * (r * y)) := by
        field_simp
      rw [h9, mul_assoc ε, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ hε
      have h10 := sq_nonneg ((C * K / l) * (r * ζ * x) - r * y)
      have h11 := sq_nonneg ((C * K / l) * x - r * y)
      linarith [sq_nonneg ((C * K / l) * (r * ζ * x)), sq_nonneg ((C * K / l) * x)]
  linarith [mul_nonneg hε (sq_nonneg d), mul_nonneg hε (sq_nonneg (r * y))]

/-- **The energy of the fast part** of a pair near the ray of vortices. -/
theorem exists_integral_energy_le (hκ : 0 < κ) : ∃ C : ℝ, 0 < C ∧ ∀ {m : ℂ} {c : ℂ → ℝ}
    {g : ℂ → ℂ → ℝ} {ε l K : ℝ}, m ≠ 0 → ContDiff ℝ ∞ c → (∀ b, IsPotential κ (c b) m (g b)) →
      0 ≤ ε → ε ≤ 1 → (∀ b, ‖fderiv ℝ c b‖ ≤ ε * ‖m‖) → 0 < l →
      ∀ (x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2))
        (S q : ℂ → ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)))
        (h : ℂ → ℂ → ℝ),
        ContDiff ℝ ∞ (fun p : ℂ × ℂ => x p.1 p.2) → ContDiff ℝ ∞ (fun p : ℂ × ℂ => y p.1 p.2) →
        HasCompactSupport (fun p : ℂ × ℂ => x p.1 p.2) →
        HasCompactSupport (fun p : ℂ × ℂ => y p.1 p.2) →
        ContDiff ℝ ∞ (fun p : ℂ × ℂ => q p.1 p.2) →
        (∀ b z, ‖S b z - baseHessian κ m g x y b z‖ ≤
          ε * ‖betaSection m (g b) z‖ * (‖x b z‖ + ‖y b z‖)) →
        (∀ b z, x b z ≠ 0 ∨ y b z ≠ 0 →
          ‖z‖ ≤ K * l ∧ ‖m‖ * l ≤ K * (c b + ‖m‖ ^ (2 / 3 : ℝ))) →
        (∀ b z, ‖(q b z).fst‖ ≤ ε * √(fieldSize (c b) m z) * ‖y b z‖ ∧
          ‖fderiv ℝ (fun b => (q b z).snd) b‖ ≤ ε * √(fieldSize (c b) m z) *
            (‖fderiv ℝ (fun b => x b z) b‖ + ‖fderiv ℝ (fun b => y b z) b‖ + h b z)) →
        ∀ F : ℂ × ℂ → ℝ, Integrable F → (∀ p : ℂ × ℂ, F p = 6 * ‖S p.1 p.2 + q p.1 p.2‖ ^ 2 +
          12 * (1 + κ) * (‖betaSection m (g p.1) p.2‖ ^ 2 *
            (‖x p.1 p.2‖ ^ 2 + ‖y p.1 p.2‖ ^ 2)) +
          (1 / 8 + ε / 2) * (‖(hessian κ 0 (g p.1) (x p.1) (y p.1) p.2).fst‖ ^ 2 +
              ‖baseDeriv y 1 p.1 p.2 - I • baseDeriv y I p.1 p.2‖ ^ 2) +
          ε * (5 * (fieldSize (c p.1) m p.2 * ‖y p.1 p.2‖ ^ 2) +
            ‖fderiv ℝ (fun b => x b p.2) p.1‖ ^ 2 + ‖fderiv ℝ (fun b => y b p.2) p.1‖ ^ 2 +
              h p.1 p.2 ^ 2) +
          ε * (C * K / l) ^ 2 * (fieldSize (c p.1) m p.2 * ‖p.2‖ ^ 2 * ‖x p.1 p.2‖ ^ 2 +
            ‖x p.1 p.2‖ ^ 2)) →
          ∫ p : ℂ × ℂ, (‖(hessian κ 0 (g p.1) (x p.1) (y p.1) p.2).fst‖ ^ 2 +
              ‖baseDeriv y 1 p.1 p.2 - I • baseDeriv y I p.1 p.2‖ ^ 2) ≤ ∫ p, F p := by
  obtain ⟨C, hC, h⟩ := exists_integral_le_of_mul_le hκ
  refine ⟨C, hC, fun {m c g ε l K} hm hc hg hε hε1 hcm hl x y S q h' hx hy hxc hyc hq hS hK hqs F hF
    hFp => ?_⟩
  have hq2 : ContDiff ℝ ∞ fun p : ℂ × ℂ => (q p.1 p.2).snd :=
    (WithLp.sndL 2 ℝ (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2))).contDiff.comp hq
  refine h hm hc hg x y (fun b z => (q b z).fst) (fun b z => (q b z).snd) hx hy hxc hyc hq2 F hF
    fun b z => ?_
  have hF0 := fieldSize_pos hm (c b) z
  have h1 := norm_add_sq_le_of_norm_sub_le (q := q b z) hκ.le hε1 (hS b z)
  have hQ : ‖baseDeriv (fun b z => (q b z).snd) 1 b z +
      I • baseDeriv (fun b z => (q b z).snd) I b z‖ ≤ 2 * (ε * √(fieldSize (c b) m z) *
        (‖fderiv ℝ (fun b => x b z) b‖ + ‖fderiv ℝ (fun b => y b z) b‖ + h' b z)) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_I, one_mul, two_mul]
    have h3 (v : ℂ) (hv : ‖v‖ = 1) : ‖baseDeriv (fun b z => (q b z).snd) v b z‖ ≤ _ :=
      ((fderiv ℝ (fun b => (q b z).snd) b).le_opNorm v).trans
        ((by rw [hv, mul_one] : _ = _).trans_le (hqs b z).2)
    exact add_le_add (h3 1 norm_one) (h3 I norm_I)
  have hμ (h2 : ‖x b z‖ * ‖y b z‖ ≠ 0) :
      ‖fderiv ℝ c b‖ * l ≤ ε * K * √(fieldSize (c b) m z) ^ 2 := by
    obtain ⟨h3, h4⟩ := hK b z (.inl fun h3 => h2 (by simp [h3]))
    have hK0 : 0 ≤ K := nonneg_of_mul_nonneg_left ((norm_nonneg z).trans h3) hl
    rw [Real.sq_sqrt hF0.le]
    refine (mul_le_mul_of_nonneg_right (hcm b) hl.le).trans ?_
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_left ?_ hK0)) hε
    exact add_le_add_left ((le_abs_self _).trans (le_add_of_nonneg_right (by positivity))) _
  have h2 := sum_mul_le
    (t := ‖baseDeriv x 1 b z + I • baseDeriv x I b z + (hessian κ 0 (g b) (x b) (y b) z).fst +
      (q b z).fst‖)
    (t' := ‖baseDeriv y 1 b z - I • baseDeriv y I b z + (hessian κ 0 (g b) (x b) (y b) z).snd +
      (q b z).snd‖) (d := ‖baseDeriv y 1 b z - I • baseDeriv y I b z‖)
    (norm_nonneg (hessian κ 0 (g b) (x b) (y b) z).fst) (norm_nonneg _) (norm_nonneg _)
    (Real.sqrt_pos.2 hF0) (norm_nonneg z) hε hl hC.le (hqs b z).1 hQ hμ
  rw [Real.sq_sqrt hF0.le] at h2
  rw [hFp]
  linarith

end SeibergWitten.ZeroLine
