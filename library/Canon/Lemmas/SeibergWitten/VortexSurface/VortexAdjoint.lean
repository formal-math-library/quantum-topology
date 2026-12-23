/-
The adjoint of the linearised Seiberg-Witten equations, at a vortex.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Gauge
import Canon.Lemmas.SeibergWitten.VortexSurface.Plane
import Canon.Lemmas.SeibergWitten.VortexSurface.SectionSizes
import Canon.Lemmas.SeibergWitten.VortexSurface.VortexFactors

/-!
# The adjoint equation at a vortex

The vortices along the zeros of a section `σ` have the radius `ρ⁻¹`. For a one-form `a`, the adjoint
of the linearised equations is applied to the spinor `a σ n`, cut off at that radius. The value has
order one: it contains `a` in its first component, and the derivative of `σ` along `a` in its
second. All other terms are of the order of the radius.

## Main results

* `SeibergWitten.VortexSurface.isBigO_pathHessian_fst`: the first component of the value.
* `SeibergWitten.VortexSurface.isBigO_pathHessian_snd`: the second component.
-/

open Asymptotics Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The terms of the adjoint equation that are large at the curve. -/
private theorem adjoint_main {v n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1)
    {S G G' a z : ℍ[ℝ]} (hS : imQ v * S = S * imQ n) (ha : a.re = 0) (h1 : ⟪z, S⟫ = ⟪G, a⟫)
    (h2 : ⟪z, S * imQ n⟫ = ⟪G', a⟫) :
    imQ v * G * (a * S * imQ n) * imQ n - G * (a * S * imQ n) -
      (2 * ‖S‖ ^ 2) • (alphaPart v n z * imQ n) = (2 * ⟪G' + imQ v * G, a⟫) • S := by
  have h3 := inner_smul_add_inner_smul hv hn hS z
  rw [← eq_sub_of_add_eq (alphaPart_add_betaPart v n z), h1, h2] at h3
  have hnn := imQ_mul_self_of_dotProduct_self hn
  have h4 : G * a * imQ v + imQ v * G * a =
      -((2 * ⟪imQ v * G, a⟫) • (1 : ℍ[ℝ])) - (2 * ⟪G, a⟫) • imQ v := by
    ext <;> simp [Quaternion.inner_def, ha, imQ_re] <;> ring
  have h5 : imQ v * G * (a * S * imQ n) * imQ n - G * (a * S * imQ n) =
      -((G * a * imQ v + imQ v * G * a) * S) := by
    simp only [mul_assoc, add_mul, hS, hnn]
    noncomm_ring
  rw [h5, h4, mul_smul 2 (‖S‖ ^ 2), ← smul_mul_assoc (‖S‖ ^ 2), ← h3, inner_add_left]
  simp only [sub_mul, add_mul, neg_mul, smul_mul_assoc, one_mul, hS, mul_assoc, hnn, mul_neg_one]
  module

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- A sum of derivatives of a section. -/
private theorem sum_unit_mul_pathDeriv {σ : ℝ → Y → ℍ[ℝ]} {t : ℝ} {y : Y} {a n : ℍ[ℝ]}
    (ha : a.re = 0) : ∑ k, unit k * (a * pathDeriv e σ t y (unit k) * n) =
      a * (∑ k, star (unit k) * pathDeriv e σ t y (unit k)) * n -
        (2 : ℝ) • (pathDeriv e σ t y a * n) := by
  have h1 (q : ℍ[ℝ]) : q * a = a * star q - (2 * ⟪q, a⟫) • (1 : ℍ[ℝ]) := by
    ext <;> simp [Quaternion.inner_def, ha] <;> ring
  rw [pathDeriv_eq_sum σ t y a, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.smul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, ← mul_assoc, h1]
  simp only [sub_mul, smul_mul_assoc, one_mul, mul_assoc, smul_smul]

/-- Spinors that are differentiable, as pairs. -/
private theorem mdifferentiableAt_toLp {x : ℝ → Y → ℍ[ℝ]} {p : ℝ × Y}
    (hx : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => x p.1 p.2) p) :
    MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair)
      (fun p : ℝ × Y => (WithLp.toLp 2 (0, x p.1 p.2) : SpinorPair)) p := by
  let L : ℍ[ℝ] →L[ℝ] SpinorPair :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm ∘L .inr ℝ ℍ[ℝ] ℍ[ℝ]
  exact L.differentiableAt.comp_mdifferentiableAt hx

variable [IsManifold (𝓡 3) ∞ Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- The first component of the adjoint equation on spinors. -/
theorem pathHessian_neg_one_fst {A φ x : ℝ → Y → ℍ[ℝ]} {t : ℝ} {y : Y}
    (hx : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => x p.1 p.2) (t, y)) :
    (pathHessian he u (-1) A φ (fun t y => WithLp.toLp 2 (0, x t y)) t y).fst =
      (sliceTerm u 0 he y (WithLp.toLp 2 (0, x t y))).fst +
        x t y * star (φ t y * imQ (direction he u y)) := by
  rw [pathHessian_fst (mdifferentiableAt_toLp hx)]
  simp [pathDeriv_const]

/-- The second component of the adjoint equation on spinors. -/
theorem pathHessian_neg_one_snd {A φ x : ℝ → Y → ℍ[ℝ]} {t : ℝ} {y : Y}
    (hx : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => x p.1 p.2) (t, y)) :
    (pathHessian he u (-1) A φ (fun t y => WithLp.toLp 2 (0, x t y)) t y).snd =
      (1 / 2 : ℝ) • (A t y * x t y * imQ (direction he u y)) - dirac he u y 0 (x t y) 0 -
        ∑ k, unit k * pathDeriv e x t y (unit k) := by
  have h1 := dirac_add he u y 0 0 (x t y) (fun i => pathDeriv e x t y (unit i.succ)) 0
  have h2 : dirac he u y 0 0 (fun i => pathDeriv e x t y (unit i.succ)) =
      ∑ i : Fin 3, unit i.succ * pathDeriv e x t y (unit i.succ) := by
    have h3 (k : Fin 3) : unit k.succ = imQ (Pi.single k 1) := by fin_cases k <;> rfl
    simp [h3, dirac, SeibergWitten.spinorDeriv, clifford]
  have h3 : (A t y).im - ((-1 * (A t y).re : ℝ) : ℍ[ℝ]) = A t y := by ext <;> simp
  rw [zero_add, add_zero, h2] at h1
  rw [pathHessian_snd (mdifferentiableAt_toLp hx), Fin.sum_univ_succ, h3]
  simp only [WithLp.toLp_snd, WithLp.toLp_fst, zero_mul, zero_add, h1]
  rw [neg_one_smul, show unit 0 = 1 from rfl, one_mul]
  abel

/-- The second component of the adjoint equation at a vortex, on a spinor that is cut off at the
radius of the vortex. -/
private theorem pathHessian_exp_smul_snd {v : ℝ → Y → Fin 3 → ℝ} {κ ρ : ℝ} {g : ℂ → ℝ}
    {σ P Q φ q : ℝ → Y → ℍ[ℝ]} {t : ℝ} {y : Y} (hg : IsProfile κ g) (hρ : 0 < ρ)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    (hσv : ∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y))
    (hq : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => q p.1 p.2)
      (t, y)) :
    (pathHessian he u (-1) (fun t y => vortexForm he u v g ρ P σ t y + Q t y) φ
      (fun t y => WithLp.toLp 2 (0, Real.exp (g (ρ * ‖σ t y‖ : ℝ)) • q t y)) t y).snd =
    Real.exp (g (ρ * ‖σ t y‖ : ℝ)) • ((1 / 2 : ℝ) • ((P t y + Q t y) * q t y *
      imQ (direction he u y)) - dirac he u y 0 (q t y) 0 - (ρ ^ 2 * slope g (ρ * ‖σ t y‖)) •
        (σ t y * imQ (direction he u y) * star (pathDirac he u P σ t y) * q t y *
          imQ (direction he u y)) + (ρ ^ 2 * slope g (ρ * ‖σ t y‖)) •
        (imQ (v t y) * normalVector e σ t y (σ t y) * q t y * imQ (direction he u y) -
          normalVector e σ t y (σ t y) * q t y) - ∑ k, unit k * pathDeriv e q t y (unit k)) := by
  have hG := contMDiff_profile (ρ := ρ) hg hn hn1 hv hv1 hσ hσv
  have hσ1 := hσ.mdifferentiableAt (x := (t, y)) (by simp)
  have hE : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ)
      (fun p : ℝ × Y => Real.exp (g (ρ * ‖σ p.1 p.2‖ : ℝ))) (t, y) :=
    (Real.contDiff_exp.comp_contMDiff hG).mdifferentiableAt (by simp)
  have h1 (h : ℍ[ℝ]) : pathDeriv e (fun s z => g (ρ * ‖σ s z‖ : ℝ)) t y h =
      ρ ^ 2 * slope g (ρ * ‖σ t y‖) * ⟪pathDeriv e σ t y h, σ t y⟫ := by
    rw [pathDeriv_profile hg hρ hn hn1 hv hv1 hσ hσv, pathDeriv_norm_sq hσ1]
    ring
  have h2 (h : ℍ[ℝ]) : pathDeriv e (fun s z => Real.exp (g (ρ * ‖σ s z‖ : ℝ))) t y h =
      Real.exp (g (ρ * ‖σ t y‖ : ℝ)) * (ρ ^ 2 * slope g (ρ * ‖σ t y‖) *
        ⟪pathDeriv e σ t y h, σ t y⟫) := by
    rw [pathDeriv_comp (f := fun s z => g (ρ * ‖σ s z‖ : ℝ)) (hG.mdifferentiableAt (by simp))
      Real.differentiableAt_exp, fderiv_eq_smul_deriv, Real.deriv_exp, h1, smul_eq_mul, mul_comm]
  have h3 : pathGradient e (fun s z => g (ρ * ‖σ s z‖ : ℝ)) t y =
      (ρ ^ 2 * slope g (ρ * ‖σ t y‖)) • normalVector e σ t y (σ t y) := by
    simp only [pathGradient, normalVector, h1, Finset.smul_sum, smul_smul]
  have h4 := dirac_smul he u y 0 (Real.exp (g (ρ * ‖σ t y‖ : ℝ))) (q t y) 0
  rw [smul_zero] at h4
  have h5 : ∑ k, unit k * pathDeriv e (fun t y => Real.exp (g (ρ * ‖σ t y‖ : ℝ)) • q t y) t y
      (unit k) = Real.exp (g (ρ * ‖σ t y‖ : ℝ)) • ((ρ ^ 2 * slope g (ρ * ‖σ t y‖)) •
        (normalVector e σ t y (σ t y) * q t y) + ∑ k, unit k * pathDeriv e q t y (unit k)) := by
    have h6 (h : ℍ[ℝ]) :=
      pathDeriv_smul (e := e) (c := fun s z => Real.exp (g (ρ * ‖σ s z‖ : ℝ))) hE hq h
    simp only [h6, h2, normalVector, mul_add, Finset.sum_add_distrib, Finset.sum_mul,
      Finset.smul_sum, smul_add, mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
  rw [pathHessian_neg_one_snd (hE.smul hq), h4, h5, vortexForm, h3]
  simp only [two_mul, add_mul, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
  module

variable {v : ℝ → Y → Fin 3 → ℝ} {κ : ℝ} {g : ℂ → ℝ} {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]}
  (hg : IsProfile κ g) (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hv : HasBoundedDerivs e v)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B) {a : ℝ → Y → ℍ[ℝ]}
  (ha : HasBoundedDerivs e a)

include hg hn hn1 hv hv1 hσ ha

/-- A spinor that is cut off at the radius of the vortex is smooth. -/
theorem contMDiff_exp_smul (r : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y =>
      Real.exp (g (r * ‖σ p.1 p.2‖ : ℝ)) •
        (a p.1 p.2 * σ p.1 p.2 * imQ (direction he u p.2)) := by
  have h1 := contMDiff_profile (ρ := r) hg hn hn1 hv.contMDiff hv1 hσ.contMDiff hσ.imQ_mul
  have h2 := (contDiff_fst.mul contDiff_snd).comp_contMDiff
    (ha.contMDiff.prodMk_space hσ.contMDiff)
  exact (Real.contDiff_exp.comp_contMDiff h1).smul ((contDiff_fst.mul contDiff_snd).comp_contMDiff
    (h2.prodMk_space (imQCLM.contMDiff.comp (hn.comp contMDiff_snd))))

variable [CompactSpace Y] {C δ : ℝ} (hC : HasRadialBounds g C δ) {ι : Type*} {l : Filter ι}
  {ρ t : ι → ℝ} {y : ι → Y} (hρ : ∀ i, 1 ≤ ρ i)

include hC hρ

/-- **The adjoint equation at a vortex**: the first component of the value is a multiple of `a`, up
to terms of the order of the radius. -/
theorem isBigO_pathHessian_fst {μ : ℝ → Y → ℝ} (hμ : HasBoundedDerivs e μ)
    (A : ι → ℝ → Y → ℍ[ℝ]) : (fun i =>
    (pathHessian he u (-1) (A i) (fun t y => √(μ t y) • vortexSpinor κ g (ρ i) σ B t y) (fun t y =>
      WithLp.toLp 2 (0, Real.exp (g (ρ i * ‖σ t y‖ : ℝ)) • (a t y * σ t y *
        imQ (direction he u y)))) (t i) (y i)).fst -
      ((1 - massFactor g (ρ i * ‖σ (t i) (y i)‖)) * (√(2 * κ) * √(μ (t i) (y i)))) •
        a (t i) (y i)) =O[l] fun i => (ρ i)⁻¹ := by
  obtain ⟨hσb, -, hBb⟩ := hσ.hasBoundedDerivs
  have hr (i : ι) : 0 ≤ ρ i * ‖σ (t i) (y i)‖ :=
    mul_nonneg (zero_le_one.trans (hρ i)) (norm_nonneg _)
  let E (i : ι) : ℝ := Real.exp (g (ρ i * ‖σ (t i) (y i)‖ : ℝ))
  have oE : (fun i => E i * ‖σ (t i) (y i)‖) =O[l] fun i => (ρ i)⁻¹ := by
    refine ((isBigO_radius hC hr).1.mul (isBigO_refl (fun i => (ρ i)⁻¹) l)).congr (fun i => ?_)
      fun i => one_mul _
    have := (zero_lt_one.trans_le (hρ i)).ne'
    simp only [E]
    field_simp
  have hE (i : ι) : E i * Real.exp (-g (ρ i * ‖σ (t i) (y i)‖ : ℝ)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have on : (fun i => imQ (direction he u (y i))) =O[l] fun _ => (1 : ℝ) :=
    isBigO_of_le l fun i => by rw [norm_imQ (hn1 _), norm_one]
  have oS : (fun i => σ (t i) (y i)) =O[l] fun i => ‖σ (t i) (y i)‖ :=
    isBigO_of_le l fun i => (norm_norm _).ge
  have oa := ha.isBigO l t y
  have e1 : (fun i => E i • (a (t i) (y i) * σ (t i) (y i) * imQ (direction he u (y i)))) =O[l]
      fun i => (ρ i)⁻¹ := ((isBigO_refl E l).smul ((oa.mul oS).mul on)).trans
    (oE.congr_left fun i => by rw [smul_eq_mul]; ring)
  have hs : HasBoundedDerivs e fun _ => sliceTerm u 0 he := hasBoundedDerivs_const he
    (contMDiff_sliceTerm_of_direction hn ⟨contMDiff_const, contMDiff_const⟩)
  have e2 : (fun i => (sliceTerm u 0 he (y i) (WithLp.toLp 2 (0, E i • (a (t i) (y i) *
      σ (t i) (y i) * imQ (direction he u (y i)))))).fst) =O[l] fun i => (ρ i)⁻¹ :=
    (isBigO_of_le l fun i => (WithLp.norm_fst_le _ _).trans
      ((ContinuousLinearMap.le_opNorm _ _).trans_eq (by
        rw [norm_mul, norm_norm, norm_norm, WithLp.norm_toLp_snd]))).trans
          (((hs.isBigO l t y).norm_left.mul e1.norm_left).congr_right fun i => one_mul _)
  have oμ : (fun i => √(μ (t i) (y i))) =O[l] fun _ => (1 : ℝ) := by
    obtain ⟨M, hM⟩ := hμ.exists_norm_le []
    exact isBigO_of_le' l (c := √M) fun i => by
      rw [norm_one, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt ((le_abs_self _).trans (hM _ _))
  have e3 : (fun i => (√(μ (t i) (y i)) * (√(κ / 2) * massFactor g (ρ i * ‖σ (t i) (y i)‖))) •
      (a (t i) (y i) * σ (t i) (y i) * star (B (t i) (y i)))) =O[l] fun i => (ρ i)⁻¹ := by
    refine ((oμ.mul ((isBigO_radius hC hr).2.2.const_mul_left √(κ / 2))).smul
      ((isBigO_refl E l).smul ((oa.mul oS).mul (isBigO_star (hBb.isBigO l t y))))).congr_left
        (fun i => ?_) |>.trans (oE.congr_left fun i => by simp only [smul_eq_mul]; ring)
    rw [smul_smul]
    congr 1
    linear_combination √(μ (t i) (y i)) * √(κ / 2) * massFactor g (ρ i * ‖σ (t i) (y i)‖) * hE i
  refine (e2.add e3).congr_left fun i => ?_
  have h1 := contMDiff_exp_smul hg hn hn1 hv hv1 hσ ha (ρ i)
  rw [pathHessian_neg_one_fst (h1.mdifferentiableAt (x := (t i, y i)) (by simp)), add_sub_assoc]
  refine congrArg _ (eq_sub_of_add_eq ?_)
  have h2 : imQ (direction he u (y i)) * star (√(μ (t i) (y i)) • vortexSpinor κ g (ρ i) σ B (t i)
      (y i) * imQ (direction he u (y i))) =
        √(μ (t i) (y i)) • star (vortexSpinor κ g (ρ i) σ B (t i) (y i)) := by
    rw [star_mul, star_imQ, neg_mul, mul_neg, ← mul_assoc,
      imQ_mul_self_of_dotProduct_self (hn1 _), neg_one_mul, neg_neg, Quaternion.star_smul]
  have h3 : σ (t i) (y i) * star (σ (t i) (y i)) = ‖σ (t i) (y i)‖ ^ 2 • (1 : ℍ[ℝ]) := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, ← sq,
      ← Quaternion.coe_mul_eq_smul, mul_one]
  rw [smul_mul_assoc, mul_assoc _ (imQ _), h2, vortexSpinor, ← massFactor]
  simp only [star_add, Quaternion.star_smul, mul_add, mul_smul_comm, mul_assoc, h3, mul_one]
  have h4 : massFactor g (ρ i * ‖σ (t i) (y i)‖) = 1 - (ρ i * ‖σ (t i) (y i)‖ * E i) ^ 2 := rfl
  have h5 := hE i
  simp only [E] at h4 h5 ⊢
  generalize massFactor g (ρ i * ‖σ (t i) (y i)‖) = m at h4 ⊢
  generalize Real.exp (g (ρ i * ‖σ (t i) (y i)‖ : ℝ)) = x at h4 h5 ⊢
  generalize Real.exp (-g (ρ i * ‖σ (t i) (y i)‖ : ℝ)) = z at h5 ⊢
  match_scalars
  · linear_combination (-(√(μ (t i) (y i)) * √(κ / 2) * m)) * h5
  · linear_combination (-(√(2 * κ) * √(μ (t i) (y i)))) * h4

/-- **The adjoint equation at a vortex**: the second component of the value is a multiple of the
part in the line bundle of the derivative of `σ` along `a`, up to terms of the order of the radius.
-/
theorem isBigO_pathHessian_snd {Q : ℝ → Y → ℍ[ℝ]} (hΩ : ∀ i, (t i, y i) ∈ Ω)
    (ha0 : ∀ t y, (a t y).re = 0) (hQ : HasBoundedDerivs e Q) (φ : ι → ℝ → Y → ℍ[ℝ]) : (fun i =>
    (pathHessian he u (-1) (fun t y => vortexForm he u v g (ρ i) P σ t y + Q t y) (φ i) (fun t y =>
      WithLp.toLp 2 (0, Real.exp (g (ρ i * ‖σ t y‖ : ℝ)) • (a t y * σ t y *
        imQ (direction he u y)))) (t i) (y i)).snd -
      (2 * moveFactor g (ρ i * ‖σ (t i) (y i)‖)) • (alphaPart (v (t i) (y i)) (direction he u (y i))
        (pathDeriv e σ (t i) (y i) (a (t i) (y i))) * imQ (direction he u (y i)))) =O[l]
    fun i => (ρ i)⁻¹ := by
  obtain ⟨K, hK⟩ := hσ.exists_fieldBounds hn hn1 hv.contMDiff hv.exists_norm_le
  obtain ⟨M, hM, hN⟩ := hσ.exists_norm_normalVector_add_le hn1 hv1 hK
  obtain ⟨hσb, hPb, hBb⟩ := hσ.hasBoundedDerivs
  have hr (i : ι) : 0 ≤ ρ i * ‖σ (t i) (y i)‖ :=
    mul_nonneg (zero_le_one.trans (hρ i)) (norm_nonneg _)
  let s (i : ι) : ℝ := ‖σ (t i) (y i)‖
  let q (t : ℝ) (y : Y) : ℍ[ℝ] := a t y * σ t y * imQ (direction he u y)
  let z (i : ι) : ℍ[ℝ] := pathDeriv e σ (t i) (y i) (a (t i) (y i))
  let L (i : ι) : ℝ := ρ i ^ 2 * slope g (ρ i * ‖σ (t i) (y i)‖)
  have hnb : HasBoundedDerivs e fun _ y => imQ (direction he u y) :=
    hasBoundedDerivs_const he (imQCLM.contMDiff.comp hn)
  have on : (fun i => imQ (direction he u (y i))) =O[l] fun _ => (1 : ℝ) := hnb.isBigO l t y
  have oS : (fun i => σ (t i) (y i)) =O[l] s := isBigO_of_le l fun i => (norm_norm _).ge
  have oa := ha.isBigO l t y
  have ou (k : Fin 4) : (fun _ : ι => unit k) =O[l] fun _ => (1 : ℝ) :=
    isBigO_of_le l fun i => by rw [norm_unit, norm_one]
  have oq : (fun i => q (t i) (y i)) =O[l] s := ((oa.mul oS).mul on).congr_right fun i => by ring
  have oL : (fun i => L i * s i ^ 2) =O[l] fun _ => (1 : ℝ) :=
    (isBigO_radius hC hr).2.1.congr_left fun i => by ring
  have oD := hσ.isBigO_pathDirac l hΩ
  have od {f : ι → ℍ[ℝ]} (hf : f =O[l] s) : (fun i => dirac he u (y i) 0 (f i) 0) =O[l] s :=
    (isBigO_of_le' l fun i => hK.norm_dirac_le _ _).trans hf
  have e1 : (fun i => (1 / 2 : ℝ) • ((P (t i) (y i) + Q (t i) (y i)) * q (t i) (y i) *
      imQ (direction he u (y i)))) =O[l] s :=
    (((((hPb.isBigO l t y).add (hQ.isBigO l t y)).mul oq).mul on).const_smul_left
      (1 / 2 : ℝ)).congr_right fun i => by ring
  have e2 := od oq
  have e3 : (fun i => L i • (σ (t i) (y i) * imQ (direction he u (y i)) *
      star (pathDirac he u P σ (t i) (y i)) * q (t i) (y i) * imQ (direction he u (y i)))) =O[l]
        s :=
    ((isBigO_refl L l).smul ((((oS.mul on).mul (isBigO_star oD)).mul oq).mul on)).trans
      ((oL.mul (isBigO_refl s l)).congr (fun i => by simp only [s, smul_eq_mul]; ring)
        fun i => one_mul _)
  have e4 : (fun i => L i • ((2 * ⟪normalVector e σ (t i) (y i) (σ (t i) (y i) *
      imQ (direction he u (y i))) + imQ (v (t i) (y i)) * normalVector e σ (t i) (y i)
        (σ (t i) (y i)), a (t i) (y i)⟫) • σ (t i) (y i))) =O[l] s := by
    have h1 : (fun i => normalVector e σ (t i) (y i) (σ (t i) (y i) *
        imQ (direction he u (y i))) + imQ (v (t i) (y i)) * normalVector e σ (t i) (y i)
          (σ (t i) (y i))) =O[l] fun i => s i ^ 2 := isBigO_of_le' l (c := M) fun i => by
      refine (hN _ _ (hΩ i) _ (hσ.imQ_mul _ _)).trans_eq ?_
      rw [norm_pow, norm_norm, sq, mul_assoc]
    exact ((isBigO_refl L l).smul (((isBigO_inner h1 oa).const_mul_left 2).smul oS)).trans
      ((oL.mul (isBigO_refl s l)).congr (fun i => by simp only [smul_eq_mul]; ring)
        fun i => one_mul _)
  have m1 (i : ι) := ha.contMDiff.mdifferentiableAt (x := (t i, y i)) (by simp)
  have m2 (i : ι) := hσb.contMDiff.mdifferentiableAt (x := (t i, y i)) (by simp)
  have m3 (i : ι) := hnb.contMDiff.mdifferentiableAt (x := (t i, y i)) (by simp)
  have e5 : (fun i => ∑ k, unit k * pathDeriv e q (t i) (y i) (unit k) + (2 : ℝ) •
      (alphaPart (v (t i) (y i)) (direction he u (y i)) (z i) * imQ (direction he u (y i)))) =O[l]
        s := by
    have h1 (i : ι) (k : Fin 4) : pathDeriv e q (t i) (y i) (unit k) =
        (pathDeriv e a (t i) (y i) (unit k) * σ (t i) (y i) * imQ (direction he u (y i)) +
          a (t i) (y i) * σ (t i) (y i) * pathDeriv e (fun _ y => imQ (direction he u y)) (t i)
            (y i) (unit k)) + a (t i) (y i) * pathDeriv e σ (t i) (y i) (unit k) *
              imQ (direction he u (y i)) := by
      have h2 := pathDeriv_quaternion_mul (e := e) (m1 i) (m2 i) (unit k)
      have h3 := pathDeriv_quaternion_mul (e := e) (f := fun t y => a t y * σ t y)
        (g := fun _ y => imQ (direction he u y)) ((m1 i).mul (m2 i)) (m3 i) (unit k)
      refine h3.trans ?_
      rw [h2]
      noncomm_ring
    have h2 (i : ι) : ∑ k, star (unit k) * pathDeriv e σ (t i) (y i) (unit k) =
        pathDirac he u P σ (t i) (y i) + dirac he u (y i) 0 (σ (t i) (y i)) 0 +
          (1 / 2 : ℝ) • (star (P (t i) (y i)) * σ (t i) (y i) * imQ (direction he u (y i))) := by
      rw [pathDirac_eq_sub 0 P]
      simp only [pathDirac_eq_sum, VortexSurface.spinorDeriv, Pi.zero_apply, inner_zero_left,
        mul_zero, zero_smul, sub_zero]
      abel
    have h3 : (fun i => (∑ k, unit k * (pathDeriv e a (t i) (y i) (unit k) * σ (t i) (y i) *
        imQ (direction he u (y i)) + a (t i) (y i) * σ (t i) (y i) *
          pathDeriv e (fun _ y => imQ (direction he u y)) (t i) (y i) (unit k))) +
        a (t i) (y i) * (∑ k, star (unit k) * pathDeriv e σ (t i) (y i) (unit k)) *
          imQ (direction he u (y i)) - (2 : ℝ) • (betaPart (v (t i) (y i)) (direction he u (y i))
            (z i) * imQ (direction he u (y i)))) =O[l] s := by
      refine ((IsBigO.fun_sum fun k _ => ((ou k).mul (((((ha.pathDeriv he k).isBigO l t y).mul
        oS).mul on).add ((oa.mul oS).mul ((hnb.pathDeriv he k).isBigO l t y)))).congr_right
          fun i => ?_).add ?_).sub ?_
      · ring
      · have h3 := (((isBigO_star (hPb.isBigO l t y)).mul oS).mul on).const_smul_left (1 / 2 : ℝ)
        refine ((oa.mul (((oD.add (od oS)).add (h3.congr_right fun i => by ring)).congr_left
          fun i => (h2 i).symm)).mul on).congr_right fun i => by ring
      · have h3 : (fun i => betaPart (v (t i) (y i)) (direction he u (y i)) (z i)) =O[l]
            fun i => s i * ‖a (t i) (y i)‖ := isBigO_of_le' l (c := K) fun i =>
          (hK.norm_betaPart_le _ _ _).trans_eq (by rw [norm_mul, norm_norm, norm_norm, mul_assoc])
        exact (((h3.trans ((isBigO_refl s l).mul oa.norm_left)).mul on).const_smul_left
          (2 : ℝ)).congr_right fun i => by ring
    refine h3.congr_left fun i => ?_
    simp only [h1, mul_add, Finset.sum_add_distrib, sum_unit_mul_pathDeriv (ha0 _ _)]
    rw [show pathDeriv e σ (t i) (y i) (a (t i) (y i)) = _ from
      (alphaPart_add_betaPart (v (t i) (y i)) (direction he u (y i)) (z i)).symm, add_mul, smul_add]
    abel
  refine ((isBigO_refl (fun i => Real.exp (g (ρ i * ‖σ (t i) (y i)‖ : ℝ))) l).smul
    ((((e1.sub e2).sub e3).add e4).sub e5)).trans ?_ |>.congr_left fun i => ?_
  · refine ((isBigO_radius hC hr).1.mul (isBigO_refl (fun i => (ρ i)⁻¹) l)).congr (fun i => ?_)
      fun i => one_mul _
    have := (zero_lt_one.trans_le (hρ i)).ne'
    simp only [s, smul_eq_mul]
    field_simp
  · have h0 (w : ℍ[ℝ]) : ⟪z i, w⟫ = ⟪normalVector e σ (t i) (y i) w, a (t i) (y i)⟫ := by
      rw [inner_normalVector (t i, y i), derivMap_apply, real_inner_comm]
    have h1 := adjoint_main (hv1 (t i) (y i)) (hn1 (y i)) (hσ.imQ_mul (t i) (y i)) (ha0 (t i) (y i))
      (h0 _) (h0 _)
    rw [pathHessian_exp_smul_snd hg (zero_lt_one.trans_le (hρ i)) hn hn1 hv.contMDiff hv1
      hσ.contMDiff hσ.imQ_mul (q := q) (((m1 i).mul (m2 i)).mul (m3 i)), ← h1, moveFactor]
    simp only [L, q, z]
    module

end SeibergWitten.VortexSurface
