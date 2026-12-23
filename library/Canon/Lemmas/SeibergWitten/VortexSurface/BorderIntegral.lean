/-
Borders of the deformed Seiberg-Witten equations against the zero modes along a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.BorderSize
import Canon.Lemmas.SeibergWitten.VortexSurface.BoundedFields
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveProducts

/-!
# Borders against modes

The zero modes along a holomorphic curve and the variations that are given by one-forms `h` are both
concentrated at the curve. Their products are, up to terms of order `ρ⁻¹`, a constant times the
integrals over the curve of the products of `h` and the one-forms of the modes.

## Main results

* `SeibergWitten.VortexSurface.exists_abs_integral_modeValue_sub_le`: variations of vortices whose
  one-form is a linear function of a spinor on the curve.
* `SeibergWitten.VortexSurface.exists_abs_integral_borderField_sub_le`: the modes of both types.
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- Products of vectors that are close to other vectors. -/
private theorem abs_inner_sub_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {κ ρ m s E A D M K W ε : ℝ} {q q₀ h h₀ : V} (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hm : 0 ≤ m)
    (hm1 : m ≤ 1) (hs : 0 ≤ s) (hD : (1 + ρ * s) * m ≤ D * ε) (hE : |E + √(2 * κ) * ρ * m| ≤ A)
    (hq : ‖q‖ ≤ M * W) (hq₀ : ‖q₀‖ ≤ M * W) (hqq : ‖q - q₀‖ ≤ M * s * W) (hh : ‖h‖ ≤ K)
    (hhh : ‖h - h₀‖ ≤ K * s) :
    |-(ρ * √(κ / 2) * m * E) * ⟪q, h⟫ - κ * ρ ^ 2 * m ^ 2 * ⟪q₀, h₀⟫| ≤
      (√(κ / 2) * A * M * K + 2 * κ * M * K) * D * (ρ * ε * W) := by
  have h1 : √(κ / 2) * √(2 * κ) = κ := by
    rw [← Real.sqrt_mul (by positivity), show κ / 2 * (2 * κ) = κ ^ 2 by ring, Real.sqrt_sq hκ]
  have h2 : -(ρ * √(κ / 2) * m * E) * ⟪q, h⟫ - κ * ρ ^ 2 * m ^ 2 * ⟪q₀, h₀⟫ =
      -(ρ * √(κ / 2) * m * (E + √(2 * κ) * ρ * m) * ⟪q, h⟫) +
        κ * ρ ^ 2 * m ^ 2 * (⟪q - q₀, h⟫ + ⟪q₀, h - h₀⟫) := by
    rw [inner_sub_left, inner_sub_right]
    linear_combination ρ ^ 2 * m ^ 2 * ⟪q, h⟫ * h1
  have hMW : 0 ≤ M * W := (norm_nonneg _).trans hq
  have hK : 0 ≤ K := (norm_nonneg _).trans hh
  have hA : 0 ≤ A := (abs_nonneg _).trans hE
  have h3 : |⟪q, h⟫| ≤ M * W * K :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hq hh (norm_nonneg _) hMW)
  have h4 : |⟪q - q₀, h⟫ + ⟪q₀, h - h₀⟫| ≤ 2 * (M * W * K) * s := by
    refine (abs_add_le _ _).trans ((add_le_add ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul hqq hh (norm_nonneg _) ((norm_nonneg _).trans hqq)))
        ((abs_real_inner_le_norm _ _).trans (mul_le_mul hq₀ hhh (norm_nonneg _) hMW))).trans_eq ?_)
    ring
  have h5 : m ≤ D * ε := (le_mul_of_one_le_left hm (by nlinarith)).trans hD
  have h6 : ρ * s * m ^ 2 ≤ D * ε := by
    have h7 : ρ * s * m ≤ D * ε := (mul_le_mul_of_nonneg_right (by linarith) hm).trans hD
    have h8 : ρ * s * m * m ≤ ρ * s * m := mul_le_of_le_one_right (by positivity) hm1
    linarith
  rw [h2]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_mul, abs_mul, abs_mul (κ * ρ ^ 2 * m ^ 2),
    abs_of_nonneg (by positivity : 0 ≤ ρ * √(κ / 2) * m),
    abs_of_nonneg (by positivity : 0 ≤ κ * ρ ^ 2 * m ^ 2)]
  have h7 : ρ * √(κ / 2) * m * |E + √(2 * κ) * ρ * m| * |⟪q, h⟫| ≤
      ρ * √(κ / 2) * (D * ε) * A * (M * W * K) := by
    have h7 := hm.trans h5
    generalize D * ε = δ at *
    gcongr
  have h8 : κ * ρ ^ 2 * m ^ 2 * |⟪q - q₀, h⟫ + ⟪q₀, h - h₀⟫| ≤
      2 * κ * ρ * (M * W * K) * (D * ε) :=
    (mul_le_mul_of_nonneg_left h4 (by positivity)).trans ((mul_le_mul_of_nonneg_left h6
      (by positivity : 0 ≤ 2 * κ * ρ * (M * W * K))).trans' (le_of_eq (by ring)))
  linarith

/-- Products of two functions with compact support, with a continuous weight. -/
private theorem IsCompactPath.integrable_mul_inner {Y V : Type*} [TopologicalSpace Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {f g : ℝ → Y → V}
    (hf : IsCompactPath f) (hg : IsCompactPath g) {F : ℝ × Y → ℝ} (hF : Continuous F) :
    Integrable (fun p : ℝ × Y => F p * ⟪f p.1 p.2, g p.1 p.2⟫) (volume.prod (frameVolume e)) := by
  simpa only [real_inner_smul_left] using (hf.of_eq_zero (g := fun t y => F (t, y) • f t y)
    (hF.smul hf.1) fun t y h => by rw [h, smul_zero]).integrable_inner he hg

/-- Smooth families of linear maps. -/
private theorem exists_linearMap {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : V → ℍ[ℝ] → ℍ[ℝ]} (hG : ∀ x, ContDiff ℝ ∞ fun p => G p x)
    (hl : ∀ p, IsLinearMap ℝ (G p)) :
    ∃ Φ : V → ℍ[ℝ] →L[ℝ] ℍ[ℝ], ContDiff ℝ ∞ Φ ∧ ∀ p x, Φ p x = G p x :=
  ⟨fun p => LinearMap.toContinuousLinearMap (IsLinearMap.mk' (G p) (hl p)),
    contDiff_clm_apply_iff.2 hG, fun _ _ => rfl⟩

section Modes

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {κ d : ℝ} {f : ℂ → ℝ}
  {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)
  (hd : IsRetraction e σ d foot R) (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h, ‖h‖ ≤ C *
    (‖R t y h‖ + ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖))
  (hΩ : ∀ p q : ℝ × Y, ‖σ p.1 p.2‖ < d → ‖σ q.1 q.2‖ < d → foot p = foot q → p ∈ Ω → q ∈ Ω)
  (hf : IsProfile κ f) (hκ : 0 < κ)

include hn hv hσ

include hvl in
/-- The one-forms of the modes of both types. -/
private theorem exists_hasBoundedDerivs_form :
    (∃ L : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ], HasBoundedDerivs e L ∧ ∀ t y w, L t y w =
      star (normalVector e σ t y (alphaPart (v t y) (direction he u y) w)) * imQ (v t y)) ∧
    ∃ L : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ], HasBoundedDerivs e L ∧
      ∀ t y w, L t y w = comodeForm e (direction he u y) σ t y w := by
  have h1 : HasBoundedDerivs e fun t y =>
      ((v t y, direction he u y), fun k => pathDeriv e σ t y (unit k)) :=
    ((⟨hv, hvl⟩ : HasBoundedDerivs e v).prodMk he (hasBoundedDerivs_const he hn)).prodMk he
      (.pi he fun k => (⟨hσ.contMDiff, fun l => (hσ.exists_norm_le l).imp fun C h t y =>
        (h t y).1⟩ : HasBoundedDerivs e σ).pathDeriv he k)
  have h2 (q : ℍ[ℝ]) : star q = starQuaternionCLM q := rfl
  have h3 (a : Fin 3 → ℝ) : imQ a = imQCLM a := rfl
  have h4 (w : ℍ[ℝ]) : ContDiff ℝ ∞ fun p : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) × (Fin 4 → ℍ[ℝ]) =>
      star (∑ k, ⟪p.2 k, alphaPart p.1.1 p.1.2 w⟫ • unit k) * imQ p.1.1 := by
    have h6 (k : Fin 4) : ContDiff ℝ ∞ fun p : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) × (Fin 4 → ℍ[ℝ]) =>
        ⟪p.2 k, alphaPart p.1.1 p.1.2 w⟫ := by
      simp only [alphaPart, h3]
      exact ContDiff.inner ℝ (by fun_prop) (by fun_prop)
    exact (starQuaternionCLM.contDiff.comp (ContDiff.sum fun k _ => (h6 k).smul contDiff_const)).mul
      (imQCLM.contDiff.comp (by fun_prop))
  have h5 (w : ℍ[ℝ]) : ContDiff ℝ ∞ fun p : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) × (Fin 4 → ℍ[ℝ]) =>
      -(1 / 2 : ℝ) • (∑ k, unit k * w * imQ p.1.2 * star (p.2 k)).im := by
    have h6 (q : ℍ[ℝ]) : q.im = (1 / 2 : ℝ) • (q - starQuaternionCLM q) := by
      ext <;> simp [starQuaternionCLM] <;> ring
    simp only [h6, h2, h3]
    fun_prop
  obtain ⟨Φ, h6, h7⟩ := exists_linearMap h4 fun p => ⟨fun a b => by
    rw [show alphaPart p.1.1 p.1.2 (a + b) = _ from map_add (alphaMap p.1.1 p.1.2) a b]
    simp only [inner_add_right, add_smul, Finset.sum_add_distrib, star_add, add_mul]
    rfl, fun c a => by
    rw [show alphaPart p.1.1 p.1.2 (c • a) = _ from map_smul (alphaMap p.1.1 p.1.2) c a]
    simp only [inner_smul_right, mul_smul, ← Finset.smul_sum, Quaternion.star_smul, smul_mul_assoc]
    rfl⟩
  obtain ⟨Ψ, h8, h9⟩ := exists_linearMap h5 fun p => ⟨fun a b => by
    simp only [mul_add, add_mul, Finset.sum_add_distrib, Quaternion.im_add, smul_add], fun c a => by
    simp only [mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum, Quaternion.im_smul]
    rw [smul_comm]⟩
  exact ⟨⟨_, h1.comp he h6, fun t y w => h7 _ w⟩, _, h1.comp he h8, fun t y w => h9 _ w⟩

variable [T2Space Y]

include hn1 hv1 hd hc

/-- Linear maps with bounded derivatives are near their values on the curve. -/
private theorem exists_norm_map_sub_foot_le {L : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    (hL : HasBoundedDerivs e L) : ∃ C, 0 ≤ C ∧ ∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d → foot p ∈ Ω →
      ‖L p.1 p.2 - L (foot p).1 (foot p).2‖ ≤ C * ‖σ p.1 p.2‖ := by
  choose K hK using fun k : Fin 4 => hL.exists_norm_le [k]
  obtain ⟨C, hC, h⟩ := exists_norm_sub_foot_le hn hn1 hv hv1 hσ hd hc (∑ k, |K k|)
  refine ⟨C, hC, fun p hp hf => ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    fun x hx => h (fun t y => L t y x) ((ContinuousLinearMap.apply ℝ ℍ[ℝ] x).contDiff.comp_contMDiff
      hL.contMDiff) (fun t y k => ?_) p hp hf⟩
  have h1 := pathDeriv_comp (e := e) (g := ContinuousLinearMap.apply ℝ ℍ[ℝ] x)
    (hL.contMDiff.mdifferentiableAt (x := (t, y)) (by simp))
      (ContinuousLinearMap.apply ℝ ℍ[ℝ] x).differentiableAt (unit k)
  rw [(ContinuousLinearMap.apply ℝ ℍ[ℝ] x).fderiv] at h1
  refine (congrArg norm h1).trans_le
    ((ContinuousLinearMap.le_opNorm (pathDeriv e L t y (unit k)) x).trans ?_)
  rw [hx, mul_one]
  exact ((hK k t y).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun k => |K k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k))

variable [MeasurableSpace Y] [BorelSpace Y]

include hvl hΩ hf hκ

/-- **Borders against variations of a vortex** whose one-form is `L` of a spinor on the curve. -/
theorem exists_abs_integral_modeValue_sub_le {L : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    (hL : HasBoundedDerivs e L) (K : ℝ) : ∃ C ρ₀ : ℝ, ∀ (ρ : ℝ) (φ h w η : ℝ → Y → ℍ[ℝ]), ρ₀ ≤ ρ →
      Continuous (fun p : ℝ × Y => φ p.1 p.2) →
      (∀ p ∈ Ω, ‖φ p.1 p.2 - vortexSpinor κ f ρ σ B p.1 p.2‖ ≤ 1) →
      IsTestField Ω h → (∀ t y i, ‖h t y‖ ≤ K ∧ ‖pathDeriv e h t y (unit i)‖ ≤ K) →
      (∃ a, ∀ t y, h t y ≠ 0 → t ∈ Icc a (a + K)) →
      IsTestField univ w → IsTestField Ω (spread σ d foot w) →
      |∫ p : ℝ × Y, ⟪modeValue κ f ρ ‖σ p.1 p.2‖ (L p.1 p.2 (spread σ d foot w p.1 p.2))
            (η p.1 p.2), borderField (2 * κ * ρ ^ 2) φ h p.1 p.2⟫ ∂(volume.prod (frameVolume e)) -
          (κ * ∫ z : ℂ, (1 - (‖z‖ * Real.exp (f ‖z‖)) ^ 2) ^ 2) *
            curveIntegral e σ foot fun t y => ⟪L t y (w t y), h t y⟫| ≤
        C / ρ * √(curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2) := by
  obtain ⟨hF, hF0, b, D, hb, hD, hm⟩ := exists_profileWeight hf hκ
  obtain ⟨C₁, hC₁, h1⟩ := exists_abs_integral_inner_sub_le hn hn1 hv hvl hv1 hσ hd hc hF hF0 hb
    fun x hx => (hm x hx).2.2
  obtain ⟨C₂, hC₂, h2⟩ := exists_norm_map_sub_foot_le hn hn1 hv hv1 hσ hd hc hL
  obtain ⟨C₃, hC₃, h3⟩ := exists_border_le hn hn1 hv hvl hv1 hσ hd hc hΩ K
  obtain ⟨C₄, ρ₀, hC₄, h4⟩ := exists_integral_exp_mul_norm_le hn hn1 hv hvl hv1 hσ hd hc hb C₃
  obtain ⟨C₅, hC₅, h5⟩ := exists_sqrt_curveIntegral_le hn hn1 hv hvl hv1 hσ hd hc
  obtain ⟨C₆, hC₆, h6⟩ := exists_curveMean_le hn hn1 hv hvl hv1 hσ hd hc
  obtain ⟨M, hM⟩ := hL.exists_norm_le []
  obtain ⟨M', hM'⟩ := hσ.exists_norm_le []
  obtain ⟨A, hA, h7⟩ := exists_abs_div_add_le hf hκ σ fun t y => (hM' t y).2.2
  have hd0 := hd.pos
  have hML (t : ℝ) (y : Y) : ‖L t y‖ ≤ |M| + C₂ := (hM t y).trans (by linarith [le_abs_self M])
  set A' := (√(κ / 2) * A * (|M| + C₂) * C₃ + 2 * κ * (|M| + C₂) * C₃) * D
  refine ⟨A' * C₄ + κ * C₁ * (C₅ * ((|M| + C₂) * (d * C₆))) * C₃, max ρ₀ 1,
    fun ρ φ h w η hρ hφ hφv hh hK ⟨a, ha⟩ hw hW => ?_⟩
  obtain ⟨hρ₀, hρ1⟩ := max_le_iff.1 hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  obtain ⟨hH, n1, h9, h10⟩ := h3 h a hh hK ha
  -- the values on the curve
  set w₁ : ℝ → Y → ℍ[ℝ] := fun t y => L t y (w t y)
  have hw₁ : IsTestField univ w₁ := hw.bilin (ContinuousLinearMap.apply ℝ ℍ[ℝ]) hL.contMDiff
  have e1 (p : ℝ × Y) : spread σ d foot w₁ p.1 p.2 =
      L (foot p).1 (foot p).2 (spread σ d foot w p.1 p.2) := (map_smul _ _ _).symm
  have hW₁ : IsTestField Ω (spread σ d foot w₁) := by
    refine isTestField_spread_of_tsupport hn hn1 hv hv1 hσ hd hΩ hc hW hw₁.1 fun p hp hp' => ?_
    have h11 := image_eq_zero_of_notMem_tsupport hp'
    rw [spread, tubeCutoff_eq_one hd0 (by rw [hp, norm_zero]; positivity), one_smul,
      show foot (p.1, p.2) = p from hd.eq_self p hp] at h11
    exact (congrArg (L p.1 p.2) h11).trans (map_zero _)
  have n2 : √(curveIntegral e σ foot fun t y => ‖w₁ t y‖ ^ 2) ≤ C₅ * ((|M| + C₂) * (d * C₆)) *
      √(curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2) := by
    have n3 := h6 w hw hW
    rw [curveMean, div_le_iff₀ hd0] at n3
    refine (h5 w₁ hw₁ hW₁).trans ((mul_le_mul_of_nonneg_left ((pathMean_le_mul he
      (by positivity : 0 ≤ |M| + C₂) hW fun t y => ?_).trans (mul_le_mul_of_nonneg_left n3
        (by positivity))) hC₅).trans_eq (by ring))
    exact (congrArg norm (e1 (t, y))).trans_le ((L _ _).le_of_opNorm_le (hML _ _) _)
  -- the integrals
  set μ : Measure (ℝ × Y) := volume.prod (frameVolume e)
  set m : ℝ × Y → ℝ := fun p => 1 - (ρ * ‖σ p.1 p.2‖ * Real.exp (f (ρ * ‖σ p.1 p.2‖ : ℝ))) ^ 2
  set E : ℝ × Y → ℝ := fun p => (‖φ p.1 p.2‖ ^ 2 - 2 * κ * ρ ^ 2) / √(2 * κ * ρ ^ 2)
  have hfc := hf.contDiff.continuous
  have hσc := hσ.contMDiff.continuous
  have hmc : Continuous m := by fun_prop
  have hEc : Continuous E := by fun_prop
  have e2 (p : ℝ × Y) : ⟪modeValue κ f ρ ‖σ p.1 p.2‖ (L p.1 p.2 (spread σ d foot w p.1 p.2))
      (η p.1 p.2), borderField (2 * κ * ρ ^ 2) φ h p.1 p.2⟫ =
        -(ρ * √(κ / 2) * m p * E p) * ⟪L p.1 p.2 (spread σ d foot w p.1 p.2), h p.1 p.2⟫ := by
    rw [modeValue, borderField, real_inner_smul_left, WithLp.prod_inner_apply]
    simp only [inner_smul_left, inner_smul_right, inner_zero_right, add_zero, m, E]
    simp
    ring
  have hLW : IsCompactPath fun t y => L t y (spread σ d foot w t y) :=
    hW.isCompactPath.of_eq_zero (hL.contMDiff.continuous.clm_apply hW.1.continuous)
      fun t y h => by rw [h, map_zero]
  have i1 := hLW.integrable_mul_inner he hh.isCompactPath
    (F := fun p => -(ρ * √(κ / 2) * m p * E p)) (by fun_prop)
  have i2 := hW₁.isCompactPath.integrable_mul_inner he hH.isCompactPath
    (F := fun p => κ * ρ ^ 2 * m p ^ 2) (by fun_prop)
  have h11 (p : ℝ × Y) : ‖-(ρ * √(κ / 2) * m p * E p) *
      ⟪L p.1 p.2 (spread σ d foot w p.1 p.2), h p.1 p.2⟫ - κ * ρ ^ 2 * m p ^ 2 *
        ⟪spread σ d foot w₁ p.1 p.2, spread σ d foot h p.1 p.2⟫‖ ≤
      (Icc (a - C₃) (a + C₃) ×ˢ univ).indicator (fun p : ℝ × Y => A' * ρ *
        (Real.exp (-(b * ρ * ‖σ p.1 p.2‖)) * ‖spread σ d foot w p.1 p.2‖)) p := by
    rw [Real.norm_eq_abs]
    by_cases h12 : p ∈ Icc (a - C₃) (a + C₃) ×ˢ (univ : Set Y)
    · rw [indicator_of_mem h12, e1]
      by_cases h13 : spread σ d foot w p.1 p.2 = 0
      · simp [h13]
      obtain ⟨h14, h15, -, h16⟩ := hW.foot_mem hd h13
      have hx : 0 ≤ ρ * ‖σ p.1 p.2‖ := by positivity
      have h17 := abs_inner_sub_le (M := |M| + C₂) hκ.le hρ0.le (hm _ hx).1
        (sub_le_self _ (sq_nonneg _)) (norm_nonneg (σ p.1 p.2)) (hm _ hx).2.1
        (h7 ρ p.1 p.2 (φ p.1 p.2) hρ1 (hφv p h14))
        (q := L p.1 p.2 (spread σ d foot w p.1 p.2))
        (q₀ := L (foot p).1 (foot p).2 (spread σ d foot w p.1 p.2)) (h := h p.1 p.2)
        (h₀ := spread σ d foot h p.1 p.2) (W := ‖spread σ d foot w p.1 p.2‖)
        ((L _ _).le_of_opNorm_le (hML _ _) _) ((L _ _).le_of_opNorm_le (hML _ _) _) ?_
        (h9 _ _).1 (h9 _ _).2
      · refine h17.trans_eq ?_
        rw [← mul_assoc b]
        ring
      · rw [← sub_apply]
        refine ((L p.1 p.2 - L (foot p).1 (foot p).2).le_of_opNorm_le (h2 p h15 h16) _).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
            (norm_nonneg _))
        linarith [abs_nonneg M]
    · rw [indicator_of_notMem h12, (h10 p h12).1, (h10 p h12).2]
      simp
  have hA' : 0 ≤ A' := by positivity
  have hS : MeasurableSet (Icc (a - C₃) (a + C₃) ×ˢ (univ : Set Y)) := measurableSet_Icc.prod .univ
  have i3 : Integrable (fun p : ℝ × Y => A' * ρ * (Real.exp (-(b * ρ * ‖σ p.1 p.2‖)) *
      ‖spread σ d foot w p.1 p.2‖)) μ := by
    have := isFiniteMeasure_frameVolume he
    exact ((Continuous.mul (by fun_prop) hW.1.continuous.norm).integrable_of_hasCompactSupport
      hW.2.1.norm.mul_left).const_mul _
  have h12 := norm_integral_le_of_norm_le (i3.indicator hS) (.of_forall h11)
  rw [integral_sub i1 i2, integral_indicator hS, integral_const_mul] at h12
  have h13 := h4 ρ a w hρ₀ hw hW
  have h14 := h1 ρ w₁ h hρ0 hw₁ hW₁ ⟨hh.1, hh.2.1, subset_univ _⟩ hH
  rw [mul_assoc] at h14
  have e3 : ∫ p, κ * ρ ^ 2 * m p ^ 2 * ⟪spread σ d foot w₁ p.1 p.2, spread σ d foot h p.1 p.2⟫ ∂μ =
      κ * (ρ ^ 2 * ∫ p, m p ^ 2 *
        ⟪spread σ d foot w₁ p.1 p.2, spread σ d foot h p.1 p.2⟫ ∂μ) := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun p => ?_)
    simp only
    ring
  simp only [e2]
  rw [e3, Real.norm_eq_abs] at h12
  replace h14 := h14.trans (mul_le_mul_of_nonneg_left (mul_le_mul n2 n1 (Real.sqrt_nonneg _)
    (by positivity)) (by positivity))
  generalize √(curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2) = N at *
  have h15 := mul_le_mul_of_nonneg_left h14 hκ.le
  rw [← abs_of_pos hκ, ← abs_mul, abs_of_pos hκ, mul_sub, ← mul_assoc κ (∫ z : ℂ, _)] at h15
  refine (abs_sub_le _ _ _).trans ((add_le_add (h12.trans (mul_le_mul_of_nonneg_left h13
    (by positivity))) h15).trans_eq ?_)
  field_simp

end Modes

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {v : Y → Fin 3 → ℝ} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  {κ d : ℝ} {f : ℂ → ℝ} {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y}
  {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  (hσ : IsNormalSection he u (fun _ => v) Ω σ P B) (hd : IsRetraction e σ d foot R)
  (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h, ‖h‖ ≤ C * (‖R t y h‖ +
    ‖alphaPart (v y) (direction he u y) (pathDeriv e σ t y h)‖))
  (hΩ : ∀ p q : ℝ × Y, ‖σ p.1 p.2‖ < d → ‖σ q.1 q.2‖ < d → foot p = foot q → p ∈ Ω → q ∈ Ω)
  (hf : IsProfile κ f) (hκ : 0 < κ)

include hu hu0 hv hv1 hσ hd hc hΩ hf hκ

/-- **Borders against the modes** of both types. -/
theorem exists_abs_integral_borderField_sub_le (K : ℝ) : ∃ C ρ₀ : ℝ,
    ∀ (ρ : ℝ) (φ h w : ℝ → Y → ℍ[ℝ]), ρ₀ ≤ ρ →
      Continuous (fun p : ℝ × Y => φ p.1 p.2) →
      (∀ p ∈ Ω, ‖φ p.1 p.2 - vortexSpinor κ f ρ σ B p.1 p.2‖ ≤ 1) →
      IsTestField Ω h → (∀ t y i, ‖h t y‖ ≤ K ∧ ‖pathDeriv e h t y (unit i)‖ ≤ K) →
      (∃ a, ∀ t y, h t y ≠ 0 → t ∈ Set.Icc a (a + K)) →
      IsTestField Set.univ w → IsTestField Ω (spread σ d foot w) →
      pathMean e (borderField (2 * κ * ρ ^ 2) φ h) ≤ C ∧
      ((∀ t y, imQ (v y) * w t y = w t y * imQ (direction he u y)) →
        |∫ p : ℝ × Y, ⟪mode (fun _ => v) e κ f ρ σ (normalField he u (fun _ => v) σ d foot w)
            p.1 p.2, borderField (2 * κ * ρ ^ 2) φ h p.1 p.2⟫ ∂(volume.prod (frameVolume e)) -
          (κ * ∫ z : ℂ, (1 - (‖z‖ * Real.exp (f ‖z‖)) ^ 2) ^ 2) *
            curveIntegral e σ foot fun t y =>
              ⟪star (normalVector e σ t y (w t y)) * imQ (v y), h t y⟫| ≤
            C / ρ * √(curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2)) ∧
      (IsConormal he u (fun _ => v) σ w →
        |∫ p : ℝ × Y, ⟪comode he u κ f ρ σ (spread σ d foot w) p.1 p.2,
            borderField (2 * κ * ρ ^ 2) φ h p.1 p.2⟫ ∂(volume.prod (frameVolume e)) -
          (κ * ∫ z : ℂ, (1 - (‖z‖ * Real.exp (f ‖z‖)) ^ 2) ^ 2) *
            curveIntegral e σ foot fun t y =>
              ⟪comodeForm e (direction he u y) σ t y (w t y), h t y⟫| ≤
            C / ρ * √(curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2)) := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  have hv' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.2 :=
    hv.comp contMDiff_snd
  have hvl := exists_norm_pathDerivs_const_le he hv
  obtain ⟨⟨L, hL, hL1⟩, L', hL', hL1'⟩ := exists_hasBoundedDerivs_form hn hv' hvl hσ
  obtain ⟨C₁, h1⟩ := exists_pathMean_borderField_le hn hn1 hv' hvl (fun _ => hv1) hσ hd hc hΩ hf
    hκ K
  obtain ⟨C₂, ρ₂, h2⟩ := exists_abs_integral_modeValue_sub_le hn hn1 hv' hvl (fun _ => hv1) hσ hd
    hc hΩ hf hκ hL K
  obtain ⟨C₃, ρ₃, h3⟩ := exists_abs_integral_modeValue_sub_le hn hn1 hv' hvl (fun _ => hv1) hσ hd
    hc hΩ hf hκ hL' K
  refine ⟨max C₁ (max C₂ C₃), max 1 (max ρ₂ ρ₃), fun ρ φ h w hρ hφ hφv hh hK ha hw hW => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨hρ1, hρ2, hρ3⟩ := hρ
  have h4 {x C : ℝ} (hC : C ≤ max C₁ (max C₂ C₃))
      (hx : x ≤ C / ρ * √(curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2)) :
      x ≤ max C₁ (max C₂ C₃) / ρ * √(curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2) :=
    hx.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hC (by linarith))
      (Real.sqrt_nonneg _))
  refine ⟨(h1 ρ φ h hρ1 hφv hh hK ha).trans (le_max_left _ _), fun hwv => ?_, fun _ => ?_⟩
  · have h5 := h2 ρ φ h w (normalField he u (fun _ => v) σ d foot w) hρ2 hφ hφv hh hK ha hw hW
    have h6 (t : ℝ) (y : Y) : alphaPart (v y) (direction he u y) (w t y) = w t y :=
      (isProj_alphaMap (hv1 y) (hn1 y)).map_id _ (hwv t y)
    simp only [hL1, h6] at h5
    exact h4 ((le_max_left _ _).trans (le_max_right _ _)) h5
  · have h5 := h3 ρ φ h w (spread σ d foot w) hρ3 hφ hφv hh hK ha hw hW
    simp only [hL1'] at h5
    exact h4 ((le_max_right _ _).trans (le_max_right _ _)) h5

end SeibergWitten.VortexSurface
