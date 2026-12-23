/-
The adjoint of the linearised equation of a holomorphic curve controls the derivatives.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.BoundedFields
import Canon.Lemmas.SeibergWitten.VortexSurface.ConormalProduct
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveProducts
import Canon.Lemmas.SeibergWitten.VortexSurface.ThinTubes

/-!
# The adjoint equation of a curve

The adjoint of the linearised equation of a holomorphic curve is an operator of Dirac on conormal
spinors, up to terms of order zero. So a conormal spinor whose products with the values of the
linearised equation are bounded has first derivatives in mean square.

## Main results

* `SeibergWitten.VortexSurface.exists_abs_curveIntegral_add_le`: **integration by parts** on the
  curve.
* `SeibergWitten.VortexSurface.exists_curveMeanOne_le_of_forall`: the derivatives of conormal
  spinors.
-/

open Filter Manifold MeasureTheory SeibergWitten.LargeField Set
open scoped ContDiff Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The weight of the normal discs is smaller than an exponential function. -/
private theorem exp_neg_sq_le {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x ^ 2) ≤ Real.exp (1 - x) ∧
    x * Real.exp (-x ^ 2) ≤ Real.exp (-x) ∧ x ^ 2 * Real.exp (-x ^ 2) ≤ Real.exp (1 - x) := by
  have h1 : x ≤ Real.exp (x - 1) := by linarith [Real.add_one_le_exp (x - 1)]
  refine ⟨Real.exp_le_exp.2 (by nlinarith [sq_nonneg (x - 1 / 2)]), ?_, ?_⟩
  · refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg (x - 1)])
  · refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx h1 2) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    push_cast
    nlinarith [sq_nonneg (x - 3 / 2)]

/-- The derivative of the weight. -/
private theorem fderiv_exp_neg_sq (ρ : ℝ) (x h : ℍ[ℝ]) :
    fderiv ℝ (fun x : ℍ[ℝ] => Real.exp (-(ρ * ‖x‖) ^ 2)) x h =
      -(2 * ρ ^ 2 * Real.exp (-(ρ * ‖x‖) ^ 2) * ⟪x, h⟫) := by
  have h1 := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (ρ ^ 2)).neg.exp
  simp only [← mul_pow] at h1
  rw [show fderiv ℝ (fun x : ℍ[ℝ] => Real.exp (-(ρ * ‖x‖) ^ 2)) x = _ from h1.fderiv]
  simp
  ring

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- Products with compact support, with the weight of the normal discs. -/
private theorem integrable_exp_mul_inner [MeasurableSpace Y] [BorelSpace Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {σ x z : ℝ → Y → ℍ[ℝ]}
    (hσ : Continuous fun p : ℝ × Y => σ p.1 p.2) (hx : IsCompactPath x)
    (hz : Continuous fun p : ℝ × Y => z p.1 p.2) (ρ : ℝ) : Integrable
      (fun p : ℝ × Y => Real.exp (-(ρ * ‖σ p.1 p.2‖) ^ 2) * ⟪x p.1 p.2, z p.1 p.2⟫)
        (volume.prod (frameVolume e)) := by
  have := isFiniteMeasure_frameVolume he
  have h0 : Continuous fun p : ℝ × Y => Real.exp (-(ρ * ‖σ p.1 p.2‖) ^ 2) := by fun_prop
  obtain ⟨h1, h2⟩ := hx.of_eq_zero
    (g := fun t y => Real.exp (-(ρ * ‖σ t y‖) ^ 2) * ⟪x t y, z t y⟫) (h0.mul (hx.1.inner hz))
      fun t y h => by rw [h, inner_zero_left, mul_zero]
  exact h1.integrable_of_hasCompactSupport h2

omit [CompactSpace Y] in
/-- The operator of Dirac on functions with compact support. -/
private theorem isTestField_sum_mul {Ω : Set (ℝ × Y)} {H : ℝ → Y → ℍ[ℝ]}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hH : IsTestField Ω H)
    (c : Fin 4 → ℍ[ℝ]) : IsTestField Ω fun t y => ∑ k, c k * pathDeriv e H t y (unit k) :=
  .sum fun k => (hH.pathDeriv he (unit k)).of_eq_zero
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ] (c k)).contDiff.comp_contMDiff (hH.pathDeriv he (unit k)).1)
      fun t y h => by rw [h, mul_zero]

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {d : ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)
  (hd : IsRetraction e σ d foot R) (hΩ : ∀ p q : ℝ × Y, ‖σ p.1 p.2‖ < d → ‖σ q.1 q.2‖ < d →
    foot p = foot q → p ∈ Ω → q ∈ Ω)

include hn hn1 hv hvl hv1 hσ hd

/-- The operator of Dirac takes conormal spinors to the line bundle, up to terms of order zero. -/
private theorem exists_norm_betaPart_sum_le : ∃ C, 0 ≤ C ∧ ∀ w : ℝ → Y → ℍ[ℝ],
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => w p.1 p.2) →
    IsTestField Ω (spread σ d foot w) → IsConormal he u v σ w → ∀ p : ℝ × Y, σ p.1 p.2 = 0 →
      ‖betaPart (v p.1 p.2) (direction he u p.2)
        (∑ k, unit k * pathDeriv e (spread σ d foot w) p.1 p.2 (unit k))‖ ≤ C * ‖w p.1 p.2‖ := by
  have hs : Continuous fun p : ℝ × Y => σ p.1 p.2 := hσ.contMDiff.continuous
  have hσb : HasBoundedDerivs e σ :=
    ⟨hσ.contMDiff, fun l => (hσ.exists_norm_le l).imp fun C hC t y => (hC t y).1⟩
  -- the parts of the units along the curve
  let Φ (k : Fin 4) (x : Fin 4 → ℍ[ℝ]) : ℍ[ℝ] := unit k - ∑ j, ⟪x j, x k⟫ • unit j
  have hΦ (k : Fin 4) : ContDiff ℝ ∞ (Φ k) := contDiff_const.sub (ContDiff.sum fun j _ =>
    ((contDiff_apply ℝ ℍ[ℝ] j).inner ℝ (contDiff_apply ℝ ℍ[ℝ] k)).smul contDiff_const)
  let τ (k : Fin 4) (t : ℝ) (y : Y) : ℍ[ℝ] := Φ k fun j => pathDeriv e σ t y (unit j)
  have hτ (k : Fin 4) : HasBoundedDerivs e (τ k) :=
    (HasBoundedDerivs.pi he fun j => hσb.pathDeriv he j).comp he (hΦ k)
  have hτ0 (k : Fin 4) (t : ℝ) (y : Y) :
      τ k t y = unit k - normalVector e σ t y (pathDeriv e σ t y (unit k)) := rfl
  choose K hK0 hK using fun k => exists_norm_pathDeriv_le_of_forall (hτ k).exists_norm_le
  choose K' hK' using fun k => (hτ k).exists_norm_le []
  obtain ⟨C, hC, h1⟩ := exists_norm_betaPart_pathDeriv_le hn hn1 hv hvl
  obtain ⟨D, hD⟩ := hd.exists_le []
  refine ⟨∑ k, (C * |K' k| + K k) * |D|, Finset.sum_nonneg fun k _ => mul_nonneg
    (add_nonneg (by positivity) (hK0 k)) (abs_nonneg D), fun w hw hW hwc p hp => ?_⟩
  have hpd : ‖σ p.1 p.2‖ < d := by rw [hp, norm_zero]; exact hd.pos
  have hf : foot p = p := hd.eq_self p hp
  -- the derivatives along the curve
  set L := derivMap e w p
  have hL (k : Fin 4) : pathDeriv e (spread σ d foot w) p.1 p.2 (unit k) =
      L (R p.1 p.2 (unit k)) := by
    rw [pathDeriv_congr (g := fun s z => w (foot (s, z)).1 (foot (s, z)).2)
      (eventually_spread_eq hd hs w (by rw [hp, norm_zero]; linarith [hd.pos])),
      hd.pathDeriv_comp hs hpd (hw.mdifferentiable (by simp) _), hf, derivMap_apply]
  have h2 : ∑ k, unit k * L (R p.1 p.2 (unit k)) = ∑ k, τ k p.1 p.2 * L (R p.1 p.2 (unit k)) := by
    have h3 : ∑ k, normalVector e σ p.1 p.2 (pathDeriv e σ p.1 p.2 (unit k)) *
        L (R p.1 p.2 (unit k)) = 0 := by
      simp only [normalVector, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have h4 := hd.apply_normalVector p.1 p.2 (pathDeriv e σ p.1 p.2 (unit j)) hp
      have h5 := congrArg (fun x => unit j * L x) h4
      simp only [normalVector, map_sum, map_smul, Finset.mul_sum, map_zero, mul_zero] at h5
      rw [← h5]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_mul_assoc, mul_smul_comm, real_inner_comm]
    simp only [hτ0, sub_mul, Finset.sum_sub_distrib, h3, sub_zero]
  simp only [hL, h2]
  -- the sections of the line bundle
  let η (k : Fin 4) (t : ℝ) (y : Y) : ℍ[ℝ] :=
    alphaPart (v t y) (direction he u y) (τ k t y * w t y)
  have hτw (k : Fin 4) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun q : ℝ × Y => τ k q.1 q.2 * w q.1 q.2 :=
    LargeField.isSmoothFunctionFamily_bilin (.mul ℝ ℍ[ℝ]) (hτ k).contMDiff hw
  have hη (k : Fin 4) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun q : ℝ × Y => η k q.1 q.2 :=
    (contMDiff_alphaMap hn hv).clm_apply (hτw k)
  have hη0 (k : Fin 4) (q : ℝ × Y) (hq : σ q.1 q.2 = 0) :
      η k q.1 q.2 = τ k q.1 q.2 * w q.1 q.2 := by
    by_cases hqΩ : q ∈ Ω
    · refine (isProj_alphaMap (hv1 q.1 q.2) (hn1 q.2)).map_id _
        (hwc.mul_mem_lineSpace hn hn1 hv hv1 hσ hq hqΩ ?_)
      have h3 := hσ.imQ_mul_derivMap hn hv hq (unit k)
      rw [derivMap_apply] at h3
      rw [hτ0, map_sub, hσ.derivMap_normalVector hn hv hq hqΩ h3, derivMap_apply, sub_self]
    · have h3 : w q.1 q.2 = 0 := by
        rw [← spread_of_eq_zero (η := w) hd hq]
        exact image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Y => spread σ d foot w p.1 p.2)
          fun h => hqΩ (hW.2.2 h)
      simp only [η, h3, mul_zero, alphaPart, zero_mul, sub_zero, smul_zero]
  have h3 (k : Fin 4) : τ k p.1 p.2 * L (R p.1 p.2 (unit k)) =
      pathDeriv e (η k) p.1 p.2 (R p.1 p.2 (unit k)) -
        pathDeriv e (τ k) p.1 p.2 (R p.1 p.2 (unit k)) * w p.1 p.2 := by
    have h4 := hd.pathDeriv_comp hs hpd ((hη k).mdifferentiable (by simp) _) (unit k)
    have h5 := hd.pathDeriv_comp hs hpd (f := fun s z => τ k s z * w s z)
      ((hτw k).mdifferentiable (by simp) _) (unit k)
    rw [hf, pathDeriv_quaternion_mul ((hτ k).contMDiff.mdifferentiable (by simp) p)
      (hw.mdifferentiable (by simp) p), ← derivMap_apply (σ := w)] at h5
    rw [hf, pathDeriv_congr (g := fun s z => τ k (foot (s, z)).1 (foot (s, z)).2 *
      w (foot (s, z)).1 (foot (s, z)).2) ?_, h5] at h4
    · rw [← h4, add_sub_cancel_left]
    · filter_upwards [(isOpen_lt hs.norm continuous_const).mem_nhds hpd] with q hq
      exact hη0 k _ (hd.eq_zero q hq)
  have hβ (x : ℍ[ℝ]) : betaPart (v p.1 p.2) (direction he u p.2) x =
      x - alphaMap (v p.1 p.2) (direction he u p.2) x :=
    eq_sub_of_add_eq' (alphaPart_add_betaPart _ _ x)
  have hβ1 (x : ℍ[ℝ]) : ‖betaPart (v p.1 p.2) (direction he u p.2) x‖ ≤ ‖x‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg x)
    rw [norm_sq_eq (φ := x) (hv1 p.1 p.2) (hn1 p.2)]
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [hβ, map_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
  simp only [← hβ]
  refine norm_sum_le_of_le _ fun k _ => ?_
  have h4 : ‖R p.1 p.2 (unit k)‖ ≤ |D| :=
    ((R p.1 p.2).le_opNorm _).trans (by
      rw [norm_unit, mul_one]
      exact (hD _ _ hpd).trans (le_abs_self D))
  have h5 : ‖η k p.1 p.2‖ ≤ |K' k| * ‖w p.1 p.2‖ := by
    rw [hη0 k p hp, norm_mul]
    exact mul_le_mul_of_nonneg_right ((hK' k p.1 p.2).trans (le_abs_self _)) (norm_nonneg _)
  have h6 := h1 (η k) (hη k) (fun t y => imQ_mul_alphaPart (hv1 t y) (hn1 y)) p.1 p.2
    (R p.1 p.2 (unit k))
  have h7 := hβ1 (pathDeriv e (τ k) p.1 p.2 (R p.1 p.2 (unit k)) * w p.1 p.2)
  rw [norm_mul] at h7
  rw [h3, hβ, map_sub, sub_sub_sub_comm, ← hβ, ← hβ]
  refine (norm_sub_le _ _).trans ?_
  calc _ ≤ C * (|K' k| * ‖w p.1 p.2‖) * |D| + K k * |D| * ‖w p.1 p.2‖ :=
        add_le_add (h6.trans (mul_le_mul (mul_le_mul_of_nonneg_left h5 hC) h4 (norm_nonneg _)
          (by positivity))) (h7.trans (mul_le_mul_of_nonneg_right ((hK k _ _ _).trans
            (mul_le_mul_of_nonneg_left h4 (hK0 k))) (norm_nonneg _)))
    _ = _ := by ring

variable [T2Space Y] (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h : ℍ[ℝ],
  ‖h‖ ≤ C * (‖R t y h‖ + ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖))

include hc

omit hvl in
/-- Near the curve the radial vector takes conormal spinors nearly to the other line bundle. -/
private theorem exists_abs_inner_star_mul_le : ∃ C, 0 ≤ C ∧ ∀ w η : ℝ → Y → ℍ[ℝ],
    IsTestField Ω (spread σ d foot w) → IsConormal he u v σ w →
    (∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he u y)) → ∀ t y,
      |⟪spread σ d foot w t y, star (normalVector e σ t y (σ t y)) * spread σ d foot η t y⟫| ≤
        C * ‖σ t y‖ ^ 2 * (‖spread σ d foot w t y‖ * ‖spread σ d foot η t y‖) := by
  choose A hA using hσ.exists_norm_le
  have hM (t : ℝ) (y : Y) (k l : Fin 4) :
      ‖pathDeriv e (fun t y => pathDeriv e σ t y (unit k)) t y (unit l)‖ ≤
        ∑ k, ∑ l, |A [l, k]| := by
    refine ((hA [l, k] t y).1.trans (le_abs_self _)).trans ?_
    exact (Finset.single_le_sum (f := fun l => |A [l, k]|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ l)).trans (Finset.single_le_sum (f := fun k => ∑ l, |A [l, k]|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k))
  obtain ⟨C, hC, h1⟩ := exists_norm_sub_foot_le hn hn1 hv hv1 hσ hd hc (∑ k, ∑ l, |A [l, k]|)
  refine ⟨4 * C, by positivity, fun w η hW hwc hη t y => ?_⟩
  rcases eq_or_ne (spread σ d foot w t y) 0 with h0 | h0
  · simp [h0]
  obtain ⟨-, hp, hq, hqΩ⟩ := hW.foot_mem hd (p := (t, y)) h0
  set q := foot (t, y) with hqdef
  -- at the centre of the disc
  have h2 : ⟪spread σ d foot w t y, star (normalVector e σ q.1 q.2 (σ t y)) *
      spread σ d foot η t y⟫ = 0 := by
    have h3 : normalVector e σ q.1 q.2 (σ t y) =
        normalVector e σ q.1 q.2 (alphaMap (v q.1 q.2) (direction he u q.2) (σ t y)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have h4 := hσ.imQ_mul_derivMap hn hv hq (unit k)
      rw [derivMap_apply] at h4
      rw [← inner_alphaMap]
      congr 2
      exact ((isProj_alphaMap (hv1 q.1 q.2) (hn1 q.2)).map_id _ h4).symm
    rw [h3, spread, spread, mul_smul_comm, real_inner_smul_left, real_inner_smul_right]
    refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (hwc _ _ hq _ _ ?_ (hη _ _)))
    exact (isProj_alphaMap (hv1 q.1 q.2) (hn1 q.2)).map_mem _
  have h3 : ‖normalVector e σ t y (σ t y) - normalVector e σ q.1 q.2 (σ t y)‖ ≤
      4 * C * ‖σ t y‖ ^ 2 := by
    rw [normalVector, normalVector, ← Finset.sum_sub_distrib]
    refine (norm_sum_le_of_le _ (n := fun _ => C * ‖σ t y‖ ^ 2) fun k _ => ?_).trans_eq
      (by simp; ring)
    rw [← sub_smul, ← inner_sub_left, norm_smul, norm_unit, mul_one]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h1 _ (contMDiff_pathDeriv he hσ.contMDiff (unit k))
      (fun t y l => hM t y k l) (t, y) hp hqΩ) (norm_nonneg _)
  have h4 := inner_sub_right (𝕜 := ℝ) (spread σ d foot w t y)
    (star (normalVector e σ t y (σ t y)) * spread σ d foot η t y)
    (star (normalVector e σ q.1 q.2 (σ t y)) * spread σ d foot η t y)
  rw [h2, sub_zero, ← sub_mul, ← star_sub] at h4
  rw [← h4]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [norm_mul, norm_star]
  calc _ ≤ ‖spread σ d foot w t y‖ * (4 * C * ‖σ t y‖ ^ 2 * ‖spread σ d foot η t y‖) := by gcongr
    _ = _ := by ring

variable [MeasurableSpace Y] [BorelSpace Y]

include hvl

/-- **Products over thin normal discs** with a function near the curve. -/
private theorem tendsto_integral_exp_mul_inner {x y : ℝ → Y → ℍ[ℝ]} (hx : IsTestField univ x)
    (hX : IsTestField Ω (spread σ d foot x)) (hy : IsTestField univ y)
    (hY : IsTestField Ω (spread σ d foot y)) :
    Tendsto (fun ρ : ℝ => ρ ^ 2 * ∫ p : ℝ × Y, Real.exp (-(ρ * ‖σ p.1 p.2‖) ^ 2) *
      ⟪spread σ d foot x p.1 p.2, y p.1 p.2⟫ ∂(volume.prod (frameVolume e))) atTop
      (𝓝 (Real.pi * curveIntegral e σ foot fun t z => ⟪x t z, y t z⟫)) := by
  have := isFiniteMeasure_frameVolume he
  have hd0 := hd.pos
  have hs : Continuous fun p : ℝ × Y => ‖σ p.1 p.2‖ := hσ.contMDiff.continuous.norm
  let F (x : ℝ) : ℝ := Real.exp (-x ^ 2)
  have hF : ContDiff ℝ 1 F := Real.contDiff_exp.comp (contDiff_id.pow 2).neg
  have hF0 : Tendsto F atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_pow_atTop two_ne_zero)
  have hF1 (x : ℝ) (hx : 0 ≤ x) : |deriv F x| ≤ 2 * Real.exp (-(1 * x)) := by
    have h1 : HasDerivAt F (Real.exp (-x ^ 2) * -(2 * x)) x := by
      simpa using ((hasDerivAt_id x).pow 2).neg.exp
    rw [h1.deriv, mul_neg, abs_neg, abs_of_nonneg (by positivity), one_mul]
    linarith [(exp_neg_sq_le hx).2.1]
  have hπ : ∫ z : ℂ, F ‖z‖ = Real.pi := by
    simpa using GaussianFourier.integral_rexp_neg_mul_sq_norm (V := ℂ) one_pos
  obtain ⟨C, hC, h1⟩ := exists_abs_integral_inner_sub_le hn hn1 hv hvl hv1 hσ hd hc hF hF0 one_pos
    hF1
  rw [hπ] at h1
  -- the function near the curve and on the curve
  obtain ⟨M, hM⟩ := hy.1.continuous.bounded_above_of_compact_support hy.2.1
  choose K hK using fun k => (hy.pathDeriv he
    (unit k)).1.continuous.bounded_above_of_compact_support (hy.pathDeriv he (unit k)).2.1
  obtain ⟨C₂, hC₂, h2⟩ := exists_norm_sub_foot_le hn hn1 hv hv1 hσ hd hc (∑ k, |K k|)
  set K₂ := C₂ + 3 * |M| / d
  have hK₂ : 0 ≤ K₂ := by positivity
  have h3 (p : ℝ × Y) (hp : spread σ d foot x p.1 p.2 ≠ 0) :
      ‖y p.1 p.2 - spread σ d foot y p.1 p.2‖ ≤ K₂ * ‖σ p.1 p.2‖ := by
    obtain ⟨-, hp1, -, hp2⟩ := hX.foot_mem hd hp
    have h4 := h2 y hy.1 (fun t z k => (hK k (t, z)).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun k => |K k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k))))
        p hp1 hp2
    have h5 : ‖y (foot p).1 (foot p).2 - spread σ d foot y p.1 p.2‖ ≤
        3 * |M| / d * ‖σ p.1 p.2‖ := by
      have h6 := tubeCutoff_mem_Icc (σ := σ) (a := d) (t := p.1) (y := p.2)
      rcases le_or_gt ‖σ p.1 p.2‖ (d / 3) with h7 | h7
      · rw [spread, tubeCutoff_eq_one hd0 h7, one_smul, sub_self, norm_zero]
        positivity
      · have h8 : y (foot p).1 (foot p).2 - spread σ d foot y p.1 p.2 =
            (1 - tubeCutoff σ d p.1 p.2) • y (foot p).1 (foot p).2 := by
          rw [sub_smul, one_smul]
          rfl
        rw [h8, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 h6.2)]
        calc _ ≤ 1 * |M| := mul_le_mul (by linarith [h6.1]) ((hM (foot p)).trans (le_abs_self M))
              (norm_nonneg _) zero_le_one
          _ = 3 * |M| / d * (d / 3) := by field_simp
          _ ≤ _ := by gcongr
    calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ (y (foot p).1 (foot p).2) _
      _ ≤ C₂ * ‖σ p.1 p.2‖ + 3 * |M| / d * ‖σ p.1 p.2‖ := add_le_add h4 h5
      _ = _ := by ring
  obtain ⟨C₃, ρ₃, h4⟩ := exists_integral_spread_le hn hn1 hv hvl hv1 hσ hd hc one_pos
  obtain ⟨h5, h6⟩ := hX.isCompactPath_spread hσ hd (f := fun t z => ‖x t z‖) hx.1.continuous.norm
    fun t z h => by rw [h, norm_zero]
  set I := ∫ p : ℝ × Y, spread σ d foot (fun t z => ‖x t z‖) p.1 p.2 ∂(volume.prod (frameVolume e))
  have h7 (ρ : ℝ) (hρ : ρ₃ ≤ ρ) := (h4 ρ hρ (fun t z => ‖x t z‖) hx.1.continuous.norm
    (hx.2.1.mono fun p hp h0 => hp (by simp [show x p.1 p.2 = 0 from h0]))
      (fun _ _ => norm_nonneg _) h6).1
  have h8 (p : ℝ × Y) : spread σ d foot (fun t z => ‖x t z‖) p.1 p.2 =
      ‖spread σ d foot x p.1 p.2‖ := by
    rw [spread, spread, norm_smul, Real.norm_of_nonneg tubeCutoff_mem_Icc.1, smul_eq_mul]
  set A := √(curveIntegral e σ foot fun t z => ‖x t z‖ ^ 2) *
    √(curveIntegral e σ foot fun t z => ‖y t z‖ ^ 2) with hA
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_const_nhds (x := K₂ * (C₃ * I) + C * A) |>.div_atTop tendsto_id))
  filter_upwards [eventually_ge_atTop (max 1 ρ₃)] with ρ hρ
  have hρ0 : 0 < ρ := one_pos.trans_le ((le_max_left _ _).trans hρ)
  have i1 {z : ℝ → Y → ℍ[ℝ]} (hz : Continuous fun p : ℝ × Y => z p.1 p.2) :=
    integrable_exp_mul_inner he hσ.contMDiff.continuous hX.isCompactPath hz ρ
  have i2 : Integrable (fun p : ℝ × Y => Real.exp (-(1 * ρ * ‖σ p.1 p.2‖)) *
      spread σ d foot (fun t z => ‖x t z‖) p.1 p.2) (volume.prod (frameVolume e)) := by
    obtain ⟨h9, h10⟩ := h5.of_eq_zero (g := fun t y => Real.exp (-(1 * ρ * ‖σ t y‖)) *
      spread σ d foot (fun t z => ‖x t z‖) t y) ((Real.continuous_exp.comp
        (hs.const_mul (1 * ρ)).neg).mul h5.1) fun t z h => by rw [h, mul_zero]
    exact h9.integrable_of_hasCompactSupport h10
  have h9 : |(∫ p : ℝ × Y, F (ρ * ‖σ p.1 p.2‖) * ⟪spread σ d foot x p.1 p.2, y p.1 p.2⟫
      ∂(volume.prod (frameVolume e))) - ∫ p : ℝ × Y, F (ρ * ‖σ p.1 p.2‖) *
        ⟪spread σ d foot x p.1 p.2, spread σ d foot y p.1 p.2⟫ ∂(volume.prod (frameVolume e))| ≤
      K₂ / ρ * (C₃ / ρ ^ 2 * I) := by
    rw [← integral_sub (i1 hy.1.continuous) (i1 hY.1.continuous)]
    refine (abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
      (.of_forall fun _ => abs_nonneg _) (i2.const_mul (K₂ / ρ)) (.of_forall fun p => ?_))).trans
        ((integral_const_mul _ _).trans_le (mul_le_mul_of_nonneg_left
          (h7 ρ ((le_max_right _ _).trans hρ)) (by positivity)))
    beta_reduce
    rw [h8, ← mul_sub, ← inner_sub_right, abs_mul, abs_of_pos (Real.exp_pos _), one_mul]
    rcases eq_or_ne (spread σ d foot x p.1 p.2) 0 with h9 | h9
    · simp [h9]
    have h10 := (exp_neg_sq_le (mul_nonneg hρ0.le (norm_nonneg (σ p.1 p.2)))).2.1
    calc _ ≤ F (ρ * ‖σ p.1 p.2‖) * (‖spread σ d foot x p.1 p.2‖ * (K₂ * ‖σ p.1 p.2‖)) :=
          mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (h3 p h9) (norm_nonneg _))) (Real.exp_pos _).le
      _ = K₂ / ρ * (ρ * ‖σ p.1 p.2‖ * F (ρ * ‖σ p.1 p.2‖) * ‖spread σ d foot x p.1 p.2‖) := by
          field_simp
      _ ≤ _ := by gcongr
  have h10 := h1 ρ x y hρ0 hx hX hy hY
  have h11 := mul_le_mul_of_nonneg_left h9 (sq_nonneg ρ)
  rw [← abs_of_nonneg (sq_nonneg ρ), ← abs_mul, abs_of_nonneg (sq_nonneg ρ), mul_sub] at h11
  rw [Real.norm_eq_abs]
  refine (abs_sub_le _ _ _).trans ((add_le_add h11 h10).trans_eq ?_)
  rw [hA, id]
  field_simp

/-- **Integration by parts** over thin normal discs. -/
private theorem exists_abs_integral_exp_mul_add_le : ∃ C, 0 ≤ C ∧ ∀ (ρ : ℝ) (w η : ℝ → Y → ℍ[ℝ]),
    1 ≤ ρ → IsTestField univ w → IsTestField Ω (spread σ d foot w) → IsConormal he u v σ w →
    IsTestField univ η → IsTestField Ω (spread σ d foot η) →
    (∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he u y)) →
    ρ ^ 2 * |∫ p : ℝ × Y, Real.exp (-(ρ * ‖σ p.1 p.2‖) ^ 2) *
        (⟪∑ k, unit k * pathDeriv e (spread σ d foot w) p.1 p.2 (unit k),
            spread σ d foot η p.1 p.2⟫ +
          ⟪spread σ d foot w p.1 p.2,
            ∑ k, star (unit k) * pathDeriv e (spread σ d foot η) p.1 p.2 (unit k)⟫)
        ∂(volume.prod (frameVolume e))| ≤
      C * (√(curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2) *
        √(curveIntegral e σ foot fun t y => ‖η t y‖ ^ 2)) := by
  have := isFiniteMeasure_frameVolume he
  have hs := hσ.contMDiff
  obtain ⟨C₀, hC₀, h0⟩ := exists_abs_integral_pathDeriv_le he
  obtain ⟨C₁, hC₁, h1⟩ := exists_abs_inner_star_mul_le hn hn1 hv hv1 hσ hd hc
  obtain ⟨C₂, hC₂, h2⟩ := exists_integral_mul_exp_le hn hn1 hv hvl hv1 hσ hd hc one_pos
  refine ⟨(4 * C₀ + 2 * C₁) * (Real.exp 1 * C₂), by positivity,
    fun ρ w η hρ hw hW hwc hη hH hηv => ?_⟩
  set W := spread σ d foot w
  set E := spread σ d foot η
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  -- products with an exponential weight
  let g (x : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) : ℍ[ℝ] := Real.exp (-(ρ * ‖σ t y‖) / 2) • x t y
  have hgc {x : ℝ → Y → ℍ[ℝ]} (hx : IsTestField Ω x) : IsCompactPath (g x) :=
    hx.isCompactPath.of_eq_zero ((Real.continuous_exp.comp
      ((hs.continuous.norm.const_mul ρ).neg.div_const 2)).smul hx.1.continuous) fun t y h => by
        simp only [g, h, smul_zero]
  have hg2 (x : ℝ → Y → ℍ[ℝ]) (p : ℝ × Y) : ‖g x p.1 p.2‖ ^ 2 =
      ‖x p.1 p.2‖ ^ 2 * Real.exp (-(1 * (ρ * ‖σ p.1 p.2‖))) := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul, mul_comm]
    congr 2
    push_cast
    ring
  have h3 {x : ℝ → Y → ℍ[ℝ]} (hx : IsTestField univ x) (hX : IsTestField Ω (spread σ d foot x)) :
      ρ * pathMean e (g (spread σ d foot x)) ≤
        √C₂ * √(curveIntegral e σ foot fun t y => ‖x t y‖ ^ 2) := by
    rw [← Real.sqrt_mul hC₂, pathMean, ← Real.sqrt_sq hρ0.le, ← Real.sqrt_mul (sq_nonneg ρ)]
    simp only [hg2]
    exact Real.sqrt_le_sqrt (h2 ρ x hρ hx hX)
  set I := ∫ p : ℝ × Y, ‖g W p.1 p.2‖ * ‖g E p.1 p.2‖ ∂(volume.prod (frameVolume e))
  have h4 : ρ ^ 2 * I ≤ C₂ * (√(curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2) *
      √(curveIntegral e σ foot fun t y => ‖η t y‖ ^ 2)) := by
    calc _ ≤ ρ ^ 2 * (pathMean e (g W) * pathMean e (g E)) :=
          mul_le_mul_of_nonneg_left ((hgc hW).integral_norm_mul_norm_le he (hgc hH)) (sq_nonneg ρ)
      _ = ρ * pathMean e (g W) * (ρ * pathMean e (g E)) := by ring
      _ ≤ _ := mul_le_mul (h3 hw hW) (h3 hη hH) (mul_nonneg hρ0.le (pathMean_nonneg _))
          (by positivity)
      _ = _ := by rw [mul_mul_mul_comm, Real.mul_self_sqrt hC₂]
  have h5 (p : ℝ × Y) : ‖g W p.1 p.2‖ * ‖g E p.1 p.2‖ =
      Real.exp (-(ρ * ‖σ p.1 p.2‖)) * (‖W p.1 p.2‖ * ‖E p.1 p.2‖) := by
    rw [norm_smul, norm_smul, mul_mul_mul_comm, Real.norm_of_nonneg (Real.exp_pos _).le,
      ← Real.exp_add, add_halves]
  -- the weight
  let φ (x : ℍ[ℝ]) : ℝ := Real.exp (-(ρ * ‖x‖) ^ 2)
  have hφ : ContDiff ℝ ∞ φ := by
    simp only [φ, mul_pow]
    exact Real.contDiff_exp.comp (contDiff_const.mul (contDiff_norm_sq ℝ)).neg
  let f (k : Fin 4) (t : ℝ) (y : Y) : ℝ := φ (σ t y) * ⟪unit k * W t y, E t y⟫
  let L (k : Fin 4) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℝ := (innerSL ℝ).comp (.mul ℝ ℍ[ℝ] (unit k))
  have hi (k : Fin 4) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × Y => ⟪unit k * W p.1 p.2, E p.1 p.2⟫ :=
    LargeField.isSmoothFunctionFamily_bilin (L k) hW.1 hH.1
  have hφσ := hφ.comp_contMDiff hs
  have hf (k : Fin 4) : IsTestField univ (f k) := by
    have h6 := hW.of_eq_zero (g := f k) (hφσ.smul (hi k)) fun t y h => by
      simp only [f, h, mul_zero, inner_zero_left]
    exact ⟨h6.1, h6.2.1, subset_univ _⟩
  have h6 (p : ℝ × Y) : Real.exp (-(ρ * ‖σ p.1 p.2‖) ^ 2) *
        (⟪∑ k, unit k * pathDeriv e W p.1 p.2 (unit k), E p.1 p.2⟫ +
          ⟪W p.1 p.2, ∑ k, star (unit k) * pathDeriv e E p.1 p.2 (unit k)⟫) =
      ∑ k, pathDeriv e (f k) p.1 p.2 (unit k) + 2 * ρ ^ 2 * φ (σ p.1 p.2) *
        ⟪W p.1 p.2, star (normalVector e σ p.1 p.2 (σ p.1 p.2)) * E p.1 p.2⟫ := by
    have h7 (k : Fin 4) : pathDeriv e (f k) p.1 p.2 (unit k) =
        -(2 * ρ ^ 2 * φ (σ p.1 p.2) * ⟪σ p.1 p.2, pathDeriv e σ p.1 p.2 (unit k)⟫) *
          ⟪unit k * W p.1 p.2, E p.1 p.2⟫ + φ (σ p.1 p.2) *
            (⟪unit k * pathDeriv e W p.1 p.2 (unit k), E p.1 p.2⟫ +
              ⟪unit k * W p.1 p.2, pathDeriv e E p.1 p.2 (unit k)⟫) := by
      rw [pathDeriv_mul (c := fun t y => φ (σ t y)) (hφσ.mdifferentiable (by simp) p)
        ((hi k).mdifferentiable (by simp) p), pathDeriv_comp (hs.mdifferentiable (by simp) p)
          (hφ.differentiable (by simp) _), fderiv_exp_neg_sq]
      congr 2
      exact pathDeriv_bilin (L k) (hW.1.mdifferentiable (by simp) p)
        (hH.1.mdifferentiable (by simp) p) (unit k)
    have h8 (k : Fin 4) (x : ℍ[ℝ]) : ⟪W p.1 p.2, star (unit k) * x⟫ = ⟪unit k * W p.1 p.2, x⟫ := by
      simp only [Quaternion.inner_def, star_mul, star_star, Quaternion.re_mul, Quaternion.imI_mul,
        Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star,
        Quaternion.imJ_star, Quaternion.imK_star]
      ring
    simp only [h7, normalVector, star_sum, Quaternion.star_smul, Finset.sum_mul, inner_sum, h8,
      sum_inner, smul_mul_assoc, real_inner_smul_right, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [real_inner_comm (σ p.1 p.2)]
    ring
  have hgI := (hgc hW).integrable_norm_mul_norm he (hgc hH)
  have h7 (k : Fin 4) : |∫ p : ℝ × Y, pathDeriv e (f k) p.1 p.2 (unit k)
      ∂(volume.prod (frameVolume e))| ≤ C₀ * (Real.exp 1 * I) := by
    refine (h0 (f k) k (hf k)).trans (mul_le_mul_of_nonneg_left ?_ hC₀)
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (hgI.const_mul _)
      (.of_forall fun p => ?_)
    beta_reduce
    rw [h5, ← mul_assoc, ← Real.exp_add, ← sub_eq_add_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul (exp_neg_sq_le (by positivity)).1 ((abs_real_inner_le_norm _ _).trans_eq ?_)
      (abs_nonneg _) (Real.exp_pos _).le
    rw [norm_mul, norm_unit, one_mul]
  have h8 : |∫ p : ℝ × Y, 2 * ρ ^ 2 * φ (σ p.1 p.2) *
      ⟪W p.1 p.2, star (normalVector e σ p.1 p.2 (σ p.1 p.2)) * E p.1 p.2⟫
        ∂(volume.prod (frameVolume e))| ≤ 2 * C₁ * (Real.exp 1 * I) := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
      (.of_forall fun _ => abs_nonneg _) ((hgI.const_mul _).const_mul _) (.of_forall fun p => ?_))
    beta_reduce
    rw [h5, ← mul_assoc (Real.exp 1), ← Real.exp_add, ← sub_eq_add_neg, abs_mul,
      abs_of_nonneg (by positivity)]
    calc _ ≤ 2 * ρ ^ 2 * φ (σ p.1 p.2) *
          (C₁ * ‖σ p.1 p.2‖ ^ 2 * (‖W p.1 p.2‖ * ‖E p.1 p.2‖)) :=
          mul_le_mul_of_nonneg_left (h1 w η hW hwc hηv p.1 p.2) (by positivity)
      _ = 2 * C₁ * ((ρ * ‖σ p.1 p.2‖) ^ 2 * φ (σ p.1 p.2) * (‖W p.1 p.2‖ * ‖E p.1 p.2‖)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (exp_neg_sq_le (by positivity)).2.2 (by positivity)) (by positivity)
  have i1 (k : Fin 4) : Integrable (fun p : ℝ × Y => pathDeriv e (f k) p.1 p.2 (unit k))
      (volume.prod (frameVolume e)) := ((hf k).pathDeriv he (unit k)).integrable he
  have i2 : Integrable (fun p : ℝ × Y => 2 * ρ ^ 2 * φ (σ p.1 p.2) *
      ⟪W p.1 p.2, star (normalVector e σ p.1 p.2 (σ p.1 p.2)) * E p.1 p.2⟫)
        (volume.prod (frameVolume e)) := by
    have h9 := (hφσ.continuous.const_mul (2 * ρ ^ 2)).mul (hW.1.continuous.inner
      ((continuous_star.comp (contMDiff_normalVector he hs hs).continuous).mul hH.1.continuous))
    obtain ⟨h10, h11⟩ := hW.isCompactPath.of_eq_zero (g := fun t y => 2 * ρ ^ 2 * φ (σ t y) *
      ⟪W t y, star (normalVector e σ t y (σ t y)) * E t y⟫) h9 fun t y h => by
        rw [h, inner_zero_left, mul_zero]
    exact h10.integrable_of_hasCompactSupport h11
  simp only [h6]
  rw [integral_add (integrable_finsetSum _ fun k _ => i1 k) i2,
    integral_finsetSum _ fun k _ => i1 k]
  calc _ ≤ ρ ^ 2 * (∑ _k : Fin 4, C₀ * (Real.exp 1 * I) + 2 * C₁ * (Real.exp 1 * I)) :=
        mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => h7 k)) h8))
            (sq_nonneg ρ)
    _ = (4 * C₀ + 2 * C₁) * Real.exp 1 * (ρ ^ 2 * I) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq (by ring)

include hΩ

/-- **Integration by parts on the curve**: the linearised equation and the operator of Dirac on
conormal spinors are adjoint, up to terms of order zero. -/
theorem exists_abs_curveIntegral_add_le : ∃ C, 0 ≤ C ∧ ∀ w η : ℝ → Y → ℍ[ℝ],
    IsTestField univ w → IsTestField Ω (spread σ d foot w) → IsConormal he u v σ w →
    IsTestField univ η → IsTestField Ω (spread σ d foot η) →
    (∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he u y)) →
    |(curveIntegral e σ foot fun t y =>
          ⟪η t y, ∑ k, unit k * pathDeriv e (spread σ d foot w) t y (unit k)⟫) +
        curveIntegral e σ foot fun t y =>
          ⟪w t y, curveOperator he u P B σ (normalField he u v σ d foot η) t y⟫| ≤
      C * (√(curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2) *
        √(curveIntegral e σ foot fun t y => ‖η t y‖ ^ 2)) := by
  obtain ⟨C, hC, h1⟩ := exists_abs_integral_exp_mul_add_le hn hn1 hv hvl hv1 hσ hd hc
  obtain ⟨K, hK, h2⟩ := exists_norm_sum_sub_curveOperator_le hn hn1 hv hvl hσ hd
  refine ⟨C / Real.pi + K, by positivity, fun w η hw hW hwc hη hH hηv => ?_⟩
  have hu {x : ℝ → Y → ℍ[ℝ]} (hx : IsTestField Ω x) : IsTestField univ x :=
    ⟨hx.1, hx.2.1, subset_univ _⟩
  have hX {x : ℝ → Y → ℍ[ℝ]} (hx : IsTestField Ω x) : IsTestField Ω (spread σ d foot x) :=
    isTestField_spread_of_tsupport hn hn1 hv hv1 hσ hd hΩ hc hx hx.1 fun p _ hp =>
      image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Y => x p.1 p.2) hp
  set S : ℝ → Y → ℍ[ℝ] := fun t y => ∑ k, unit k * pathDeriv e (spread σ d foot w) t y (unit k)
  set T : ℝ → Y → ℍ[ℝ] := fun t y =>
    ∑ k, star (unit k) * pathDeriv e (spread σ d foot η) t y (unit k)
  set D : ℝ → Y → ℍ[ℝ] := curveOperator he u P B σ (normalField he u v σ d foot η)
  have hS : IsTestField Ω S := isTestField_sum_mul he hW unit
  have hT : IsTestField Ω T := isTestField_sum_mul he hH fun k => star (unit k)
  have hD : IsTestField Ω D := isTestField_curveOperator hn hσ.contMDiff hσ.contMDiff_form
    hσ.contMDiff_spinor (isTestField_normalField hn hv hH)
  -- the operator of Dirac
  have h3 : |(curveIntegral e σ foot fun t y => ⟪η t y, S t y⟫) +
      curveIntegral e σ foot fun t y => ⟪w t y, T t y⟫| ≤
        C / Real.pi * (√(curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2) *
          √(curveIntegral e σ foot fun t y => ‖η t y‖ ^ 2)) := by
    have h4 := (tendsto_integral_exp_mul_inner hn hn1 hv hvl hv1 hσ hd hc hη hH (hu hS) (hX hS)).add
      (tendsto_integral_exp_mul_inner hn hn1 hv hvl hv1 hσ hd hc hw hW (hu hT) (hX hT))
    rw [← mul_add] at h4
    rw [div_mul_eq_mul_div, le_div_iff₀' Real.pi_pos, ← abs_of_pos Real.pi_pos, ← abs_mul]
    refine le_of_tendsto h4.abs ?_
    filter_upwards [eventually_ge_atTop 1] with ρ hρ
    refine Eq.trans_le ?_ (h1 ρ w η hρ hw hW hwc hη hH hηv)
    rw [← mul_add, ← integral_add
      (integrable_exp_mul_inner he hσ.contMDiff.continuous hH.isCompactPath hS.1.continuous ρ)
      (integrable_exp_mul_inner he hσ.contMDiff.continuous hW.isCompactPath hT.1.continuous ρ),
      abs_mul, abs_of_nonneg (sq_nonneg ρ)]
    simp only [← mul_add, real_inner_comm (S _ _)]
    rfl
  -- the terms of order zero
  have hA := hT.sub hD
  have h4 := curveIntegral_add hn hn1 hv hvl hv1 hσ hd hc
    (hw.isCurveFunction_inner hd hW hT.1.continuous)
    (hw.isCurveFunction_inner (w := fun t y => T t y - D t y) hd hW hA.1.continuous) 1 (-1)
      (h := fun t y => ⟪w t y, D t y⟫) fun t y _ => by
        rw [inner_sub_right]
        ring
  have h5 := abs_curveIntegral_inner_le hn hn1 hv hvl hv1 hσ hd hc hw hW (hu hA) (hX hA)
  have h6 : √(curveIntegral e σ foot fun t y => ‖T t y - D t y‖ ^ 2) ≤
      K * √(curveIntegral e σ foot fun t y => ‖η t y‖ ^ 2) := by
    rw [← Real.sqrt_sq hK, ← Real.sqrt_mul (sq_nonneg K)]
    refine Real.sqrt_le_sqrt ?_
    have h7 := isCurveFunction_norm_sq hd hη hH
    have h8 := curveIntegral_add hn hn1 hv hvl hv1 hσ hd hc h7 h7 (K ^ 2) 0
      (h := fun t y => K ^ 2 * ‖η t y‖ ^ 2) fun t y _ => by ring
    rw [zero_mul, add_zero] at h8
    rw [← h8]
    refine curveIntegral_le hn hn1 hv hvl hv1 hσ hd hc (isCurveFunction_norm_sq hd (hu hA) (hX hA))
      (h7.of_eq_zero h7 (h7.1.const_mul _) fun t y h _ => by rw [h, mul_zero]) fun t y h0 => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h2 η hη.1 hηv hH.1 (t, y) h0) 2
  have h7 := h5.trans (mul_le_mul_of_nonneg_left h6 (Real.sqrt_nonneg _))
  rw [h4, one_mul, neg_one_mul, ← add_assoc]
  refine (abs_add_le _ _).trans ((add_le_add h3 ((abs_neg _).trans_le h7)).trans_eq ?_)
  ring

/-- **The adjoint equation controls the derivatives**: a conormal spinor whose products with the
values of the linearised equation are bounded has derivatives in mean square. -/
theorem exists_curveMeanOne_le_of_forall : ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : ℝ → Y → ℍ[ℝ]) (M : ℝ), 0 ≤ M →
    IsTestField Set.univ w → IsTestField Ω (spread σ d foot w) → IsConormal he u v σ w →
    (∀ η w' : ℝ → Y → ℍ[ℝ], IsTestField Set.univ η → IsTestField Ω (spread σ d foot η) →
      (∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he u y)) → IsTestField Set.univ w' →
      (∀ t y, σ t y = 0 →
        w' t y = curveOperator he u P B σ (normalField he u v σ d foot η) t y) →
      |curveIntegral e σ foot fun t y => ⟪w t y, w' t y⟫| ≤
        M * √(curveIntegral e σ foot fun t y => ‖η t y‖ ^ 2)) →
    curveMeanOne e σ d foot w ≤
      C * (M + √(curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2)) := by
  obtain ⟨A, hA, h1⟩ := exists_norm_betaPart_sum_le hn hn1 hv hvl hv1 hσ hd
  obtain ⟨K, hK, h2⟩ := exists_abs_curveIntegral_add_le hn hn1 hv hvl hv1 hσ hd hΩ hc
  obtain ⟨D, hD, h3⟩ := exists_curveMeanOne_le_of_norm_sum_le hn hn1 hv hvl hv1 hσ hd hΩ hc
    (.inl rfl) hA
  obtain ⟨E, hE, h4⟩ := exists_curveMean_le hn hn1 hv hvl hv1 hσ hd hc
  refine ⟨D * (E * (K + 1)), by positivity, fun w M hM hw hW hwc hwM => ?_⟩
  set S : ℝ → Y → ℍ[ℝ] := fun t y => ∑ k, unit k * pathDeriv e (spread σ d foot w) t y (unit k)
  have hS : IsTestField Ω S := isTestField_sum_mul he hW unit
  -- the part in the line bundle
  let η (t : ℝ) (y : Y) : ℍ[ℝ] := alphaPart (v t y) (direction he u y) (S t y)
  have hη : IsTestField Ω η := hS.of_eq_zero ((contMDiff_alphaMap hn hv).clm_apply hS.1)
    fun t y h => by simp only [η, h, alphaPart, mul_zero, zero_mul, sub_zero, smul_zero]
  have hηu : IsTestField univ η := ⟨hη.1, hη.2.1, subset_univ _⟩
  have hH : IsTestField Ω (spread σ d foot η) :=
    isTestField_spread_of_tsupport hn hn1 hv hv1 hσ hd hΩ hc hη hη.1 fun p _ hp =>
      image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Y => η p.1 p.2) hp
  have hηv (t : ℝ) (y : Y) : imQ (v t y) * η t y = η t y * imQ (direction he u y) :=
    imQ_mul_alphaPart (hv1 t y) (hn1 y)
  have hD' := isTestField_curveOperator hn hσ.contMDiff hσ.contMDiff_form hσ.contMDiff_spinor
    (isTestField_normalField hn hv hH)
  have h5 := hwM η _ hηu hH hηv ⟨hD'.1, hD'.2.1, subset_univ _⟩ fun _ _ _ => rfl
  have h6 := h2 w η hw hW hwc hηu hH hηv
  have hβ (t : ℝ) (y : Y) : S t y = η t y + betaPart (v t y) (direction he u y) (S t y) :=
    (alphaPart_add_betaPart _ _ _).symm
  have h7 (t : ℝ) (y : Y) : ⟪η t y, S t y⟫ = ‖η t y‖ ^ 2 := by
    rw [hβ, inner_add_right, real_inner_self_eq_norm_sq, inner_alphaPart_betaPart (hv1 t y) (hn1 y),
      add_zero]
  change ∀ t y, ⟪η t y, ∑ k, unit k * pathDeriv e (spread σ d foot w) t y (unit k)⟫ = _ at h7
  simp only [h7] at h6
  have h8 := Real.sq_sqrt (curveIntegral_norm_sq_nonneg hn hn1 hv hvl hv1 hσ hd hc hηu hH)
  set X := √(curveIntegral e σ foot fun t y => ‖η t y‖ ^ 2)
  set Z := √(curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2)
  have hX : 0 ≤ X := Real.sqrt_nonneg _
  have hZ : 0 ≤ Z := Real.sqrt_nonneg _
  have h9 : X ≤ M + K * Z := by
    rcases hX.eq_or_lt with h9 | h9
    · rw [← h9]
      positivity
    · refine le_of_mul_le_mul_right ?_ h9
      linarith [(abs_le.1 h5).1, (abs_le.1 h6).2]
  have h10 := h3 w η hW hH fun t y h0 => by
    have h10 := (norm_add_le _ _).trans (add_le_add_right (h1 w hw.1 hW hwc (t, y) h0) ‖η t y‖)
    rwa [← hβ] at h10
  refine h10.trans ?_
  calc _ ≤ D * (E * (M + K * Z) + E * Z) := mul_le_mul_of_nonneg_left (add_le_add
        ((h4 η hηu hH).trans (mul_le_mul_of_nonneg_left h9 hE)) (h4 w hw hW)) hD
    _ ≤ D * (E * (K + 1) * (M + Z)) := mul_le_mul_of_nonneg_left (by
        nlinarith [mul_nonneg hE (mul_nonneg hK hM)]) hD
    _ = _ := by ring

end SeibergWitten.VortexSurface
