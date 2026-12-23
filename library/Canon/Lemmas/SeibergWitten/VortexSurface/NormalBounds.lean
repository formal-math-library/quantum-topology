/-
The equations of a normal section up to terms of second order.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.NormalZero
import Canon.Lemmas.SeibergWitten.VortexSurface.SecondOrder
import Canon.Lemmas.SeibergWitten.VortexSurface.VortexError

/-!
# Sections with normal zeros

Let `σ` be a section with uniformly transverse zeros that are normal on a part of `ℝ × Y`. There the
Dirac operator of `σ` and the lengths of its normal vectors are given by the formulas for normal
coordinates, up to terms that are quadratic in `σ`.

## Main results

* `SeibergWitten.VortexSurface.IsTransverseSection.exists_pathDirac_le`: the Dirac operator.
* `SeibergWitten.VortexSurface.IsTransverseSection.exists_normalVector_le`: the normal vectors.
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

open LargeField VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {n : Y → Fin 3 → ℝ}
  {σ τ T : ℝ → Y → ℍ[ℝ]} {t : ℝ} {y : Y}

variable [IsManifold (𝓡 3) ∞ Y]
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) [CompactSpace Y] [T2Space Y]

namespace IsSteady

include he

/-- The normal vectors of paths that come to rest. -/
theorem normalVector (h : IsSteady e σ) (h' : IsSteady e τ) :
    IsSteady e fun t y => normalVector e σ t y (τ t y) :=
  .sum he Finset.univ fun k => ((h.pathDeriv he k).inner he h').smul he
    (.const he (contMDiff_const (c := unit k)))

/-- The one-form of paths that come to rest. -/
theorem derivForm (hv : IsSteady e v) (h : IsSteady e σ) (h' : IsSteady e T) :
    IsSteady e (derivForm e v σ T) :=
  mul he (hv.clm he imQCLM) (.sum he Finset.univ fun k =>
    (h.pathDeriv he k).mul he ((h'.pathDeriv he k).clm he starQuaternionCLM))

/-- The spinor of paths that come to rest. -/
theorem derivSpinor (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hv : IsSteady e v)
    (h : IsSteady e σ) (h' : IsSteady e T) : IsSteady e (derivSpinor e v n σ T) := by
  have h1 := IsSteady.sum he Finset.univ fun k =>
    (h.normalVector he (h.pathDeriv he k)).mul he (h'.pathDeriv he k)
  have h2 := (h1.sub he (apply he (isSteady_alphaCLM he hn hv) h1)).clm he
    ((1 / 2 : ℝ) • .id ℝ ℍ[ℝ])
  refine (congrArg (IsSteady e) (funext₂ fun t y => ?_)).mp h2
  rw [VortexSurface.derivSpinor, eq_sub_of_add_eq' (alphaPart_add_betaPart (v t y) (n y) _),
    ← alphaCLM_apply]
  rfl

end IsSteady

include he in
/-- The derivative of a normal vector that vanishes. -/
theorem pathDeriv_normalVector_of_eq_zero (h : IsSteady e σ) (h' : IsSteady e τ) (h0 : τ t y = 0)
    (X : ℍ[ℝ]) : pathDeriv e (fun t y => normalVector e σ t y (τ t y)) t y X =
      normalVector e σ t y (pathDeriv e τ t y X) := by
  have h1 (k : Fin 4) := (h.pathDeriv he k).inner he h'
  have h2 (k : Fin 4) := (h.pathDeriv he k).pathDeriv_bilin_of_eq_zero h'.1
    (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := ℍ[ℝ])).toContinuousLinearMap h0 X
  have h3 (k : Fin 4) := (h1 k).pathDeriv_clm (t := t) (y := y) (.toSpanSingleton ℝ (unit k)) X
  have h4 := HasBoundedDerivs.pathDeriv_sum (t := t) (y := y) Finset.univ
    (fun k => ((h1 k).clm he (.toSpanSingleton ℝ (unit k))).1) X
  refine h4.trans (Finset.sum_congr rfl fun k _ => (h3 k).trans ?_)
  exact congrArg (· • unit k) (h2 k)

variable {he} {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : IsSteady e v) (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)

include hn hn1 hv hv1

/-- **The Dirac operator of a normal section** up to terms of second order. -/
theorem IsTransverseSection.exists_pathDirac_le (hσ : IsTransverseSection he u v σ)
    (hs : IsSteady e σ) {χ : ℝ → Y → ℝ} (hχ : HasBoundedDerivs e χ)
    (h : ∀ t y, χ t y ≠ 0 → σ t y = 0 → IsNormalZero he u v σ t y) :
    ∃ C, ∀ t y, χ t y = 1 → ‖pathDirac he u (derivForm e v σ (pathDirac he u 0 σ)) σ t y -
      (1 / 2 : ℝ) • (star (pathGradient e (fun s z => ‖σ s z‖ ^ 2) t y) *
        derivSpinor e v (direction he u) σ (pathDirac he u 0 σ) t y)‖ ≤ C * ‖σ t y‖ ^ 2 := by
  set T := pathDirac he u 0 σ
  set P := derivForm e v σ T
  set B := derivSpinor e v (direction he u) σ T
  have hT : IsSteady e T := hs.pathDirac hn
  have hP : IsSteady e P := hv.derivForm he hs hT
  have hB : IsSteady e B := hv.derivSpinor he hn hs hT
  have hN : IsSteady e fun _ y => imQ (direction he u y) := .const he (imQCLM.contMDiff.comp hn)
  have h1 := ((hP.clm he starQuaternionCLM).mul he hs).mul he hN
  have h2 := ((hs.normalVector he hs).clm he starQuaternionCLM).mul he hB
  have h3 := (hT.sub he (h1.clm he ((1 / 2 : ℝ) • .id ℝ ℍ[ℝ]))).sub he h2
  refine (hσ.exists_norm_le_sq hn hn1 hv.1 hv1 hχ h3.1 fun t y hχ0 h0 => ?_).imp fun C hC t y hty =>
    le_trans (le_of_eq ?_) (hC t y hty)
  · have h4 := h t y hχ0 h0
    have h5 : T t y = 0 := h4.pathDirac_eq_zero hv1
    have h6 : normalVector e σ t y 0 = 0 := by simp [normalVector]
    refine ⟨?_, fun s hs' => ?_⟩
    · simp only [h0, h5, h6, mul_zero, zero_mul, map_zero, sub_zero]
    set X := normalVector e σ t y s
    have h7 := (hT.sub he (h1.clm he ((1 / 2 : ℝ) • .id ℝ ℍ[ℝ]))).pathDeriv_sub h2.1 (t := t)
      (y := y) X
    have h8 := hT.pathDeriv_sub (h1.clm he ((1 / 2 : ℝ) • .id ℝ ℍ[ℝ])).1 (t := t) (y := y) X
    have h9 := h1.pathDeriv_clm (t := t) (y := y) ((1 / 2 : ℝ) • .id ℝ ℍ[ℝ]) X
    have h10 := ((hP.clm he starQuaternionCLM).mul he hs).pathDeriv_bilin hN.1 (.mul ℝ ℍ[ℝ])
      (t := t) (y := y) X
    have h11 := (hP.clm he starQuaternionCLM).pathDeriv_bilin_of_eq_zero hs.1 (.mul ℝ ℍ[ℝ]) h0 X
    have h12 := ((hs.normalVector he hs).clm he starQuaternionCLM).pathDeriv_bilin hB.1
      (.mul ℝ ℍ[ℝ]) (t := t) (y := y) X
    have h13 := (hs.normalVector he hs).pathDeriv_clm (t := t) (y := y) starQuaternionCLM X
    have h14 := pathDeriv_normalVector_of_eq_zero he hs hs h0 X
    have h15 := h4.pathDeriv_eq hn hn1 hv hσ.imQ_mul hs hs'
    have h16 := h4.pathDeriv_pathDirac_eq hn hn1 hv hv1 hσ.imQ_mul hs hs'
    have h17 : pathDeriv e (fun t y => starQuaternionCLM (P t y) * σ t y *
        imQ (direction he u y)) t y X = star (P t y) * s * imQ (direction he u y) := by
      refine h10.trans ?_
      rw [show ContinuousLinearMap.mul ℝ ℍ[ℝ] (starQuaternionCLM (P t y) * σ t y) = 0 by
        rw [h0, mul_zero, map_zero], zero_apply, add_zero]
      exact congrArg (· * imQ (direction he u y)) (h11.trans (congrArg (star (P t y) * ·) h15))
    have h18 : pathDeriv e (fun t y => starQuaternionCLM (normalVector e σ t y (σ t y)) * B t y)
        t y X = star X * B t y := by
      refine h12.trans ?_
      rw [show ContinuousLinearMap.mul ℝ ℍ[ℝ] (starQuaternionCLM
        (normalVector e σ t y (σ t y))) = 0 by rw [h0, h6, map_zero, map_zero], zero_apply,
        add_zero, h13, h14, h15]
      rfl
    refine h7.trans ?_
    rw [h8, h9, h17, h18]
    refine sub_eq_zero.2 (sub_eq_iff_eq_add'.2 h16)
  · congr 1
    rw [pathGradient_norm_sq hs.1.mdifferentiableAt, pathDirac_eq_sub 0, Pi.zero_apply,
      Pi.zero_apply, sub_zero, Quaternion.star_smul, smul_mul_assoc, smul_smul]
    norm_num
    rfl

/-- The lengths of the normal vectors of a normal section. -/
theorem IsTransverseSection.exists_normalVector_le (hσ : IsTransverseSection he u v σ)
    (hs : IsSteady e σ) {χ : ℝ → Y → ℝ} (hχ : HasBoundedDerivs e χ)
    (h : ∀ t y, χ t y ≠ 0 → σ t y = 0 → IsNormalZero he u v σ t y) :
    ∃ C, ∀ t y, χ t y = 1 → ∀ w : ℍ[ℝ], imQ (v t y) * w = w * imQ (direction he u y) →
      |‖normalVector e σ t y w‖ ^ 2 - ‖w‖ ^ 2| ≤ C * ‖σ t y‖ ^ 2 * ‖w‖ ^ 2 := by
  obtain ⟨C, hC⟩ := hσ.exists_norm_le_sq hn hn1 hv.1 hv1 hχ (hv.metricDefect he hn hs).1
    fun t y hχ0 h0 => ⟨(h t y hχ0 h0).metricDefect_eq_zero, (h t y hχ0 h0).pathDeriv_metricDefect⟩
  refine ⟨C, fun t y hty w hw => ?_⟩
  rw [norm_normalVector_sq_sub hn1 hw]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [sq ‖w‖, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (((metricDefect e v (direction he u) σ t y).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right (hC t y hty) (norm_nonneg w))) (norm_nonneg w)

end SeibergWitten.VortexSurface
