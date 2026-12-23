/-
Curves into a surface composed with holomorphic maps.
-/
import Canon.Lemmas.RiemannSurface.Similarity.SurfaceCurves
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Changes of parameter of curves into a surface

A solution of the equation of a path of structures stays one after a holomorphic change of
parameter.

## Main results

* `CauchyTransform.IsSurfaceCurveOn.comp_holomorphic`: the change of parameter.
* `CauchyTransform.IsSurfaceCurveOn.mfderiv_comp_ne_zero`: it keeps curves immersed.
-/

open scoped Manifold ContDiff Topology
open Set
open Complex (I)

noncomputable section

namespace CauchyTransform

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
  {J : ℝ → ∀ a : S, TangentSpace 𝓘(ℝ, ℂ) a →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) a} {U : ℂ → S}
  {W : ℂ → ℂ} {s t : Set ℂ}

/-- A curve composed with a holomorphic map is a curve. -/
theorem IsSurfaceCurveOn.comp_holomorphic (h : IsSurfaceCurveOn J U W s) (ht : IsOpen t)
    {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ t) (hm : MapsTo φ t s) :
    IsSurfaceCurveOn J (U ∘ φ) (W ∘ φ) t where
  path := h.path
  positive := h.positive
  isOpen := ht
  smooth := h.smooth.comp (contMDiffOn_iff_contDiffOn.2
    ((hφ.contDiffOn (n := ∞) ht).restrict_scalars ℝ)) hm
  holomorphic := h.holomorphic.comp hφ hm
  strip z hz := h.strip _ (hm hz)
  equation z hz := by
    set z' := φ z
    have hU : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z' :=
      ((h.smooth _ (hm hz)).contMDiffAt (h.isOpen.mem_nhds (hm hz))).mdifferentiableAt (by simp)
    set c := deriv φ z
    have hφd : HasFDerivAt φ ((ContinuousLinearMap.mul ℝ ℂ) c) z := by
      convert! (hφ.differentiableAt (ht.mem_nhds hz)).hasDerivAt.hasFDerivAt.restrictScalars ℝ
        using 1
      ext a; simp [c, mul_comm]
    set dU : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z'
    have hcomp : ∀ a : ℂ, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (U ∘ φ) z a : ℂ) = dU (c * a) := fun a => by
      rw [mfderiv_comp z hU (mdifferentiableAt_iff_differentiableAt.2 hφd.differentiableAt),
        mfderiv_eq_fderiv, hφd.fderiv]
      rfl
    set L : ℂ →L[ℝ] ℂ := J (W z').re (U z')
    have hI : dU I = L (dU 1) := h.equation _ (hm hz)
    have hLL : L (L (dU 1)) = -dU 1 :=
      h.path.1 _ (Ioo_subset_Icc_self (h.strip _ (hm hz))) _ _
    have hlin : ∀ a : ℂ, dU a = a.re • dU 1 + a.im • dU I := fun a => by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      simp [Complex.real_smul, Complex.re_add_im]
    show (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (U ∘ φ) z I : ℂ) =
      L (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (U ∘ φ) z (1 : ℂ))
    rw [hcomp, hcomp, mul_one, hlin (c * I), hlin c, map_add, map_smul, map_smul, hI, hLL]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      zero_sub, add_zero, neg_smul, smul_neg]
    abel

/-- A regular change of parameter keeps the differential of a curve from vanishing. -/
theorem IsSurfaceCurveOn.mfderiv_comp_ne_zero (h : IsSurfaceCurveOn J U W s) {φ : ℂ → ℂ} {z : ℂ}
    (hφ : DifferentiableAt ℂ φ z) (hd : deriv φ z ≠ 0) (hz : φ z ∈ s)
    (hne : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U (φ z) (1 : ℂ) : ℂ) ≠ 0) :
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (U ∘ φ) z (1 : ℂ) : ℂ) ≠ 0 := by
  have hU : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U (φ z) :=
    ((h.smooth _ hz).contMDiffAt (h.isOpen.mem_nhds hz)).mdifferentiableAt (by simp)
  set c := deriv φ z
  set dU : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U (φ z)
  have hval : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (U ∘ φ) z (1 : ℂ) : ℂ) = dU c := by
    rw [mfderiv_comp z hU (mdifferentiableAt_iff_differentiableAt.2 (hφ.restrictScalars ℝ)),
      mfderiv_eq_fderiv, (hφ.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
    show dU _ = dU _
    congr 1
    exact one_smul ℂ _
  rw [hval]
  intro h0
  set A := dU 1
  set L : ℂ →L[ℝ] ℂ := J (W (φ z)).re (U (φ z))
  have hI : dU I = L A := h.equation _ hz
  have hLL : L (L A) = -A := h.path.1 _ (Ioo_subset_Icc_self (h.strip _ hz)) _ _
  rw [show c = c.re • (1 : ℂ) + c.im • I by
    simp [Complex.real_smul, Complex.re_add_im], map_add, map_smul, map_smul, hI] at h0
  replace h0 : c.re • A + c.im • L A = (0 : ℂ) := h0
  have h1 := congrArg L h0
  rw [map_add, map_smul, map_smul, hLL] at h1
  replace h1 : c.re • L A + c.im • -A = 0 := h1.trans L.map_zero
  have h2 : (c.re ^ 2 + c.im ^ 2) • A = 0 :=
    calc (c.re ^ 2 + c.im ^ 2) • A =
          c.re • (c.re • A + c.im • L A) - c.im • (c.re • L A + c.im • -A) := by module
      _ = 0 := by rw [h0, h1, smul_zero, smul_zero, sub_zero]
  have h3 := (smul_eq_zero.1 h2).resolve_right hne
  exact hd (Complex.ext (by simp; nlinarith) (by simp; nlinarith))

end CauchyTransform
