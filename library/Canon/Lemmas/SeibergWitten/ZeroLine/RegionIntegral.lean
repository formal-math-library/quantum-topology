/-
Test fields near a line of zeros of the perturbation.
-/
import Canon.Lemmas.SeibergWitten.ZeroLine.BaseTerms
import Canon.Lemmas.SeibergWitten.ZeroLine.Region

/-!
# Test fields near a line of zeros

The estimates near a line of zeros of the perturbation are integrated over a flat region. This file
has the facts about test fields that are needed for it.

## Main results

* `SeibergWitten.ZeroLine.integrable_norm_sq_terms`: the terms of the estimates are integrable.
* `SeibergWitten.VortexSurface.IsFlatRegion.isTestField_pathHessian`: the linearised equations of a
  test field are a test field.
-/

open Complex Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.PlaneVortex SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.ZeroLine

/-- The terms of the estimate near the solutions on the planes are integrable. -/
theorem integrable_norm_sq_terms {κ : ℝ} (hκ : 0 < κ) {m : ℂ} {c : ℂ → ℝ} {g : ℂ → ℂ → ℝ}
    (hm : m ≠ 0) (hc : ContDiff ℝ ∞ c) (hg : ∀ b, IsPotential κ (c b) m (g b))
    {x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)} (hx : ContDiff ℝ ∞ fun p : ℂ × ℂ => x p.1 p.2)
    (hy : ContDiff ℝ ∞ fun p : ℂ × ℂ => y p.1 p.2)
    (hxc : HasCompactSupport fun p : ℂ × ℂ => x p.1 p.2)
    (hyc : HasCompactSupport fun p : ℂ × ℂ => y p.1 p.2) : Integrable fun p : ℂ × ℂ =>
      ‖fderiv ℝ (fun b => x b p.2) p.1‖ ^ 2 + ‖fderiv ℝ (fun b => y b p.2) p.1‖ ^ 2 +
        ‖fderiv ℝ (y p.1) p.2‖ ^ 2 +
        ‖betaSection m (g p.1) p.2‖ ^ 2 * (‖x p.1 p.2‖ ^ 2 + ‖y p.1 p.2‖ ^ 2) +
        fieldSize (c p.1) m p.2 * ‖y p.1 p.2‖ ^ 2 := by
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure ℂ).prod volume).IsAddHaarMeasure
  choose G hG using fun c => exists_isPotential hκ hm c
  obtain rfl : g = fun b => G (c b) := funext fun b => (hG (c b)).eq hκ hm (hg b)
  have hβ : Continuous fun p : ℂ × ℂ => betaSection m (G (c p.1)) p.2 :=
    continuous_const.mul (continuous_ofReal.comp ((contDiff_of_isPotential hκ hm hG).continuous.comp
      ((hc.continuous.comp continuous_fst).prodMk continuous_snd)).neg.rexp)
  have hs : Continuous fun p : ℂ × ℂ => fieldSize (c p.1) m p.2 :=
    ((hc.continuous.comp continuous_fst).abs.add (continuous_const.mul continuous_snd.norm)).add
      continuous_const
  -- derivatives along the two planes
  have hd {x : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)} (hx : ContDiff ℝ ∞ fun p : ℂ × ℂ => x p.1 p.2)
      (hxc : HasCompactSupport fun p : ℂ × ℂ => x p.1 p.2) :
      Integrable (fun p : ℂ × ℂ => ‖fderiv ℝ (fun b => x b p.2) p.1‖ ^ 2) ∧
        Integrable (fun p : ℂ × ℂ => ‖fderiv ℝ (x p.1) p.2‖ ^ 2) := by
    have h1 (p : ℂ × ℂ) := (hx.differentiable (by simp) p).hasFDerivAt
    have h2 := hx.continuous_fderiv (by simp)
    have h3 (L : ℂ →L[ℝ] ℂ × ℂ) := integrable_norm_sq (μ := (volume : Measure (ℂ × ℂ)))
      (h2.clm_comp (continuous_const (y := L))) ((hxc.fderiv ℝ).mono fun p hp hp' => hp
        ((congrArg (·.comp L) hp').trans (ContinuousLinearMap.zero_comp L)))
    exact ⟨(h3 (.inl ℝ ℂ ℂ)).congr (.of_forall fun p => congrArg (‖·‖ ^ 2) (HasFDerivAt.comp
        (f := fun b => (b, p.2)) p.1 (h1 p) (hasFDerivAt_prodMk_left p.1 p.2)).fderiv.symm),
      (h3 (.inr ℝ ℂ ℂ)).congr (.of_forall fun p => congrArg (‖·‖ ^ 2) (HasFDerivAt.comp
        (f := fun z => (p.1, z)) p.2 (h1 p) (hasFDerivAt_prodMk_right p.1 p.2)).fderiv.symm)⟩
  have hw {w : ℂ × ℂ → ℝ} (hw : Continuous w) {x : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)}
      (hx : ContDiff ℝ ∞ fun p : ℂ × ℂ => x p.1 p.2)
      (hxc : HasCompactSupport fun p : ℂ × ℂ => x p.1 p.2) :
      Integrable fun p : ℂ × ℂ => w p * ‖x p.1 p.2‖ ^ 2 :=
    (hw.mul (hx.continuous.norm.pow 2)).integrable_of_hasCompactSupport
      (hxc.mono fun p hp hp' => hp (by simp [show x p.1 p.2 = 0 from hp']))
  simp only [mul_add]
  exact ((((hd hx hxc).1.fun_add (hd hy hyc).1).fun_add (hd hy hyc).2).fun_add
    ((hw (hβ.norm.pow 2) hx hxc).fun_add (hw (hβ.norm.pow 2) hy hyc))).fun_add (hw hs hy hyc)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- The linearised equations of a test field over the region. -/
theorem _root_.SeibergWitten.VortexSurface.IsFlatRegion.isTestField_pathHessian
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v m n : Fin 3 → ℝ}
    {D : Set (ℝ × ℂ)} {f : ℝ × ℂ → Y} (hf : IsFlatRegion e v m D f)
    {u : (y : Y) → TangentSpace (𝓡 3) y} {A φ : ℝ → Y → ℍ[ℝ]}
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ q ∈ D, direction he u (f q) = n)
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun q : ℝ × Y => A q.1 q.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun q : ℝ × Y => φ q.1 q.2) (s : ℝ)
    {V : ℝ → Y → SpinorPair} (hV : IsTestField {q : ℝ × Y | q.2 ∈ f '' D} V) :
    IsTestField {q : ℝ × Y | q.2 ∈ f '' D} (pathHessian he u s A φ V) := by
  have h1 (t : ℝ) (y : Y) : pathHessian he u s A φ V t y =
      ∑ k, symbolBilin s (unit k) (pathDeriv e V t y (unit k)) +
        fieldTerm s (direction he u y) (A t y) (φ t y) (V t y) := by
    have h : sliceTerm u 0 he y (V t y) = 0 := by
      by_cases hy : y ∈ f '' D
      · obtain ⟨p, hp, rfl⟩ := hy
        exact hf.sliceTerm_eq_zero hp hu hn _
      · rw [show V t y = 0 from image_eq_zero_of_notMem_tsupport (f := fun q : ℝ × Y => V q.1 q.2)
          (x := (t, y)) fun h => hy (hV.2.2 h), map_zero]
    rw [pathHessian, h, add_zero]
    rfl
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, (Fin 3 → ℝ) × ℍ[ℝ] × ℍ[ℝ] × SpinorPair) ∞
      fun q : ℝ × Y => (direction he u q.2, A q.1 q.2, φ q.1 q.2, V q.1 q.2) :=
    (hu.comp contMDiff_snd).prodMk_space (hA.prodMk_space (hφ.prodMk_space hV.1))
  have hV' : IsTestField (tsupport fun q : ℝ × Y => V q.1 q.2) V := ⟨hV.1, hV.2.1, Subset.rfl⟩
  have h3 : Function.support (fun q : ℝ × Y => pathHessian he u s A φ V q.1 q.2) ⊆
      tsupport fun q : ℝ × Y => V q.1 q.2 := fun q hq => by
    by_contra hq'
    refine hq ((h1 q.1 q.2).trans ?_)
    have h4 (k : Fin 4) : pathDeriv e V q.1 q.2 (unit k) = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun q : ℝ × Y => pathDeriv e V q.1 q.2 (unit k))
        fun h => hq' ((hV'.pathDeriv he (unit k)).2.2 h)
    rw [show V q.1 q.2 = 0 from
      image_eq_zero_of_notMem_tsupport (f := fun q : ℝ × Y => V q.1 q.2) hq']
    simp [h4, fieldTerm]
  refine ⟨?_, hV.2.1.mono' h3, (closure_minimal h3 (isClosed_tsupport _)).trans hV.2.2⟩
  refine ((ContMDiff.sum fun k _ => (symbolBilin s (unit k)).contMDiff.comp
    (hV.pathDeriv he (unit k)).1).add ((contDiff_fieldTerm s).comp_contMDiff h2)).congr
      fun q => h1 q.1 q.2

end SeibergWitten.ZeroLine
