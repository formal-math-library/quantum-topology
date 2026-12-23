import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.ExteriorChart
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Frame
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Orientation
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The chart of the exterior of the circle preserves orientations

In the coordinates `(θ, u, v) ↦ (exp (iθ), u + iv)` of the product, the circle first, the chart
of the exterior of the unit circle is a positive local diffeomorphism.

## Main results

* `Canon.isLocalDiffeomorphAt_exteriorChart_coord`;
* `Canon.preservesOrientationAt_exteriorChart_coord`.
-/

noncomputable section

open Set Complex Module
open scoped ContDiff Manifold Topology Real

namespace Canon

/-- The coordinates of the domain of the chart. -/
def chartCoordDomain : Set (EuclideanSpace ℝ (Fin 3)) := solidTorusCoord ⁻¹' chartDomain

theorem isOpen_chartCoordDomain : IsOpen chartCoordDomain := by
  refine isOpen_chartDomain.preimage ?_
  exact (Circle.exp.continuous.comp (by fun_prop)).prodMk
    (continuous_fst.comp (f := fun v : EuclideanSpace ℝ (Fin 3) =>
      ((equivRealProdCLM.symm (v 1, v 2) : ℂ), ())) (by fun_prop))

private theorem contDiffOn_coord :
    ContDiffOn ℝ ∞ (exteriorChart ∘ solidTorusCoord) chartCoordDomain := by
  rw [← contMDiffOn_iff_contDiffOn]
  refine contMDiffOn_exteriorChart.comp ?_ Subset.rfl
  exact ((contMDiff_circleExp.comp
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contMDiff).prodMk
      (show ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) =>
        (equivRealProdCLM.symm (v 1, v 2) : ℂ) by fun_prop).contMDiff).contMDiffOn

private theorem bijective_fderiv_coord {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ chartCoordDomain) :
    Function.Bijective (fderiv ℝ (exteriorChart ∘ solidTorusCoord) v) := by
  obtain ⟨g, hg⟩ := exists_inverse_exteriorChart
  set f := exteriorChart ∘ solidTorusCoord
  have hd : DifferentiableAt ℝ f v :=
    ((contDiffOn_coord v hv).contDiffAt (isOpen_chartCoordDomain.mem_nhds hv)).differentiableAt
      (by simp)
  let C : EuclideanSpace ℝ (Fin 3) → ℂ × ℂ := fun w => (cexp (w 0 * I), ⟨w 1, w 2⟩)
  have he : g ∘ f =ᶠ[𝓝 v] C := by
    filter_upwards [isOpen_chartCoordDomain.mem_nhds hv] with w hw
    show g (exteriorChart (solidTorusCoord w)) = C w
    rw [(hg _ hw).2]
    simp [C, solidTorusCoord, Circle.coe_exp]
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℂ :=
    ((cexp (v 0 * I) * I) • ofRealCLM.comp (EuclideanSpace.proj (0 : Fin 3))).prod
      ((equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
        ((EuclideanSpace.proj (1 : Fin 3)).prod (EuclideanSpace.proj (2 : Fin 3))))
  have hC : HasFDerivAt C L v := by
    refine HasFDerivAt.prodMk ?_ ?_
    · have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) => ((w 0 : ℝ) : ℂ) * I)
          ((ofRealCLM.comp (EuclideanSpace.proj (0 : Fin 3))).smulRight I) v :=
        ((ofRealCLM.comp (EuclideanSpace.proj (0 : Fin 3))).hasFDerivAt).mul_const I
          |>.congr_fderiv (by ext w; simp [mul_comm])
      exact h1.cexp.congr_fderiv (by ext w; simp; ring)
    · exact ((equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
        ((EuclideanSpace.proj (1 : Fin 3)).prod (EuclideanSpace.proj (2 : Fin 3)))).hasFDerivAt
  have hi : Function.Injective (fderiv ℝ f v) := fun a b hab => by
    have h := ((hg _ hv).1.differentiableAt (by simp)).hasFDerivAt.comp v hd.hasFDerivAt
    have hL := (hC.congr_of_eventuallyEq he).unique h
    have e : L a = L b := by simp [hL, hab]
    simp only [L, ContinuousLinearMap.prod_apply, Prod.mk.injEq] at e
    obtain ⟨e0, e12⟩ := e
    simp [Complex.ext_iff] at e0 e12
    replace e0 := e0.resolve_right fun h => by
      simpa [h.1, h.2] using Real.sin_sq_add_cos_sq (v 0)
    ext i
    fin_cases i
    exacts [e0, e12.1, e12.2]
  exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩

/-- The chart in coordinates is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_exteriorChart_coord {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v ∈ chartCoordDomain) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (exteriorChart ∘ solidTorusCoord) v :=
  isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_chartCoordDomain
    contDiffOn_coord.contMDiffOn hv (by rw [mfderiv_eq_fderiv]; exact bijective_fderiv_coord hv)

private theorem isPreconnected_chartCoordDomain : IsPreconnected chartCoordDomain := by
  have hR : IsPreconnected {w : ℂ | w ≠ 0 ∧ ‖w‖ < 1} := by
    have : {w : ℂ | w ≠ 0 ∧ ‖w‖ < 1} =
        (fun p : ℝ × ℝ => (p.1 : ℂ) * cexp (p.2 * I)) '' (Ioo 0 1 ×ˢ univ) := by
      ext w
      constructor
      · rintro ⟨h0, h1⟩
        exact ⟨(‖w‖, w.arg), ⟨⟨norm_pos_iff.2 h0, h1⟩, mem_univ _⟩, norm_mul_exp_arg_mul_I w⟩
      · rintro ⟨p, ⟨⟨h0, h1⟩, -⟩, rfl⟩
        exact ⟨mul_ne_zero (ofReal_ne_zero.2 h0.ne') (exp_ne_zero _),
          by simp [norm_exp_ofReal_mul_I, abs_of_pos h0, h1]⟩
    rw [this]
    exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)
  have : chartCoordDomain = (fun p : ℝ × ℂ => (!₂[p.1, p.2.re, p.2.im] : EuclideanSpace ℝ (Fin 3))) ''
      (univ ×ˢ {w : ℂ | w ≠ 0 ∧ ‖w‖ < 1}) := by
    ext v
    constructor
    · intro hv
      exact ⟨(v 0, ⟨v 1, v 2⟩), ⟨mem_univ _, hv⟩, by ext i; fin_cases i <;> simp⟩
    · rintro ⟨p, ⟨-, hp⟩, rfl⟩
      simpa [chartCoordDomain, solidTorusCoord, chartDomain] using hp
  rw [this]
  exact (isPreconnected_univ.prod hR).image _ (by fun_prop)

/-- The chart in coordinates preserves orientations. -/
theorem preservesOrientationAt_exteriorChart_coord {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v ∈ chartCoordDomain) :
    PreservesOrientationAt (standardOrientation 3) (standardOrientation 3)
      (exteriorChart ∘ solidTorusCoord) v := by
  set f := exteriorChart ∘ solidTorusCoord with hfdef
  set v₀ : EuclideanSpace ℝ (Fin 3) := !₂[π, 3 / 5, 0] with hv₀
  have hmem : v₀ ∈ chartCoordDomain := by
    refine ⟨fun e => ?_, ?_⟩
    · have := congrArg Complex.re e; simp [solidTorusCoord, hv₀] at this
    · simp [solidTorusCoord, hv₀, norm_def, normSq_mk]
      rw [Real.sqrt_mul_self (by norm_num)]; norm_num
  refine PreservesOrientationAt.of_isPreconnected (x := v₀) isPreconnected_chartCoordDomain
    (fun w hw => ((contDiffOn_coord w hw).contDiffAt
      (isOpen_chartCoordDomain.mem_nhds hw)).contMDiffAt.of_le (by simp))
    (fun w hw => by rw [differential, mfderiv_eq_fderiv]; exact bijective_fderiv_coord hw) hmem ?_ hv
  have hd : HasFDerivAt f (fderiv ℝ f v₀) v₀ :=
    (((contDiffOn_coord v₀ hmem).contDiffAt (isOpen_chartCoordDomain.mem_nhds hmem)).differentiableAt
      (by simp)).hasFDerivAt
  have hval : ∀ w, f w = (1 - √(1 - (w 1 ^ 2 + w 2 ^ 2)) * Real.cos (w 0))⁻¹ •
      !₂[w 1, w 2, -(√(1 - (w 1 ^ 2 + w 2 ^ 2)) * Real.sin (w 0))] := fun w => by
    have hn : ‖(⟨w 1, w 2⟩ : ℂ)‖ ^ 2 = w 1 ^ 2 + w 2 ^ 2 := by
      rw [Complex.sq_norm, normSq_mk]; ring
    simp [hfdef, exteriorChart, fibreHeight, solidTorusCoord, hn, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
  -- the velocities of the three coordinate lines at `v₀`
  have hline : ∀ (i : Fin 3), HasDerivAt (fun t : ℝ => f (v₀ + t • EuclideanSpace.single i 1))
      (fderiv ℝ f v₀ (EuclideanSpace.single i 1)) 0 := fun i => by
    refine hd.comp_hasDerivAt_of_eq 0 ?_ (by simp)
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single i (1 : ℝ))).const_add v₀
  have hs : √(1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
    rw [show (1 - (3 / 5 : ℝ) ^ 2) = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h0 : fderiv ℝ f v₀ (EuclideanSpace.single 0 1) = !₂[0, 0, 4 / 9] := by
    have hF : HasDerivAt (fun t : ℝ => (1 - 4 / 5 * Real.cos (π + t))⁻¹ •
        (!₂[(3 / 5 : ℝ), 0, 0] + (-(4 / 5 * Real.sin (π + t))) • !₂[(0 : ℝ), 0, 1] :
          EuclideanSpace ℝ (Fin 3))) _ 0 :=
      ((((Real.hasDerivAt_cos _).comp 0 ((hasDerivAt_id 0).const_add π)).const_mul
        (4 / 5 : ℝ)).const_sub 1 |>.inv (by norm_num)).smul
        (((((Real.hasDerivAt_sin _).comp 0 ((hasDerivAt_id 0).const_add π)).const_mul
          (4 / 5 : ℝ)).neg.smul_const _).const_add _)
    have e : (fun t : ℝ => f (v₀ + t • EuclideanSpace.single 0 1)) = fun t =>
        (1 - 4 / 5 * Real.cos (π + t))⁻¹ • (!₂[(3 / 5 : ℝ), 0, 0] +
          (-(4 / 5 * Real.sin (π + t))) • !₂[(0 : ℝ), 0, 1] : EuclideanSpace ℝ (Fin 3)) := by
      funext t; rw [hval]; ext i
      fin_cases i <;> simp [hv₀, hs] <;> ring
    rw [← e] at hF
    rw [(hline 0).unique hF]
    ext i; fin_cases i <;> simp <;> norm_num
  have hsq : ∀ a : ℝ → ℝ, a 0 = 3 / 5 → ∀ a', HasDerivAt a a' 0 →
      HasDerivAt (fun t => √(1 - a t ^ 2)) (-(3 / 4) * a') 0 := fun a ha a' h => by
    refine ((h.pow 2).const_sub 1 |>.sqrt (by simp [ha]; norm_num)).congr_deriv ?_
    simp [ha, hs]; ring
  have h1 : fderiv ℝ f v₀ (EuclideanSpace.single 1 1) = !₂[25 / 36, 0, 0] := by
    have hF : HasDerivAt (fun t : ℝ => ((3 / 5 + t) * (1 + √(1 - (3 / 5 + t) ^ 2))⁻¹) •
        (!₂[(1 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3))) _ 0 :=
      (((hasDerivAt_id 0).const_add (3 / 5)).mul
        ((hsq _ (by norm_num) _ ((hasDerivAt_id 0).const_add (3 / 5))).const_add 1 |>.inv
          (by simp [hs]; norm_num))).smul_const _
    have e : (fun t : ℝ => f (v₀ + t • EuclideanSpace.single 1 1)) = fun t =>
        ((3 / 5 + t) * (1 + √(1 - (3 / 5 + t) ^ 2))⁻¹) •
          (!₂[(1 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3)) := by
      funext t; rw [hval]; ext i
      fin_cases i <;> simp [hv₀] <;> ring
    rw [← e] at hF
    rw [(hline 1).unique hF]
    ext i; fin_cases i <;> simp [hs] <;> norm_num
  have h2 : fderiv ℝ f v₀ (EuclideanSpace.single 2 1) = !₂[0, 5 / 9, 0] := by
    have hsq2 : HasDerivAt (fun t : ℝ => √(1 - ((3 / 5) ^ 2 + t ^ 2))) 0 0 := by
      refine ((((hasDerivAt_id (0 : ℝ)).pow 2).const_add ((3 / 5 : ℝ) ^ 2)).const_sub 1 |>.sqrt
        (by norm_num)).congr_deriv (by simp)
    have hinv := (hsq2.const_add 1).inv (by simp [hs]; norm_num)
    have hF : HasDerivAt (fun t : ℝ => (1 + √(1 - ((3 / 5) ^ 2 + t ^ 2)))⁻¹ •
        (!₂[(3 / 5 : ℝ), 0, 0] + t • !₂[(0 : ℝ), 1, 0] : EuclideanSpace ℝ (Fin 3))) _ 0 :=
      hinv.smul (((hasDerivAt_id (0 : ℝ)).smul_const _).const_add _)
    have e : (fun t : ℝ => f (v₀ + t • EuclideanSpace.single 2 1)) = fun t =>
        (1 + √(1 - ((3 / 5) ^ 2 + t ^ 2)))⁻¹ •
          (!₂[(3 / 5 : ℝ), 0, 0] + t • !₂[(0 : ℝ), 1, 0] : EuclideanSpace ℝ (Fin 3)) := by
      funext t; rw [hval]; ext i
      fin_cases i <;> simp [hv₀]
    rw [← e] at hF
    rw [(hline 2).unique hF]
    ext i; fin_cases i <;> simp [hs] <;> norm_num
  refine preservesOrientationAt_of_isPositiveFrame_single (h := finrank_euclideanSpace_fin) ?_
  show IsPositiveFrame (euclideanOrientation 3) _
  rw [isPositiveFrame_euclidean_det]
  simp only [mfderiv_eq_fderiv, differential, Matrix.det_fin_three, Matrix.of_apply, Fin.cast_cast,
    Fin.cast_eq_self, ← hfdef, h0, h1, h2]
  simp

end Canon

end
