/-
Forms supported in the interior with a non-zero integral `∫ β ∧ dα`.
-/
import Canon.Lemmas.FieldTheory.BVBFV.CohomologyPairing
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.CrossForm
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.SmoothPairForm
import Canon.Lemmas.Manifold.Integral.WedgeNondegenerate
import Canon.Lemmas.Manifold.LocalCohomology.BumpForm

/-!
# An exact form that pairs non-trivially

Near an interior point a form `α` with linear coefficients in a chart has a constant non-zero
derivative, and a bump form `β` of complementary degree makes `β ∧ dα` a form with non-zero
integral.

## Main results

* `QuantisationTheory.BVBFV.AcyclicPair.exists_wedgeIntegral_extDeriv_ne_zero`: in every degree
  `p ≤ n` there are forms with Dirichlet conditions and `∫ β ∧ dα ≠ 0`.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology
open Manifold Manifold.LocalCohomology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.AcyclicPair

open _root_.BVBFV

/-- In every degree up to the dimension there is a non-zero form. -/
theorem exists_form_ne_zero {d k : ℕ} (hk : k ≤ d) :
    ∃ f : EuclideanSpace ℝ (Fin d) [⋀^Fin k]→L[ℝ] ℝ, f ≠ 0 := by
  classical
  let π : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin k → ℝ) :=
    ContinuousLinearMap.pi fun i => EuclideanSpace.proj (Fin.castLE hk i)
  let e := Pi.basisFun ℝ (Fin k)
  let det : (Fin k → ℝ) [⋀^Fin k]→L[ℝ] ℝ :=
    { toMultilinearMap := e.det.toMultilinearMap
      cont := MultilinearMap.continuous_of_finiteDimensional_real e.det.toMultilinearMap
      map_eq_zero_of_eq' := e.det.map_eq_zero_of_eq }
  refine ⟨det.compContinuousLinearMap π, fun h => one_ne_zero (α := ℝ) ?_⟩
  have h' := DFunLike.congr_fun h fun i => EuclideanSpace.single (Fin.castLE hk i) (1 : ℝ)
  refine Eq.trans ?_ h'
  show 1 = e.det fun i => π (EuclideanSpace.single (Fin.castLE hk i) (1 : ℝ))
  rw [show (fun i => π (EuclideanSpace.single (Fin.castLE hk i) (1 : ℝ))) = e from
    funext fun i => funext fun j => by simp [π, e, Pi.single_apply, eq_comm], Basis.det_self]

variable {n : ℕ} (P : PolarisedManifold n)

/-- **Forms with `∫ β ∧ dα ≠ 0`** on a polarised manifold with an interior point, in every degree
`p ≤ n`. -/
theorem exists_wedgeIntegral_extDeriv_ne_zero {c : P.M}
    (hc : (𝓡∂ (n + 1)).IsInteriorPoint c) {p : ℕ} (hp : p ≤ n) :
    ∃ (α : relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart p)
      (β : relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart (n + 1 - (p + 1))),
      P.wedgeIntegral β.1 (Manifold.extDeriv (𝓡∂ (n + 1)) α.1) ≠ 0 := by
  classical
  -- constant forms with product one on a basis
  obtain ⟨f₀, hf₀⟩ := exists_form_ne_zero (show p + 1 ≤ n + 1 by omega)
  set L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin p]→L[ℝ] ℝ :=
    f₀.curryLeft
  set f := ContinuousAlternatingMap.alternatizeUncurryFin L with hf
  have hf0 : f ≠ 0 := by
    rw [hf, ContinuousAlternatingMap.alternatizeUncurryFin_curryLeft,
      ← Nat.cast_smul_eq_nsmul ℝ]
    exact smul_ne_zero (by exact_mod_cast Nat.succ_ne_zero p) hf₀
  have hk : n + 1 - (p + 1) + (p + 1) = finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [finrank_euclideanSpace_fin]; omega
  obtain ⟨a₀, ha₀⟩ := WedgeAlgebra.exists_wedgeAt_ne_zero hk hf0
  set b : Basis (Fin (n + 1 - (p + 1) + (p + 1))) ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
    (finBasis ℝ _).reindex (finCongr hk.symm)
  have hA : wedgeAt a₀ f b ≠ 0 := fun h => ha₀ (ContinuousAlternatingMap.ext fun u => by
    refine (alternatingMap_eq_det_smul b (wedgeAt a₀ f).toAlternatingMap u).trans ?_
    exact smul_eq_zero_of_right _ h)
  set a := (wedgeAt a₀ f b)⁻¹ • a₀
  have ha : wedgeAt a f b = 1 := by
    rw [WedgeAlgebra.wedgeAt_smul_left]
    exact inv_mul_cancel₀ hA
  -- the region and the bump form
  set e := extChartAt (𝓡∂ (n + 1)) c with he
  set U : Set P.M := e.source ∩ (range P.incl)ᶜ
  have hrange : IsClosed (range P.incl) := (isCompact_range P.incl_spec.1.continuous).isClosed
  have hU : IsOpen U := (isOpen_extChartAt_source c).inter hrange.isOpen_compl
  have hcU : c ∈ U := ⟨mem_extChartAt_source c, fun h => by
    rw [P.incl_spec.2.1] at h
    exact (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint c).1 h hc⟩
  have hUR : ∀ (s : Set P.N) {x}, x ∈ U → x ∉ P.incl '' s := fun s x hx h =>
    hx.2 (image_subset_range _ _ h)
  obtain ⟨R, hR, hball⟩ := exists_closedBall_subset_interior_target (P := P) hc
  obtain ⟨θ₀, K, hθ₀, hK, hKU, -, h0, hint⟩ := exists_integral_ne_zero P.orientation hk hU hcU
    (hball (Metric.mem_closedBall_self hR.le))
  -- the exact form
  have hη : chartForm (𝓡∂ (n + 1)) c (fun z => L z) ∈
      smoothFormsOn (tangentialZero (P.incl '' P.aPart)) U p := fun x hx =>
    ⟨contDiffWithinAt_chartForm hx.1 L.contDiff.contDiffWithinAt,
      fun h => absurd h (hUR _ hx)⟩
  obtain ⟨η', hη', W, hW, hKW, hWU, heq⟩ := exists_global_eqOn hU hK hKU hη
  have hdη : ∀ x ∈ K, Manifold.extDeriv (𝓡∂ (n + 1)) η' x =
      chartForm (𝓡∂ (n + 1)) c (fun _ => f) x := fun x hx => by
    rw [extDeriv_congr_of_eqOn hW heq (hKW hx),
      extDeriv_chartForm (hKU hx).1 L.contDiff.contDiffWithinAt]
    have h1 : extDerivWithin (fun z => L z) (range (𝓡∂ (n + 1))) (e x) = f := by
      rw [extDerivWithin, show fderivWithin ℝ (fun z => L z) (range (𝓡∂ (n + 1))) (e x) = L from
        L.fderivWithin ((𝓡∂ (n + 1)).uniqueDiffOn _
          (extChartAt_target_subset_range c (e.map_source (hKU hx).1)))]
    show ContinuousAlternatingMap.compContinuousLinearMap
        (extDerivWithin (fun z => L z) (range (𝓡∂ (n + 1))) (e x)) _ = _
    rw [h1]
    rfl
  -- the bump form of complementary degree
  set t : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun z => formInChartB (𝓡∂ (n + 1)) c θ₀ z b
  set β : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - (p + 1))]→L[ℝ] ℝ := fun x =>
    if x ∈ K then chartForm (𝓡∂ (n + 1)) c (fun z => t z • a) x else 0 with hβdef
  have hvanish : ∀ y ∈ U, y ∉ K → chartForm (𝓡∂ (n + 1)) c (fun z => t z • a) y = 0 :=
    fun y hy hyK => by
      have ht : t (e y) = 0 := by
        show formInChartB (𝓡∂ (n + 1)) c θ₀ (e y) b = 0
        rw [formInChart_apply, e.left_inv hy.1, h0 y hyK]
        rfl
      refine ContinuousAlternatingMap.ext fun v => ?_
      show t (e y) • a _ = 0
      rw [ht, zero_smul]
  have hβ : β ∈ smoothFormsOn (tangentialZero (P.incl '' P.bPart)) univ (n + 1 - (p + 1)) := by
    refine mem_smoothFormsOn_of_eventuallyEq fun x _ => ?_
    by_cases hx : x ∈ K
    · refine ⟨chartForm (𝓡∂ (n + 1)) c (fun z => t z • a),
        contDiffWithinAt_chartForm (hKU hx).1 ?_, fun h => absurd h (hUR _ (hKU hx)), ?_⟩
      · have h : ContDiffWithinAt ℝ ∞ (formInChartB (𝓡∂ (n + 1)) c θ₀) (range (𝓡∂ (n + 1)))
            (e x) :=
          ((hθ₀ c) (e x) (e.map_source (hKU hx).1)).mono_of_mem_nhdsWithin
            (extChartAt_target_mem_nhdsWithin' (hKU hx).1)
        exact (((ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin (n + 1))) ℝ
          ⇑b).contDiff.comp_contDiffWithinAt h)).smul_const a
      · filter_upwards [hU.mem_nhds (hKU hx)] with y hy
        by_cases hyK : y ∈ K
        · exact if_pos hyK
        · exact (if_neg hyK).trans (hvanish y hy hyK).symm
    · refine ⟨0, ?_, Submodule.zero_mem _, ?_⟩
      · rw [formInChart_zero]
        exact contDiffWithinAt_const
      · filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
        exact if_neg hy
  have hwedge : wedgeForms β (Manifold.extDeriv (𝓡∂ (n + 1)) η') = θ₀ := funext fun y => by
    by_cases hy : y ∈ K
    · have hL : wedgeForms β (Manifold.extDeriv (𝓡∂ (n + 1)) η') y =
          chartForm (𝓡∂ (n + 1)) c (fun z => wedgeAt (t z • a) f) y := by
        show wedgeAt (E := EuclideanSpace ℝ (Fin (n + 1))) (β y) _ = _
        rw [hβdef, hdη y hy]
        simp only [if_pos hy]
        exact (WedgeAlgebra.wedgeAt_compContinuousLinearMap (E := EuclideanSpace ℝ (Fin (n + 1)))
          (t (e y) • a) f (tangentCoordChange (𝓡∂ (n + 1)) y c y))
      have hz : ∀ z, wedgeAt (t z • a) f = formInChartB (𝓡∂ (n + 1)) c θ₀ z := fun z =>
        ContinuousAlternatingMap.ext fun u => by
          refine (alternatingMap_eq_det_smul b (wedgeAt (t z • a) f).toAlternatingMap u).trans ?_
          refine Eq.trans ?_ (alternatingMap_eq_det_smul b
            (formInChartB (𝓡∂ (n + 1)) c θ₀ z).toAlternatingMap u).symm
          refine congrArg (b.det u • ·) ?_
          show wedgeAt (t z • a) f b = t z
          rw [WedgeAlgebra.wedgeAt_smul_left]
          exact (congrArg (t z * ·) ha).trans (mul_one _)
      rw [hL, funext hz]
      exact chartForm_formInChartB c θ₀ (hKU hy).1
    · show wedgeAt (E := EuclideanSpace ℝ (Fin (n + 1))) (β y) _ = _
      rw [hβdef, h0 y hy]
      simp only [if_neg hy]
      exact wedgeAt_zero_fst _
  refine ⟨⟨η', (mem_relativeForms_iff P.smooth_incl P.incl_spec.2.1.subset P.incl_spec.2.2 _).2
      hη'⟩,
    ⟨β, (mem_relativeForms_iff P.smooth_incl P.incl_spec.2.1.subset P.incl_spec.2.2 _).2 hβ⟩, ?_⟩
  show integral (𝓡∂ (n + 1)) P.orientation (wedgeForms β _) ≠ 0
  rw [hwedge]
  exact hint

end QuantisationTheory.BVBFV.AcyclicPair

end
