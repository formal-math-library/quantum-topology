/-
Uniform convergence of nearly symmetric paths is weaker than convergence of all derivatives.
-/
import Canon.HeegaardFloer.Holomorphic.GenericPath
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Complete
import Canon.Lemmas.HeegaardFloer.TorusShearFamily
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The smooth topology on the nearly symmetric paths

On the torus with its meridian and longitude every nearly symmetric path is a uniform limit of
nearly symmetric paths whose velocity at the crossing of the two curves, at the time `1/2`, has a
given horizontal part. The velocity depends continuously on the path for the `C^∞` topology, so
these paths are not dense.

## Main results

* `Supplements.NearlySymmetricPaths.tendstoUniformlyOn_shearedPath`: the uniform limits.
* `Supplements.NearlySymmetricPaths.exists_uniformly_dense_not_dense`: the set of paths.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer HeegaardFloer.PathCoefficients HeegaardFloer.TorusShear
  FloerAnalysis.PathSpace

noncomputable section

namespace Supplements.NearlySymmetricPaths

/-- The nearly symmetric paths on the torus with the meridian, the longitude and one marked
point. -/
abbrev torusPaths : Set (EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1)) :=
  nearlySymmetricPaths SymmetricProductSpace.mk cornerSet AngleTorus.flatMetric
    {F | IsNearlySymmetric alphaCurve betaCurve markedPoint cornerSet AngleTorus.flatMetric F}

/-- The velocity of a path at the crossing, at the time `1/2`. -/
def velocityAt (J : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1)) :
    (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) :=
  coeffDeriv J crossing 1 (1 / 2, extChartAt 𝓘(ℝ, Fin 1 → ℂ) crossing crossing) fun _ => (1, 0)

/-- The velocity depends continuously on the path. -/
theorem continuous_velocityAt : Continuous velocityAt := by
  refine continuous_iff_continuousAt.2 fun J => ?_
  have h := (tendsto_nhds_iff.1 (tendsto_id (x := 𝓝 J)) crossing 1
    {(1 / 2, extChartAt 𝓘(ℝ, Fin 1 → ℂ) crossing crossing)} isCompact_singleton
    (singleton_subset_iff.2 ⟨by norm_num, mem_extChartAt_target crossing⟩)).tendsto_at
      (mem_singleton _)
  exact ((continuous_eval_const _).tendsto _).comp h

/-- The velocity of a smooth path is its derivative. -/
theorem hasDerivAt_of_mem
    {J : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1)}
    (hJ : J ∈ torusPaths) : HasDerivAt
      (fun s => (J s crossing : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ))) (velocityAt J) (1 / 2) := by
  set p : ℝ × (Fin 1 → ℂ) := (1 / 2, extChartAt 𝓘(ℝ, Fin 1 → ℂ) crossing crossing) with hp
  have hpd : chartDomain (Fin 1 → ℂ) crossing ∈ 𝓝 p :=
    prod_mem_nhds (Icc_mem_nhds (by norm_num) (by norm_num)) (extChartAt_target_mem_nhds crossing)
  have hd : HasFDerivAt (coefficients J crossing)
      (fderivWithin ℝ (coefficients J crossing) (chartDomain (Fin 1 → ℂ) crossing) p) p :=
    (((contDiffOn_coefficients hJ.1.1.2 crossing).differentiableOn (by simp) p
      (mem_of_mem_nhds hpd)).hasFDerivWithinAt).hasFDerivAt hpd
  have hl : HasDerivAt (fun s : ℝ => (s, p.2)) ((1 : ℝ), (0 : Fin 1 → ℂ)) (1 / 2) :=
    HasDerivAt.prodMk (hasDerivAt_id _) (hasDerivAt_const _ _)
  have h1 := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, p.2)) (1 / 2 : ℝ) hd hl
  refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
  · exact (coefficients_self J s crossing).symm
  · exact (iteratedFDerivWithin_one_apply (((uniqueDiffOn_Icc zero_lt_one).prod
      (isOpen_extChartAt_target crossing).uniqueDiffOn) p (mem_of_mem_nhds hpd))
        fun _ => (1, 0)).symm

/-- The conjugates of a nearly symmetric path by shears are nearly symmetric. -/
theorem shearedPath_mem {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ)
    {J : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1)}
    (hJ : J ∈ torusPaths) : shearedPath τ J ∈ torusPaths :=
  ⟨isNearlySymmetricPathFor_shearedPath hτ (fun _ hx v => shearGenerator_eq_zero hx v)
    AngleTorus.flatMetric_mul_I hJ.1, fun s hs => isNearlySymmetric_shearedFamily (hJ.2 s hs)⟩

/-- When the parameters of the shears tend to zero uniformly, the conjugates of a path tend to it
uniformly on compact sets, however fast the parameters oscillate. -/
theorem tendstoUniformlyOn_shearedPath
    {J : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1)}
    (hJ : J ∈ torusPaths) {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) {u : ℕ → ℝ → ℝ}
    (hu : ∀ n s, |u n s| ≤ 1) (x₀ : SymmetricProductSpace AngleTorus 1) {K : Set (ℝ × (Fin 1 → ℂ))}
    (hK : IsCompact K) (hKs : K ⊆ chartDomain (Fin 1 → ℂ) x₀) :
    TendstoUniformlyOn (fun n => coefficients (shearedPath (fun s => t n * u n s) J) x₀)
      (coefficients J x₀) atTop K := by
  set D : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ
  have hJ' : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin 1 → ℂ).tangent) 𝓘(ℝ, Fin 1 → ℂ).tangent ∞
      (fun p : (ℝ × ℝ) × TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1) =>
        (⟨p.2.1, J p.1.1 p.2.1 p.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1))) (D ×ˢ univ) :=
    hJ.1.1.2.comp ((contDiff_fst.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
      fun p hp => ⟨hp.1.1, mem_univ _⟩
  have h := tendstoUniformlyOn_shearedFamily (J := fun z : ℝ × ℝ => J z.1) (b := Prod.snd)
    contDiff_snd
    ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ) hJ' ht x₀ 0
    (K := (fun q : (ℝ × (Fin 1 → ℂ)) × ℝ => ((q.1.1, q.2), q.1.2)) '' (K ×ˢ Icc (-1) 1))
    ((hK.prod isCompact_Icc).image (by fun_prop)) ?_
  · refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 h ε hε] with n hn q hq
    have h1 := hn _ ⟨(q, u n q.1), ⟨hq, abs_le.1 (hu n q.1)⟩, rfl⟩
    rw [iteratedFDerivWithin_zero_eq_comp, iteratedFDerivWithin_zero_eq_comp, Function.comp_apply,
      Function.comp_apply, LinearIsometryEquiv.dist_map] at h1
    exact h1
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨⟨(hKs hq.1).1, mem_univ _⟩, (hKs hq.1).2⟩

/-- The image of the horizontal vector, as a linear map. -/
def horizontalMap : ((Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) 0).comp
    ((dMkInv crossing).comp (ContinuousLinearMap.apply ℝ (Fin 1 → ℂ)
      (dMk (fun _ => AngleTorus.mk 1 1) fun _ => 1)))

/-- Its value. -/
theorem horizontalMap_apply (L : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) :
    horizontalMap L = horizontalImage L :=
  rfl

/-- The velocity of a conjugate by shears whose parameter is zero at the time `1/2`. -/
theorem velocityAt_shearedPath {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (h0 : τ (1 / 2) = 0) {c : ℝ}
    (hc : HasDerivAt τ c (1 / 2))
    {J : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1)}
    (hJ : J ∈ torusPaths) :
    horizontalImage (velocityAt (shearedPath τ J)) =
      horizontalImage (velocityAt J) + c * (horizontalImage (J (1 / 2) crossing)).im := by
  have h1 := horizontalMap.hasFDerivAt.comp_hasDerivAt (1 / 2) (hasDerivAt_of_mem hJ)
  have h2 := horizontalMap.hasFDerivAt.comp_hasDerivAt (1 / 2)
    (hasDerivAt_of_mem (shearedPath_mem hτ hJ))
  have h3 := h1.add (hc.ofReal_comp.mul
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (1 / 2 : ℝ) h1).ofReal_comp)
  refine ((h2.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).unique h3).trans ?_
  · exact (horizontalImage_shearedFamily (J := J) s).symm
  · rw [h0, Complex.ofReal_zero, zero_mul, add_zero]
    rfl

/-- **Dense for the smooth topology is more than dense for uniform convergence.** On the torus with
its meridian and longitude there is a set of nearly symmetric paths whose uniform limits are all the
nearly symmetric paths and which is not dense. -/
theorem exists_uniformly_dense_not_dense :
    ∃ P : Set torusPaths, ¬ Dense P ∧ ∀ J : torusPaths, ∃ F : ℕ → torusPaths, (∀ n, F n ∈ P) ∧
      (∀ s x, Tendsto (fun n => ((F n).1 s x : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ))) atTop
        (𝓝 (J.1 s x))) ∧
      ∀ (x₀ : SymmetricProductSpace AngleTorus 1) (K : Set (ℝ × (Fin 1 → ℂ))), IsCompact K →
        K ⊆ Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin 1 → ℂ) x₀).target →
        TendstoUniformlyOn (fun n => pathInChart 𝓘(ℝ, Fin 1 → ℂ) (F n).1 x₀)
          (pathInChart 𝓘(ℝ, Fin 1 → ℂ) J.1 x₀) atTop K := by
  set P : Set torusPaths := {J | (horizontalImage (velocityAt J.1)).re = 1} with hP
  refine ⟨P, fun h => ?_, fun J => ?_⟩
  · have hi : complexStructurePath (SymmetricProductSpace AngleTorus 1) ∈ torusPaths :=
      have hp := ComplexStructurePath.isNearlySymmetricPathFor_smul_I
        isNearlySymmetricData_cornerSet.2.1 AngleTorus.flatMetric
      ⟨hp, fun _ _ => ⟨⟨finite_singleton _, disjoint_markedPoint, isNearlySymmetricData_cornerSet⟩,
        hp⟩⟩
    have hc : IsClosed P :=
      isClosed_eq (Complex.continuous_re.comp (continuous_horizontalImage.comp
        (continuous_velocityAt.comp continuous_subtype_val))) continuous_const
    have h0 : velocityAt (complexStructurePath _) = 0 :=
      (hasDerivAt_of_mem hi).unique (hasDerivAt_const _ _)
    have h1 : (⟨_, hi⟩ : torusPaths) ∈ P := by
      rw [← hc.closure_eq]
      exact h _
    have h2 : (horizontalImage (velocityAt (complexStructurePath _))).re = 1 := h1
    rw [h0, ← horizontalMap_apply, map_zero] at h2
    exact zero_ne_one h2
  · have hy : (horizontalImage (J.1 (1 / 2) crossing)).im ≠ 0 :=
      im_horizontalImage_ne_zero fun v => J.2.1.1.1 (1 / 2) ⟨by norm_num, by norm_num⟩ crossing v
    set c : ℝ := (1 - (horizontalImage (velocityAt J.1)).re) /
      (horizontalImage (J.1 (1 / 2) crossing)).im with hc
    set t : ℕ → ℝ := fun n => c / (n + 1) with ht
    set u : ℕ → ℝ → ℝ := fun n s => Real.sin ((n + 1) * (s - 1 / 2)) with hu
    have ht0 : Tendsto t atTop (𝓝 0) := by
      simpa [ht, div_eq_mul_one_div c] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul c
    have hτ : ∀ n, ContDiff ℝ ∞ fun s => t n * u n s := fun n => by
      simp only [hu]
      fun_prop
    have hd : ∀ n, HasDerivAt (fun s => t n * u n s) c (1 / 2) := fun n => by
      have h := ((((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2)).const_mul
        ((n : ℝ) + 1)).sin).const_mul (t n)
      refine h.congr_deriv ?_
      have : (n : ℝ) + 1 ≠ 0 := by positivity
      simp [ht]
      field_simp
    refine ⟨fun n => ⟨shearedPath (fun s => t n * u n s) J.1, shearedPath_mem (hτ n) J.2⟩,
      fun n => ?_, fun s x => ?_, fun x₀ K hK hKs => ?_⟩
    · show (horizontalImage (velocityAt (shearedPath _ J.1))).re = 1
      rw [velocityAt_shearedPath (hτ n) (by simp [hu]) (hd n) J.2, ← Complex.ofReal_mul, hc,
        div_mul_cancel₀ _ hy]
      simp
    · have hr : Tendsto (fun n => t n * u n s) atTop (𝓝 0) :=
        ht0.zero_mul_isBoundedUnder_le (isBoundedUnder_of ⟨1, fun n => Real.abs_sin_le_one _⟩)
      have hlim : ∀ L : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ), Tendsto (fun r : ℝ =>
          (shearAt r x).comp (L.comp (shearAt (-r) x))) (𝓝 0) (𝓝 L) := fun L => by
        have hs : Continuous fun r : ℝ => shearAt r x :=
          continuous_const.add (continuous_id.smul continuous_const)
        have h := (hs.clm_comp
          (continuous_const (y := L).clm_comp (hs.comp continuous_neg))).tendsto 0
        have h0 : shearAt 0 x = ContinuousLinearMap.id ℝ (Fin 1 → ℂ) := by
          ext v
          simp [shearAt]
        simpa [h0] using h
      exact (hlim (J.1 s x)).comp hr
    · have h := tendstoUniformlyOn_shearedPath J.2 ht0 (u := u)
        (fun n s => Real.abs_sin_le_one _) x₀ hK hKs
      rw [FloerAnalysis.pathInChart_eq_coefficients]
      exact h.congr (Eventually.of_forall fun n q _ =>
        (congrFun (FloerAnalysis.pathInChart_eq_coefficients _ x₀) q).symm)

end Supplements.NearlySymmetricPaths

end
