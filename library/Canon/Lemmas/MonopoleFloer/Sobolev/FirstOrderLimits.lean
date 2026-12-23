/-
Limits of smooth functions on framed manifolds with their first derivatives.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.Limit

/-!
# Limits with first derivatives

If the derivatives of a sequence of smooth functions along a frame converge locally uniformly, the
limit of the functions is continuously differentiable and has the limits as derivatives.

## Main result

* `MonopoleFloer.contMDiff_one_of_tendsto`: the limit.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter
open FurtherProofs.MonopoleKnot (exists_ofFrameValues)

noncomputable section

set_option maxSynthPendingDepth 3

namespace MonopoleFloer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Limits of smooth functions** whose first derivatives converge locally uniformly. -/
theorem contMDiff_one_of_tendsto (he : IsLocalFrameOn I E ∞ e univ) {f : ℕ → M → V}
    (hf : ∀ n, ContMDiff I 𝓘(ℝ, V) ∞ (f n)) {g : M → V} {g' : ι → M → V}
    (h0 : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (h1 : ∀ i, TendstoLocallyUniformly (fun n => frameDeriv e i (f n)) (g' i) atTop) :
    ContMDiff I 𝓘(ℝ, V) 1 g ∧ ∀ i x, frameDeriv e i g x = g' i x := by
  have hF (n : ℕ) (i : ι) : ContMDiff I 𝓘(ℝ, V) ∞ (frameDeriv e i (f n)) :=
    contMDiff_foldr_frameDeriv he (hf n) [i]
  have hg (i : ι) : Continuous (g' i) := (h1 i).continuous
    (.of_forall fun n => (hF n i).continuous)
  -- the derivative in a chart
  have hd (x₀ : M) : ContDiffOn ℝ 1 (g ∘ (extChartAt I x₀).symm) (extChartAt I x₀).target ∧
      ∀ i, ∀ y ∈ (extChartAt I x₀).target, fderiv ℝ (g ∘ (extChartAt I x₀).symm) y
        (chartVectorField (e i) x₀ y) = g' i ((extChartAt I x₀).symm y) := by
    set φ := extChartAt I x₀
    have hT : IsOpen φ.target := isOpen_extChartAt_target_of_boundaryless x₀
    obtain ⟨A, hA, hAL⟩ := exists_ofFrameValues (V := V) he x₀
    have h2 (n : ℕ) (y : E) (hy : y ∈ φ.target) (i : ι) :
        fderiv ℝ (f n ∘ φ.symm) y (chartVectorField (e i) x₀ y) = frameDeriv e i (f n) (φ.symm y) :=
      fderiv_comp_extChartAt_symm_chartVectorField (e i) x₀ hy
        ((hf n).mdifferentiableAt (by simp))
    have h3 (n : ℕ) (y : E) (hy : y ∈ φ.target) : HasFDerivAt (f n ∘ φ.symm)
        (A y fun i => frameDeriv e i (f n) (φ.symm y)) y := by
      have hsm : ContDiffOn ℝ ∞ (f n ∘ φ.symm) φ.target :=
        contMDiffOn_iff_contDiffOn.1 ((hf n).comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))
      have h := ((hsm.contDiffAt (hT.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
      rwa [← hAL y hy (fderiv ℝ _ y), funext (h2 n y hy)] at h
    have h4 : TendstoLocallyUniformlyOn (fun n y => A y fun i => frameDeriv e i (f n) (φ.symm y))
        (fun y => A y fun i => g' i (φ.symm y)) atTop φ.target := by
      refine (tendstoLocallyUniformlyOn_iff_forall_isCompact hT).2 fun K hKT hK => ?_
      obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn (hA.continuousOn.mono hKT)
      have hK' : IsCompact (φ.symm '' K) :=
        hK.image_of_continuousOn ((continuousOn_extChartAt_symm x₀).mono hKT)
      refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
      filter_upwards [eventually_all.2 fun i => Metric.tendstoUniformlyOn_iff.1
        ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK').1
          (h1 i).tendstoLocallyUniformlyOn) (ε / (|R| + 1)) (by positivity)] with n hn y hy
      rw [dist_eq_norm, ← map_sub]
      have hR' : ‖A y‖ ≤ |R| := (hR y hy).trans (le_abs_self R)
      calc _ ≤ |R| * (ε / (|R| + 1)) := (A y).le_of_opNorm_le_of_le hR'
            ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
              simpa [dist_eq_norm] using (hn i (φ.symm y) (mem_image_of_mem _ hy)).le)
        _ < ε := by
            rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
            nlinarith [abs_nonneg R]
    have h5 (y : E) (hy : y ∈ φ.target) : HasFDerivAt (g ∘ φ.symm)
        (A y fun i => g' i (φ.symm y)) y :=
      hasFDerivAt_of_tendstoLocallyUniformlyOn hT h4 h3 (fun z _ => h0 _) hy
    refine ⟨?_, fun i y hy => ?_⟩
    · rw [← zero_add (1 : WithTop ℕ∞), contDiffOn_succ_iff_fderiv_of_isOpen hT]
      refine ⟨fun y hy => (h5 y hy).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      refine (contDiffOn_zero.2 (hA.continuousOn.clm_apply (continuousOn_pi.2 fun i =>
        (hg i).comp_continuousOn (continuousOn_extChartAt_symm x₀)))).congr fun y hy =>
          (h5 y hy).fderiv
    · rw [(h5 y hy).fderiv]
      refine tendsto_nhds_unique ((((ContinuousLinearMap.apply ℝ V
        (chartVectorField (e i) x₀ y)).continuous.tendsto _).comp (h4.tendsto_at hy)).congr
          fun n => ?_) ((h1 i).tendstoLocallyUniformlyOn.tendsto_at (mem_univ (φ.symm y)))
      rw [← h2 n y hy i, (h3 n y hy).fderiv]
      rfl
  have hs : ContMDiff I 𝓘(ℝ, V) 1 g := fun x => by
    have h1 := (contMDiffAt_iff_contDiffAt.2 ((hd x).1.contDiffAt
      ((isOpen_extChartAt_target_of_boundaryless x).mem_nhds (mem_extChartAt_target x)))).comp x
        (contMDiffAt_extChartAt (I := I) (x := x) (n := 1))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [extChartAt_source_mem_nhds (I := I) x] with z hz
    rw [Function.comp_apply, Function.comp_apply, (extChartAt I x).left_inv hz]
  refine ⟨hs, fun i x => ?_⟩
  have h2 := fderiv_comp_extChartAt_symm_chartVectorField (e i) x (mem_extChartAt_target x)
    (hs.mdifferentiableAt (by simp))
  rw [(hd x).2 i _ (mem_extChartAt_target x), extChartAt_to_inv] at h2
  exact h2.symm

end MonopoleFloer
