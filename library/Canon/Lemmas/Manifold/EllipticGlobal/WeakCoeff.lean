/-
Coefficients in a patch as `L²` products with smooth sections.
-/
import Canon.Lemmas.Analysis.DifferentialOperator.Adjoint
import Canon.Lemmas.Manifold.EllipticPatch.Atlas
import Canon.Lemmas.Manifold.EllipticPatch.Gram
import Canon.Lemmas.Manifold.EllipticPatch.Synth

/-!
# Dual sections in a patch

Over a patch the fibre metric of a Hermitian bundle is smooth and invertible in coordinates.  So
integrating a coordinate of the reading of a section against a test function of
the patch is taking the `L²` product with a smooth section, and sections that tend to zero weakly
have coefficients in patches that tend to zero.

## Main results

* `EllipticPatch.Patch.exists_dualSection`: the smooth section of a test function and a coordinate.
* `EllipticPatch.Patch.tendsto_coeffs_of_tendsto_sectionInner`: weak convergence of coefficients.
-/

open Bundle Set Function Filter MeasureTheory EllipticTorus Manifold Module
open scoped Manifold ContDiff Topology InnerProductSpace

noncomputable section

namespace EllipticPatch

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M]
  {𝕜 : Type*} [RCLike 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace 𝕜 (V x)] [∀ x, Module ℝ (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)] [IsSmoothHermitianBundle (𝓡 n) 𝕜 F V]
  {e : Trivialization F (π F V)} [MemTrivializationAtlas e] {P : Patch n M}

variable (he : P.chart.source ⊆ e.baseSet)
include he

variable [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

/-- A coordinate of the reading, integrated against a test function of the patch, is the `L²`
product with a smooth section. -/
theorem Patch.exists_dualSection {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφt : tsupport φ ⊆ P.chart.target) (l : Fin (finrank 𝕜 F)) :
    ∃ t : contMDiffSections (𝓡 n) 𝕜 F V, ∀ h : contMDiffSections (𝓡 n) 𝕜 F V,
      sectionInner g t h = ∫ y, (φ y : 𝕜) * (finBasis 𝕜 F).repr (P.read e h.1 y) l := by
  classical
  set u : (Fin n → ℝ) → EuclideanSpace 𝕜 (Fin (finrank 𝕜 F)) := fun y =>
    Ring.inverse (P.gram 𝕜 e y) ((φ y / P.density g y) • EuclideanSpace.single l (1 : 𝕜))
  set v : (Fin n → ℝ) → F := fun y => (innerCoord 𝕜 F).symm (u y)
  have hinv := DifferentialOperator.contDiffOn_inverse (P.contDiffOn_gram (𝕜 := 𝕜) he)
    fun y hy => P.isUnit_gram (𝕜 := 𝕜) he hy
  have hdiv : ContDiffOn ℝ ∞ (fun y => φ y / P.density g y) P.chart.target :=
    hφ.contDiffOn.div (P.contDiffOn_density g) fun y hy => (P.density_pos g hy).ne'
  have happly : ContDiff ℝ ∞ fun q : (EuclideanSpace 𝕜 (Fin (finrank 𝕜 F)) →L[𝕜]
      EuclideanSpace 𝕜 (Fin (finrank 𝕜 F))) × EuclideanSpace 𝕜 (Fin (finrank 𝕜 F)) => q.1 q.2 :=
    isBoundedBilinearMap_apply.contDiff.restrict_scalars ℝ
  have hu : ContDiffOn ℝ ∞ u P.chart.target :=
    happly.comp_contDiffOn
      (hinv.prodMk (hdiv.smul (contDiffOn_const (c := EuclideanSpace.single l (1 : 𝕜)))))
  have hvd : ContDiffOn ℝ ∞ v P.chart.target :=
    ((((innerCoord 𝕜 F).symm : EuclideanSpace 𝕜 (Fin (finrank 𝕜 F)) →L[𝕜] F)).restrictScalars ℝ
      ).contDiff.comp_contDiffOn hu
  have hφc : IsCompact (tsupport φ) := isCompact_Icc.of_isClosed_subset (isClosed_tsupport φ)
    fun y hy => ⟨fun i => (P.target_subset (hφt hy) i (mem_univ i)).1.le,
      fun i => (P.target_subset (hφt hy) i (mem_univ i)).2.le⟩
  have hvs : tsupport v ⊆ tsupport φ :=
    closure_mono (support_subset_iff'.2 fun y hy => by simp [v, u, notMem_support.1 hy])
  refine ⟨⟨P.unread e v, P.contMDiff_unread he hvd
    (hφc.of_isClosed_subset (isClosed_tsupport v) hvs) (hvs.trans hφt)⟩, fun h => ?_⟩
  rw [P.sectionInner_eq he g _ h fun x hx => Or.inl (P.unread_of_notMem _ hx)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ P.chart.target
  · have hread : P.vread 𝕜 e (P.unread e v) y = u y := by
      simp [Patch.vread, P.read_unread he v hy, v]
    show P.density g y • ⟪P.gram 𝕜 e y (P.vread 𝕜 e (P.unread e v) y), _⟫_𝕜 = _
    have hg : P.gram 𝕜 e y (u y) = (φ y / P.density g y) • EuclideanSpace.single l (1 : 𝕜) :=
      DFunLike.congr_fun (Ring.mul_inverse_cancel _ (P.isUnit_gram he hy)) _
    rw [hread, hg, RCLike.real_smul_eq_coe_smul (K := 𝕜) (φ y / P.density g y),
      inner_smul_left, EuclideanSpace.inner_single_left, map_one, one_mul,
      RCLike.conj_ofReal, RCLike.real_smul_eq_coe_mul, ← mul_assoc, ← RCLike.ofReal_mul,
      mul_div_cancel₀ _ (P.density_pos g hy).ne', Patch.vread, innerCoord_apply]
  · simp [image_eq_zero_of_notMem_tsupport fun h => hy (hφt h), Patch.vread, Patch.read,
      indicator_of_notMem hy]

/-- If the `L²` products with every smooth section tend to zero, so do the coefficients in the
patch of the sections cut off in it. -/
theorem Patch.tendsto_coeffs_of_tendsto_sectionInner {β : Type*} {F₀ : Filter β}
    {h : β → contMDiffSections (𝓡 n) 𝕜 F V}
    (hweak : ∀ t, Tendsto (fun j => sectionInner g t (h j)) F₀ (𝓝 0))
    {θ : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯} (hθ : tsupport θ ⊆ P.chart.source) (p : Fin n → ℤ) :
    Tendsto (fun j => P.coeffs 𝕜 e (contMDiffSections.smulFun θ (h j)).1 p) F₀ (𝓝 0) := by
  obtain ⟨-, -, hθt, hθc⟩ := P.tsupport_chartFun_subset hθ
  set χ : (Fin n → ℝ) → ℂ := character (-p)
  set φr : (Fin n → ℝ) → ℝ := fun y => P.chartFun θ y * (χ y).re
  set φi : (Fin n → ℝ) → ℝ := fun y => P.chartFun θ y * (χ y).im
  have hr : ContDiff ℝ ∞ φr := (P.contDiff_chartFun hθ).mul
    (Complex.reCLM.contDiff.comp (contDiff_character _))
  have hi : ContDiff ℝ ∞ φi := (P.contDiff_chartFun hθ).mul
    (Complex.imCLM.contDiff.comp (contDiff_character _))
  have hrt : tsupport φr ⊆ P.chart.target := tsupport_mul_subset_left.trans hθt
  have hit : tsupport φi ⊆ P.chart.target := tsupport_mul_subset_left.trans hθt
  refine (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (finrank 𝕜 F) => ℂ)
    ).toHomeomorph.isInducing.tendsto_nhds_iff.2 ?_
  simp only [Function.comp_def, ContinuousLinearEquiv.coe_toHomeomorph, map_zero]
  refine tendsto_pi_nhds.2 fun l => ?_
  obtain ⟨tr, htr⟩ := P.exists_dualSection he g hr hrt l
  obtain ⟨ti, hti⟩ := P.exists_dualSection he g hi hit l
  have hlim : Tendsto (fun j => toC 𝕜 (sectionInner g tr (h j)) +
      Complex.I * toC 𝕜 (sectionInner g ti (h j))) F₀ (𝓝 0) := by
    simpa using (((toC 𝕜).continuous.tendsto' 0 0 (map_zero _)).comp (hweak tr)).add
      ((((toC 𝕜).continuous.tendsto' 0 0 (map_zero _)).comp (hweak ti)).const_mul Complex.I)
  refine hlim.congr fun j => ?_
  have hscube : ∀ φ : (Fin n → ℝ) → ℝ, tsupport φ ⊆ tsupport (P.chartFun θ) →
      ∫ y, (φ y : 𝕜) * (finBasis 𝕜 F).repr (P.read e (h j).1 y) l =
        ∫ y in unitCube (Fin n), (φ y : 𝕜) * (finBasis 𝕜 F).repr (P.read e (h j).1 y) l :=
    fun φ hφ => (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      have h0 : y ∉ tsupport φ := fun hs => hy fun i hi' =>
        Ioo_subset_Ioc_self (hθc (hφ hs) i hi')
      simp [image_eq_zero_of_notMem_tsupport h0]).symm
  have hint : ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ P.chart.target →
      IntegrableOn (fun y => (φ y : 𝕜) * (finBasis 𝕜 F).repr (P.read e (h j).1 y) l)
        (unitCube (Fin n)) := fun φ hφ hφt => by
    refine integrableOn_unitCube (continuous_of_tsupport fun y hy => ?_)
    have hyt : y ∈ P.chart.target := hφt (closure_mono
        (support_subset_iff'.2 fun z hz => by simp [notMem_support.1 hz]) hy)
    exact ((RCLike.continuous_ofReal.comp hφ.continuous).continuousAt).mul
      ((fibreCoord 𝕜 F l).continuous.continuousAt.comp
        ((P.contDiffOn_read he (h j).2).continuousOn.continuousAt
          (P.chart.open_target.mem_nhds hyt)))
  have hcd := P.contDiff_cread (𝕜 := 𝕜) he (contMDiffSections.smulFun θ (h j)).2
    (supportedIn_smulFun P θ hθ _)
  have hintc : IntegrableOn
      (fun y => χ y • P.cread 𝕜 e (contMDiffSections.smulFun θ (h j)).1 y) (unitCube (Fin n)) :=
    integrableOn_unitCube ((contDiff_character (k := 0) _).continuous.smul hcd.1.continuous)
  show _ = (coeff (P.cread 𝕜 e (contMDiffSections.smulFun θ (h j)).1) p) l
  rw [htr, hti, hscube φr tsupport_mul_subset_left, hscube φi tsupport_mul_subset_left,
    ← (toC 𝕜).integral_comp_comm (hint φr hr hrt), ← (toC 𝕜).integral_comp_comm (hint φi hi hit),
    ← integral_const_mul, ← integral_add ((toC 𝕜).integrable_comp (hint φr hr hrt))
      (((toC 𝕜).integrable_comp (hint φi hi hit)).const_mul Complex.I),
    coeff, show (∫ y in unitCube (Fin n), χ y • P.cread 𝕜 e (contMDiffSections.smulFun θ (h j)).1 y) l
      = EuclideanSpace.proj (𝕜 := ℂ) l (∫ y in unitCube (Fin n),
          χ y • P.cread 𝕜 e (contMDiffSections.smulFun θ (h j)).1 y) from rfl,
    ← (EuclideanSpace.proj (𝕜 := ℂ) l).integral_comp_comm hintc]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have hread : P.cread 𝕜 e (contMDiffSections.smulFun θ (h j)).1 y l =
      (P.chartFun θ y : ℂ) * toC 𝕜 ((finBasis 𝕜 F).repr (P.read e (h j).1 y) l) := by
    by_cases hy : y ∈ P.chart.target
    · simp only [Patch.cread, P.read_of_mem _ hy, contMDiffSections.smulFun_apply, Patch.chartFun,
        indicator_of_mem hy, cplx_apply, (e.linear 𝕜 (he (P.chart.map_target hy))).map_smul,
        map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, toC_mul, toC_ofReal]
    · simp [Patch.cread, Patch.read, Patch.chartFun, hy]
  simp only [PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul, hread, φr, φi, toC_mul, toC_ofReal,
    Complex.ofReal_mul]
  conv_rhs => rw [← Complex.re_add_im (χ y)]
  ring

end EllipticPatch
