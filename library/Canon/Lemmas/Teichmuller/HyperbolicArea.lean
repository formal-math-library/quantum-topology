/-
The area of a hyperbolic surface seen from its universal covering.
-/
import Canon.Lemmas.Riemannian.VolumePullback
import Canon.Teichmuller.FiniteArea
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# The area of a surface covered by the hyperbolic plane

A local isometry `p : ℍ → M` of the hyperbolic plane onto a Riemannian surface takes some measurable
part of `ℍ` bijectively onto `M`, and the hyperbolic area of this part is the area of `M`.  So `M`
has finite area exactly when a part of `ℍ` of finite hyperbolic area covers it.

* `Teichmuller.volume_eq_hyperbolicArea`: the area of `M` is that of a part of `ℍ` taken
  bijectively onto `M`.
* `Teichmuller.volume_lt_top_iff_exists_hyperbolicArea`: finite area in terms of covering sets.
-/

open UpperHalfPlane MeasureTheory Set Bundle
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

noncomputable section

namespace Teichmuller

/-- A local homeomorphism of a Polish space is injective on some measurable part of every measurable
set, with the same image. -/
theorem exists_measurableSet_injOn_image_eq {X M : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace M] [T2Space M] {p : X → M}
    (hp : IsLocalHomeomorph p) {D : Set X} (hD : MeasurableSet D) :
    ∃ D' ⊆ D, MeasurableSet D' ∧ InjOn p D' ∧ p '' D' = p '' D := by
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨D, subset_rfl, hD, fun x => isEmptyElim x, rfl⟩
  have hloc : ∀ x, ∃ U, IsOpen U ∧ x ∈ U ∧ InjOn p U := fun x => hp.isLocallyInjective x
  choose U hU hxU hinj using hloc
  obtain ⟨s, hs, hsU⟩ := TopologicalSpace.countable_cover_nhds fun x => (hU x).mem_nhds (hxU x)
  have hne : s.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.1 h] at hsU
    simp only [mem_empty_iff_false, iUnion_of_empty, iUnion_empty] at hsU
    exact empty_ne_univ hsU
  obtain ⟨a, rfl⟩ := hs.exists_eq_range hne
  have hcov : ∀ x, ∃ k, x ∈ U (a k) := fun x => by
    have h : x ∈ ⋃ y ∈ range a, U y := hsU ▸ mem_univ x
    simpa using h
  have hm : ∀ k, MeasurableSet (p '' (D ∩ U (a k))) := fun k =>
    (hD.inter (hU (a k)).measurableSet).image_of_continuousOn_injOn hp.continuous.continuousOn
      ((hinj (a k)).mono inter_subset_right)
  let P : ℕ → Set M := disjointed fun k => p '' (D ∩ U (a k))
  have hPm : ∀ k, MeasurableSet (P k) := fun k => MeasurableSet.disjointed hm k
  refine ⟨⋃ k, D ∩ U (a k) ∩ p ⁻¹' P k, iUnion_subset fun k x hx => hx.1.1,
    .iUnion fun k => (hD.inter (hU _).measurableSet).inter (hp.continuous.measurable (hPm k)),
    fun x hx y hy hxy => ?_, (image_mono (iUnion_subset fun k x hx => hx.1.1)).antisymm ?_⟩
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    obtain ⟨l, hl⟩ := mem_iUnion.1 hy
    have hkl : k = l := by
      by_contra hne
      have hd : Disjoint (P k) (P l) := disjoint_disjointed _ hne
      exact disjoint_left.1 hd hk.2 (by rw [hxy]; exact hl.2)
    subst hkl
    exact hinj _ hk.1.2 hl.1.2 hxy
  · rintro _ ⟨x, hx, rfl⟩
    have h : p x ∈ ⋃ k, P k := by
      rw [iUnion_disjointed]
      obtain ⟨k, hk⟩ := hcov x
      exact mem_iUnion.2 ⟨k, x, ⟨hx, hk⟩, rfl⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    obtain ⟨y, hy, hyx⟩ := disjointed_subset _ k hk
    exact ⟨y, mem_iUnion.2 ⟨k, hy, by simpa [hyx] using hk⟩, hyx⟩

/-- The coordinates `(x, y)` of a point `x + i y` of the upper half-plane. -/
def standardCoord (z : ℍ) : EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr z

/-- The point of the upper half-plane with given coordinates, if there is one. -/
def standardPoint (v : EuclideanSpace ℝ (Fin 2)) : ℍ :=
  ofComplex (Complex.orthonormalBasisOneI.repr.symm v)

/-- The point with the coordinates of `z` is `z`. -/
theorem standardPoint_standardCoord (z : ℍ) : standardPoint (standardCoord z) = z := by
  rw [standardPoint, standardCoord, LinearIsometryEquiv.symm_apply_apply, ofComplex_apply]

/-- The second coordinate is the height. -/
theorem standardCoord_one (z : ℍ) : standardCoord z 1 = z.im := by
  simp [standardCoord, Complex.orthonormalBasisOneI]

/-- The second coordinate of a vector is the imaginary part of the complex number. -/
theorem im_repr_symm (v : EuclideanSpace ℝ (Fin 2)) :
    (Complex.orthonormalBasisOneI.repr.symm v).im = v 1 := by
  simp

/-- A vector of positive height gives the coordinates of its point. -/
theorem standardCoord_standardPoint {v : EuclideanSpace ℝ (Fin 2)} (hv : 0 < v 1) :
    standardCoord (standardPoint v) = v := by
  rw [standardPoint, standardCoord, ofComplex_apply_of_im_pos (by rwa [im_repr_symm])]
  exact LinearIsometryEquiv.apply_symm_apply _ _

/-- The coordinates identify the measurable sets. -/
theorem measurableEmbedding_standardCoord : MeasurableEmbedding standardCoord :=
  Complex.orthonormalBasisOneI.repr.toHomeomorph.measurableEmbedding.comp measurableEmbedding_coe

/-- The hyperbolic area in the standard coordinates. -/
theorem hyperbolicArea_apply {D : Set ℍ} (hD : MeasurableSet D) :
    hyperbolicArea D = ∫⁻ v in standardCoord '' D, ENNReal.ofReal (1 / v 1 ^ 2) := by
  have hκ := measurableEmbedding_standardCoord
  have hcomap : (volume : Measure ℂ).comap UpperHalfPlane.coe = volume.comap standardCoord := by
    refine Measure.ext fun s hs => ?_
    rw [measurableEmbedding_coe.comap_apply, hκ.comap_apply,
      show standardCoord '' s = Complex.orthonormalBasisOneI.repr '' (UpperHalfPlane.coe '' s) by
        rw [image_image]; rfl,
      ← Complex.orthonormalBasisOneI.measurePreserving_repr.measure_preimage_emb
        Complex.orthonormalBasisOneI.repr.toHomeomorph.measurableEmbedding,
      preimage_image_eq _ Complex.orthonormalBasisOneI.repr.injective]
  have hpre : standardCoord ⁻¹' (standardCoord '' D) = D := preimage_image_eq _ hκ.injective
  rw [hyperbolicArea, withDensity_apply _ hD, hcomap]
  calc _ = ∫⁻ z in D, ENNReal.ofReal (1 / standardCoord z 1 ^ 2) ∂volume.comap standardCoord := by
        refine lintegral_congr fun z => ?_
        rw [standardCoord_one, ENNReal.ofReal, ENNReal.coe_inj]
        refine NNReal.eq ?_
        rw [Real.coe_toNNReal _ (by positivity), NNReal.coe_pow, NNReal.coe_div, div_pow]
        simp
    _ = ∫⁻ v in standardCoord '' D, ENNReal.ofReal (1 / v 1 ^ 2)
          ∂(volume.comap standardCoord).map standardCoord := by
        rw [hκ.restrict_map, hκ.lintegral_map, hpre]
    _ = _ := by
        rw [hκ.map_comap, Measure.restrict_restrict (hκ.measurableSet_image.2 hD),
          inter_eq_left.2 (image_subset_range _ _)]

/-- The points of the upper half-plane are smooth functions of their coordinates. -/
theorem contMDiffAt_standardPoint {v : EuclideanSpace ℝ (Fin 2)} (hv : 0 < v 1) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ standardPoint v := by
  have hz : 0 < (Complex.orthonormalBasisOneI.repr.symm v).im := by rwa [im_repr_symm]
  have h : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ofComplex (Complex.orthonormalBasisOneI.repr.symm v) := by
    rw [_root_.contMDiffAt_iff]
    refine ⟨(contMDiffAt_ofComplex (n := 0) hz).continuousAt, ?_⟩
    simpa using! contDiffAt_id.congr_of_eventuallyEq (eventuallyEq_coe_comp_ofComplex hz)
  exact h.comp v
    Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffAt

/-- The derivative of the point with given coordinates. -/
theorem mfderiv_standardPoint {v : EuclideanSpace ℝ (Fin 2)} (hv : 0 < v 1)
    (a : EuclideanSpace ℝ (Fin 2)) : mfderiv (𝓡 2) 𝓘(ℝ, ℂ) standardPoint v a =
      (Complex.orthonormalBasisOneI.repr.symm a : ℂ) := by
  have hz : 0 < (Complex.orthonormalBasisOneI.repr.symm v).im := by rwa [im_repr_symm]
  have hd := (contMDiffAt_standardPoint hv).mdifferentiableAt (by simp)
  have he : (fun w => (standardPoint w : ℂ)) =ᶠ[𝓝 v] Complex.orthonormalBasisOneI.repr.symm := by
    have hc : Continuous fun w : EuclideanSpace ℝ (Fin 2) => w 1 := by fun_prop
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hv)] with w hw
    exact congrArg UpperHalfPlane.coe (ofComplex_apply_of_im_pos
      (z := Complex.orthonormalBasisOneI.repr.symm w) (by rwa [im_repr_symm]))
  have h1 : mfderiv (𝓡 2) 𝓘(ℝ, ℂ) standardPoint v =
      fderiv ℝ (fun w => (standardPoint w : ℂ)) v := by
    refine hd.mfderiv.trans ?_
    rw [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    rfl
  rw [h1, he.fderiv_eq]
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ => L a)
    Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.fderiv

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
    (fun x : M => TangentSpace (𝓡 2) x)} {p : ℍ → M}

/-- The hyperbolic metric in the standard coordinates. -/
def standardMetric (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (1 / v 1 ^ 2 : ℝ) • innerSL ℝ

/-- The area element of the hyperbolic metric. -/
theorem gramDensity_standardMetric {v : EuclideanSpace ℝ (Fin 2)} (hv : 0 < v 1) :
    Riemannian.gramDensity (standardMetric v) = ENNReal.ofReal (1 / v 1 ^ 2) := by
  have h : ∀ i j : Fin 2, standardMetric v (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      if i = j then 1 / v 1 ^ 2 else 0 := fun i j => by
    have h : standardMetric v (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      1 / v 1 ^ 2 * ⟪(EuclideanSpace.single i (1 : ℝ)), EuclideanSpace.single j (1 : ℝ)⟫ := rfl
    rw [h, EuclideanSpace.inner_single_left]
    simp
  rw [Riemannian.gramDensity, Matrix.det_fin_two]
  simp only [Matrix.of_apply, h]
  simp only [if_true, Fin.reduceEq, if_false, mul_zero, sub_zero]
  rw [Real.sqrt_mul_self (by positivity)]

/-- A local isometry of the upper half-plane pulls the metric of the surface back to the hyperbolic
metric in the standard coordinates. -/
theorem inner_mfderiv_comp_standardPoint (hp : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ p)
    (hg : ∀ (z : ℍ) (u : ℂ), g.inner (p z) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) p z u)
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) p z u) = ‖u‖ ^ 2 / z.im ^ 2)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : 0 < v 1) (a b : EuclideanSpace ℝ (Fin 2)) :
    g.inner ((p ∘ standardPoint) v) (mfderiv (𝓡 2) (𝓡 2) (p ∘ standardPoint) v a)
      (mfderiv (𝓡 2) (𝓡 2) (p ∘ standardPoint) v b) = standardMetric v a b := by
  have hdiag : ∀ c : EuclideanSpace ℝ (Fin 2), g.inner ((p ∘ standardPoint) v)
      (mfderiv (𝓡 2) (𝓡 2) (p ∘ standardPoint) v c) (mfderiv (𝓡 2) (𝓡 2) (p ∘ standardPoint) v c) =
      standardMetric v c c := fun c => by
    have hc : mfderiv (𝓡 2) (𝓡 2) (p ∘ standardPoint) v c =
        mfderiv 𝓘(ℝ, ℂ) (𝓡 2) p (standardPoint v)
          (Complex.orthonormalBasisOneI.repr.symm c : ℂ) := by
      rw [← mfderiv_standardPoint hv c]
      exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L c)
        (mfderiv_comp v (hp.mdifferentiableAt (by simp))
          ((contMDiffAt_standardPoint hv).mdifferentiableAt (by simp)))
    have him : (standardPoint v).im = v 1 := by
      rw [← standardCoord_one, standardCoord_standardPoint hv]
    have hpm : standardMetric v c c = 1 / v 1 ^ 2 * ⟪c, c⟫ := rfl
    rw [hc, hpm, real_inner_self_eq_norm_sq]
    refine (hg _ _).trans ?_
    rw [him, LinearIsometryEquiv.norm_map]
    ring
  set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡 2) (𝓡 2) (p ∘ standardPoint) v
  let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    g.inner ((p ∘ standardPoint) v)
  have hB : ∀ c, B (L c) (L c) = standardMetric v c c := hdiag
  have hsymm : B (L b) (L a) = B (L a) (L b) := g.symm _ _ _
  have hG : standardMetric v b a = standardMetric v a b := by
    change 1 / v 1 ^ 2 * ⟪b, a⟫ = 1 / v 1 ^ 2 * ⟪a, b⟫
    rw [real_inner_comm]
  have h := hB (a + b)
  simp only [map_add, add_apply] at h
  change B (L a) (L b) = standardMetric v a b
  linarith [hB a, hB b]

/-- The area of a surface is that of a measurable part of the upper half-plane that a local
isometry takes bijectively onto the surface. -/
theorem volume_eq_hyperbolicArea [T2Space M] (hp : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ p)
    (hg : ∀ (z : ℍ) (u : ℂ), g.inner (p z) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) p z u)
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) p z u) = ‖u‖ ^ 2 / z.im ^ 2)
    {D : Set ℍ} (hD : MeasurableSet D) (hinj : InjOn p D) (himg : p '' D = univ) :
    Riemannian.volume g = hyperbolicArea D := by
  let W : Set (EuclideanSpace ℝ (Fin 2)) := {v | 0 < v 1}
  have hW : IsOpen W := isOpen_lt continuous_const (by fun_prop)
  have hφ : ContMDiffOn (𝓡 2) (𝓡 2) ∞ (p ∘ standardPoint) W := fun v hv =>
    (hp.contMDiffAt.comp v (contMDiffAt_standardPoint hv)).contMDiffWithinAt
  have hG : ∀ v ∈ W, ∀ a b, g.inner ((p ∘ standardPoint) v)
      (mfderiv (𝓡 2) (𝓡 2) (p ∘ standardPoint) v a)
      (mfderiv (𝓡 2) (𝓡 2) (p ∘ standardPoint) v b) = standardMetric v a b := fun v hv a b =>
    inner_mfderiv_comp_standardPoint hp hg hv a b
  have hsub : ∀ s : Set ℍ, standardCoord '' s ⊆ W := by
    rintro s _ ⟨z, -, rfl⟩
    exact z.im_pos.trans_eq (standardCoord_one z).symm
  have hφc : ∀ z, (p ∘ standardPoint) (standardCoord z) = p z := fun z =>
    congrArg p (standardPoint_standardCoord z)
  have hφi : InjOn (p ∘ standardPoint) (standardCoord '' D) := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
    rw [hφc, hφc] at h
    rw [hinj hz hw h]
  have harea : ∀ {s : Set ℍ}, MeasurableSet s →
      hyperbolicArea s = ∫⁻ v in standardCoord '' s, Riemannian.gramDensity (standardMetric v) :=
    fun {s} hs => (hyperbolicArea_apply hs).trans (setLIntegral_congr_fun
      (measurableEmbedding_standardCoord.measurableSet_image.2 hs) fun v hv =>
        (gramDensity_standardMetric (hsub s hv)).symm)
  refine le_antisymm ?_ ?_
  · refine iSup_le fun m => iSup_le fun e => iSup_le fun A => iSup_le fun he => iSup_le fun hA =>
      iSup_le fun hd => ?_
    let _ : MeasurableSpace M := borel M
    have : BorelSpace M := ⟨rfl⟩
    let N : Fin m → Set ℍ := fun i => D ∩ p ⁻¹' ((e i).symm '' A i)
    have hN : ∀ i, MeasurableSet (N i) := fun i => hD.inter (hp.continuous.measurable
      ((hA i).1.image_of_continuousOn_injOn ((e i).continuousOn_symm.mono (hA i).2)
        ((e i).symm.injOn.mono (hA i).2)))
    have hNd : Pairwise fun i j => Disjoint (N i) (N j) := fun i j hij =>
      ((hd hij).preimage p).mono inter_subset_right inter_subset_right
    have hNe : ∀ i, (e i ∘ p ∘ standardPoint) '' (standardCoord '' N i) = A i := fun i => by
      rw [image_image]
      ext y
      constructor
      · rintro ⟨z, ⟨-, y', hy', hz⟩, rfl⟩
        simp only [Function.comp_apply, standardPoint_standardCoord]
        rw [← hz, (e i).right_inv ((hA i).2 hy')]
        exact hy'
      · intro hy
        obtain ⟨z, hz, hzy⟩ : (e i).symm y ∈ p '' D := himg ▸ mem_univ _
        refine ⟨z, ⟨hz, y, hy, hzy.symm⟩, ?_⟩
        simp only [Function.comp_apply, standardPoint_standardCoord]
        rw [hzy, (e i).right_inv ((hA i).2 hy)]
    have hmaps : ∀ i, MapsTo (p ∘ standardPoint) (standardCoord '' N i) (e i).source := fun i => by
      rintro _ ⟨z, ⟨-, y, hy, hz⟩, rfl⟩
      rw [hφc, ← hz]
      exact (e i).map_target ((hA i).2 hy)
    calc _ = ∑ i, hyperbolicArea (N i) := Finset.sum_congr rfl fun i _ => by
          rw [harea (hN i), (Riemannian.lintegral_gramDensity_eq_of_subset hW hφ hG (he i)
            (measurableEmbedding_standardCoord.measurableSet_image.2 (hN i)) (hsub _)
            (hφi.mono (image_mono inter_subset_left)) (hmaps i)).2, hNe]
      _ = hyperbolicArea (⋃ i, N i) := by
          rw [measure_iUnion hNd hN, tsum_fintype]
      _ ≤ _ := measure_mono (iUnion_subset fun i => inter_subset_left)
  · rw [harea hD]
    exact Riemannian.lintegral_gramDensity_le_volume hW hφ hG
      (measurableEmbedding_standardCoord.measurableSet_image.2 hD) (hsub D) hφi

/-- **The area of a hyperbolic surface.**  If `p : ℍ → M` is a local isometry of the hyperbolic
plane onto a Riemannian surface, the surface has finite area exactly when some part of the
hyperbolic plane of finite area covers it. -/
theorem volume_lt_top_iff_exists_hyperbolicArea [T2Space M] (hl : IsLocalHomeomorph p)
    (hs : Function.Surjective p)
    (hp : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ p)
    (hg : ∀ (z : ℍ) (u : ℂ), g.inner (p z) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) p z u)
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) p z u) = ‖u‖ ^ 2 / z.im ^ 2) :
    Riemannian.volume g < ⊤ ↔ ∃ D : Set ℍ, p '' D = univ ∧ hyperbolicArea D < ⊤ := by
  constructor
  · intro h
    obtain ⟨D, -, hD, hinj, himg⟩ := exists_measurableSet_injOn_image_eq hl MeasurableSet.univ
    rw [image_univ, hs.range_eq] at himg
    exact ⟨D, himg, (volume_eq_hyperbolicArea hp hg hD hinj himg).symm.trans_lt h⟩
  · rintro ⟨D, hD, hv⟩
    obtain ⟨D', hsub, hD', hinj, himg⟩ := exists_measurableSet_injOn_image_eq hl
      (measurableSet_toMeasurable hyperbolicArea D)
    have hall : p '' D' = univ := himg.trans (eq_univ_of_univ_subset
      (hD.symm.subset.trans (image_mono (subset_toMeasurable _ _))))
    rw [volume_eq_hyperbolicArea hp hg hD' hinj hall]
    exact (measure_mono hsub).trans_lt ((measure_toMeasurable D).trans_lt hv)

end Teichmuller
