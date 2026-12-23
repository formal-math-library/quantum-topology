/-
The changes of charts of a Riemann surface with boundary are smooth up to the boundary.
-/
import Canon.Lemmas.Analysis.Complex.RealLineReflection
import Canon.Lemmas.RiemannSurface.Bordered
import Canon.Lemmas.Topology.DoubledPointChart
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.HalfPlane

/-!
# Changes of charts at the boundary

A homeomorphism between open parts of the closed half-plane that is holomorphic inside, with its
inverse, takes the real line to the real line by the open mapping theorem, and is smooth up to it by
the reflection principle. So a Hausdorff space with charts in the closed half-plane whose changes of
charts are holomorphic inside is a Riemann surface with boundary. The half-plane with the point `i`
doubled has such charts and is not Hausdorff.

## Main results

* `BorderedRiemannSurface.iff_isHolomorphicInside`: smoothness up to the boundary is automatic.
* `BorderedRiemannSurface.exists_charts_not_t2Space`: being Hausdorff is not.
-/

noncomputable section

open Set Filter Topology EuclideanHalfSpace
open scoped Manifold ContDiff ComplexConjugate

namespace BorderedRiemannSurface

variable {φ : OpenPartialHomeomorph (EuclideanHalfSpace 2) (EuclideanHalfSpace 2)}

/-- A homeomorphism between open parts of the half-plane whose inverse is holomorphic inside takes
the real line to the real line. -/
theorem val_zero_eq_zero (h : IsHolomorphicInside φ.symm φ.target) {v : EuclideanHalfSpace 2}
    (hv : v ∈ φ.source) (h0 : v.val 0 = 0) : (φ v).val 0 = 0 := by
  by_contra hne
  have hpos : 0 < (toComplex (φ v)).im := lt_of_le_of_ne (φ v).2 (Ne.symm hne)
  set G : ℂ → ℂ := toComplex ∘ φ.symm ∘ ofComplex
  have hV : IsOpen {z : ℂ | 0 < z.im ∧ ofComplex z ∈ φ.target} :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (φ.open_target.preimage continuous_ofComplex)
  have hw : toComplex (φ v) ∈ {z : ℂ | 0 < z.im ∧ ofComplex z ∈ φ.target} :=
    ⟨hpos, by rw [ofComplex_toComplex]; exact φ.map_source hv⟩
  have hGw : G (toComplex (φ v)) = toComplex v := by
    simp only [G, Function.comp_apply, ofComplex_toComplex, φ.left_inv hv]
  rcases (h.analyticAt (hV.mem_nhds hw)).eventually_constant_or_nhds_le_map_nhds with hc | hc
  · obtain ⟨z, ⟨hz, hzV⟩, hzne⟩ := (((hc.and (hV.mem_nhds hw)).filter_mono
      (nhdsWithin_le_nhds (s := {toComplex (φ v)}ᶜ))).and self_mem_nhdsWithin).exists
    refine hzne ?_
    have h1 := congrArg ofComplex hz
    simp only [Function.comp_apply, ofComplex_toComplex] at h1
    have h2 := φ.symm.injOn hzV.2 (φ.map_source hv) (h1.trans rfl)
    rw [mem_singleton_iff, ← toComplex_ofComplex hzV.1.le, h2]
  · have h1 : {z : ℂ | 0 ≤ z.im} ∈ 𝓝 (toComplex v) :=
      hGw ▸ hc (Filter.mem_map.2 (Filter.univ_mem' fun z => (φ.symm (ofComplex z)).2))
    have h2 := mem_interior_iff_mem_nhds.2 h1
    rw [Complex.interior_setOfPred_le_im] at h2
    exact (show (0 : ℝ) < v.val 0 from h2).ne' h0

/-- A homeomorphism between open parts of the half-plane, holomorphic inside with its inverse, is
smooth up to the real line. -/
theorem contDiffOn_of_isHolomorphicInside (h : IsHolomorphicInside φ φ.source)
    (h' : IsHolomorphicInside φ.symm φ.target) :
    ContDiffOn ℝ ∞ ((𝓡∂ 2) ∘ φ ∘ (𝓡∂ 2).symm)
      ((𝓡∂ 2).symm ⁻¹' φ.source ∩ range (𝓡∂ 2)) := by
  let up : ℂ → EuclideanHalfSpace 2 := fun z => ofComplex ⟨z.re, |z.im|⟩
  have hup : Continuous up := continuous_ofComplex.comp
    (Complex.equivRealProdCLM.symm.continuous.comp
      (Complex.continuous_re.prodMk Complex.continuous_im.abs))
  have hup' : ∀ z : ℂ, 0 ≤ z.im → up z = ofComplex z := fun z hz => by
    show ofComplex ⟨z.re, |z.im|⟩ = _
    rw [abs_of_nonneg hz]
  have hsource : IsOpen (up ⁻¹' φ.source) := φ.open_source.preimage hup
  have hmem : ∀ z ∈ up ⁻¹' φ.source, 0 ≤ z.im → ofComplex z ∈ φ.source := fun z hz h0 =>
    hup' z h0 ▸ hz
  have hcoord (i : Fin 2) : Continuous fun v : EuclideanHalfSpace 2 => v.val i :=
    (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
  have hto : Continuous toComplex :=
    Complex.equivRealProdCLM.symm.continuous.comp ((hcoord 1).prodMk (hcoord 0))
  have hcont : ContinuousOn (toComplex ∘ φ ∘ ofComplex) (up ⁻¹' φ.source ∩ {z | 0 ≤ z.im}) :=
    hto.comp_continuousOn
      (φ.continuousOn.comp continuous_ofComplex.continuousOn fun z hz => hmem z hz.1 hz.2)
  obtain ⟨F, hF, hFf, -⟩ := RealLineReflection.exists_symmetric_extension hsource
    (fun z hz => by simpa [up] using hz) hcont
    (fun z hz h0 => h.differentiableAt
      (((isOpen_lt continuous_const Complex.continuous_im).inter
        (φ.open_source.preimage continuous_ofComplex)).mem_nhds ⟨h0, hmem z hz h0.le⟩))
    fun z hz h0 => val_zero_eq_zero h' (hmem z hz h0.ge) ((ofComplex_val h0.ge).1.trans h0)
  let c : EuclideanSpace ℝ (Fin 2) → ℂ := fun w => ⟨w 1, w 0⟩
  have hc : ContDiff ℝ ∞ c := Complex.equivRealProdCLM.symm.contDiff.comp
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.prodMk
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)
  let d : ℂ → EuclideanSpace ℝ (Fin 2) := fun z => WithLp.toLp 2 ![z.im, z.re]
  have hd : ContDiff ℝ ∞ d := (contDiff_piLp 2).2 <| Fin.forall_fin_two.2
    ⟨Complex.imCLM.contDiff, Complex.reCLM.contDiff⟩
  have key : ∀ w ∈ (𝓡∂ 2).symm ⁻¹' φ.source ∩ range (𝓡∂ 2),
      c w ∈ up ⁻¹' φ.source ∧ ((𝓡∂ 2) ∘ φ ∘ (𝓡∂ 2).symm) w = (d ∘ F ∘ c) w := by
    rintro _ ⟨hw, v, rfl⟩
    rw [mem_preimage, (𝓡∂ 2).left_inv] at hw
    have h1 : up (c ((𝓡∂ 2) v)) = v := (hup' _ v.2).trans (ofComplex_toComplex v)
    have h2 : c ((𝓡∂ 2) v) ∈ up ⁻¹' φ.source := by rwa [mem_preimage, h1]
    refine ⟨h2, ?_⟩
    have h3 : F (c ((𝓡∂ 2) v)) = toComplex (φ v) :=
      (hFf ⟨h2, v.2⟩).trans (congrArg (fun v => toComplex (φ v)) (ofComplex_toComplex v))
    simp only [Function.comp_apply, (𝓡∂ 2).left_inv, h3]
    exact PiLp.ext <| Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  refine ContDiffOn.congr (fun w hw => ?_) fun w hw => (key w hw).2
  exact (hd.contDiffAt.comp w ((((hF.contDiffOn hsource).contDiffAt
    (hsource.mem_nhds (key w hw).1)).restrict_scalars ℝ).comp w
      hc.contDiffAt)).contDiffWithinAt

/-- A space with charts in the closed half-plane is a Riemann surface with boundary exactly if it is
Hausdorff and its changes of charts are holomorphic inside: their smoothness up to the boundary
follows. -/
theorem iff_isHolomorphicInside (X : Type*) [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] :
    BorderedRiemannSurface X ↔ T2Space X ∧ ∀ e ∈ atlas (EuclideanHalfSpace 2) X,
      ∀ e' ∈ atlas (EuclideanHalfSpace 2) X,
        IsHolomorphicInside (e' ∘ e.symm) (e.symm ≫ₕ e').source := by
  refine ⟨fun h => ⟨h.toT2Space, h.isHolomorphicInside⟩, fun ⟨h, h'⟩ =>
    { toIsManifold := isManifold_of_contDiffOn _ _ _ fun e e' he he' =>
        contDiffOn_of_isHolomorphicInside (h' e he e' he') ?_
      toT2Space := h
      isHolomorphicInside := h' }⟩
  have h1 := h' e' he' e he
  rwa [← OpenPartialHomeomorph.symm_target, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
    OpenPartialHomeomorph.symm_symm] at h1

/-- The half-plane with the point `i` doubled: two charts, with the identity as change of charts.
It is smooth and holomorphic inside, and not Hausdorff. -/
theorem exists_charts_not_t2Space : ∃ (X : Type) (_ : TopologicalSpace X)
    (_ : ChartedSpace (EuclideanHalfSpace 2) X), IsManifold (𝓡∂ 2) ∞ X ∧
      (∀ e ∈ atlas (EuclideanHalfSpace 2) X, ∀ e' ∈ atlas (EuclideanHalfSpace 2) X,
        IsHolomorphicInside (e' ∘ e.symm) (e.symm ≫ₕ e').source) ∧ ¬ T2Space X := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {v : EuclideanSpace ℝ (Fin 2) // 0 ≤ v 0})
  let N : EuclideanHalfSpace 2 := ofComplex Complex.I
  let _ : ChartedSpace (EuclideanHalfSpace 2) (DoubledPoint (EuclideanHalfSpace 2) N) :=
    { atlas := range (DoubledPoint.chart N)
      chartAt := fun p => DoubledPoint.chart N (DoubledPoint.exists_mem_chart_source p).choose
      mem_chart_source := fun p => (DoubledPoint.exists_mem_chart_source p).choose_spec
      chart_mem_atlas := fun _ => mem_range_self _ }
  have key : ∀ (k l : Bool), ∀ v ∈ ((DoubledPoint.chart N k).symm ≫ₕ DoubledPoint.chart N l).source,
      DoubledPoint.chart N l ((DoubledPoint.chart N k).symm v) = v := fun k l v hv =>
    (DoubledPoint.chart_eq_of_mem_source hv.2 ((DoubledPoint.chart N k).map_target hv.1)).trans
      ((DoubledPoint.chart N k).right_inv hv.1)
  refine ⟨DoubledPoint (EuclideanHalfSpace 2) N, inferInstance, inferInstance,
    isManifold_of_contDiffOn _ _ _ ?_, ?_, DoubledPoint.not_t2Space fun hN => ?_⟩
  · rintro _ _ ⟨k, rfl⟩ ⟨l, rfl⟩
    exact contDiffOn_id.congr fun w hw =>
      (congrArg (𝓡∂ 2) (key k l _ hw.1)).trans ((𝓡∂ 2).right_inv hw.2)
  · rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩
    exact differentiableOn_id.congr fun z hz =>
      (congrArg toComplex (key k l _ hz.2)).trans (toComplex_ofComplex hz.1.le)
  · have h1 : {z : ℂ | 0 < z.im} ∩ ofComplex ⁻¹' {N} = {Complex.I} := by
      ext z
      refine ⟨fun ⟨hz, h⟩ => ?_, ?_⟩
      · rw [mem_singleton_iff, ← toComplex_ofComplex (le_of_lt hz), h,
          toComplex_ofComplex (by simp)]
      · rintro rfl
        exact ⟨by simp, rfl⟩
    exact not_isOpen_singleton Complex.I
      (h1 ▸ (isOpen_lt continuous_const Complex.continuous_im).inter
        (hN.preimage continuous_ofComplex))

end BorderedRiemannSurface

end
