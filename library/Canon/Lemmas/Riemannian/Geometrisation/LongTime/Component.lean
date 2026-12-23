/-
Almost geometric metrics restrict to closed components.
-/
import Canon.Lemmas.Manifold.InverseDiffeomorph
import Canon.Lemmas.Riemannian.Ball
import Canon.Lemmas.Riemannian.Coordinate.CompNaturality
import Canon.Lemmas.Riemannian.Geometrisation.AlmostGeometric
import Canon.Lemmas.Riemannian.Geometrisation.MetricComap
import Canon.Lemmas.Riemannian.Global.LocalIsometry

/-!
# Restriction to a component

A smooth injective immersion `f` of a closed manifold into a closed manifold of the same dimension
has open and closed image, so for the pulled back metric it is an isometry onto a union of
components: balls, volumes and curvature correspond, and a metric that is almost geometric pulls
back to one that is.

## Main results

* `Geometrisation.exists_comap_isAlmostGeometric`: the pullback of an almost geometric metric.
-/

open Bundle Set MeasureTheory Function Manifold
open scoped Manifold ContDiff Topology
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

namespace Geometrisation

open Riemannian

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {h : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : N => TangentSpace (𝓡 3) x)} {f : M → N}

/-- Bounds of the sectional curvature correspond under a local isometry. -/
theorem curvatureMemOn_comap_iff (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f)
    (hfg : ∀ x v w, g.inner x v w =
      h.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x w))
    (s : Set M) (I : Set ℝ) :
    CurvatureMemOn h (f '' s) I ↔ CurvatureMemOn g s I := by
  constructor
  · intro H y hy e he hye u v huv
    have he' := chart_mem_atlas (EuclideanSpace ℝ (Fin 3)) (f y)
    have hyl : e.symm (e y) = y := e.left_inv hye
    obtain ⟨hτ, hp⟩ := pullsBackNear_chartMetric_comap g.inner h.inner he he'
      (e.map_source hye) (by rw [hyl]; exact mem_chart_source _ _) isOpen_univ (mem_univ _)
      hf.contMDiffOn fun x _ => hfg x
    have hτy : (chartAt (EuclideanSpace ℝ (Fin 3)) (f y) ∘ f ∘ e.symm) (e y) =
        chartAt (EuclideanSpace ℝ (Fin 3)) (f y) (f y) := by simp only [comp_apply, hyl]
    rw [← sectionalCurvature_pullback (isMetricOn_chartMetric g he) (isMetricOn_chartMetric h he')
      (e.map_source hye) (by rw [hτy]; exact (chartAt _ _).map_source (mem_chart_source _ _))
      (hτ.of_le (WithTop.coe_le_coe.2 le_top)) hp, hτy]
    refine H (f y) ⟨y, hy, rfl⟩ _ he' (mem_chart_source _ _) _ _ ?_
    have hi := injective_fderiv_of_pullsBack (isMetricOn_chartMetric g he) (e.map_source hye) hp
    refine LinearIndependent.pair_iff.2 fun a b hab =>
      LinearIndependent.pair_iff.1 huv a b (hi ?_)
    rw [map_add, map_smul, map_smul, map_zero]
    exact hab
  · rintro H _ ⟨y, hy, rfl⟩ e' he' hye' u' v' huv
    have he := chart_mem_atlas (EuclideanSpace ℝ (Fin 3)) y
    set e := chartAt (EuclideanSpace ℝ (Fin 3)) y
    have hye : y ∈ e.source := mem_chart_source _ y
    have hyl : e.symm (e y) = y := e.left_inv hye
    obtain ⟨hτ, hp⟩ := pullsBackNear_chartMetric_comap g.inner h.inner he he'
      (e.map_source hye) (by rw [hyl]; exact hye') isOpen_univ (mem_univ _)
      hf.contMDiffOn fun x _ => hfg x
    have hτy : (e' ∘ f ∘ e.symm) (e y) = e' (f y) := by simp only [comp_apply, hyl]
    obtain ⟨u, rfl⟩ := surjective_fderiv_of_pullsBack (isMetricOn_chartMetric g he)
      (e.map_source hye) hp u'
    obtain ⟨v, rfl⟩ := surjective_fderiv_of_pullsBack (isMetricOn_chartMetric g he)
      (e.map_source hye) hp v'
    rw [← hτy, sectionalCurvature_pullback (isMetricOn_chartMetric g he)
      (isMetricOn_chartMetric h he') (e.map_source hye) (by rw [hτy]; exact e'.map_source hye')
      (hτ.of_le (WithTop.coe_le_coe.2 le_top)) hp]
    refine H y hy e he hye _ _ (LinearIndependent.pair_iff.2 fun a b hab =>
      LinearIndependent.pair_iff.1 huv a b ?_)
    rw [← map_smul, ← map_smul, ← map_add, hab, map_zero]

/-- The derivatives of the curvature correspond under an isometry between open sets. -/
theorem derivSq_comp_eq {Φ : OpenPartialHomeomorph M N}
    (hΦ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ Φ.source)
    (hiso : ∀ x ∈ Φ.source, ∀ v w, h.inner (Φ x) (mfderiv (𝓡 3) (𝓡 3) Φ x v)
      (mfderiv (𝓡 3) (𝓡 3) Φ x w) = g.inner x v w) {x : M} (hx : x ∈ Φ.source) (k : ℕ) :
    Global.derivSq g k x = Global.derivSq h k (Φ x) := by
  obtain ⟨h1, h2, h3⟩ := Global.localIsometry_chart_data hΦ hiso hx
  have e := Coord.derivSq_pullback (isMetricOn_chartMetric g (chart_mem_atlas _ x))
    (isMetricOn_chartMetric h (chart_mem_atlas _ (Φ x)))
    ((chartAt (EuclideanSpace ℝ (Fin 3)) x).map_source (mem_chart_source _ x))
    (by rw [show chartAt (EuclideanSpace ℝ (Fin 3)) x x = Global.chartPt x from rfl, h1]
        exact (chartAt (EuclideanSpace ℝ (Fin 3)) (Φ x)).map_source (mem_chart_source _ _))
    (h2.of_le (WithTop.coe_le_coe.2 le_top)) h3 k
  rw [show chartAt (EuclideanSpace ℝ (Fin 3)) x x = Global.chartPt x from rfl, h1] at e
  exact e

/-- An isometry keeps the lengths of paths. -/
theorem pathELength_comap (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f)
    (hfg : ∀ x v w, g.inner x v w =
      h.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x w))
    {γ : ℝ → M} {a b : ℝ} (hγ : ContMDiffOn 𝓘(ℝ) (𝓡 3) 1 γ (Icc a b)) :
    (letI : RiemannianBundle (fun x : N => TangentSpace (𝓡 3) x) := ⟨h.toRiemannianMetric⟩
    pathELength (𝓡 3) (f ∘ γ) a b) =
    (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
    pathELength (𝓡 3) γ a b) := by
  rcases le_or_gt b a with hba | hab
  · simp only [pathELength_eq_lintegral_mfderiv_Ioo, Ioo_eq_empty (not_lt.2 hba),
      Measure.restrict_empty, lintegral_zero_measure]
  simp only [pathELength_eq_lintegral_mfderivWithin_Icc]
  refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  have hd : mfderivWithin 𝓘(ℝ) (𝓡 3) (f ∘ γ) (Icc a b) t =
      (mfderiv (𝓡 3) (𝓡 3) f (γ t)).comp (mfderivWithin 𝓘(ℝ) (𝓡 3) γ (Icc a b) t) := by
    exact mfderiv_comp_mfderivWithin t (hf.mdifferentiableAt (by simp))
      ((hγ t ht).mdifferentiableWithinAt one_ne_zero)
      ((uniqueDiffOn_Icc hab t ht).uniqueMDiffWithinAt)
  simp only [enorm_tangentSpace_eq, hd, hfg]
  rfl

variable [T2Space N] [CompactSpace M]

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- An injective immersion of a closed manifold in one of the same dimension, as an isometry of
open sets. -/
theorem exists_partialHomeomorph_comap [Nonempty M] (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f)
    (hinj : Injective f) (hd : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) f x)) :
    ∃ Φ : OpenPartialHomeomorph M N, ⇑Φ = f ∧ Φ.source = univ ∧ Φ.target = range f ∧
      IsClosed (range f) ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ.symm Φ.target := by
  have hbij : ∀ x, Bijective (mfderiv (𝓡 3) (𝓡 3) f x) := fun x => by
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 3) (𝓡 3) f x
    exact ⟨hd x, LinearMap.surjective_of_injective (f := L.toLinearMap) (hd x)⟩
  have hemb : Topology.IsOpenEmbedding f := .of_continuous_injective_isOpenMap hf.continuous hinj
    (Manifold.isOpenMap_of_bijective_mfderiv (hf.of_le (by simp)) hbij)
  let Φ := hemb.toOpenPartialHomeomorph f
  have hΦ : ⇑Φ = f := hemb.toOpenPartialHomeomorph_apply f
  refine ⟨Φ, hΦ, hemb.toOpenPartialHomeomorph_source f, hemb.toOpenPartialHomeomorph_target f,
    (isCompact_range hf.continuous).isClosed, fun y hy => ?_⟩
  refine (Φ.contMDiffAt_symm_of_bijective_mfderiv hy (by simp) ?_ ?_).contMDiffWithinAt
  · rw [hΦ]
    exact hf.contMDiffAt
  · rw [hΦ]
    exact hbij _

/-- **The balls about a point of the component** are the images of the balls of the pullback. -/
theorem ball_eq_image_comap (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f)
    (hinj : Injective f) (hd : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) f x))
    (hfg : ∀ x v w, g.inner x v w =
      h.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x w))
    (x : M) (r : ℝ) :
    Riemannian.ball h (f x) r = f '' Riemannian.ball g x r := by
  have : Nonempty M := ⟨x⟩
  obtain ⟨Φ, hΦ, hsrc, htgt, hcl, hsymm⟩ := exists_partialHomeomorph_comap hf hinj hd
  refine Subset.antisymm (fun y hy => ?_) ?_
  · obtain ⟨γ, h0, h1, hγ, hlen⟩ :=
      letI : RiemannianBundle (fun x : N => TangentSpace (𝓡 3) x) := ⟨h.toRiemannianMetric⟩
      exists_lt_of_riemannianEDist_lt hy
    have hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ range f := fun t ht =>
      (isPreconnected_Icc.image γ hγ.continuousOn).subset_isClopen
        ⟨hcl, htgt ▸ Φ.open_target⟩ ⟨γ 0, ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩, h0 ▸ ⟨x, rfl⟩⟩
        ⟨t, ht, rfl⟩
    set δ := Φ.symm ∘ γ with hδdef
    have hδ : ContMDiffOn 𝓘(ℝ) (𝓡 3) 1 δ (Icc 0 1) :=
      (hsymm.of_le (by simp)).comp hγ fun t ht => htgt ▸ hmem t ht
    have hfδ : EqOn γ (f ∘ δ) (Icc 0 1) := fun t ht => by
      rw [← hΦ]
      exact (Φ.right_inv (htgt ▸ hmem t ht)).symm
    refine ⟨δ 1, ?_, by rw [← hΦ, hδdef, comp_apply, Φ.right_inv (htgt ▸ hmem 1 (by simp)), h1]⟩
    let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
    show riemannianEDist (𝓡 3) x (δ 1) < ENNReal.ofReal r
    refine (riemannianEDist_le_pathELength hδ ?_ rfl zero_le_one).trans_lt ?_
    · rw [hδdef, comp_apply, h0, ← hΦ, Φ.left_inv (hsrc ▸ mem_univ x)]
    · rw [← pathELength_comap hf hfg hδ]
      refine lt_of_eq_of_lt ?_ hlen
      exact (letI : RiemannianBundle (fun x : N => TangentSpace (𝓡 3) x) := ⟨h.toRiemannianMetric⟩
        pathELength_congr hfδ).symm
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨γ, h0, h1, hγ, hlen⟩ :=
      letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
      exists_lt_of_riemannianEDist_lt hz
    let _ : RiemannianBundle (fun x : N => TangentSpace (𝓡 3) x) := ⟨h.toRiemannianMetric⟩
    show riemannianEDist (𝓡 3) (f x) (f z) < ENNReal.ofReal r
    refine (riemannianEDist_le_pathELength (γ := f ∘ γ) ((hf.of_le (by simp)).comp_contMDiffOn hγ)
      (by rw [comp_apply, h0]) (by rw [comp_apply, h1]) zero_le_one).trans_lt ?_
    rw [pathELength_comap hf hfg hγ]
    exact hlen

variable [CompactSpace N] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N]
  [BorelSpace N]

/-- **An almost geometric metric pulls back to a component.** The pullback also keeps lower bounds
of the scalar curvature and does not increase the volume. -/
theorem exists_comap_isAlmostGeometric {θ rbar : ℕ → ℝ} {K : ℕ → ℕ → ℝ} {k : ℕ}
    (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f) (hinj : Injective f)
    (hd : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) f x))
    (hh : IsAlmostGeometric h θ rbar K k) :
    ∃ g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M => TangentSpace (𝓡 3) x),
      (∀ c, (∀ y, c ≤ Global.scal h y) → ∀ x, c ≤ Global.scal g x) ∧
      (Riemannian.volumeMeasure g).real univ ≤ (Riemannian.volumeMeasure h).real univ ∧
      IsAlmostGeometric g θ rbar K k := by
  obtain ⟨g, hfg⟩ := exists_metric_comap h hf hd
  have := isFiniteMeasure_volumeMeasure h
  rcases isEmpty_or_nonempty M with hM | hM
  · refine ⟨g, fun _ _ x => isEmptyElim x, ?_, fun _ _ x => isEmptyElim x,
      fun _ _ x => isEmptyElim x⟩
    rw [Subsingleton.elim (univ : Set M) ∅, measureReal_empty]
    exact measureReal_nonneg
  obtain ⟨Φ, hΦ, hsrc, htgt, hcl, hsymm⟩ := exists_partialHomeomorph_comap hf hinj hd
  have hsm : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ Φ.source := hΦ ▸ hf.contMDiffOn
  have hiso : ∀ x ∈ Φ.source, ∀ v w, h.inner (Φ x) (mfderiv (𝓡 3) (𝓡 3) Φ x v)
      (mfderiv (𝓡 3) (𝓡 3) Φ x w) = g.inner x v w := by
    rw [hΦ]
    exact fun x _ v w => (hfg x v w).symm
  have hsrc' : ∀ x, x ∈ Φ.source := fun x => hsrc ▸ mem_univ x
  have hball : ∀ x r, Riemannian.ball h (f x) r = f '' Riemannian.ball g x r :=
    ball_eq_image_comap hf hinj hd hfg
  have hmap := Global.map_restrict_volumeMeasure hsm hiso
  rw [hsrc, Measure.restrict_univ, htgt] at hmap
  have hrange : MeasurableSet (range f) := hcl.measurableSet
  have hvol : ∀ s, MeasurableSet s →
      (Riemannian.volumeMeasure g).real s = (Riemannian.volumeMeasure h).real (f '' s) := by
    intro s hs
    rw [← hmap, measureReal_def, measureReal_def,
      Measure.map_apply_of_aemeasurable ((htgt ▸ hsymm.continuousOn).aemeasurable hrange) hs,
      Measure.restrict_apply' hrange]
    congr 2
    ext y
    constructor
    · rintro ⟨hy, hyr⟩
      exact ⟨Φ.symm y, hy, by rw [← hΦ, Φ.right_inv (htgt ▸ hyr)]⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨?_, z, rfl⟩
      rwa [mem_preimage, ← hΦ, Φ.left_inv (hsrc' z)]
  have hvolball : ∀ x r, (Riemannian.volumeMeasure g).real (Riemannian.ball g x r) =
      (Riemannian.volumeMeasure h).real (Riemannian.ball h (f x) r) := fun x r => by
    rw [hball, hvol _ (isOpen_ball g x r).measurableSet]
  have hder : ∀ x m, Global.derivSq g m x = Global.derivSq h m (f x) := fun x m =>
    (derivSq_comp_eq hsm hiso (hsrc' x) m).trans (by rw [hΦ])
  refine ⟨g, fun c hc x => ?_, ?_, fun j hj x => ?_, fun j hj x r hr hrj hcurv hv y hy m hm => ?_⟩
  · rw [Global.scal_comp_eq hsm hiso (hsrc' x)]
    exact hc _
  · rw [hvol univ MeasurableSet.univ]
    exact measureReal_mono (subset_univ _)
  · rcases hh.1 j hj (f x) with ⟨ρ, hρ, hc, hv⟩ | ⟨hv, hc, hm⟩
    · rw [hball] at hc
      exact .inl ⟨ρ, hρ, (curvatureMemOn_comap_iff hf hfg _ _).1 hc, by rwa [hvolball]⟩
    · refine .inr ⟨by rwa [hvolball], ?_, fun y hy m h1 h2 => ?_⟩
      · rw [hball] at hc
        exact (curvatureMemOn_comap_iff hf hfg _ _).1 hc
      · rw [hder]
        exact hm (f y) (hball x _ ▸ ⟨y, hy, rfl⟩) m h1 h2
  · rw [hder]
    refine hh.2 j hj (f x) r hr hrj ?_ (by rwa [← hvolball]) (f y) (hball x _ ▸ ⟨y, hy, rfl⟩) m hm
    rw [hball]
    exact (curvatureMemOn_comap_iff hf hfg _ _).2 hcurv

end Geometrisation
