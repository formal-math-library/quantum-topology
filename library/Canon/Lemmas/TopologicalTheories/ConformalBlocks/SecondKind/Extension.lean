/-
The projective connection of a pointed curve and of its extensions.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.ConnectionOperator
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.Existence
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic
import Canon.Lemmas.StableMappingClass.Moduli.Maps.OpenEmbedding

/-!
# Extensions keep the projective connection

An extension of a pointed curve has the same holomorphic charts, hence the same holomorphic
forms, and near the old points the same coordinates, so the normalised differentials and the
series of the projective connection at the old points are the same.

## Main results

* `FarTopology.ConformalBlocks.IsExtension.mem_maximalAtlas_iff`: the charts are the same.
* `FarTopology.ConformalBlocks.IsExtension.isProjectiveConnectionSeries_iff`: the series agree.
-/

open Set Filter Topology AlgebraicTopology BordismB
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks

/-- A chart of a complex structure is one of another for which the identity is holomorphic, and
conversely. -/
theorem ComplexStructure.mem_maximalAtlas_iff_of_mdifferentiable
    {S : BordismB.ClosedOrientedManifold 2} (C C' : ComplexStructure S)
    (h : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (M := C.Curve) (M' := C'.Curve) (id : S.carrier → S.carrier))
    (e : OpenPartialHomeomorph S.carrier ℂ) :
    (letI := C.chartedSpace; e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S.carrier) ↔
      (letI := C'.chartedSpace; e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S.carrier) := by
  let g : C.Curve → C'.Curve := fun y => y
  have hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g := h
  let g' : C'.Curve → C.Curve := fun y => y
  have hg' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g' := by
    intro y
    have : Nonempty C.Curve := ⟨(y : S.carrier)⟩
    have he : IsOpenEmbedding g := (Homeomorph.refl S.carrier).isOpenEmbedding
    refine ((StableMappingClass.Moduli.mdifferentiableOn_invFun hg he y ⟨y, rfl⟩).mdifferentiableAt
      (mem_of_superset univ_mem fun z _ => ⟨z, rfl⟩)).congr_of_eventuallyEq (.of_forall fun z => ?_)
    exact (Function.rightInverse_invFun (fun w => ⟨w, rfl⟩ : Function.Surjective g) z).symm
  have hs : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω g := contMDiffOn_univ.1
    (StableMappingClass.Moduli.contMDiffOn_omega_of_mdifferentiableOn isOpen_univ
      hg.mdifferentiableOn)
  have hs' : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω g' := contMDiffOn_univ.1
    (StableMappingClass.Moduli.contMDiffOn_omega_of_mdifferentiableOn isOpen_univ
      hg'.mdifferentiableOn)
  constructor
  · intro he
    let e₀ : OpenPartialHomeomorph C.Curve ℂ := e
    have he₀ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.Curve := he
    let e₁ : OpenPartialHomeomorph C'.Curve ℂ := e
    show e₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C'.Curve
    exact OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
      ((contMDiffOn_of_mem_maximalAtlas he₀).comp hs'.contMDiffOn fun y hy => hy)
      (hs.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he₀))
  · intro he
    let e₁ : OpenPartialHomeomorph C'.Curve ℂ := e
    have he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C'.Curve := he
    let e₀ : OpenPartialHomeomorph C.Curve ℂ := e
    show e₀ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.Curve
    exact OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
      ((contMDiffOn_of_mem_maximalAtlas he₁).comp hs.contMDiffOn fun y hy => hy)
      (hs'.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he₁))

variable {S : BordismB.ClosedOrientedManifold 2} [ChartedSpace ℂ S.carrier] [RiemannSurface S.carrier]
  {L : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1)}

/-- A normalised differential of the second kind for a coordinate is one, with the same
expansion, for every coordinate equal to it near the point. -/
theorem IsNormalisedSecondKind.congr_coordinate (hC : HasRegularCharts S.carrier)
    {x : S.carrier} {ξ ξ' : OpenPartialHomeomorph S.carrier ℂ} {m : ℕ}
    {η : CovectorField S.carrier} {c : LaurentSeries ℂ}
    (hξ : ξ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S.carrier) (hx : x ∈ ξ.source) (hξx : ξ x = 0)
    (hξ' : ξ' ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S.carrier) (hx' : x ∈ ξ'.source)
    (heq : (ξ : S.carrier → ℂ) =ᶠ[𝓝 x] ξ') (h : IsNormalisedSecondKind S L x ξ m η c) :
    IsNormalisedSecondKind S L x ξ' m η c := by
  obtain ⟨hol, hper, hpol, f, hf, hfη⟩ := h
  obtain ⟨g, -, hgη⟩ := hol ξ' hξ'
  refine ⟨hol, hper, hpol, g, hf.of_eventuallyEq ?_, hgη⟩
  have h0 : (0 : ℂ) ∈ ξ.target := hξx ▸ ξ.map_source hx
  have hx0 : ξ.symm 0 = x := by rw [← hξx, ξ.left_inv hx]
  have hc := ξ.continuousAt_symm h0
  have h1 : ∀ᶠ s in 𝓝 (0 : ℂ), s ∈ ξ.target ∧ ξ.symm s ∈ ξ'.source ∧
      (ξ : S.carrier → ℂ) =ᶠ[𝓝 (ξ.symm s)] ξ' := by
    refine Filter.Eventually.and (ξ.open_target.mem_nhds h0) (Filter.Eventually.and ?_ ?_)
    · exact hc.eventually (ξ'.open_source.mem_nhds (hx0.symm ▸ hx'))
    · exact hc.eventually (hx0.symm ▸ heq.eventuallyEq_nhds)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds h1, self_mem_nhdsWithin]
    with s ⟨hst, hs', hev⟩ (hs0 : s ≠ 0)
  have hy : ξ.symm s ≠ x := fun h => hs0 (by
    rw [← ξ.right_inv hst]; exact (congrArg ξ h).trans hξx)
  refine hC.eq_of_mul_eq hξ (ξ.map_target hst) fun v => ?_
  have h2 := (hfη _ ⟨ξ.map_target hst, hy⟩ v).symm.trans (hgη _ ⟨hs', hy⟩ v)
  have hd : coordinateDifferential ξ' (ξ.symm s) v = coordinateDifferential ξ (ξ.symm s) v := by
    unfold coordinateDifferential
    rw [hev.mfderiv_eq]
  rwa [← hev.eq_of_nhds, ξ.right_inv hst, hd] at h2

end FarTopology.ConformalBlocks

namespace FarTopology.ConformalBlocks.IsExtension

variable {S : MarkedSurface} {m m' : ℕ} {j : Fin m ↪ Fin m'} {c : PointedCurve S m}
  {c' : PointedCurve S m'}

/-- The holomorphic charts of an extension are those of the curve. -/
theorem mem_maximalAtlas_iff (h : IsExtension j c c')
    (e : OpenPartialHomeomorph S.surface.carrier ℂ) :
    (letI := c.complexStructure.chartedSpace;
      e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S.surface.carrier) ↔
      (letI := c'.complexStructure.chartedSpace;
        e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S.surface.carrier) :=
  c.complexStructure.mem_maximalAtlas_iff_of_mdifferentiable c'.complexStructure h.1 e

/-- The holomorphic forms of an extension are those of the curve. -/
theorem isHolomorphicFormOn_iff (h : IsExtension j c c') {η : CovectorField S.surface.carrier}
    {U : Set S.surface.carrier} :
    (letI := c.complexStructure.chartedSpace; IsHolomorphicFormOn η U) ↔
      (letI := c'.complexStructure.chartedSpace; IsHolomorphicFormOn η U) :=
  ⟨fun hη e he => hη e ((h.mem_maximalAtlas_iff e).2 he),
    fun hη e he => hη e ((h.mem_maximalAtlas_iff e).1 he)⟩

/-- **The series of the projective connection at an old point are the same.** -/
theorem isProjectiveConnectionSeries_iff (h : IsExtension j c c') (i : PointIndex S m)
    {L : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)} {s : LaurentSeries ℂ} :
    (letI := c.complexStructure.chartedSpace;
      IsProjectiveConnectionSeries S.surface L (c.point i) (c.insertion.coord i) s) ↔
      (letI := c'.complexStructure.chartedSpace;
        IsProjectiveConnectionSeries S.surface L (c'.point (i.map id j))
          (c'.insertion.coord (i.map id j)) s) := by
  obtain ⟨hp, heq⟩ := h.2 i
  let ξ : OpenPartialHomeomorph S.surface.carrier ℂ := c.insertion.coord i
  let ξ' : OpenPartialHomeomorph S.surface.carrier ℂ := c'.insertion.coord (i.map id j)
  obtain ⟨hξ, hx, hξx⟩ := c.insertion.2 i
  obtain ⟨hξ', hx', hξ'x⟩ := c'.insertion.2 (i.map id j)
  have hx'' : c.point i ∈ ξ'.source := hp ▸ hx'
  have hξ'x' : ξ' (c.point i) = 0 := (congrArg ξ' hp).symm.trans hξ'x
  have heq' : (ξ' : S.surface.carrier → ℂ) =ᶠ[𝓝 (c.point i)] ξ := heq
  rw [hp]
  constructor
  · rintro ⟨-, η, co, hη, hneg, hco⟩
    refine ⟨⟨hξ', hx'', hξ'x'⟩, η, co, fun k => ?_, hneg, hco⟩
    let := c.complexStructure.chartedSpace
    have := c.complexStructure.isRiemannSurface
    obtain ⟨hol, hper, hpol, hexp⟩ := (hη k).congr_coordinate c.complexStructure.hasRegularCharts
      hξ hx hξx ((h.mem_maximalAtlas_iff ξ').2 hξ') hx'' heq'.symm
    exact ⟨h.isHolomorphicFormOn_iff.1 hol, hper, hpol, hexp⟩
  · rintro ⟨-, η, co, hη, hneg, hco⟩
    refine ⟨⟨hξ, hx, hξx⟩, η, co, fun k => ?_, hneg, hco⟩
    let := c'.complexStructure.chartedSpace
    have := c'.complexStructure.isRiemannSurface
    obtain ⟨hol, hper, hpol, hexp⟩ := (hη k).congr_coordinate c'.complexStructure.hasRegularCharts
      hξ' hx'' hξ'x' ((h.mem_maximalAtlas_iff ξ).1 hξ) hx heq'
    exact ⟨h.isHolomorphicFormOn_iff.2 hol, hper, hpol, hexp⟩

end FarTopology.ConformalBlocks.IsExtension

end
