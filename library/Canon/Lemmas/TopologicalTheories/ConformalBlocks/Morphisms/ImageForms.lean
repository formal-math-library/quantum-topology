/-
One-forms, dual loops and periods carried by diffeomorphisms of marked surfaces.
-/
import Canon.Bordism.MarkedMorphismComp
import Canon.TopologicalTheories.ConformalBlocks.BergmanConnection
import Canon.TopologicalTheories.ConformalBlocks.Frame
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Image
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.Covector
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Union.DualLoop

/-!
# Forms carried by diffeomorphisms

A diffeomorphism of marked surfaces carries dual loops to dual loops and one-forms to one-forms
with the same periods; on curves which are images of one another holomorphic forms, normalised
forms of the second kind, projective connections and matrices of periods correspond.

## Main results

* `FarTopology.ConformalBlocks.IsDualLoop.image`: dual loops.
* `FarTopology.ConformalBlocks.PointedCurve.IsImage.isProjectiveConnectionSeries`: connections.
-/

open Set Filter Topology AlgebraicTopology BordismB BordismB.MarkedSurface
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks

variable {S T : MarkedSurface} {m : ℕ} {φ : Morphism.MarkedDiffeo S T}

/-- The pull-back of classes along a diffeomorphism of marked surfaces. -/
abbrev pullClass (φ : Morphism.MarkedDiffeo S T) :
    singularCohomologyB ℤ T.surface.carrier ℤ 1 →ₗ[ℤ]
      singularCohomologyB ℤ S.surface.carrier ℤ 1 :=
  singularCohomologyB.map ℤ ℤ 1 (⟨φ.1, φ.1.continuous⟩ : C(S.surface.carrier, T.surface.carrier))

/-- The pull-back along a diffeomorphism of marked surfaces and that along its inverse are
inverse to one another. -/
theorem pullClass_pullClass_symm (φ : Morphism.MarkedDiffeo S T)
    (a : singularCohomologyB ℤ S.surface.carrier ℤ 1) :
    pullClass φ (pullClass (⟨φ.1.symm, φ.2.symm⟩ : Morphism.MarkedDiffeo T S) a) = a := by
  refine (LinearMap.comp_apply (pullClass φ) (singularCohomologyB.map ℤ ℤ 1
      (⟨φ.1.symm, φ.1.symm.continuous⟩ : C(T.surface.carrier, S.surface.carrier))) a).symm.trans ?_
  rw [← singularCohomologyB.map_comp,
    show (⟨φ.1.symm, φ.1.symm.continuous⟩ : C(T.surface.carrier, S.surface.carrier)).comp
      ⟨φ.1, φ.1.continuous⟩ = ContinuousMap.id _ from
      ContinuousMap.ext φ.1.symm_apply_apply, singularCohomologyB.map_id]
  rfl

/-- **Dual loops go to dual loops.** -/
theorem IsDualLoop.image {a : singularCohomologyB ℤ S.surface.carrier ℤ 1}
    {a' : singularCohomologyB ℤ T.surface.carrier ℤ 1} (ha : pullClass φ a' = a)
    {γ : ℝ → S.surface.carrier} (h : IsDualLoop S.surface a γ) :
    IsDualLoop T.surface a' (φ.1 ∘ γ) := by
  obtain ⟨hs, hp, hc, hd⟩ := h
  refine ⟨φ.1.contMDiff.comp hs, hp.comp _, φ.1.continuous.comp hc, ?_⟩
  subst ha
  obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ a'
  obtain ⟨μ⟩ := FundamentalCycle.nonempty S.surface
  have hμ := μ.isFundamentalCycle
  rw [pullClass, singularCohomologyB.map_mk,
    ClosedOrientedManifold.isPoincareDual_mk_iff _ hμ] at hd
  refine (ClosedOrientedManifold.isPoincareDual_mk_iff (q := 1) (p := 1) (M := T.surface) α
    (hμ.push_diffeomorph φ.1 φ.2.1)).2 ?_
  have h₁ := ClosedOrientedManifold.singularChainBoundary_capChain_cocycle
    (singularCocycleMap ℤ ℤ 1
      (⟨φ.1, φ.1.continuous⟩ : C(S.surface.carrier, T.surface.carrier)) α) hμ
  have e := homologyMap_loopHomologyClass
    (⟨φ.1, φ.1.continuous⟩ : C(S.surface.carrier, T.surface.carrier)) ⟨γ, hc⟩
    (by simpa using (hp 0).symm)
  rw [hd] at e
  refine e.symm.trans ((homologyMap_cycleClass_symm _ _ h₁).trans ?_)
  rw [capChain_singularChainPush]
  rfl

/-- The one-form carried by a diffeomorphism. -/
def pushCovector (φ : Morphism.MarkedDiffeo S T) (η : CovectorField S.surface.carrier) :
    CovectorField T.surface.carrier :=
  fun y => (η (φ.1.symm y)).comp (mfderiv (𝓡 2) (𝓡 2) φ.1.symm y)

/-- A carried form on a carried vector is the form on the vector. -/
theorem pushCovector_mfderiv (η : CovectorField S.surface.carrier) (x : S.surface.carrier)
    (v : TangentSpace (𝓡 2) x) :
    pushCovector φ η (φ.1 x) (mfderiv (𝓡 2) (𝓡 2) φ.1 x v) = η x v := by
  have h := mfderiv_comp_apply (x := x) (φ.1.symm.mdifferentiable Morphism.infty_ne_zero (φ.1 x))
    (φ.1.mdifferentiable Morphism.infty_ne_zero x) v
  rw [show (φ.1.symm : T.surface.carrier → S.surface.carrier) ∘ φ.1 = id from
    funext φ.1.symm_apply_apply, mfderiv_id] at h
  show η (φ.1.symm (φ.1 x)) _ = _
  erw [← h]
  rw [φ.1.symm_apply_apply]
  rfl

/-- **The periods of a carried form are the periods of the form.** -/
theorem pathIntegral_pushCovector (η : CovectorField S.surface.carrier) {γ : ℝ → S.surface.carrier}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ) :
    pathIntegral (pushCovector φ η) (φ.1 ∘ γ) = pathIntegral η γ := by
  refine intervalIntegral.integral_congr fun t _ => ?_
  exact (congrArg (pushCovector φ η (φ.1 (γ t))) (mfderiv_comp_apply (x := t)
    (φ.1.mdifferentiable Morphism.infty_ne_zero _) (hγ.mdifferentiableAt (by simp)) _)).trans
      (pushCovector_mfderiv η _ _)

/-- The carried form of a zero periods form has zero periods against the carried subgroup. -/
theorem HasZeroPeriods.image {η : CovectorField S.surface.carrier} {U : Set S.surface.carrier}
    {L : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)}
    (h : HasZeroPeriods S.surface η U L) :
    HasZeroPeriods T.surface (pushCovector φ η) (φ.1.symm ⁻¹' U)
      (Morphism.push (Quot.mk _ φ) L) := by
  intro a' ha' δ hδ hr
  have hγ : IsDualLoop S.surface (pullClass φ a') (φ.1.symm ∘ δ) :=
    IsDualLoop.image (φ := ⟨φ.1.symm, φ.2.symm⟩) (pullClass_pullClass_symm
      (⟨φ.1.symm, φ.2.symm⟩ : Morphism.MarkedDiffeo T S) a') hδ
  have e : φ.1 ∘ (φ.1.symm ∘ δ) = δ := funext fun t => φ.1.apply_symm_apply (δ t)
  rw [← e, pathIntegral_pushCovector η hγ.1]
  refine h _ ha' _ hγ ?_
  rintro _ ⟨t, rfl⟩
  exact hr (mem_range_self t)

namespace PointedCurve.IsImage

variable {c : PointedCurve S m} {c' : PointedCurve T m}

/-- The carried form of a holomorphic form is holomorphic on an image. -/
theorem isHolomorphicFormOn (h : IsImage φ c c') {η : CovectorField S.surface.carrier}
    {U : Set S.surface.carrier}
    (hη : letI := c.complexStructure.chartedSpace; IsHolomorphicFormOn η U) :
    letI := c'.complexStructure.chartedSpace
    IsHolomorphicFormOn (pushCovector φ η) (φ.1.symm ⁻¹' U) := by
  intro e he
  let e' : OpenPartialHomeomorph c'.complexStructure.Curve ℂ := e
  have he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω c'.complexStructure.Curve := he
  let e₀ : OpenPartialHomeomorph c.complexStructure.Curve ℂ :=
    h.biholomorph.toHomeomorph.transOpenPartialHomeomorph e'
  have he₀ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω c.complexStructure.Curve := by
    refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
    · exact (contMDiffOn_of_mem_maximalAtlas he').comp
        h.biholomorph.contMDiff.contMDiffOn fun y hy => hy
    · exact h.biholomorph.symm.contMDiff.comp_contMDiffOn
        (contMDiffOn_symm_of_mem_maximalAtlas he')
  obtain ⟨f, hf, hfe⟩ := hη e₀ he₀
  refine ⟨f, hf.mono ?_, fun y hy v => ?_⟩
  · rintro _ ⟨y, ⟨hy, hyU⟩, rfl⟩
    refine ⟨φ.1.symm y, ⟨?_, hyU⟩, ?_⟩
    · show φ.1 (φ.1.symm y) ∈ e.source
      rwa [φ.1.apply_symm_apply]
    · show e (φ.1 (φ.1.symm y)) = e y
      rw [φ.1.apply_symm_apply]
  · have hy₀ : φ.1 (φ.1.symm y) ∈ e.source := by rw [φ.1.apply_symm_apply]; exact hy.1
    refine (hfe (φ.1.symm y) ⟨hy₀, hy.2⟩ _).trans ?_
    have e1 : (e₀ : S.surface.carrier → ℂ) (φ.1.symm y) = e y :=
      congrArg e (φ.1.apply_symm_apply y)
    refine congrArg₂ (· * ·) (congrArg f e1) ?_
    have hd : MDifferentiableAt (M := S.surface.carrier) (𝓡 2) 𝓘(ℝ, ℂ)
        (e₀ : S.surface.carrier → ℂ) (φ.1.symm y) :=
      ((contMDiffOn_of_mem_maximalAtlas_curve c.complexStructure he₀).contMDiffAt
        (e₀.open_source.mem_nhds hy₀)).mdifferentiableAt (by simp)
    refine (mfderiv_comp_apply (x := y) (g := (e₀ : S.surface.carrier → ℂ)) (f := φ.1.symm) hd
      (φ.1.symm.mdifferentiable Morphism.infty_ne_zero y) v).symm.trans ?_
    exact congrArg (fun g : T.surface.carrier → ℂ => coordinateDifferential g y v)
      (funext fun z => congrArg e (φ.1.apply_symm_apply z))

/-- The carried forms of holomorphic forms are holomorphic forms of an image. -/
theorem mem_holomorphicForms (h : IsImage φ c c') {η : CovectorField S.surface.carrier}
    (hη : letI := c.complexStructure.chartedSpace; η ∈ holomorphicForms S.surface.carrier) :
    letI := c'.complexStructure.chartedSpace
    pushCovector φ η ∈ holomorphicForms T.surface.carrier :=
  h.isHolomorphicFormOn (U := univ) hη

/-- **Normalised forms of the second kind are carried to such forms**, at corresponding
points. -/
theorem isProjectiveConnectionSeries (h : IsImage φ c c') (i : PointIndex S m)
    {L : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)} {s : LaurentSeries ℂ}
    (hs : letI := c.complexStructure.chartedSpace
      IsProjectiveConnectionSeries S.surface L (c.point i) (c.insertion.coord i) s) :
    letI := c'.complexStructure.chartedSpace
    IsProjectiveConnectionSeries T.surface (Morphism.push (Quot.mk _ φ) L)
      (c'.point (indexEquiv φ m i)) (c'.insertion.coord (indexEquiv φ m i)) s := by
  obtain ⟨-, η, co, hη, hneg, hco⟩ := hs
  refine ⟨c'.insertion.2 _, fun k => pushCovector φ (η k), co, fun k => ?_, hneg, hco⟩
  obtain ⟨hhol, hper, hc, f, hexp, hf⟩ := hη k
  have hset : φ.1.symm ⁻¹' {c.point i}ᶜ = {c'.point (indexEquiv φ m i)}ᶜ := by
    ext y
    rw [h.point_eq]
    exact not_congr ⟨fun e => (φ.1.apply_symm_apply y).symm.trans (congrArg φ.1 e),
      fun e => (congrArg φ.1.symm e).trans (φ.1.symm_apply_apply _)⟩
  refine ⟨hset ▸ h.isHolomorphicFormOn hhol, hset ▸ hper.image, hc, ?_⟩
  obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 ((h.coord_eventuallyEq i).and
    ((c.insertion.coord i).open_source.mem_nhds (c.insertion.2 i).2.1))
  let := c'.complexStructure.chartedSpace
  obtain ⟨g, hg, hge⟩ := h.isHolomorphicFormOn hhol (c'.insertion.coord (indexEquiv φ m i))
    (c'.insertion.2 _).1
  refine ⟨g, ?_, fun y hy => hge y ⟨hy.1, fun e => hy.2 ?_⟩⟩
  · set ξ := c.insertion.coord i
    obtain ⟨hA, hsrc, h0⟩ := c.insertion.2 i
    have ht : ξ.target ∈ 𝓝 (0 : ℂ) := h0 ▸ ξ.open_target.mem_nhds (ξ.map_source hsrc)
    have hlim : Tendsto ξ.symm (𝓝 0) (𝓝 (c.point i)) := by
      have := (ξ.continuousAt_symm (ξ.map_source hsrc)).tendsto
      rwa [ξ.left_inv hsrc, h0] at this
    obtain ⟨-, hs', h0'⟩ := c'.insertion.2 (indexEquiv φ m i)
    have hlim' : ∀ᶠ z in 𝓝 (0 : ℂ),
        φ.1 (ξ.symm z) ∈ (c'.insertion.coord (indexEquiv φ m i)).source := by
      refine ((φ.1.continuous.tendsto _).comp hlim).eventually ?_
      rw [← h.point_eq]
      exact (c'.insertion.coord _).open_source.mem_nhds hs'
    filter_upwards [hexp, mem_nhdsWithin_of_mem_nhds ht, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds hlim',
      mem_nhdsWithin_of_mem_nhds (hlim.eventually (hOo.mem_nhds hxO))]
      with z hz hzt hz0 hz' hzO
    set y := ξ.symm z
    have hy : y ∈ ξ.source := ξ.map_target hzt
    have hyz : ξ y = z := ξ.right_inv hzt
    have hne : y ≠ c.point i := fun e => hz0 (hyz.symm.trans ((congrArg ξ e).trans h0))
    have hz1 : c'.insertion.coord (indexEquiv φ m i) (φ.1 y) = z :=
      (hO y hzO).1.trans hyz
    obtain ⟨v, hv⟩ := @HasRegularCharts.exists_eq_one _ _ _ c.complexStructure.chartedSpace
      c.complexStructure.isRiemannSurface c.complexStructure.hasRegularCharts ξ hA y hy
    have hmem : φ.1.symm (φ.1 y) ∈ ({c.point i}ᶜ : Set S.surface.carrier) := by
      exact fun e => hne ((φ.1.symm_apply_apply y).symm.trans e)
    have key := hge (φ.1 y) ⟨hz', hmem⟩ (mfderiv (𝓡 2) (𝓡 2) φ.1 y v)
    have key' : f z = g z * coordinateDifferential (c'.coord (indexEquiv φ m i)) (φ.1 y)
        (mfderiv (𝓡 2) (𝓡 2) φ.1 y v) := by
      refine ((hf y ⟨hy, hne⟩ v).trans ?_).symm.trans
        (((pushCovector_mfderiv (φ := φ) (η k) y v).symm.trans key).trans ?_)
      · exact (congrArg₂ (· * ·) (congrArg f hyz) hv).trans (mul_one _)
      · exact congrArg (fun w => g w * _) hz1
    have hd : coordinateDifferential (c'.coord (indexEquiv φ m i)) (φ.1 y)
        (mfderiv (𝓡 2) (𝓡 2) φ.1 y v) = 1 := by
      refine (mfderiv_comp_apply (x := y) (g := c'.coord (indexEquiv φ m i)) (f := φ.1)
        (((c'.contMDiffOn_coord _).contMDiffAt ((c'.insertion.coord _).open_source.mem_nhds
          hz')).mdifferentiableAt (by simp))
        (φ.1.mdifferentiable Morphism.infty_ne_zero y) v).symm.trans (Eq.trans ?_ hv)
      exact DFunLike.congr_fun (Filter.EventuallyEq.mfderiv_eq (I := 𝓡 2) (I' := 𝓘(ℝ, ℂ))
        (f₁ := c'.coord (indexEquiv φ m i) ∘ φ.1) (f := c.coord i)
        (show c'.coord (indexEquiv φ m i) ∘ φ.1 =ᶠ[𝓝 (y : S.surface.carrier)] c.coord i from
          mem_of_superset (hOo.mem_nhds hzO) fun w hw => (hO w hw).1)) v
    rw [show coordinateDifferential (c'.coord (indexEquiv φ m i)) (φ.1 y)
      (mfderiv (𝓡 2) (𝓡 2) φ.1 y v) = 1 from hd, mul_one] at key'
    rwa [← key']
  · show y = _
    exact (φ.1.apply_symm_apply y).symm.trans
      ((congrArg φ.1 (show φ.1.symm y = c.point i from e)).trans (h.point_eq i).symm)

/-- **Matrices of periods are the same on an image**, for the carried subgroups. -/
theorem isPeriodRatio (h : IsImage φ c c')
    {L L' : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)} {n : ℕ}
    {R : Matrix (Fin n) (Fin n) ℂ}
    (hR : letI := c.complexStructure.chartedSpace; IsPeriodRatio S.surface L L' R) :
    letI := c'.complexStructure.chartedSpace
    IsPeriodRatio T.surface (Morphism.push (Quot.mk _ φ) L) (Morphism.push (Quot.mk _ φ) L') R := by
  obtain ⟨a, b, γ, δ, om, hai, has, hbi, hbs, hloop, hom, hper⟩ := hR
  set ψ : Morphism.MarkedDiffeo T S := ⟨φ.1.symm, φ.2.symm⟩
  let e : singularCohomologyB ℤ S.surface.carrier ℤ 1 ≃ₗ[ℤ]
      singularCohomologyB ℤ T.surface.carrier ℤ 1 :=
    LinearEquiv.ofLinearMap (pullClass ψ) (pullClass φ)
      (LinearMap.ext fun x => pullClass_pullClass_symm ψ x)
      (LinearMap.ext fun x => pullClass_pullClass_symm φ x)
  have hspan : ∀ {M : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)}
      {u : Fin n → singularCohomologyB ℤ S.surface.carrier ℤ 1},
      Submodule.span ℤ (Set.range u) = M →
        Submodule.span ℤ (Set.range fun k => e (u k)) = Morphism.push (Quot.mk _ φ) M := by
    intro M u hu
    rw [show Set.range (fun k => e (u k)) = e '' Set.range u from Set.range_comp e u,
      ← LinearEquiv.coe_coe, ← Submodule.map_span, hu]
    exact Submodule.map_equiv_eq_comap_symm e M
  refine ⟨fun k => e (a k), fun k => e (b k), fun k => φ.1 ∘ γ k, fun k => φ.1 ∘ δ k,
    fun k => pushCovector φ (om k), hai.map' _ e.ker, hspan has, hbi.map' _ e.ker, hspan hbs,
    fun k => ⟨(hloop k).1.image (pullClass_pullClass_symm φ _),
      (hloop k).2.image (pullClass_pullClass_symm φ _)⟩,
    fun k => h.mem_holomorphicForms (hom k), fun k l => ?_⟩
  exact ⟨(pathIntegral_pushCovector _ (hloop k).1.1).trans (hper k l).1,
    (hper k l).2.trans (pathIntegral_pushCovector _ (hloop k).2.1).symm⟩

end PointedCurve.IsImage

end FarTopology.ConformalBlocks

end
