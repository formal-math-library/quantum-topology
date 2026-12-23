import Canon.Lemmas.MicrolocalSheaf.Assembly.DerivedStalk
import Canon.Lemmas.MicrolocalSheaf.Estimates.HalfLine
import Canon.Lemmas.MicrolocalSheaf.Manifold.ChartEmbedding
import Canon.Lemmas.MicrolocalSheaf.Manifold.ProjectionModel

/-!
# The micro-support of an inverse image on the product with the line

For a bounded below object `F` on a manifold `N` the covectors `(x, t; ξ, τ)` in the micro-support
of its inverse image on `N × ℝ` are those with `τ = 0` and `(x, ξ)` in the micro-support of `F`.

## Main results

* `TopCat.CohomologicalSystem.restrictionAcyclicAt_of_pullback`.
* `MicrolocalSheaf.mem_microSupport_derivedInverseImage_projMap_iff`.
-/

universe v w u

open CategoryTheory Limits TopologicalSpace Set Filter Topology
open TopCat.SheafComplex TopCat.CohomologicalSystem TopCat.Sheaf.Microlocal
open Microlocal.Estimates
open scoped Manifold

noncomputable section

namespace TopCat.CohomologicalSystem

variable {X : Type u} [TopologicalSpace X] {A : CohomologicalSystem.{w} X}
  {B : CohomologicalSystem.{v} (X × ℝ)} {φ : Comparison A B ContinuousMap.fst}

/-- Acyclicity of restriction at a point of the product descends to the base. -/
theorem restrictionAcyclicAt_of_pullback (hφ : φ.IsFibrewiseBijective ⊤ ⊤) {Ω : Opens X} {x : X}
    {t : ℝ} (h : B.RestrictionAcyclicAt (Opens.comap ContinuousMap.fst Ω) (x, t)) :
    A.RestrictionAcyclicAt Ω x := by
  intro i U hxU
  -- a product of a neighbourhood with an interval inside a given neighbourhood
  have hbox : ∀ W : Opens (X × ℝ), (x, t) ∈ W → ∃ (U' : Opens X) (D : Opens (X × ℝ)),
      x ∈ U' ∧ (x, t) ∈ D ∧ D ≤ W ∧ D ≤ Opens.comap ContinuousMap.fst U' ∧
        (∀ z ∈ U', ∃ s, (z, s) ∈ D) ∧ ∀ z, {s | (z, s) ∈ D}.OrdConnected := by
    intro W hW
    obtain ⟨U', L, hU', hL, hxU', htL, hUL⟩ := isOpen_prod_iff.1 W.2 x t hW
    obtain ⟨ε, hε, hεL⟩ := Metric.isOpen_iff.1 hL t htL
    refine ⟨⟨U', hU'⟩, ⟨U' ×ˢ Metric.ball t ε, hU'.prod Metric.isOpen_ball⟩, hxU',
      ⟨hxU', Metric.mem_ball_self hε⟩, fun p hp => hUL ⟨hp.1, hεL hp.2⟩, fun p hp => hp.1,
      fun z hz => ⟨t, hz, Metric.mem_ball_self hε⟩, fun z => ⟨fun a ha b hb c hc => ?_⟩⟩
    exact ⟨ha.1, (convex_ball t ε).ordConnected.out ha.2 hb.2 hc⟩
  refine ⟨fun a ha => ?_, fun b => ?_⟩
  · obtain ⟨W, hW, hxW, hres⟩ := (h i (Opens.comap ContinuousMap.fst U) hxU).1
      (B.res i inf_le_left (φ.app i U (A.res i (le_inf le_rfl le_top) a))) (by
        have h0 := congrArg (φ.app i (U ⊓ ⊤ ⊓ Ω)) ha
        rw [φ.app_res, map_zero] at h0
        rw [B.res_res, φ.app_res, B.res_res]
        have h1 := congrArg (B.res i (show Opens.comap ContinuousMap.fst U ⊓ ⊤ ⊓
          Opens.comap ContinuousMap.fst Ω ≤ Opens.comap ContinuousMap.fst (U ⊓ ⊤ ⊓ Ω) from
            fun p hp => ⟨⟨hp.1.1, True.intro⟩, hp.2⟩)) h0
        rwa [B.res_res, map_zero] at h1)
    obtain ⟨U', D, hxU', -, hDW, hDU', hne, hord⟩ := hbox W hxW
    have hle : U' ≤ U := fun z hz => by
      obtain ⟨s, hs⟩ := hne z hz
      exact hW (hDW hs)
    refine ⟨U', hle, hxU', ?_⟩
    have hinj := (hφ i U' le_top D hDU' le_top hne hord).injective
      (a₁ := A.res i (le_inf hle le_top) a) (a₂ := 0) (by
        have h2 := congrArg (B.res i (show D ≤ W ⊓ ⊤ from le_inf hDW le_top)) hres
        rw [B.res_res, B.res_res, map_zero, φ.app_res, B.res_res] at h2
        simp only [φ.app_res, B.res_res, map_zero]
        exact h2)
    exact (A.res_res i (inf_le_left : U' ⊓ ⊤ ≤ U') (le_inf hle le_top) a).symm.trans
      ((congrArg _ hinj).trans (map_zero _))
  · obtain ⟨W, hW, hxW, a, ha⟩ := (h i (Opens.comap ContinuousMap.fst U) hxU).2
      (B.res i (show Opens.comap ContinuousMap.fst U ⊓ ⊤ ⊓ Opens.comap ContinuousMap.fst Ω ≤
        Opens.comap ContinuousMap.fst (U ⊓ ⊤ ⊓ Ω) from fun p hp => ⟨⟨hp.1.1, True.intro⟩, hp.2⟩)
          (φ.app i (U ⊓ ⊤ ⊓ Ω) b))
    obtain ⟨U', D, hxU', -, hDW, hDU', hne, hord⟩ := hbox W hxW
    have hle : U' ≤ U := fun z hz => by
      obtain ⟨s, hs⟩ := hne z hz
      exact hW (hDW hs)
    obtain ⟨c, hc⟩ := (hφ i U' le_top D hDU' le_top hne hord).surjective
      (B.res i (show D ≤ W ⊓ ⊤ from le_inf hDW le_top) a)
    refine ⟨U', hle, hxU', A.res i inf_le_left c, ?_⟩
    have hsub : D ⊓ Opens.comap ContinuousMap.fst Ω ≤
        Opens.comap ContinuousMap.fst (U' ⊓ ⊤ ⊓ Ω) := fun p hp => ⟨⟨hDU' hp.1, True.intro⟩, hp.2⟩
    refine (hφ i (U' ⊓ ⊤ ⊓ Ω) le_top (D ⊓ Opens.comap ContinuousMap.fst Ω) hsub le_top
      (fun z hz => (hne z hz.1.1).imp fun s hs => ⟨hs, hz.2⟩) fun z => ⟨fun p hp q hq s hs =>
        ⟨(hord z).out hp.1 hq.1 hs, hp.2⟩⟩).injective ?_
    simp only [φ.app_res, B.res_res]
    have h3 := congrArg (B.res i (show D ⊓ Opens.comap ContinuousMap.fst Ω ≤
      W ⊓ ⊤ ⊓ Opens.comap ContinuousMap.fst Ω from inf_le_inf_right _ (le_inf hDW le_top))) ha
    have h4 := congrArg (B.res i (inf_le_left : D ⊓ Opens.comap ContinuousMap.fst Ω ≤ D)) hc
    simp only [B.res_res] at h3 h4
    exact h4.trans h3

end TopCat.CohomologicalSystem

namespace MicrolocalSheaf

variable {k : Type u} [Ring k]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

section Model

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A covector of a sheaf on a normed space gives one of its inverse image on the product with the
line. -/
theorem mem_microSupport_inverseImage_line
    {F : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of V))} {a : ℤ} (hF : F.IsGE a)
    {x : V} {t : ℝ} {ξ : V →L[ℝ] ℝ}
    (h : (modelCovectorHomeomorph V).symm (x, ξ) ∈ microSupport 𝓘(ℝ, V) F) :
    (modelCovectorHomeomorph (V × ℝ)).symm
        ((x, t), ξ.comp (ContinuousLinearMap.fst ℝ V ℝ)) ∈
      microSupport 𝓘(ℝ, V × ℝ) ((derivedInverseImage k (projMap V)).obj F) := by
  by_contra hno
  obtain ⟨A, n, hA, hAi, hAK, ⟨eA⟩⟩ := exists_injective_complex ⟨F, a, hF⟩
  obtain ⟨J, m, u, hJ, hJi, hJK, hu⟩ := exists_projection_model hA
  have hflA : ∀ i, (A.X i).IsFlasque := fun i => isFlasque_of_injective (A.X i)
  have hflJ : ∀ i, (J.X i).IsFlasque := fun i => isFlasque_of_injective (J.X i)
  have : IsIso (DerivedCategory.Q.map ((projComplexAdjunction.homEquiv A J).symm u)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 hu
  let e : (derivedInverseImage k (projMap V)).obj F ≅ DerivedCategory.Q.obj J :=
    (derivedInverseImage k (projMap V)).mapIso eA.symm ≪≫
      (TopCat.Sheaf.pullback (ModuleCat.{u} k) (projMap V)).mapDerivedCategoryFactors.app A ≪≫
        asIso (DerivedCategory.Q.map ((projComplexAdjunction.homEquiv A J).symm u))
  let up : V × (V →L[ℝ] ℝ) → (V × ℝ) × (V × ℝ →L[ℝ] ℝ) := fun p =>
    ((p.1, t), p.2.comp (ContinuousLinearMap.fst ℝ V ℝ))
  have hup : Continuous up :=
    (continuous_fst.prodMk continuous_const).prodMk (continuous_snd.clm_comp continuous_const)
  let C : Set (V × (V →L[ℝ] ℝ)) := up ⁻¹' microSupportCompl (DerivedCategory.Q.obj J)
  rw [microSupport_congr e] at hno
  have eA' : DerivedCategory.Q.obj A ≅ F := eA
  rw [← microSupport_congr eA'] at h
  refine notMem_microSupport_of_isNonCharacteristic hA (C := C) ?_
    (p := (modelCovectorHomeomorph V).symm (x, ξ))
    (((isOpen_microSupportCompl (DerivedCategory.Q.obj J)).preimage hup).mem_nhds ?_) h
  · intro O ψ hψ y hy hψy hd
    refine restrictionAcyclicAt_of_pullback (t := t)
      (isFibrewiseBijective_projection hflA hA hflJ hJ hu) ?_
    have hψ' : ContDiffOn ℝ 1 (ψ ∘ Prod.fst)
        ((Opens.comap ContinuousMap.fst O : Opens (V × ℝ)) : Set (V × ℝ)) :=
      hψ.comp (s := Prod.fst ⁻¹' (O : Set V)) contDiff_fst.contDiffOn fun _ hz => hz
    have hd' : fderiv ℝ (ψ ∘ Prod.fst) (y, t) =
        (fderiv ℝ ψ y).comp (ContinuousLinearMap.fst ℝ V ℝ) := by
      rw [fderiv_comp _ (((hψ.differentiableOn one_ne_zero).differentiableAt
        (O.isOpen.mem_nhds hy))) differentiableAt_fst, fderiv_fst]
    have hbelow : below (Opens.comap ContinuousMap.fst O : Opens (V × ℝ)) (ψ ∘ Prod.fst) =
        Opens.comap (ContinuousMap.fst : C(V × ℝ, V)) (below O ψ) := by
      rw [below_eq hψ.continuousOn, below_eq hψ'.continuousOn]
      rfl
    rw [← hbelow]
    exact isNonCharacteristic_sectionsSystem hJ _ _ hψ' (y, t) hy hψy (by rw [hd']; exact hd)
  · rw [Homeomorph.apply_symm_apply]
    exact hno

/-- The micro-support of an inverse image on the product of a normed space with the line. -/
theorem mem_microSupport_projMap_iff_of_model
    {F : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of V))} {a : ℤ} (hF : F.IsGE a)
    (q : Manifold.CotangentBundle 𝓘(ℝ, V × ℝ) (V × ℝ)) :
    q ∈ microSupport 𝓘(ℝ, V × ℝ) ((derivedInverseImage k (projMap V)).obj F) ↔
      (q.2 : V × ℝ →L[ℝ] ℝ) (0, 1) = 0 ∧
        (modelCovectorHomeomorph V).symm
            (q.proj.1, (q.2 : V × ℝ →L[ℝ] ℝ).comp (ContinuousLinearMap.inl ℝ V ℝ)) ∈
          microSupport 𝓘(ℝ, V) F := by
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := microSupport_inverseImage_line (E := V) ⟨F, a, hF⟩ h
    exact ⟨h₂, h₁⟩
  · rintro ⟨h₁, h₂⟩
    have h₃ := mem_microSupport_inverseImage_line hF (t := q.proj.2) h₂
    suffices hq : q = (modelCovectorHomeomorph (V × ℝ)).symm ((q.proj.1, q.proj.2),
        ((q.2 : V × ℝ →L[ℝ] ℝ).comp (ContinuousLinearMap.inl ℝ V ℝ)).comp
          (ContinuousLinearMap.fst ℝ V ℝ)) by
      rw [hq]
      exact h₃
    have key : ∀ η : V × ℝ →L[ℝ] ℝ, η (0, 1) = 0 →
        η = (η.comp (ContinuousLinearMap.inl ℝ V ℝ)).comp (ContinuousLinearMap.fst ℝ V ℝ) :=
      fun η h => ContinuousLinearMap.ext fun v => by
        show η v = η (v.1, 0)
        conv_lhs => rw [show v = (v.1, 0) + v.2 • ((0 : V), (1 : ℝ)) by simp, map_add, map_smul, h,
          smul_zero, add_zero]
    exact cotangent_ext rfl (key q.2 h₁)

end Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type u} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]

/-- The covector of `N` given by a covector of `N × ℝ` along `N`. -/
def lineBasePart (q : Manifold.CotangentBundle (I.prod 𝓘(ℝ, ℝ)) (N × ℝ)) :
    Manifold.CotangentBundle I N :=
  ⟨q.proj.1, (q.2 : E × ℝ →L[ℝ] ℝ).comp (ContinuousLinearMap.inl ℝ E ℝ)⟩

/-- The micro-support of an inverse image on the product with the line. -/
theorem mem_microSupport_derivedInverseImage_projMap_iff
    {F : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of N))} {a : ℤ} (hF : F.IsGE a)
    (q : Manifold.CotangentBundle (I.prod 𝓘(ℝ, ℝ)) (N × ℝ)) :
    q ∈ microSupport (I.prod 𝓘(ℝ, ℝ)) ((derivedInverseImage k (projMap N)).obj F) ↔
      (q.2 : E × ℝ →L[ℝ] ℝ) (0, 1) = 0 ∧ lineBasePart q ∈ microSupport I F := by
  obtain ⟨g, r, hg, hgs, hr, hrg, v₀, hv₀⟩ := exists_chartEmbedding (I := I)
    (ContinuousLinearEquiv.ofFinrankEq
      (by rw [finrank_euclideanSpace, Fintype.card_ulift, Fintype.card_fin]) :
        EuclideanSpace ℝ (ULift.{u} (Fin (Module.finrank ℝ E))) ≃L[ℝ] E) q.proj.1
  let V := EuclideanSpace ℝ (ULift.{u} (Fin (Module.finrank ℝ E)))
  let G : TopCat.of V ⟶ TopCat.of N := TopCat.ofHom g
  let j : TopCat.of (V × ℝ) ⟶ TopCat.of (N × ℝ) :=
    TopCat.ofHom ⟨Prod.map g id, g.continuous.prodMap continuous_id⟩
  have hj : IsOpenEmbedding j := hg.prodMap IsOpenEmbedding.id
  have hdg : MDifferentiableAt 𝓘(ℝ, V) I g v₀ := hgs.mdifferentiable one_ne_zero _
  have hdr : ContMDiffAt I 𝓘(ℝ, V) 1 r (g v₀) :=
    hr.contMDiffAt (hg.isOpen_range.mem_nhds (mem_range_self _))
  have hgr : ∀ᶠ y in 𝓝 (g v₀), g (r y) = y := by
    filter_upwards [hg.isOpen_range.mem_nhds (mem_range_self v₀)]
    rintro _ ⟨v, rfl⟩
    rw [hrg]
  let q' : Manifold.CotangentBundle 𝓘(ℝ, V × ℝ) (V × ℝ) :=
    ⟨(v₀, q.proj.2), (q.2 : E × ℝ →L[ℝ] ℝ).comp
      (mfderiv 𝓘(ℝ, V × ℝ) (I.prod 𝓘(ℝ, ℝ)) (Prod.map g id) (v₀, q.proj.2) :
        V × ℝ →L[ℝ] E × ℝ)⟩
  let p' : Manifold.CotangentBundle 𝓘(ℝ, V) V :=
    ⟨v₀, ((lineBasePart q).2 : E →L[ℝ] ℝ).comp (mfderiv 𝓘(ℝ, V) I g v₀ : V →L[ℝ] E)⟩
  have hjd : MDifferentiableAt 𝓘(ℝ, V × ℝ) (I.prod 𝓘(ℝ, ℝ)) (Prod.map g id) (v₀, q.proj.2) :=
    (contMDiff_prodMap_id hgs).mdifferentiable one_ne_zero _
  have hback : covectorTransport 𝓘(ℝ, V) I g r p' = lineBasePart q := by
    have h := covectorTransport_covectorTransport (I := I) (I' := 𝓘(ℝ, V)) (g := r) (r := g)
      (p := lineBasePart q) (show MDifferentiableAt I 𝓘(ℝ, V) r q.proj.1 from
        hv₀ ▸ hdr.mdifferentiableAt one_ne_zero)
      (show MDifferentiableAt 𝓘(ℝ, V) I g (r q.proj.1) by rw [← hv₀, hrg]; exact hdg)
      (show ∀ᶠ y in 𝓝 q.proj.1, g (r y) = y from hv₀ ▸ hgr)
    convert h using 2
    exact cotangent_ext (show v₀ = r q.proj.1 by rw [← hv₀, hrg]) (by
      show ((lineBasePart q).2 : E →L[ℝ] ℝ).comp (mfderiv 𝓘(ℝ, V) I g v₀ : V →L[ℝ] E) =
        ((lineBasePart q).2 : E →L[ℝ] ℝ).comp (mfderiv 𝓘(ℝ, V) I g (r q.proj.1) : V →L[ℝ] E)
      rw [← hv₀, hrg])
  have hback' : covectorTransport 𝓘(ℝ, V × ℝ) (I.prod 𝓘(ℝ, ℝ)) j (Prod.map r id) q' = q := by
    have hq : q.proj = (g v₀, q.proj.2) := Prod.ext hv₀.symm rfl
    have h := covectorTransport_covectorTransport (I := I.prod 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, V × ℝ))
      (g := Prod.map r id) (r := j) (p := q)
      (show MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, V × ℝ) (Prod.map r id) q.proj by
        rw [hq]
        exact ((contMDiffOn_prodMap_id hr).contMDiffAt
          ((hg.isOpen_range.preimage continuous_fst).mem_nhds (mem_range_self _))).mdifferentiableAt
            one_ne_zero)
      (show MDifferentiableAt 𝓘(ℝ, V × ℝ) (I.prod 𝓘(ℝ, ℝ)) (Prod.map g id)
          (r q.proj.1, q.proj.2) by rw [← hv₀, hrg]; exact hjd)
      (show ∀ᶠ y in 𝓝 q.proj, Prod.map g id (Prod.map r id y) = y by
        rw [hq]
        filter_upwards [(hg.isOpen_range.preimage continuous_fst).mem_nhds
          (show (g v₀, q.proj.2) ∈ Prod.fst ⁻¹' range g from mem_range_self _)] with y hy
        obtain ⟨v, hv⟩ := hy
        exact Prod.ext (by simp [← hv, hrg]) rfl)
    convert h using 2
    exact cotangent_ext (show (v₀, q.proj.2) = (r q.proj.1, q.proj.2) by rw [← hv₀, hrg]) (by
      show (q.2 : E × ℝ →L[ℝ] ℝ).comp (mfderiv 𝓘(ℝ, V × ℝ) (I.prod 𝓘(ℝ, ℝ)) (Prod.map g id)
          (v₀, q.proj.2) : V × ℝ →L[ℝ] E × ℝ) = (q.2 : E × ℝ →L[ℝ] ℝ).comp
            (mfderiv 𝓘(ℝ, V × ℝ) (I.prod 𝓘(ℝ, ℝ)) (Prod.map g id) (r q.proj.1, q.proj.2) :
              V × ℝ →L[ℝ] E × ℝ)
      rw [← hv₀, hrg])
  have hGF : ((derivedInverseImage k G).obj F).IsGE a := by
    obtain ⟨K, _, ⟨eK⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isGE F a
    have : CochainComplex.IsStrictlyGE (((TopCat.Sheaf.pullback (ModuleCat.{u} k)
        G).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) a := inferInstance
    have : DerivedCategory.TStructure.t.IsGE (DerivedCategory.Q.obj
        (((TopCat.Sheaf.pullback (ModuleCat.{u} k) G).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K)) a :=
      inferInstanceAs ((DerivedCategory.Q.obj _).IsGE a)
    exact DerivedCategory.TStructure.t.isGE_of_iso (X := DerivedCategory.Q.obj
        (((TopCat.Sheaf.pullback (ModuleCat.{u} k) G).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K))
      (((TopCat.Sheaf.pullback (ModuleCat.{u} k) G).mapDerivedCategoryFactors.app K).symm ≪≫
        (derivedInverseImage k G).mapIso eK.symm) a
  have hsq : j ≫ projMap N = projMap V ≫ G := rfl
  have h1 := mem_microSupport_derivedInverseImage_iff (I := 𝓘(ℝ, V × ℝ)) (I' := I.prod 𝓘(ℝ, ℝ))
    (g := Prod.map g id) (r := Prod.map r id) hj (contMDiff_prodMap_id hgs)
    ((contMDiffOn_prodMap_id hr).mono fun z ⟨w, hw⟩ => ⟨w.1, congrArg Prod.fst hw⟩)
    (fun w => Prod.ext (hrg _) rfl) ((derivedInverseImage k (projMap N)).obj F) q'
  rw [show covectorTransport 𝓘(ℝ, V × ℝ) (I.prod 𝓘(ℝ, ℝ)) (Prod.map g id) (Prod.map r id) q' = q
    from hback'] at h1
  have h2 : microSupport 𝓘(ℝ, V × ℝ)
      ((derivedInverseImage k j).obj ((derivedInverseImage k (projMap N)).obj F)) =
      microSupport 𝓘(ℝ, V × ℝ)
        ((derivedInverseImage k (projMap V)).obj ((derivedInverseImage k G).obj F)) :=
    microSupport_congr ((derivedPullbackSquareIso hsq).app F)
  refine h1.symm.trans ((Set.ext_iff.1 h2 q').trans
    ((mem_microSupport_projMap_iff_of_model hGF q').trans (and_congr ?_ ?_)))
  · show (q.2 : E × ℝ →L[ℝ] ℝ) ((mfderiv 𝓘(ℝ, V × ℝ) (I.prod 𝓘(ℝ, ℝ)) (Prod.map g id)
      (v₀, q.proj.2) : V × ℝ →L[ℝ] E × ℝ) (0, 1)) = 0 ↔ _
    rw [mfderiv_prodMap_id_apply' (p := (v₀, q.proj.2)) hdg]
    erw [map_zero]
    exact Iff.rfl
  · rw [← hback, ← mem_microSupport_derivedInverseImage_iff hg hgs hr hrg F p']
    refine iff_of_eq (congrArg (· ∈ _) (cotangent_ext rfl (ContinuousLinearMap.ext fun v => ?_)))
    show (q.2 : E × ℝ →L[ℝ] ℝ) ((mfderiv 𝓘(ℝ, V × ℝ) (I.prod 𝓘(ℝ, ℝ)) (Prod.map g id)
      (v₀, q.proj.2) : V × ℝ →L[ℝ] E × ℝ) (v, 0)) =
        (q.2 : E × ℝ →L[ℝ] ℝ) ((mfderiv 𝓘(ℝ, V) I g v₀ : V →L[ℝ] E) v, 0)
    rw [mfderiv_prodMap_id_apply' (p := (v₀, q.proj.2)) hdg]
    rfl

end MicrolocalSheaf
