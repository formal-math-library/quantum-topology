import Canon.Lemmas.MicrolocalSheaf.Derived.StalkGerm
import Canon.Lemmas.MicrolocalSheaf.Estimates.Propagation
import Canon.Lemmas.MicrolocalSheaf.Manifold.ChartEmbedding
import Canon.Lemmas.MicrolocalSheaf.Manifold.ProjectionModel

/-!
# Propagation on the product of a manifold with the line

A bounded below object on `N × ℝ` whose micro-support has no component along the line is, by the
counit, the inverse image of its direct image on `N`. The statement about germs is transported to
a normed space by a chart.

## Main results

* `MicrolocalSheaf.openRestrictQIso`.
* `MicrolocalSheaf.exists_derivedInverseImage_projMap_iso`.
-/

universe w u

open CategoryTheory Limits TopologicalSpace Set Filter Topology
open TopCat.SheafComplex TopCat.CohomologicalSystem TopCat.Sheaf.Microlocal
open scoped Manifold

noncomputable section

namespace MicrolocalSheaf

variable {k : Type u} [Ring k]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

section Restrict

variable {X Y : TopCat.{u}} {j : X ⟶ Y} (hj : IsOpenEmbedding j)
  (J : CochainComplex (TopCat.Sheaf (ModuleCat.{u} k) Y) ℤ)

/-- The restriction of a complex to an open subspace. -/
abbrev restrictComplex : CochainComplex (TopCat.Sheaf (ModuleCat.{u} k) X) ℤ :=
  ((openRestrict hj).mapHomologicalComplex (ComplexShape.up ℤ)).obj J

/-- In the derived category restriction to an open subspace is inverse image. -/
def openRestrictQIso :
    (derivedInverseImage k j).obj (DerivedCategory.Q.obj J) ≅
      DerivedCategory.Q.obj (restrictComplex hj J) :=
  (TopCat.Sheaf.pullback (ModuleCat.{u} k) j).mapDerivedCategoryFactors.app J ≪≫
    DerivedCategory.Q.mapIso
      (((NatIso.mapHomologicalComplex (hj.sheafPullbackIso (ModuleCat.{u} k))
        (ComplexShape.up ℤ)).app J))

omit [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)] in
/-- Restriction keeps injectivity. -/
theorem injective_restrictComplex [hJ : ∀ i, Injective (J.X i)] (i : ℤ) :
    Injective ((restrictComplex hj J).X i) :=
  (extendByZeroRestrictAdjunction hj).map_injective _ (hJ i)

end Restrict

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type u} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]

section Chart

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {g : C(V, N)} {r : N → V} (hg : IsOpenEmbedding g) (hgs : ContMDiff 𝓘(ℝ, V) I 1 g)
  (hr : ContMDiffOn I 𝓘(ℝ, V) 1 r (range g)) (hrg : ∀ v, r (g v) = v)
  {J : CochainComplex (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of (N × ℝ))) ℤ} {m : ℤ}
  (hb : ∀ i < m, IsZero (J.X i)) [hinj : ∀ i, Injective (J.X i)]
  (hτ : ∀ q ∈ microSupport (I.prod 𝓘(ℝ, ℝ)) (DerivedCategory.Q.obj J),
    (q.2 : E × ℝ →L[ℝ] ℝ) (0, 1) = 0)

/-- The product of a chart embedding with the line. -/
abbrev chartLineMap (g : C(V, N)) : TopCat.of (V × ℝ) ⟶ TopCat.of (N × ℝ) :=
  TopCat.ofHom ⟨Prod.map g id, g.continuous.prodMap continuous_id⟩

omit [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]
  [FiniteDimensional ℝ E] [IsManifold I 1 N] [NormedSpace ℝ V] [FiniteDimensional ℝ V] hinj in
include hg in
theorem isOpenEmbedding_chartLineMap : IsOpenEmbedding (chartLineMap g) :=
  hg.prodMap IsOpenEmbedding.id

include hgs hr hrg hτ hb hinj in
/-- Read in a chart, the sections are non-characteristic off the covectors without component along
the line. -/
theorem exists_isNonCharacteristic_chart :
    ∃ (hfl : ∀ l, ((restrictComplex (isOpenEmbedding_chartLineMap hg) J).X l).IsFlasque)
      (hb' : ∀ l < m, IsZero ((restrictComplex (isOpenEmbedding_chartLineMap hg) J).X l)),
      (sectionsSystem _ hfl hb').IsNonCharacteristic (1 : ℕ∞)
        {p | p.1.1 ∈ (⊤ : Opens V) ∧ p.1.2 ∈ (⊤ : Opens ℝ) ∧ p.2 (0, 1) ≠ 0} := by
  have hj := isOpenEmbedding_chartLineMap hg
  let J' := restrictComplex hj J
  have hb' : ∀ l < m, IsZero (J'.X l) := fun l hl => (openRestrict hj).map_isZero (hb l hl)
  have : ∀ l, Injective (J'.X l) := fun l => injective_restrictComplex hj J l
  have : CochainComplex.IsStrictlyGE J' m := (CochainComplex.isStrictlyGE_iff _ _).2 hb'
  have : J'.IsKInjective := CochainComplex.isKInjective_of_injective _ m
  refine ⟨fun l => isFlasque_of_injective (J'.X l), hb',
    (isNonCharacteristic_sectionsSystem hb').mono fun p hp h => hp.2.2 ?_⟩
  have h₁ := (microSupport_congr (I := 𝓘(ℝ, V × ℝ)) (openRestrictQIso hj J)).symm ▸ h
  have h' := (mem_microSupport_derivedInverseImage_iff (I' := I.prod 𝓘(ℝ, ℝ))
    (r := Prod.map r id) hj (contMDiff_prodMap_id hgs)
    ((contMDiffOn_prodMap_id hr).mono fun z ⟨w, hw⟩ => ⟨w.1, congrArg Prod.fst hw⟩)
    (fun w => Prod.ext (hrg _) rfl) _ _).1 h₁
  have hD := mfderiv_prodMap_id_apply (p := Prod.map g id p.1)
    ((hr.contMDiffAt (hg.isOpen_range.mem_nhds (mem_range_self p.1.1))).mdifferentiableAt
      one_ne_zero) ((0 : E), (1 : ℝ))
  erw [map_zero] at hD
  exact (congrArg p.2 hD.symm).trans (hτ _ h')

include hg hgs hr hrg hτ hb hinj in
/-- A cocycle on the product with the line that is a coboundary near a point is one on the product
of a neighbourhood with the line. -/
theorem isRelCoboundary_of_propagation (v₀ : V) (t₀ : ℝ) {i : ℤ} {U : Opens N} (hU : g v₀ ∈ U)
    (c : cocycles J i (Opens.comap (projMap N).hom U)) {W : Opens (N × ℝ)}
    (hW : W ≤ Opens.comap (projMap N).hom U) (hy : (g v₀, t₀) ∈ W)
    (hc : IsRelCoboundary ⊥ (res J hW c.1)) :
    ∃ (U' : Opens N) (h : U' ≤ U), g v₀ ∈ U' ∧
      IsRelCoboundary ⊥ (res J (OrderHomClass.mono (Opens.comap (projMap N).hom) h) c.1) := by
  have hj := isOpenEmbedding_chartLineMap hg
  obtain ⟨hfl, hb', hnc⟩ := exists_isNonCharacteristic_chart hg hgs hr hrg hb hτ
  obtain ⟨e, -, he⟩ := hc
  let U₁ : Opens V := Opens.comap g U
  have hU₁ : hj.functor.obj (box U₁ ⊤) ≤ Opens.comap (projMap N).hom U := by
    rintro _ ⟨p, hp, rfl⟩
    exact hp.1
  have hW₁' : hj.functor.obj ((Opens.map (chartLineMap g)).obj W) ≤ W := by
    rintro _ ⟨p, hp, rfl⟩
    exact hp
  let c₁ : cocycles (restrictComplex hj J) i (box U₁ ⊤) :=
    ⟨(cocyclesRes J hU₁ c).1, (cocyclesRes J hU₁ c).2⟩
  obtain ⟨U', hU', hxU', hres⟩ := propagation_injective
    (isDeformationInvariant_sectionsSystem hfl hb') (isContinuous_sectionsSystem hfl hb') le_rfl
    (by simpa using ordConnected_univ) hnc (x₀ := v₀) (t₀ := t₀) trivial trivial (V := U₁) hU
    (cohomologyClass (restrictComplex hj J) c₁)
    (W := (Opens.map (chartLineMap g)).obj W) (fun p hp => ⟨hW hp, trivial⟩) hy
    ((cohomologyClass_eq_zero_iff (restrictComplex hj J) _).2 ⟨res J hW₁' e, isRel_bot _, by
      change diff J (i - 1) i _ (res J hW₁' e) = res J _ (res J hU₁ c.1)
      rw [← res_diff, he]
      exact (TopCat.SheafComplex.res_res (F := J) _ _ _).trans
        (TopCat.SheafComplex.res_res (F := J) _ _ _).symm⟩)
  obtain ⟨e', -, he'⟩ := (cohomologyClass_eq_zero_iff (restrictComplex hj J) _).1 hres
  let U'' : Opens N := ⟨g '' (U' : Set V), hg.isOpenMap _ U'.2⟩
  have hU'' : U'' ≤ U := by
    rintro _ ⟨v, hv, rfl⟩
    exact (hU' (show (v, (0 : ℝ)) ∈ box U' ⊤ from ⟨hv, trivial⟩)).1
  have hle : Opens.comap (projMap N).hom U'' ≤ hj.functor.obj (box U' ⊤) := by
    rintro ⟨x, t⟩ ⟨v, hv, rfl⟩
    exact ⟨(v, t), ⟨hv, trivial⟩, rfl⟩
  refine ⟨U'', hU'', ⟨v₀, hxU', rfl⟩, res J hle e', isRel_bot _, ?_⟩
  refine ((res_diff (F := J) hle e').symm.trans (congrArg (res J hle) he')).trans ?_
  change res J hle (res J _ (res J hU₁ c.1)) = _
  exact (TopCat.SheafComplex.res_res (F := J) _ _ _).trans
    (TopCat.SheafComplex.res_res (F := J) _ _ _)

include hg hgs hr hrg hτ hb hinj in
/-- A cocycle near a point is, near it, cohomologous to one on the product of a neighbourhood
with the line. -/
theorem exists_cocycle_of_propagation (v₀ : V) (t₀ : ℝ) {i : ℤ} {W : Opens (N × ℝ)}
    (hy : (g v₀, t₀) ∈ W) (c : cocycles J i W) :
    ∃ (U' : Opens N) (d : cocycles J i (Opens.comap (projMap N).hom U')) (W' : Opens (N × ℝ))
      (h : W' ≤ W) (h' : W' ≤ Opens.comap (projMap N).hom U'), g v₀ ∈ U' ∧ (g v₀, t₀) ∈ W' ∧
      IsRelCoboundary ⊥ (res J h' d.1 - res J h c.1) := by
  have hj := isOpenEmbedding_chartLineMap hg
  obtain ⟨hfl, hb', hnc⟩ := exists_isNonCharacteristic_chart hg hgs hr hrg hb hτ
  have hW₁' : hj.functor.obj ((Opens.map (chartLineMap g)).obj W) ≤ W := by
    rintro _ ⟨p, hp, rfl⟩
    exact hp
  let c₁ : cocycles (restrictComplex hj J) i ((Opens.map (chartLineMap g)).obj W) :=
    ⟨(cocyclesRes J hW₁' c).1, (cocyclesRes J hW₁' c).2⟩
  obtain ⟨U', a, W', hW', hW'U, -, hxW', hres⟩ := propagation_surjective
    (isDeformationInvariant_sectionsSystem hfl hb') (isContinuous_sectionsSystem hfl hb') le_rfl
    (by simpa using ordConnected_univ) hnc (x₀ := v₀) (t₀ := t₀) trivial trivial hy
    (cohomologyClass (restrictComplex hj J) c₁) (V := ⊤) trivial
  obtain ⟨d, rfl⟩ := cohomologyClass_surjective (restrictComplex hj J) a
  obtain ⟨e', -, he'⟩ := (cohomologyClass_eq_iff (restrictComplex hj J) _ _).1 hres
  let U'' : Opens N := ⟨g '' (U' : Set V), hg.isOpenMap _ U'.2⟩
  have hle : Opens.comap (projMap N).hom U'' ≤ hj.functor.obj (box U' ⊤) := by
    rintro ⟨x, t⟩ ⟨v, hv, rfl⟩
    exact ⟨(v, t), ⟨hv, trivial⟩, rfl⟩
  let d₀ : cocycles J i (hj.functor.obj (box U' ⊤)) := ⟨d.1, d.2⟩
  have hW'' : hj.functor.obj W' ≤ Opens.comap (projMap N).hom U'' := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨p.1, (hW'U hp).1, rfl⟩
  have hW'W : hj.functor.obj W' ≤ W := by
    rintro _ ⟨p, hp, rfl⟩
    exact hW₁' ⟨p, hW' hp, rfl⟩
  refine ⟨U'', cocyclesRes J hle d₀, hj.functor.obj W', hW'W, hW'', ⟨v₀, (hW'U hxW').1, rfl⟩,
    ⟨(v₀, t₀), hxW', rfl⟩, e', isRel_bot _, he'.trans ?_⟩
  change res J _ d.1 - res J _ (res J hW₁' c.1) = res J hW'' (res J hle d.1) - res J hW'W c.1
  exact congrArg₂ (· - ·) (TopCat.SheafComplex.res_res (F := J) _ _ _).symm
    (TopCat.SheafComplex.res_res (F := J) _ _ _)

end Chart

/-- Where the micro-support has no component along the line, classes near a point extend uniquely
to products of a neighbourhood with the line. -/
theorem germBijective_projection_of_microSupport
    (J : CochainComplex (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of (N × ℝ))) ℤ) {m : ℤ}
    (hb : ∀ i < m, IsZero (J.X i)) [hinj : ∀ i, Injective (J.X i)]
    (hτ : ∀ q ∈ microSupport (I.prod 𝓘(ℝ, ℝ)) (DerivedCategory.Q.obj J),
      (q.2 : E × ℝ →L[ℝ] ℝ) (0, 1) = 0) (i : ℤ) (y : N × ℝ) :
    (sectionsComparison (g := projMap N) (𝟙 _)
        (isFlasque_pushforward_X fun i => isFlasque_of_injective (J.X i))
        (isZero_pushforward_X hb) (fun i => isFlasque_of_injective (J.X i)) hb).GermInjective
          {y} i {y.1} ∧
      (sectionsComparison (g := projMap N) (𝟙 _)
        (isFlasque_pushforward_X fun i => isFlasque_of_injective (J.X i))
        (isZero_pushforward_X hb) (fun i => isFlasque_of_injective (J.X i)) hb).GermSurjective
          {y} i {y.1} := by
  obtain ⟨g, r, hg, hgs, hr, hrg, v₀, hv₀⟩ := exists_chartEmbedding (I := I)
    (ContinuousLinearEquiv.ofFinrankEq
      (by rw [finrank_euclideanSpace, Fintype.card_ulift, Fintype.card_fin]) :
        EuclideanSpace ℝ (ULift.{u} (Fin (Module.finrank ℝ E))) ≃L[ℝ] E) y.1
  have hy : y = (g v₀, y.2) := Prod.ext hv₀.symm rfl
  refine ⟨fun U hyU a W hW hyW ha => ?_, fun W hyW b => ?_⟩
  · obtain ⟨c, rfl⟩ := cohomologyClass_surjective _ a
    obtain ⟨U', hU', hxU', e, -, he⟩ := isRelCoboundary_of_propagation hg hgs hr hrg hb hτ v₀ y.2
      (U := U) (hv₀ ▸ hyU rfl) ⟨c.1, c.2⟩ hW (hy ▸ hyW ⟨rfl, rfl⟩)
      ((cohomologyClass_eq_zero_iff J _).1 ha)
    exact ⟨U', hU', singleton_subset_iff.2 (hv₀ ▸ hxU'),
      (cohomologyClass_eq_zero_iff _ _).2 ⟨e, isRel_bot _, he⟩⟩
  · obtain ⟨c, rfl⟩ := cohomologyClass_surjective J b
    obtain ⟨U', d, W', hW', hW'', hxU', hyW', hd⟩ := exists_cocycle_of_propagation hg hgs hr hrg
      hb hτ v₀ y.2 (hy ▸ hyW ⟨rfl, rfl⟩) c
    refine ⟨U', singleton_subset_iff.2 (hv₀ ▸ hxU'), cohomologyClass _ ⟨d.1, d.2⟩, W', hW', hW'',
      ?_, (cohomologyClass_eq_iff J _ _).2 hd⟩
    rintro z ⟨rfl, -⟩
    exact hy ▸ hyW'

/-- A bounded below object without micro-support along the line comes from the base. -/
theorem exists_derivedInverseImage_projMap_iso
    {G : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of (N × ℝ)))} {a : ℤ}
    (hG : G.IsGE a)
    (hτ : ∀ q ∈ microSupport (I.prod 𝓘(ℝ, ℝ)) G, (q.2 : E × ℝ →L[ℝ] ℝ) (0, 1) = 0) :
    ∃ (F : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of N))) (b : ℤ),
      F.IsGE b ∧ Nonempty ((derivedInverseImage k (projMap N)).obj F ≅ G) := by
  obtain ⟨J, m, hb, hinj, hK, ⟨e⟩⟩ := exists_injective_complex ⟨G, a, hG⟩
  let P : CochainComplex (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of N)) ℤ :=
    ((TopCat.Sheaf.pushforward (ModuleCat.{u} k) (projMap N)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj J
  have : P.IsStrictlyGE m := (CochainComplex.isStrictlyGE_iff _ _).2 (isZero_pushforward_X hb)
  have hv : QuasiIso ((projComplexAdjunction.homEquiv P J).symm (𝟙 P)) :=
    (quasiIso_adjunct_iff_germBijective (g := projMap N) _ _ _ hb).2
      fun i y => germBijective_projection_of_microSupport (I := I) J hb
        (fun q hq => hτ q (microSupport_congr (I := I.prod 𝓘(ℝ, ℝ)) e ▸ hq)) i y
  have : IsIso (DerivedCategory.Q.map ((projComplexAdjunction.homEquiv P J).symm (𝟙 P))) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 hv
  exact ⟨DerivedCategory.Q.obj P, m, inferInstance,
    ⟨(TopCat.Sheaf.pullback (ModuleCat.{u} k) (projMap N)).mapDerivedCategoryFactors.app P ≪≫
      asIso (DerivedCategory.Q.map ((projComplexAdjunction.homEquiv P J).symm (𝟙 P))) ≪≫ e⟩⟩

end MicrolocalSheaf
