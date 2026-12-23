import Canon.Lemmas.SharedLemmasB.MulticurveClasses
import Canon.Lemmas.Checks.SurfaceCurves.Smoothing
import Canon.Lemmas.Links3.Proofs.Surface.SmoothCurve

/-!
# Isotopy classes of simple diagrams

The class `Canon.Multicurve` of a smooth simple diagram is taken up to smooth families of disjoint
simple closed curves; `Skein.basicDiagramClasses F` consists of classes of link diagrams without
crossings and without trivial components, up to isotopy of the surface.  On an oriented surface,
with or without boundary, the two sets correspond: the class of a simple diagram goes to the class
of the link diagram with the same points.

A simple diagram may touch the boundary of the surface, a link diagram does not; a simple diagram is
first pushed into the interior.

## Main statement

* `Published3.Links.existsUnique_equiv_multicurve_basicDiagramClasses`
-/

open Set Function Surface
open scoped Manifold ContDiff

namespace Published3.Links

namespace SmoothDiagram

section Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- An injective immersion of a surface into itself carries smooth simple closed curves to smooth
simple closed curves. -/
theorem exists_curve_comp (γ : Canon.SimpleClosedCurve I F) {φ : F → F} (hφ : ContMDiff I I ∞ φ)
    (hi : Injective φ) (hd : ∀ x, Injective (mfderiv I I φ x)) :
    ∃ c : Canon.SimpleClosedCurve I F, c.toFun = φ ∘ γ :=
  ⟨⟨φ ∘ γ, hφ.comp γ.contMDiff_toFun, γ.periodic.comp φ, fun s t h => γ.injective_mod s t (hi h),
    fun t h => γ.immersion t (hd _ (by
      rw [mfderiv_comp t (hφ.mdifferentiableAt (by simp))
        (γ.contMDiff_toFun.mdifferentiableAt (by simp))] at h
      exact h.trans (map_zero _).symm))⟩, rfl⟩

/-- A smooth family of injective immersions of the surface which starts at the identity moves a
simple diagram through simple diagrams. -/
theorem isIsotopic_of_family {D D' : Canon.SimpleDiagram I F} {φ : ℝ → F → F}
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × F => φ p.1 p.2) (h0 : ∀ x, φ 0 x = x)
    (hi : ∀ u, Injective (φ u)) (hd : ∀ u x, Injective (mfderiv I I (φ u) x))
    (h1 : φ 1 '' D.support = D'.support) : D.IsIsotopic D' := by
  have hs : ∀ u, ContMDiff I I ∞ (φ u) := fun u =>
    hφ.comp (contMDiff_const.prodMk contMDiff_id)
  choose Φ hΦ using fun i u => exists_curve_comp (D.component i) (hs u) (hi u) (hd u)
  have hr : ∀ i u, (Φ i u).range = φ u '' (D.component i).range := fun i u => by
    rw [Canon.SimpleClosedCurve.range, hΦ, range_comp]
    rfl
  refine ⟨Φ, fun i => ?_, fun u i j hij => ?_, fun i => ?_, ?_⟩
  · have h := hφ.comp (contMDiff_fst.prodMk ((D.component i).contMDiff_toFun.comp
      (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, ℝ)) (M := ℝ) (N := ℝ))))
    exact h.congr fun p => congrFun (hΦ i p.1) p.2
  · show Disjoint (Φ i u).range (Φ j u).range
    rw [hr, hr]
    exact (disjoint_image_iff (hi u)).2 (D.disjoint hij)
  · rw [hΦ]
    exact funext fun t => h0 _
  · rw [← h1, Canon.SimpleDiagram.support, image_iUnion]
    exact iUnion_congr fun i => hr i 1

end Family

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- Every simple diagram can be pushed into the interior of the surface. -/
theorem exists_isIsotopic_interior (D : Canon.SimpleDiagram (𝓡∂ 2) F) :
    ∃ D' : Canon.SimpleDiagram (𝓡∂ 2) F, D.IsIsotopic D' ∧
      ∀ x ∈ D'.support, (𝓡∂ 2).IsInteriorPoint x := by
  choose δ hδ _ hδr using fun i => exists_isEmbedding_circle (D.component i)
  obtain ⟨φ, hφ, hφ0, hφi, hφK⟩ := Manifold.exists_inward_push (I := 𝓡∂ 2)
    (isCompact_iUnion fun i => isCompact_range (δ i).continuous)
  have hs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (φ 1) := hφ.comp (contMDiff_const.prodMk contMDiff_id)
  choose c hc using fun i => exists_curve_comp (D.component i) hs (hφi 1).1 (hφi 1).2.1
  have hr : ∀ i, (c i).range = φ 1 '' (D.component i).range := fun i => by
    rw [Canon.SimpleClosedCurve.range, hc, range_comp]
    rfl
  -- the push is an isotopy of each curve
  have hiso : ∀ i, IsotopicB (D.component i).range (c i).range := fun i => by
    have h := Checks.isotopicB_range (H := fun q : unitInterval × Circle => φ q.1 (δ i q.2))
      (hφ.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        ((δ i).continuous.comp continuous_snd))) fun t => (hφi t).1.comp (hδ i).injective
    simp only [Icc.coe_zero, hφ0, Icc.coe_one] at h
    rw [hr, ← hδr, ← range_comp]
    exact h
  let D' : Canon.SimpleDiagram (𝓡∂ 2) F := ⟨D.numComponents, c, fun i j hij => by
    show Disjoint (c i).range (c j).range
    rw [hr, hr]
    exact (disjoint_image_iff (hφi 1).1).2 (D.disjoint hij), fun i h => D.not_boundsDisc i
      (Checks.boundsDisk_iff_isContractibleCurve.2 (Checks.isContractibleCurve_of_isotopicB
        (Checks.boundsDisk_iff_isContractibleCurve.1 h) (hiso i).symm))⟩
  have hD' : D'.support = φ 1 '' D.support := by
    rw [Canon.SimpleDiagram.support, Canon.SimpleDiagram.support, image_iUnion]
    exact iUnion_congr hr
  refine ⟨D', isIsotopic_of_family hφ hφ0 (fun u => (hφi u).1) (fun u => (hφi u).2.1) hD'.symm,
    fun x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := hD' ▸ hx
  refine hφK 1 one_pos y ?_
  simp only [hδr]
  exact hy

/-- The set of points of a simple diagram in the interior is a smooth multicurve. -/
theorem isSmoothMulticurve_support {D : Canon.SimpleDiagram (𝓡∂ 2) F}
    (hD : ∀ x ∈ D.support, (𝓡∂ 2).IsInteriorPoint x) : IsSmoothMulticurve D.support :=
  ⟨D.numComponents, fun i => (D.component i).range, fun i =>
    ⟨⟨D.component i, (D.component i).contMDiff_toFun, (D.component i).periodic,
      fun t => Manifold.clm_real_injective_of_ne_zero (E := EuclideanSpace ℝ (Fin 2))
        fun h => (D.component i).immersion t (by rw [h]; rfl), (D.component i).injective_mod,
      fun t => hD _ (mem_iUnion.2 ⟨i, mem_range_self t⟩), rfl⟩,
      fun h => D.not_boundsDisc i h.boundsDisk⟩, D.disjoint, rfl⟩

/-- Every smooth multicurve is the set of points of a simple diagram. -/
theorem exists_support_eq (o : Manifold.Orientation (𝓡∂ 2) F) {C : Set F}
    (hC : IsSmoothMulticurve C) : ∃ D : Canon.SimpleDiagram (𝓡∂ 2) F, D.support = C := by
  obtain ⟨n, γ, hγ, rfl⟩ := hC.exists_isCurveSystem
  refine ⟨⟨n, fun i => ⟨γ i, hγ.contMDiff i, hγ.periodic i, fun s t h => (hγ.eq_imp i i s t h).2,
    fun t h => hγ.mfderiv_ne_zero i t (ContinuousLinearMap.ext_ring h)⟩,
    hγ.pairwise_disjoint_range, fun i hd => ?_⟩, rfl⟩
  obtain ⟨x, hx⟩ := BoundsDisk.exists_loopHomotopic_const hd (hγ.contMDiff i).continuous
    (hγ.periodic i) fun t => mem_range_self t
  exact hγ.not_nullHomotopic o hC i x hx

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Isotopic simple diagrams have isotopic sets of points. -/
theorem isotopicB_support {D D' : Canon.SimpleDiagram (𝓡∂ 2) F} (h : D.IsIsotopic D') :
    IsotopicB D.support D'.support := by
  obtain ⟨Φ, hΦ, hd, h0, h1⟩ := h
  let H : unitInterval × Fin D.numComponents × UnitAddCircle → F := fun q =>
    (Φ q.2.1 q.1).periodic.lift q.2.2
  have hH : Continuous H := by
    have h2 : ∀ i, Continuous fun q : unitInterval × UnitAddCircle => (Φ i q.1).periodic.lift q.2 :=
      fun i => (IsOpenQuotientMap.id.prodMap
        QuotientAddGroup.isOpenQuotientMap_mk).continuous_comp_iff.1
        ((hΦ i).continuous.comp (continuous_subtype_val.prodMap continuous_id))
    exact (continuous_prod_of_discrete_left (f := fun q : Fin D.numComponents × unitInterval ×
      UnitAddCircle => (Φ q.1 q.2.1).periodic.lift q.2.2)).2 h2 |>.comp (by fun_prop :
        Continuous fun q : unitInterval × Fin D.numComponents × UnitAddCircle =>
          (q.2.1, q.1, q.2.2))
  have hr : ∀ u, (range fun k => H (u, k)) = ⋃ i, (Φ i u).range := fun u => by
    ext x
    constructor
    · rintro ⟨⟨i, z⟩, rfl⟩
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective z
      exact mem_iUnion.2 ⟨i, t, rfl⟩
    · intro hx
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      exact ⟨(i, (t : UnitAddCircle)), rfl⟩
  have h := Checks.isotopicB_range hH fun u => by
    rintro ⟨i, z⟩ ⟨j, w⟩ h
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective z
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective w
    have h3 : Φ i u s = Φ j u t := h
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (hd u hij) (mem_range_self s) (h3 ▸ mem_range_self t)
    obtain ⟨n, rfl⟩ := (Φ i u).injective_mod s t h3
    refine Prod.ext rfl ((QuotientAddGroup.eq).2 ⟨n, ?_⟩)
    simp
  rw [hr, hr] at h
  rw [Canon.SimpleDiagram.support, ← h1]
  refine Eq.subst (motive := fun C => IsotopicB C _) (iUnion_congr fun i => ?_) h
  exact congrArg range (h0 i)

/-- Simple diagrams in the interior of an oriented surface are isotopic when their sets of points
are. -/
theorem isIsotopic_of_isotopicB (o : Manifold.Orientation (𝓡∂ 2) F)
    {D D' : Canon.SimpleDiagram (𝓡∂ 2) F} (hD : ∀ x ∈ D.support, (𝓡∂ 2).IsInteriorPoint x)
    (hD' : ∀ x ∈ D'.support, (𝓡∂ 2).IsInteriorPoint x) (h : IsotopicB D.support D'.support) :
    D.IsIsotopic D' := by
  obtain ⟨Φ, hΦ, h0, h1⟩ := (Checks.smoothIsotopic_iff_isotopicB o (isSmoothMulticurve_support hD)
    (isSmoothMulticurve_support hD')).2 h
  exact isIsotopic_of_family (φ := fun u x => (Φ (u, x)).2) (contMDiff_snd.comp Φ.contMDiff)
    (fun x => congrArg Prod.snd (h0 x))
    (fun u => (Skein.SurfaceDiagram.timeDiffeo Φ hΦ u).injective)
    (fun u x => ((Skein.SurfaceDiagram.timeDiffeo Φ hΦ u).mfderivToContinuousLinearEquiv
      (by simp) x).injective) h1

/-- Two simple diagrams of an oriented surface have the same class exactly when their sets of points
are isotopic. -/
theorem mk_eq_mk_iff (o : Manifold.Orientation (𝓡∂ 2) F) {D D' : Canon.SimpleDiagram (𝓡∂ 2) F} :
    Canon.Multicurve.mk D = .mk D' ↔ IsotopicB D.support D'.support := by
  constructor
  · intro h
    let f : Canon.Multicurve (𝓡∂ 2) F → MulticurveClass F :=
      Quot.lift (fun D => .mk D.support (isMulticurve_support D)) fun _ _ h =>
        (MulticurveClass.mk_eq_mk_iff _ _).2 (isotopicB_support h)
    exact (MulticurveClass.mk_eq_mk_iff (isMulticurve_support D) (isMulticurve_support D')).1
      (congrArg f h)
  · intro h
    obtain ⟨D₁, h1, hi⟩ := exists_isIsotopic_interior D
    obtain ⟨D₁', h1', hi'⟩ := exists_isIsotopic_interior D'
    have h2 := isIsotopic_of_isotopicB o hi hi'
      ((isotopicB_support h1).symm.trans (h.trans (isotopicB_support h1')))
    exact (Quot.sound h1).trans ((Quot.sound h2).trans (Quot.sound h1').symm)

end SmoothDiagram

open SmoothDiagram

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- **Isotopy classes of simple diagrams.**  On an oriented surface, with or without boundary, there
is exactly one bijection from the isotopy classes of smooth simple diagrams to the isotopy classes
of link diagrams without crossings and without trivial components which sends the class of a simple
diagram to the class of the link diagram with the same points, whenever there is such a link
diagram. -/
theorem existsUnique_equiv_multicurve_basicDiagramClasses (o : Manifold.Orientation (𝓡∂ 2) F) :
    ∃! e : Canon.Multicurve (𝓡∂ 2) F ≃ Skein.basicDiagramClasses F,
      ∀ (D : Canon.SimpleDiagram (𝓡∂ 2) F) (L : Skein.SurfaceDiagram (∅ : Set F)),
        L.crossings = ∅ → L.carrier = D.support →
          (e (.mk D) : Skein.DiagramClass (∅ : Set F)) =
            Quot.mk Skein.SurfaceDiagram.IsotopicB L := by
  obtain ⟨e₁, he₁⟩ := Checks.exists_equiv_multicurveClass o
  obtain ⟨e₂, he₂, -⟩ := SharedLemmasB.existsUnique_equiv_basicDiagramClasses (F := F)
  let f : Canon.Multicurve (𝓡∂ 2) F → MulticurveClass F :=
    Quot.lift (fun D => .mk D.support (isMulticurve_support D)) fun _ _ h =>
      (MulticurveClass.mk_eq_mk_iff _ _).2 (isotopicB_support h)
  have hf : Bijective f := by
    constructor
    · intro a b h
      obtain ⟨D, rfl⟩ := Quot.exists_rep a
      obtain ⟨D', rfl⟩ := Quot.exists_rep b
      exact (mk_eq_mk_iff o).2 ((MulticurveClass.mk_eq_mk_iff _ _).1 h)
    · intro c
      obtain ⟨c, rfl⟩ := e₁.surjective c
      obtain ⟨⟨C, hC⟩, rfl⟩ := Quot.exists_rep c
      obtain ⟨D, rfl⟩ := exists_support_eq o hC
      exact ⟨.mk D, (he₁ _ hC).symm⟩
  have he : ∀ (D : Canon.SimpleDiagram (𝓡∂ 2) F) (L : Skein.SurfaceDiagram (∅ : Set F)),
      L.crossings = ∅ → L.carrier = D.support → ((e₂ (e₁.symm (f (.mk D)))) :
        Skein.DiagramClass (∅ : Set F)) = Quot.mk Skein.SurfaceDiagram.IsotopicB L := by
    intro D L hL hLD
    have hD := isSmoothMulticurve_support (D := D) fun x hx => by
      rw [(𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint]
      exact fun hb => (L.end_mem x (hLD ▸ hx) hb).2.choose_spec.1
    refine ((he₂ _ L).2 ⟨hL, hLD ▸ ⟨hD, ?_⟩⟩).symm
    exact e₁.injective ((he₁ _ hD).trans (e₁.apply_symm_apply _).symm)
  refine ⟨(Equiv.ofBijective f hf).trans (e₁.symm.trans e₂), he, fun e h => Equiv.ext fun c => ?_⟩
  obtain ⟨D, rfl⟩ := Quot.exists_rep c
  obtain ⟨D', hD, hD'⟩ := exists_isIsotopic_interior D
  obtain ⟨L, hL, h0⟩ := Skein.SurfaceDiagram.exists_carrier_eq_of_isSmoothMulticurve
    (isSmoothMulticurve_support hD')
  rw [Quot.sound hD]
  exact Subtype.ext ((h D' L h0 hL).trans (he D' L h0 hL).symm)

end Published3.Links
