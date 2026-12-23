import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.SupportCovers
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.LoopSlice
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.ModificationClass
import Canon.Lemmas.SatakeTheory.OpenWindow.Proofs.MovingWindow

/-!
# Windows of the modifications of a bundle with a frame on the disc

The modifications at one point of a family of bundles with a frame on the disc are determined by
their classes in the affine Grassmannian, and each loop gives one.  So the modifications by loops of
a level map to the product of the parameters with the ambient scheme of the lattices of the level,
and cover a closed part of it.

## Main definitions

* `SatakeTheory.HeckeSlices.sliceWindow`: the parameters and the lattice of such a modification.

## Main results

* `SatakeTheory.HeckeSlices.isLocusCover_sliceWindow`: the cover.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry HopfAlgebra
open ClassicalLanglands LanglandsStatement LanglandsStatement.PuncturedDiscData DerivedGeometry
open SatakeTheory.CoarseFunctor SatakeTheory.OpenWindow SatakeTheory.OneLabel

namespace SatakeTheory.HeckeSlices

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens} {s : Γ(X.left, V)} {hV : IsAffineOpen V}
  {hs : IsCoordinate X.hom s} {b : BunPoint X (hopfGroup k H)} {x : specOver b.algebra ⟶ X}
  {hx : ⊤ ≤ x.left ⁻¹ᵁ V} (σ : DiscFrame hV hs hx b.torsor)

/-- The classes of the modifications by loops. -/
abbrev loopSliceClass : NaturalClass H (loopSlice σ) :=
  (sliceClass σ).restrict IsLoopModification.map

variable (b) (ρ : MatrixRealisation k H) (N : ℕ)

/-- The parameters of a bundle with the lattices of a level. -/
abbrev sliceAmbient : Over (Spec (CommRingCat.of k)) :=
  testScheme b.algebra ⨯ ρ.latticeAmbient N k

/-- The part of the points whose lattices are not limits of those of loops. -/
def sliceCompl : (sliceAmbient b ρ N).left.Opens :=
  (prod.snd : sliceAmbient b ρ N ⟶ ρ.latticeAmbient N k).left ⁻¹ᵁ
    ⟨(closure (ρ.levelPoints N Set.univ))ᶜ, isClosed_closure.isOpen_compl⟩

variable {b ρ N}

/-- The parameters and the lattice of a modification by a loop of the level. -/
def sliceWindowPoint (z : ((loopSliceClass σ).levelPart ρ N).obj) :
    testScheme (Hecke.heckePt z.obj.obj).algebra ⟶ sliceAmbient b ρ N :=
  prod.lift (testHom (Hecke.paramHom z.obj.obj)) (classWindow z.property)

/-- The windows of modifications are natural. -/
theorem testHom_sliceWindowPoint {z z' : ((loopSliceClass σ).levelPart ρ N).obj} (φ : z ⟶ z') :
    testHom ((Hecke.targetSlice b (oneTuple x)).p.map φ.hom.hom) ≫ sliceWindowPoint σ z =
      sliceWindowPoint σ z' := by
  have h : Hecke.paramHom z.obj.obj ≫ (Hecke.targetSlice b (oneTuple x)).p.map φ.hom.hom =
      Hecke.paramHom z'.obj.obj := congrArg BunPoint.Hom.map (Hecke.bundleHom_comp φ.hom.hom)
  exact prod.hom_ext
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (prod.lift_fst _ _)).trans
      ((testHom_comp _ _).symm.trans ((congrArg testHom h).trans (prod.lift_fst _ _).symm))))
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (prod.lift_snd _ _)).trans
      (((map_classWindow z.property _).trans ((classWindow_eq_iff _ z'.property).2
        ((loopSliceClass σ).map_cls φ.hom))).trans (prod.lift_snd _ _).symm)))

variable (ρ N) in
/-- **The map from the modifications by loops of a level** to the lattices of this level. -/
def sliceWindow : ((loopSliceClass σ).levelPart ρ N).toBasedCategory ⥤ᵇ
    (ClassicalPrestack.ofFunctor
      ((Scheme.schemePoints (.of k)).obj (sliceAmbient b ρ N))).toBasedCategory where
  toFunctor :=
    { obj z := ⟨(Hecke.heckePt z.obj.obj).algebra, sliceWindowPoint σ z⟩
      map φ := ⟨(Hecke.targetSlice b (oneTuple x)).p.map φ.hom.hom,
        testHom_sliceWindowPoint σ φ⟩
      map_id _ := CategoryOfElements.ext _ _ _ ((Hecke.targetSlice b (oneTuple x)).p.map_id _)
      map_comp φ ψ := CategoryOfElements.ext _ _ _
        ((Hecke.targetSlice b (oneTuple x)).p.map_comp φ.hom.hom ψ.hom.hom) }
  w := rfl

/-- A map of windows comes from exactly one map of modifications. -/
theorem existsUnique_hom_of_testHom {z z' : ((loopSliceClass σ).levelPart ρ N).obj}
    (g : (Hecke.heckePt z.obj.obj).algebra ⟶ (Hecke.heckePt z'.obj.obj).algebra)
    (hg : testHom g ≫ sliceWindowPoint σ z = sliceWindowPoint σ z') :
    ∃! φ : z.obj.obj ⟶ z'.obj.obj, (Hecke.targetSlice b (oneTuple x)).p.map φ = g := by
  have h₁ := congrArg (· ≫ prod.fst) hg
  have h₂ := congrArg (· ≫ prod.snd) hg
  simp only [sliceWindowPoint, Category.assoc, prod.lift_fst, prod.lift_snd] at h₁ h₂
  rw [← testHom_comp] at h₁
  refine Hecke.existsUnique_hom_of_isPush g (isPush_of_map_modificationClass σ g ?_ ?_)
  · exact congrArg CommAlgCat.Hom.hom (Quiver.Hom.op_inj (algSpec.fullyFaithful.map_injective h₁))
  · exact (classWindow_eq_iff _ _).1 ((map_classWindow z.property g).symm.trans h₂)

omit [Algebra.FinitePresentation k H] in
/-- The class of the point of a modification. -/
theorem sliceClass_cls_sliceOf {A : CommAlgCat.{u} k} (M : Modification A (oneTuple x) b.torsor) :
    (sliceClass σ).cls (Hecke.sliceOf M) = modificationClass σ M :=
  (map_modificationClass σ (𝟙 A)
    (LanglandsSpectral.isPush_modificationOf_heckePointOf M)).symm.trans
      (congrArg (fun f => f (modificationClass σ M))
        (CategoryTheory.Functor.map_id (torsorGrassmannian (hopfGroup k H)) A))

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (T : BorelTorus k H Λ)

include hH T

/-- Points of the closed part of the lattices of the level come from modifications locally. -/
theorem exists_eq_sliceWindowPoint {R : CommAlgCat.{u} k} (hR : _root_.IsReduced R)
    (w : testScheme R ⟶ sliceAmbient b ρ N)
    (hw : Set.range w.left ⊆ (sliceCompl b ρ N : Set (sliceAmbient b ρ N).left)ᶜ)
    (p : PrimeSpectrum R) :
    ∃ (z : ((loopSliceClass σ).levelPart ρ N).obj) (m : R ⟶ (Hecke.heckePt z.obj.obj).algebra),
      testHom m ≫ w = sliceWindowPoint σ z ∧ m.hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap m.hom.toRingHom) := by
  have hz : Set.range (w ≫ prod.snd).left ⊆ closure (ρ.levelPoints N Set.univ) := by
    rintro _ ⟨q, rfl⟩
    exact not_not.1 (hw ⟨q, rfl⟩)
  obtain ⟨f, hf, g, hg, e⟩ := exists_loop_of_point hH T (Over.w (w ≫ prod.snd)) hz p
  let S := CommAlgCat.of k (Localization.Away f)
  let i : R ⟶ S := CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Localization.Away f))
  let u : b.algebra ⟶ R := (algSpec.fullyFaithful.preimage (w ≫ prod.fst)).unop
  obtain ⟨M, hM, hc⟩ := exists_modificationClass_eq σ (A := S) (u ≫ i).hom g
  have hc' : loopTorsorClass k H S g = (sliceClass σ).cls (Hecke.sliceOf M) :=
    hc.symm.trans (sliceClass_cls_sliceOf σ M).symm
  have hi : i.hom.toRingHom.Smooth :=
    RingHom.smooth_algebraMap.2 (inferInstanceAs (Algebra.Smooth R (Localization.Away f)))
  have hp : p ∈ Set.range (PrimeSpectrum.comap i.hom.toRingHom) :=
    (PrimeSpectrum.localization_away_comap_range (Localization.Away f) f).ge hf
  refine ⟨⟨⟨Hecke.sliceOf M, g, hc'⟩, g, hg, hc'⟩, i, prod.hom_ext ?_ ?_, hi, hp⟩
  · have hu : testHom u = w ≫ prod.fst := algSpec.fullyFaithful.map_preimage (w ≫ prod.fst)
    have h : CommAlgCat.ofHom M.map = u ≫ i := CommAlgCat.hom_ext hM
    exact (Category.assoc _ _ _).trans ((congrArg (testHom i ≫ ·) hu).symm.trans
      ((testHom_comp _ _).symm.trans ((congrArg testHom h).symm.trans (prod.lift_fst _ _).symm)))
  · exact (Category.assoc _ _ _).trans ((Over.OverMorphism.ext
      (e.symm.trans (classWindow_left _ hg hc').symm)).trans (prod.lift_snd _ _).symm)

/-- The modifications by loops of a level cover the closed part of the lattices of the level. -/
theorem coversLocus_sliceWindow : CoversLocus (sliceWindow σ ρ N)
    {a | Set.range a.2.left ⊆ (sliceCompl b ρ N : Set (sliceAmbient b ρ N).left)ᶜ} where
  mem z _ := by
    obtain ⟨y⟩ := LanglandsTheory.nonempty_rationalPoint X
    obtain ⟨t, ht⟩ := LanglandsTheory.LoopFamilies.exists_uniformizer (PointFibre.ratPoint y)
    rintro _ ⟨q, rfl⟩
    refine not_not.2 (OpenWindow.range_classWindow_subset hH ht z.property ⟨q, ?_⟩)
    exact (congrArg (fun f => f.left q)
      (prod.lift_snd (testHom (Hecke.paramHom z.obj.obj)) (classWindow z.property))).symm
  exists_smooth a ha hR p := by
    obtain ⟨z, m, hm, hs, hp⟩ := exists_eq_sliceWindowPoint σ hH T hR a.2 ha p
    exact ⟨z, ⟨m, hm⟩, hs, hp⟩

/-- **The modifications by loops of a level as a cover** of a closed part of a smooth scheme. -/
theorem isLocusCover_sliceWindow (hb : Algebra.Smooth k b.algebra) :
    IsLocusCover (sliceWindow σ ρ N)
      {a | Set.range a.2.left ⊆ (sliceCompl b ρ N : Set (sliceAmbient b ρ N).left)} := by
  have h : Smooth (Spec.map (CommRingCat.ofHom (algebraMap k b.algebra))) :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).2 (RingHom.smooth_algebraMap.2 hb)
  have h' : smoothSeparatedFiniteType k (sliceAmbient b ρ N) := smoothSeparatedFiniteType_prod
    ⟨h, inferInstanceAs (IsSeparated (Spec.map _)), inferInstanceAs (QuasiCompact (Spec.map _))⟩
    (smoothSeparatedFiniteType_latticeAmbient ρ N)
  rw [← TopologicalSpace.Opens.compl_compl (sliceCompl b ρ N)]
  refine isLocusCover_of_closeds (W := ⟨sliceAmbient b ρ N, h'⟩) (Z := (sliceCompl b ρ N).compl)
    (coversLocus_sliceWindow σ hH T) fun z z' => ⟨fun φ ψ e => ?_, fun g => ?_⟩
  · exact ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ ((existsUnique_hom_of_testHom σ _
      (testHom_sliceWindowPoint σ φ)).unique rfl (congrArg Subtype.val e).symm))
  · obtain ⟨φ, hφ, -⟩ := existsUnique_hom_of_testHom σ g.1 g.2
    exact ⟨ObjectProperty.homMk (ObjectProperty.homMk φ), CategoryOfElements.ext _ _ _ hφ⟩

end SatakeTheory.HeckeSlices
