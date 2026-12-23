import Canon.Lemmas.LanglandsSatake.DerivedCategory.SingleIsoOfMinus
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.LiftExact
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.LiftLocalGraph
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.InverseImage.PullbackComposition

/-!
# The local form of the lift to graphs, naturally in the module

On a chart `i : X ⟶ V` of an open `V` of `Z` the sections of `q^! M` with support on `E` are, for
holonomic modules `M` vanishing on `W`, the modules `i_* p^* M` placed in degree `-d`, naturally
in `M`. So the lift to graphs is there the functor `M ↦ i_* p^* M`.

## Main results

* `LanglandsSatake.nonempty_singleFunctor_directImage_closedImmersion_iso`
* `LanglandsSatake.nonempty_pull_sectionsSupport_natIso`
* `LanglandsSatake.nonempty_restrict_graphLift_natIso`
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits Pretriangulated TopologicalSpace DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison
  SatakePackage.ClassicalLanglands.ProperComparison DerivedCategory LanglandsStatement

open AlgebraicGeometry (LoopGroup)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

/-- Two comparisons after fully faithful functors give one before them. -/
def cancelAfterRestriction {A B B' B₁ B₂ D₀ D₁ D D' : Type*} [Category A] [Category B] [Category B']
    [Category B₁] [Category B₂] [Category D₀] [Category D₁] [Category D] [Category D'] {Q : A ⥤ B}
    (T₀ : B ⥤ D₀) (T₁ : D₀ ⥤ D₁) (T₂ : D₁ ⥤ D) (F : D ⥤ D') {G : B ⥤ B₁} {S : B₁ ⥤ D}
    (r : B₁ ⥤ B₂) (S' : B₂ ⥤ D') [S'.Full] [S'.Faithful] {G₁ : B ⥤ B'} {G₂ : B' ⥤ B₂}
    (c : Q ⋙ T₀ ⋙ T₁ ⋙ T₂ ≅ Q ⋙ G ⋙ S) (a : r ⋙ S' ≅ S ⋙ F)
    (e : Q ⋙ T₀ ⋙ T₁ ⋙ T₂ ⋙ F ≅ Q ⋙ G₁ ⋙ G₂ ⋙ S') : Q ⋙ G ⋙ r ≅ Q ⋙ G₁ ⋙ G₂ :=
  Functor.fullyFaithfulCancelRight S'
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft Q
        (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft G a) ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.associator _ _ _ ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight c.symm F ≪≫ e)

/-- An isomorphism of composites of lifts to full subcategories is one of the composites. -/
def isoOfLifts {A B Db D₀ Dz Dx Dv : Type*} [Category A] [Category B] [Category Db] [Category D₀]
    [Category Dz] [Category Dx] [Category Dv] {Q : A ⥤ B} {s : B ⥤ Db} {Pb : ObjectProperty Db}
    {Pz : ObjectProperty Dz} {Px : ObjectProperty Dx} {Pv : ObjectProperty Dv}
    (t₁ : Db ⥤ D₀) (t₂ : D₀ ⥤ Dz) (gj : Dz ⥤ Dv) {gp : Db ⥤ Dx} (gi : Dx ⥤ Dv)
    {hs : ∀ X, Pb ((Q ⋙ s).obj X)} {hS : ∀ X, Pz ((Q ⋙ s ⋙ t₁ ⋙ t₂).obj X)}
    {hj : ∀ X, Pv ((Pz.ι ⋙ gj).obj X)} {hp : ∀ X, Px ((Pb.ι ⋙ gp).obj X)}
    {hi : ∀ X, Pv ((Px.ι ⋙ gi).obj X)}
    (e : Pz.lift (Q ⋙ s ⋙ t₁ ⋙ t₂) hS ⋙ Pv.lift (Pz.ι ⋙ gj) hj ≅
      Pb.lift (Q ⋙ s) hs ⋙ Px.lift (Pb.ι ⋙ gp) hp ⋙ Pv.lift (Px.ι ⋙ gi) hi) :
    Q ⋙ s ⋙ t₁ ⋙ t₂ ⋙ gj ≅ Q ⋙ s ⋙ gp ⋙ gi :=
  Functor.isoWhiskerRight e Pv.ι

/-- A map to the identity gives one between composites of lifts to full subcategories. -/
def homOfLifts {A B Db Dz : Type*} [Category A] [Category B] [Category Db] [Category Dz]
    {Q : A ⥤ B} {s : B ⥤ Db} {Pb : ObjectProperty Db} {Pz : ObjectProperty Dz} {t₁ : Db ⥤ Dz}
    {t₂ : Dz ⥤ Dz} (ι : t₂ ⟶ 𝟭 Dz) {hs : ∀ X, Pb ((Q ⋙ s).obj X)}
    {hS : ∀ X, Pz ((Q ⋙ s ⋙ t₁ ⋙ t₂).obj X)} {hj : ∀ X, Pz ((Pb.ι ⋙ t₁).obj X)} :
    Pz.lift (Q ⋙ s ⋙ t₁ ⋙ t₂) hS ⟶ Pb.lift (Q ⋙ s) hs ⋙ Pz.lift (Pb.ι ⋙ t₁) hj where
  app _ := ObjectProperty.homMk (ι.app _)
  naturality _ _ f := ObjectProperty.hom_ext _ (ι.naturality (t₁.map (s.map (Q.map f))))

/-- A map of functors that is invertible after a right adjoint `r`, the counit being invertible on
its source, identifies the source with the image under the left adjoint. -/
def isoOfIsIsoCounit {A B C D E : Type*} [Category A] [Category B] [Category C] [Category D]
    [Category E] {S : A ⥤ C} {F : A ⥤ B} {q : B ⥤ C} {j : C ⥤ D} {l : E ⥤ D} {r : D ⥤ E}
    {p : B ⥤ E} (adj : l ⊣ r) (τ : S ⟶ F ⋙ q) [IsIso (Functor.whiskerRight τ (j ⋙ r))]
    [IsIso (Functor.whiskerLeft (S ⋙ j) adj.counit)] (c : q ⋙ j ⋙ r ≅ p) :
    S ⋙ j ≅ F ⋙ p ⋙ l :=
  (Functor.rightUnitor _).symm ≪≫ (asIso (Functor.whiskerLeft (S ⋙ j) adj.counit)).symm ≪≫
    Functor.isoWhiskerRight (asIso (Functor.whiskerRight τ (j ⋙ r))) l ≪≫
    Functor.isoWhiskerLeft F (Functor.isoWhiskerRight c l)

section Single

variable [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

omit [IsAlgClosed k] in
/-- The direct image along a closed immersion of a module placed in one degree, naturally. -/
theorem nonempty_singleFunctor_directImage_closedImmersion_iso
    {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom] (i : X ⟶ Y)
    [IsClosedImmersion i.left] (n : ℤ) :
    Nonempty (singleFunctor _ n ⋙ directImage i ≅
      (transferBimoduleLeft i).embeddingImage ⋙
        singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf Y)) n) := by
  obtain ⟨_, _⟩ := preservesFiniteLimits_colimits_embeddingImage_of_isClosedImmersion i
  exact ⟨singleIsoOfMinus n (directImageIsoEmbeddingImage i i.left.isClosedEmbedding
      (isStalkFlat_transferBimoduleLeft_of_isClosedImmersion i)) ≪≫
    (transferBimoduleLeft i).embeddingImage.mapDerivedCategorySingleFunctor n⟩

variable {Z B : SmoothVariety k} (q : Z ⟶ B) (E : Closeds Z.obj.left.toTopCat)
  (W : B.obj.left.Opens)
  {Q : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf B.obj))}

/-- **The sections with support on a chart, naturally in the module.** -/
theorem nonempty_pull_sectionsSupport_natIso
    (hQ : haveI := B.property.1; ∀ M, Q M → IsHolonomicDModule M ∧ IsZeroOn M W)
    {X : SmoothVariety k} (V : Z.obj.left.Opens) (i : X ⟶ restrictOpen Z V)
    [IsClosedImmersion (toSchemeHom i)]
    (hrange : ∀ p : (restrictOpen Z V).obj.left, V.ι p ∈ E → p ∈ Set.range (toSchemeHom i))
    (hover : ∀ x, toSchemeHom (i ≫ openInclusion Z V) x ∉ E →
      toSchemeHom ((i ≫ openInclusion Z V) ≫ q) x ∈ W) (d : ℕ)
    [SmoothOfRelativeDimension d ((i ≫ openInclusion Z V) ≫ q).hom.left] :
    Nonempty (Q.ι ⋙ singleFunctor _ 0 ⋙ shriekPullback q.hom ⋙
        derivedSupportedSections E (differentialOperatorSheaf Z.obj) ⋙
          shriekPullback (openInclusion Z V).hom ≅
      Q.ι ⋙ (transferBimodule ((i ≫ openInclusion Z V) ≫ q).hom).sheafTensorOnSheaves ⋙
        (transferBimoduleLeft i.hom).embeddingImage ⋙ singleFunctor _ (-(d : ℤ))) := by
  have := B.property.1
  have := X.property.1
  have := X.property.2.2
  have := (restrictOpen Z V).property.1
  have : IsClosedImmersion i.hom.left := ‹IsClosedImmersion (toSchemeHom i)›
  have hP : HolonomicPreservation.{w} k := holonomicPreservation
  obtain ⟨I⟩ := nonempty_holonomicInputs hP
  let R := differentialOperatorSheaf Z.obj
  let : HasDerivedCategory.{u + 1} (SheafOfModules.{u} (restrictSheafRing E.compl R)) :=
    HasDerivedCategory.standard _
  let D : Z.obj.left.Opens := E.compl
  let : HasDerivedCategory.{u + 1} (SheafOfModules.{u}
      (restrictSheafRing D (differentialOperatorSheaf Z.obj))) := by assumption
  obtain ⟨J, adjJ, _, -⟩ := exists_derived_restrictModules_adjunction E.compl R
  let O := I.operations
  let F : Q.FullSubcategory ⥤ Hol.{w} B :=
    ObjectProperty.lift (holonomicComplexes B.obj) (Q.ι ⋙ singleFunctor _ 0)
      fun M => holonomicComplexes_single B.obj (hQ M.1 M.2).1
  have hΔ := fun M : Q.FullSubcategory => exists_distTriang_derivedSupportedSections (Z := E) adjJ
    ((hP.holPull q).obj (F.obj M)).obj
  choose δ hΔ using hΔ
  let S : Q.FullSubcategory ⥤ Hol.{w} Z :=
    ObjectProperty.lift (holonomicComplexes Z.obj)
      (Q.ι ⋙ singleFunctor _ 0 ⋙ shriekPullback q.hom ⋙ derivedSupportedSections E R)
      fun M => holonomicComplexes_of_distTriang_unit D adjJ _ (δ M) (hΔ M)
        ((hP.holPull q).obj (F.obj M)).property
  let τ : S ⟶ F ⋙ hP.holPull q := homOfLifts (derivedSupportedSectionsι E R)
  let j := openInclusion Z V
  have : ∀ M, IsIso ((Functor.whiskerRight τ (hP.holPull j ⋙ hP.holPull i)).app M) := fun M =>
    isIso_pull_map_of_points hP I i ((hP.holPull j).map (τ.app M)) fun x =>
      isIso_pull_map_sectionsSupport hP I q D adjJ W (F.obj M).property
        (isZero_restrictModules_of_isZeroOn (hQ M.1 M.2).2) _ (δ M) (hΔ M)
        (supportOutside_derivedSupportedSections E R _) V i hover x
  have := NatIso.isIso_of_isIso_app (Functor.whiskerRight τ (hP.holPull j ⋙ hP.holPull i))
  obtain ⟨adj, hu⟩ := I.closedAdj i ‹_›
  have := adj.fullyFaithfulLOfIsIsoUnit.full
  have := adj.fullyFaithfulLOfIsIsoUnit.faithful
  have : ∀ M, IsIso ((Functor.whiskerLeft (S ⋙ hP.holPull j) adj.counit).app M) := fun M => by
    obtain ⟨e⟩ := nonempty_push_pull_iso_of_vanishesOn hP I i (toSchemeHom j ⁻¹ᵁ D)
      (M := (hP.holPull j).obj (S.obj M))
      (fun p => (em (toSchemeHom j p ∈ E)).symm.imp id (hrange p))
      (O.vanishesOn_pull j (IsZero.of_full_of_faithful_of_isZero (holonomicComplexes _).ι _
        ((isZero_shriekPullback_openInclusion_iff Z D (S.obj M).property).2
          (supportOutside_derivedSupportedSections E R _))))
    exact adj.isIso_counit_app_of_iso e.symm
  have := NatIso.isIso_of_isIso_app (Functor.whiskerLeft (S ⋙ hP.holPull j) adj.counit)
  let p := (i ≫ j) ≫ q
  let e : S ⋙ hP.holPull j ≅ F ⋙ hP.holPull p ⋙ hP.holPush i :=
    isoOfIsIsoCounit adj τ
      (Functor.isoWhiskerLeft _ (O.pullComp i j).some ≪≫ (O.pullComp (i ≫ j) q).some)
  have : SmoothOfRelativeDimension d p.hom.left :=
    ‹SmoothOfRelativeDimension d ((i ≫ openInclusion Z V) ≫ q).hom.left›
  have : Smooth p.hom.left := SmoothOfRelativeDimension.smooth d p.hom.left
  let C := SheafOfModules.{u} (differentialOperatorSheaf X.obj)
  obtain ⟨eI⟩ := nonempty_singleFunctor_directImage_closedImmersion_iso i.hom (-(d : ℤ))
  let ep : singleFunctor _ 0 ⋙ shriekPullback p.hom ≅
      (transferBimodule p.hom).sheafTensorOnSheaves ⋙ singleFunctor C (-(d : ℤ)) :=
    Functor.isoWhiskerLeft _ (shriekPullbackSmoothIso p.hom d) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (derivedInverseImageSingleIso p.hom 0) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _
        ((singleFunctors C).shiftIso (d : ℤ) (-(d : ℤ)) 0 (by omega))
  exact ⟨isoOfLifts _ _ _ _ e ≪≫
    Functor.isoWhiskerLeft Q.ι ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight ep (directImage i.hom) ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ eI)⟩

end Single

section Graph

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (hG : HopfAlgebra.IsReductive k H) (P : HopfAlgebra.BorelTorus k H Λ)
  (ρ : MatrixRealisation k H) {M N : ℕ}

include hG P in
/-- **The lift to graphs on a chart, naturally in the module.** -/
theorem nonempty_restrict_graphLift_natIso
    {Q : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf
      (ρ.latticeAmbient (M + N) k)))}
    (hQ : ∀ A, Q A → IsHolonomicDModule A ∧ IsZeroOn A
      ⟨(closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}))ᶜ,
        isClosed_closure.isOpen_compl⟩)
    (hZ : smoothSeparated k (graphAmbient ρ M (M + N)))
    {X : SmoothVariety k} (V : (graphAmbient ρ M (M + N)).left.Opens)
    (i : X ⟶ restrictOpen ⟨graphAmbient ρ M (M + N), hZ⟩ V) [IsClosedImmersion (toSchemeHom i)]
    (hrange : ∀ p : (restrictOpen ⟨graphAmbient ρ M (M + N), hZ⟩ V).obj.left,
      V.ι p ∈ loopGraphLocus ρ M N → p ∈ Set.range (toSchemeHom i))
    (hover : ∀ x, (i ≫ openInclusion ⟨graphAmbient ρ M (M + N), hZ⟩ V).hom.left x ∉
        loopGraphLocus ρ M N →
      ((i ≫ openInclusion ⟨graphAmbient ρ M (M + N), hZ⟩ V).hom ≫ graphLattice ρ M (M + N)).left x ∉
        closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}))
    [SmoothOfRelativeDimension (jetsDimension k H (2 * M))
      ((i ≫ openInclusion ⟨graphAmbient ρ M (M + N), hZ⟩ V).hom ≫ graphLattice ρ M (M + N)).left] :
    Nonempty (Q.ι ⋙ graphLift ρ M (M + N) ⋙
        restrictDModules (openInclusion ⟨graphAmbient ρ M (M + N), hZ⟩ V).hom ≅
      Q.ι ⋙ (transferBimodule ((i ≫ openInclusion ⟨graphAmbient ρ M (M + N), hZ⟩ V).hom ≫
          graphLattice ρ M (M + N))).sheafTensorOnSheaves ⋙
        (transferBimoduleLeft i.hom).embeddingImage) := by
  let : ∀ Z : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Z)) :=
    fun _ => HasDerivedCategory.standard _
  let Z : SmoothVariety k := ⟨graphAmbient ρ M (M + N), hZ⟩
  let q : Z ⟶ ambientVariety ρ (M + N) := ObjectProperty.homMk (graphLattice ρ M (M + N))
  have hE := coe_graphLocus ρ M N
  have : SmoothOfRelativeDimension (jetsDimension k H (2 * M))
      ((i ≫ openInclusion Z V) ≫ q).hom.left :=
    ‹SmoothOfRelativeDimension (jetsDimension k H (2 * M))
      ((i ≫ openInclusion Z V).hom ≫ graphLattice ρ M (M + N)).left›
  obtain ⟨e⟩ := nonempty_pull_sectionsSupport_natIso q (graphLocus ρ M (M + N)) _ (Q := Q) hQ V i
    (fun p hp => hrange p (hE.subset hp)) (fun x hx => hover x fun h => hx (hE.ge h))
    (jetsDimension k H (2 * M))
  obtain ⟨c⟩ := nonempty_graphLift_singleFunctor_iso hG P ρ hQ
  have : IsOpenImmersion (openInclusion Z V).hom.left := inferInstanceAs (IsOpenImmersion V.ι)
  have := (restrictOpen Z V).property.1
  have := (restrictOpen Z V).property.2.2
  let n : ℤ := -(jetsDimension k H (2 * M) : ℤ)
  let r := restrictDModules (openInclusion Z V).hom
  have hp : ((i ≫ openInclusion Z V) ≫ q).hom =
      (i ≫ openInclusion Z V).hom ≫ graphLattice ρ M (M + N) := rfl
  exact ⟨cancelAfterRestriction _ _ _ (shriekPullback (openInclusion Z V).hom) r
      (singleFunctor _ n) c
      ((r.mapDerivedCategorySingleFunctor n).symm ≪≫
        Functor.isoWhiskerLeft _ (shriekPullbackOpenIso (openInclusion Z V).hom).symm) e ≪≫
    Functor.isoWhiskerLeft Q.ι (Functor.isoWhiskerRight (transferPullbackCongr hp) _)⟩

end Graph

end SatakePackage.LanglandsSatake

end
