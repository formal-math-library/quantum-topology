import Canon.LanglandsSatake.GraphLift
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.DerivedSupportedSections
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.CostalkSupport
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.LiftLocal
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.HolonomicOperations

/-!
# The local form of the lift to graphs

On an open `V` of a graph ambient with a closed subvariety `i : X ⟶ V` which contains the locus of
loops in `V`, lies over an open `W` of the window off the locus and is smooth of the dimension of
the jets over the window by `p`, the lift of a holonomic module `M` vanishing on `W` is `i_* p^* M`.
The lift is built with the standard derived categories, so this is an isomorphism of modules; it
gives the isomorphism of complexes in degree zero for any derived categories.

## Main results

* `LanglandsSatake.nonempty_restrict_graphLift_iso`
* `LanglandsSatake.nonempty_pull_graphLift_iso`
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits Pretriangulated TopologicalSpace DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison
  SatakePackage.ClassicalLanglands.ProperComparison DerivedCategory LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

variable {k : Type u} [Field k]

variable [CharZero k]

/-- The direct image of modules along a closed immersion is exact. -/
theorem preservesFiniteLimits_colimits_embeddingImage_of_isClosedImmersion
    {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom] (i : X ⟶ Y)
    [IsClosedImmersion i.left] :
    PreservesFiniteLimits (transferBimoduleLeft i).embeddingImage ∧
      PreservesFiniteColimits (transferBimoduleLeft i).embeddingImage :=
  (isStalkFlat_transferBimoduleLeft_of_isClosedImmersion
      i).preservesFiniteLimits_colimits_embeddingImage
    i.left.isClosedEmbedding

section Derived

variable [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {Z X : SmoothVariety k} (V : Z.obj.left.Opens) (i : X ⟶ restrictOpen Z V)
  [IsClosedImmersion (toSchemeHom i)] (G : SheafOfModules.{u} (differentialOperatorSheaf Z.obj))
  (L : SheafOfModules.{u} (differentialOperatorSheaf X.obj))

/-- A module is a direct image over an open exactly when it is one as a complex in degree zero. -/
theorem nonempty_pull_single_iso_iff :
    Nonempty ((shriekPullback (openInclusion Z V).hom).obj ((singleFunctor _ 0).obj G) ≅
      (directImage i.hom).obj ((singleFunctor _ 0).obj L)) ↔
    Nonempty ((restrictDModules (openInclusion Z V).hom).obj G ≅
      (transferBimoduleLeft i.hom).embeddingImage.obj L) := by
  have : IsOpenImmersion (openInclusion Z V).hom.left := inferInstanceAs (IsOpenImmersion V.ι)
  have : IsClosedImmersion i.hom.left := ‹IsClosedImmersion (toSchemeHom i)›
  obtain ⟨_, _⟩ := preservesFiniteLimits_colimits_embeddingImage_of_isClosedImmersion i.hom
  let a : (shriekPullback (openInclusion Z V).hom).obj ((singleFunctor _ 0).obj G) ≅
      (singleFunctor _ 0).obj ((restrictDModules (openInclusion Z V).hom).obj G) :=
    (shriekPullbackOpenIso (openInclusion Z V).hom).app _ ≪≫
      ((restrictDModules (openInclusion Z V).hom).mapDerivedCategorySingleFunctor 0).app G
  let b : (directImage i.hom).obj ((singleFunctor _ 0).obj L) ≅
      (singleFunctor _ 0).obj ((transferBimoduleLeft i.hom).embeddingImage.obj L) :=
    (directImageIsoEmbeddingImage i.hom i.hom.left.isClosedEmbedding
        (isStalkFlat_transferBimoduleLeft_of_isClosedImmersion i.hom)).app
          ⟨_, mem_minus_singleFunctor 0 L⟩ ≪≫
      ((transferBimoduleLeft i.hom).embeddingImage.mapDerivedCategorySingleFunctor 0).app L
  exact ⟨fun ⟨e⟩ => ⟨(singleFunctor _ 0).preimageIso (a.symm ≪≫ e ≪≫ b)⟩,
    fun ⟨e⟩ => ⟨a ≪≫ (singleFunctor _ 0).mapIso e ≪≫ b.symm⟩⟩

end Derived

section Supported

variable [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{u + 1} k} (I : HolonomicInputs P) [IsAlgClosed k]

include I in
/-- **The local form of sections with support**, as modules: over an open `V` with a closed
subvariety which contains the support in `V`. -/
theorem nonempty_restrict_homology_supportedSections_iso {Z B X : SmoothVariety k} (q : Z ⟶ B)
    (E : Closeds Z.obj.left.toTopCat) (W : B.obj.left.Opens)
    {M : SheafOfModules.{u} (differentialOperatorSheaf B.obj)}
    (hM : haveI := B.property.1; IsHolonomicDModule M) (hW : IsZeroOn M W)
    (V : Z.obj.left.Opens) (i : X ⟶ restrictOpen Z V) [IsClosedImmersion (toSchemeHom i)]
    (hrange : ∀ p : (restrictOpen Z V).obj.left, V.ι p ∈ E → p ∈ Set.range (toSchemeHom i))
    (hover : ∀ x, (i ≫ openInclusion Z V).hom.left x ∉ E →
      ((i ≫ openInclusion Z V).hom ≫ q.hom).left x ∈ W) (d : ℕ)
    [SmoothOfRelativeDimension d ((i ≫ openInclusion Z V) ≫ q).hom.left]
    {G : SheafOfModules.{u} (differentialOperatorSheaf B.obj) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf Z.obj)}
    (hG : G = singleFunctor _ 0 ⋙ shriekPullback q.hom ⋙
      derivedSupportedSections E (differentialOperatorSheaf Z.obj) ⋙ homologyFunctor _ (-(d : ℤ))) :
    Nonempty ((restrictDModules (openInclusion Z V).hom).obj (G.obj M) ≅
      (transferBimoduleLeft i.hom).embeddingImage.obj
        ((transferBimodule ((i ≫ openInclusion Z V) ≫ q).hom).sheafTensorOnSheaves.obj M)) := by
  let : HasDerivedCategory.{u + 1} (SheafOfModules.{u}
      (restrictSheafRing E.compl (differentialOperatorSheaf Z.obj))) :=
    HasDerivedCategory.standard _
  let D : Z.obj.left.Opens := E.compl
  let : HasDerivedCategory.{u + 1} (SheafOfModules.{u}
      (restrictSheafRing D (differentialOperatorSheaf Z.obj))) := by assumption
  obtain ⟨J, adjJ, _, -⟩ := exists_derived_restrictModules_adjunction E.compl
    (differentialOperatorSheaf Z.obj)
  obtain ⟨δ, hΔ⟩ := exists_distTriang_derivedSupportedSections (Z := E) adjJ
    ((shriekPullback q.hom).obj ((singleFunctor _ 0).obj M))
  rw [hG, Functor.comp_obj, Functor.comp_obj, Functor.comp_obj]
  exact (nonempty_pull_single_iso_iff V i _ _).1 (nonempty_pull_homology_sectionsSupport_iso P I q D
    adjJ W (holonomicComplexes_single B.obj hM) (isZero_restrictModules_of_isZeroOn hW) _ δ hΔ
    (supportOutside_derivedSupportedSections E _ _) V i
    (fun p => (em (V.ι p ∈ E)).symm.imp id (hrange p)) (fun x hx => hover x hx) d)

end Supported

variable [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) (a b : ℕ) (hZ : smoothSeparated k (graphAmbient ρ a b))
  (hB : smoothSeparated k (ρ.latticeAmbient b k)) (W : (ρ.latticeAmbient b k).left.Opens)
  {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
  (hM : haveI := hB.1; IsHolonomicDModule M) (hW : IsZeroOn M W)
  {X : SmoothVariety k} (V : (graphAmbient ρ a b).left.Opens)
  (i : X ⟶ restrictOpen ⟨graphAmbient ρ a b, hZ⟩ V) [IsClosedImmersion (toSchemeHom i)]
  [SmoothOfRelativeDimension (jetsDimension k H (2 * a))
    ((i ≫ openInclusion ⟨graphAmbient ρ a b, hZ⟩ V).hom ≫ graphLattice ρ a b).left]
  (hrange : ∀ p : (restrictOpen ⟨graphAmbient ρ a b, hZ⟩ V).obj.left,
    V.ι p ∈ graphLocus ρ a b → p ∈ Set.range (toSchemeHom i))
  (hover : ∀ x, (i ≫ openInclusion ⟨graphAmbient ρ a b, hZ⟩ V).hom.left x ∉ graphLocus ρ a b →
    ((i ≫ openInclusion ⟨graphAmbient ρ a b, hZ⟩ V).hom ≫ graphLattice ρ a b).left x ∈ W)

include hB hM hW hrange hover in
/-- **The local form of the lift to graphs**, as modules. -/
theorem nonempty_restrict_graphLift_iso :
    Nonempty ((restrictDModules (openInclusion ⟨graphAmbient ρ a b, hZ⟩ V).hom).obj
        ((graphLift ρ a b).obj M) ≅
      (transferBimoduleLeft i.hom).embeddingImage.obj
        ((transferBimodule ((i ≫ openInclusion ⟨graphAmbient ρ a b, hZ⟩ V).hom ≫
          graphLattice ρ a b)).sheafTensorOnSheaves.obj M)) := by
  let : ∀ T : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T)) :=
    fun _ => HasDerivedCategory.standard _
  let Z : SmoothVariety k := ⟨graphAmbient ρ a b, hZ⟩
  let B : SmoothVariety k := ⟨ρ.latticeAmbient b k, hB⟩
  let q : Z ⟶ B := ObjectProperty.homMk (graphLattice ρ a b)
  have hP : HolonomicPreservation.{u + 1} k := holonomicPreservation
  obtain ⟨I⟩ := nonempty_holonomicInputs hP
  have : SmoothOfRelativeDimension (jetsDimension k H (2 * a))
      ((i ≫ openInclusion Z V) ≫ q).hom.left :=
    ‹SmoothOfRelativeDimension (jetsDimension k H (2 * a))
      ((i ≫ openInclusion Z V).hom ≫ graphLattice ρ a b).left›
  exact nonempty_restrict_homology_supportedSections_iso I q (graphLocus ρ a b) W hM hW V i hrange
    hover (jetsDimension k H (2 * a)) rfl

variable [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

include hB hM hW hrange hover in
/-- **The local form of the lift to graphs**, as complexes in degree zero. -/
theorem nonempty_pull_graphLift_iso :
    Nonempty ((shriekPullback (openInclusion ⟨graphAmbient ρ a b, hZ⟩ V).hom).obj
        ((singleFunctor _ 0).obj ((graphLift ρ a b).obj M)) ≅
      (directImage i.hom).obj ((singleFunctor _ 0).obj
        ((transferBimodule ((i ≫ openInclusion ⟨graphAmbient ρ a b, hZ⟩ V).hom ≫
          graphLattice ρ a b)).sheafTensorOnSheaves.obj M))) :=
  (nonempty_pull_single_iso_iff (Z := ⟨graphAmbient ρ a b, hZ⟩) V i _ _).2
    (nonempty_restrict_graphLift_iso ρ a b hZ hB W hM hW V i hrange hover)

end SatakePackage.LanglandsSatake

end
