import Canon.Lemmas.LanglandsStatement.DeRhamDualityParts
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.LiftDeltaJets
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.TargetInjective
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Pinning.ChernNaturality
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.IntegrateReading
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.SurjInduction.OrbitLineRestrict

/-!
# Holonomic complexes and the functions of one dimension

The functions `O_n` of the part of dimension `n` form a holonomic complex. Along a map `f` smooth of
relative dimension `d` into that part, `f^* O_n = O[-d]` and `f^! O_n = O[d]`. Holonomic complexes
have holonomic supported parts, so classes with supports of a holonomic module are maps of holonomic
complexes.

## Main results

* `SatakeTheory.readsClasses_hol`
* `SatakeTheory.nonempty_inverseImages_holFunctions`
-/

noncomputable section

universe w u v

open CategoryTheory Limits Pretriangulated Abelian AlgebraicGeometry TopologicalSpace Opposite
  DerivedCategory DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsSatake
  SatakePackage.LanglandsSatake ClassicalLanglands.ProperComparison
  SatakePackage.ClassicalLanglands.ProperComparison

namespace SatakePackage.SatakeTheory

open SatakePackage

attribute [local instance] SheafOfModules.hasExt

section Operations

variable {k : Type u} [Field k] {H : SmoothVariety k → Type v} [∀ X, Category.{w} (H X)]
  [∀ X, HasShift (H X) ℤ] [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)]
  (O : Operations H) {X U Y : SmoothVariety k} (g : X ⟶ U) (j : U ⟶ Y)
  [IsOpenImmersion (toSchemeHom j)] {QX : H X} {QU : H U} {QY : H Y}

/-- The inverse images along a map into an open part. -/
theorem nonempty_inverseImages_comp (eU : (O.pull j).obj QY ≅ QU) {d : ℤ}
    (eS : (O.star g).obj QU ≅ QX⟦-d⟧) (eP : (O.pull g).obj QU ≅ QX⟦d⟧) :
    Nonempty ((O.star (g ≫ j)).obj QY ≅ QX⟦-d⟧) ∧ Nonempty ((O.pull (g ≫ j)).obj QY ≅ QX⟦d⟧) :=
  ⟨⟨((O.starComp g j).some.app QY).symm ≪≫
      (O.star g).mapIso ((O.nonempty_star_iso_pull j).some.app QY ≪≫ eU) ≪≫ eS⟩,
    ⟨((O.pullComp g j).some.app QY).symm ≪≫ (O.pull g).mapIso eU ≪≫ eP⟩⟩

/-- A smooth map into an open part comes from one to that part. -/
theorem exists_comp_openInclusion (f : X ⟶ Y) (d : ℕ) [hd : SmoothOfRelativeDimension d f.hom.left]
    (V : Y.obj.left.Opens) (hf : ∀ x, toSchemeHom f x ∈ V) :
    ∃ g : X ⟶ restrictOpen Y V, SmoothOfRelativeDimension d g.hom.left ∧
      g ≫ openInclusion Y V = f := by
  have hr : Set.range f.hom.left ⊆ Set.range V.ι := by
    rintro _ ⟨x, rfl⟩
    exact V.range_ι.ge (hf x)
  let l : X.obj.left ⟶ V := IsOpenImmersion.lift V.ι f.hom.left hr
  have h : l ≫ V.ι = f.hom.left := IsOpenImmersion.lift_fac _ _ hr
  have := smoothOfRelativeDimension_isStableUnderBaseChange d
  have hp : IsPullback (𝟙 _) l f.hom.left V.ι :=
    .of_horiz_isIso_mono ⟨(Category.id_comp _).trans h.symm⟩
  exact ⟨ObjectProperty.homMk (Over.homMk l
      ((IsOpenImmersion.lift_fac_assoc _ _ hr Y.obj.hom).trans (Over.w f.hom))),
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension d) hp hd,
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext h)⟩

end Operations

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- The functions as a holonomic complex. -/
def holStructureModule (X : SmoothVariety k) : Hol.{w} X :=
  haveI := X.property.1
  ⟨(singleFunctor _ 0).obj (structureModule X.obj),
    ProperComparison.holonomicComplexes_single _ isHolonomicDModule_structureModule⟩

/-- The functions of the part of dimension `n` as a holonomic complex. -/
def holFunctions (X : SmoothVariety k) (n : ℕ) : Hol.{w} X :=
  haveI := X.property.1
  ⟨(singleFunctor _ 0).obj (structureModuleOfDim X.obj n),
    LanglandsStatement.holonomicComplexes_single (isHolonomicDModule_structureModuleOfDim n)⟩

/-- Holonomic complexes have holonomic supported parts. -/
theorem hasSupportedParts_hol (P : HolonomicPreservation.{w} k) (X : SmoothVariety k)
    (U : X.obj.left.Opens) :
    HasSupportedParts U (holonomicComplexes X.obj).ι (P.holPull (openInclusion X U)).kernel := by
  let i : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u} (restrictSheafRing U (differentialOperatorSheaf X.obj))) :=
    HasDerivedCategory.standard _
  exact ⟨i, exists_holonomic_supportedPart P X U⟩

variable [IsAlgClosed k] {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P)
  {X Y : SmoothVariety k} (f : X ⟶ Y) (d : ℕ)

/-- Classes with supports of a holonomic module are maps of holonomic complexes. -/
theorem readsClasses_hol [Smooth X.obj.hom] (Z : Closeds X.obj.left) (n : ℕ)
    {M : SheafOfModules.{u} (differentialOperatorSheaf X.obj)}
    (hM : ∀ x, x ∉ Z → IsZero ((SheafOfModules.stalkAb _ x).obj M)) {p : ℕ} {T : Hol.{w} X}
    (e : T.obj ≅ ((singleFunctor _ 0).obj M)⟦(p : ℤ)⟧) :
    ReadsClasses (I.operations.vanishesOn X Z.compl) (holFunctions X n) p
      (ReachesIn Z.isClosed (A := structureModuleOfDim X.obj n) (M := M)
        (structureModuleOfDim X.obj n)) T :=
  (hasSupportedParts_hol P X Z.compl).readsClasses Z.isClosed rfl (Iso.refl _) hM e
    fun r => ((holonomicComplexes X.obj).ι.commShiftIso (r : ℤ)).app _

/-- No classes with supports, no maps of holonomic complexes. -/
theorem receivesNothing_hol [Smooth X.obj.hom] {Z : Set X.obj.left} (hZ : IsClosed Z)
    {U : X.obj.left.Opens} (hU : (U : Set X.obj.left) = Zᶜ) {m : ℕ}
    (h : Subsingleton (Ext.{u} ((extendByZero hZ.isLocallyClosed).obj (structureModule X.obj))
      (structureModule X.obj) m)) :
    ReceivesNothing (I.operations.vanishesOn X U) (holStructureModule X)
      ((holStructureModule X)⟦(m : ℤ)⟧) :=
  (hasSupportedParts_hol P X U).receivesNothing hZ hU (Iso.refl _)
    (((holonomicComplexes X.obj).ι.commShiftIso (m : ℤ)).app _) h

/-- Over a piece without classes maps to a part come from the smaller closed subset. -/
theorem factorsInto_hol [Smooth X.obj.hom] {Z Z' : Closeds X.obj.left} (hZ : Z' ≤ Z) {n m : ℕ}
    (hC : IsLocallyClosed ((Z : Set X.obj.left) \ Z'))
    (h : Subsingleton (Ext.{u} ((extendByZero hC).obj (structureModuleOfDim X.obj n))
      (structureModuleOfDim X.obj n) m)) :
    FactorsInto (I.operations.vanishesOn X Z.compl) (I.operations.vanishesOn X Z'.compl)
      (holFunctions X n) ((holFunctions X n)⟦(m : ℤ)⟧) :=
  (hasSupportedParts_hol P X Z.compl).factorsInto (hasSupportedParts_hol P X Z'.compl)
    Z.isClosed rfl Z'.isClosed rfl (Iso.refl _)
    (((holonomicComplexes X.obj).ι.commShiftIso (m : ℤ)).app _) hZ hC h

include I in
/-- `f^* O = O[-d]`. -/
theorem nonempty_holStar_structureModule_iso [SmoothOfRelativeDimension d f.hom.left] :
    Nonempty ((P.holStar f).obj (holStructureModule Y) ≅
      (holStructureModule X)⟦(-(d : ℤ))⟧) := by
  have := X.property.1
  have := Y.property.1
  obtain ⟨e⟩ := nonempty_holStar_iso_derivedInverseImage I f d
  exact ⟨(holonomicComplexes X.obj).ι.preimageIso (e.app _ ≪≫ (shiftFunctor _ _).mapIso
      (derivedInverseImageStructureModuleIso f.hom) ≪≫
    (((holonomicComplexes X.obj).ι.commShiftIso (-(d : ℤ))).app (holStructureModule X)).symm)⟩

omit [IsAlgClosed k] in
/-- `f^! O = O[d]`. -/
theorem nonempty_holPull_structureModule_iso [SmoothOfRelativeDimension d f.hom.left] :
    Nonempty ((P.holPull f).obj (holStructureModule Y) ≅
      (holStructureModule X)⟦(d : ℤ)⟧) := by
  have := X.property.1
  have := Y.property.1
  have := X.property.2.2
  have : Smooth f.hom.left := SmoothOfRelativeDimension.smooth d _
  obtain ⟨e⟩ := nonempty_shriekPullback_structureModule_iso f.hom d
  exact ⟨(holonomicComplexes X.obj).ι.preimageIso (e ≪≫
    (((holonomicComplexes X.obj).ι.commShiftIso (d : ℤ)).app (holStructureModule X)).symm)⟩

variable {n : ℕ}

omit [IsAlgClosed k] in
/-- The functions of the part of dimension `n` on an open of that part. -/
theorem nonempty_holPull_holFunctions_iso [IsOpenImmersion f.hom.left]
    (hf : ∀ x, toSchemeHom f x ∈ dimensionLocus Y.obj n) :
    Nonempty ((P.holPull f).obj (holFunctions Y n) ≅ holStructureModule X) := by
  have := X.property.1
  have := Y.property.1
  have htop : dimensionLocus X.obj n = ⊤ :=
    top_le_iff.1 fun x _ => preimage_dimensionLocus_le f.hom n (hf x)
  obtain ⟨e⟩ := nonempty_restrict_structureModuleOfDim_iso_of_top f.hom htop
  have := isIso_sectionsSupportedInι (structureModule X.obj) htop
  exact ⟨(holonomicComplexes X.obj).ι.preimageIso ((shriekPullbackOpenIso f.hom).app _ ≪≫
    ((restrictDModules f.hom).mapDerivedCategorySingleFunctor 0).app _ ≪≫
      (singleFunctor _ 0).mapIso (e ≪≫ asIso (sectionsSupportedInι (structureModule X.obj) _)))⟩

/-- **The inverse images of the functions of the part of dimension `n`** along a smooth map into
that part. -/
theorem nonempty_inverseImages_holFunctions [SmoothOfRelativeDimension d f.hom.left]
    (hf : ∀ x, toSchemeHom f x ∈ dimensionLocus Y.obj n) :
    Nonempty ((I.operations.star f).obj (holFunctions Y n) ≅
      (holStructureModule X)⟦(-(d : ℤ))⟧) ∧
    Nonempty ((I.operations.pull f).obj (holFunctions Y n) ≅ (holStructureModule X)⟦(d : ℤ)⟧) := by
  obtain ⟨g, hg, h⟩ := exists_comp_openInclusion f d _ hf
  have eU : Nonempty ((I.operations.pull (openInclusion Y (dimensionLocus Y.obj n))).obj
      (holFunctions Y n) ≅ holStructureModule _) :=
    nonempty_holPull_holFunctions_iso (P := P) _ fun x => x.2
  have eS : Nonempty ((I.operations.star g).obj (holStructureModule _) ≅
      (holStructureModule X)⟦(-(d : ℤ))⟧) := nonempty_holStar_structureModule_iso I g d
  have eP : Nonempty ((I.operations.pull g).obj (holStructureModule _) ≅
      (holStructureModule X)⟦(d : ℤ)⟧) := nonempty_holPull_structureModule_iso (P := P) g d
  rw [← h]
  exact nonempty_inverseImages_comp I.operations g _ eU.some eS.some eP.some

end SatakePackage.SatakeTheory

end
