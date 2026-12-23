import Canon.Lemmas.AlgebraicGeometry.SmoothGeometricallyReduced
import Canon.Lemmas.ClassicalLanglands.DModule.PureDimension
import Canon.Lemmas.ClassicalLanglands.DModule.SubsetDimension
import Canon.Lemmas.ClassicalLanglands.LocalFrame.ChartedSubscheme
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.Operations
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.FieldPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SchemePoints
import Canon.Lemmas.SatakeTheory.ConvolutionNotions.ClosedIntermediate
import Canon.Lemmas.SatakeTheory.Existence.InverseImage.PartInverse
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.CompactMaps
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.OpenPart
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.Comparisons
import Canon.Lemmas.SatakeCategory.SmoothPullbackIntermediate

/-!
# Crystals of intermediate extensions

The crystal of the intermediate extension of the structure sheaf of a smooth subvariety is a
shifted structure sheaf near each point of the subvariety.

## Main definition

* `SatakeTheory.HeckeSlices.singleCrystal`: the crystal of a module in one degree.

## Main results

* `SatakeTheory.HeckeSlices.isZero_pull_singleCrystal`: it vanishes where the module does.
* `SatakeTheory.HeckeSlices.exists_pull_singleCrystal_iso`: intermediate extensions.
* `SatakeTheory.HeckeSlices.exists_pull_singleCrystal_iso_of_range_eq`: the shift is the codimension.
-/

noncomputable section

universe w u

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry DerivedGeometry
  LanglandsStatement LanglandsSpectral LanglandsTheory SatakeTheory.Transforms
open ClassicalLanglands (IsIntermediateExtensionOfStructure IsZeroOn dimensionLocus
  dimensionLocus_eq_top_of_smoothOfRelativeDimension dimensionPairLocus iSup_dimensionPairLocus
  mem_dimensionLocus_of_range_inter_eq)
open ClassicalLanglands.ProperComparison (openInclusion restrictOpen)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open DerivedGeometry.SmoothCrystals (fromKFlat qcQuasiIso)
open InfinityCat.Operators (underlyingToColoursIso)
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)
open SatakeTheory.CoarseFunctor (nonempty_toColours_unitObject_iso)

namespace SatakeTheory.HeckeSlices

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k : Type u} [Field k] [CharZero k] {X Z : (smoothSeparatedFiniteType k).FullSubcategory}
  {M : DModule X.obj}

/-- **The carrier of an intermediate extension** is near each of its points an irreducible smooth
closed subscheme of an open part. -/
theorem exists_irreducible_closedImmersion {S : Set X.obj.left} (hS : IsLocallyClosed S)
    (hM : IsIntermediateExtensionOfStructure X.obj S M.obj) {x : X.obj.left} (hx : x ∈ S) :
    ∃ (U : X.obj.left.Opens) (Z : (smoothSeparatedFiniteType k).FullSubcategory)
      (g : Z ⟶ restrictOpen X U), x ∈ U ∧ IsClosedImmersion g.hom.left ∧
        IrreducibleSpace Z.obj.left ∧ Set.range g.hom.left = U.ι ⁻¹' S := by
  obtain ⟨Z₀, f, _, _, rfl⟩ := exists_smooth_immersion_of_charts hS fun x hx => by
    obtain ⟨V, hV, n, c, T, hxV, hT, -⟩ := hM.2.2.2 x hx
    exact ⟨V, hV, n, c, T, hxV, hT⟩
  obtain ⟨z, rfl⟩ := hx
  obtain ⟨c, -, hd, ho, q, rfl⟩ := exists_domain_chart z
  let B : CommAlgCat.{u} k := c.1.obj
  have : IsDomain (B ⧸ nilradical B) := by
    have : (nilradical B).IsPrime := (nilradical_eq_zero B).symm ▸ Ideal.isPrime_bot
    exact Ideal.Quotient.isDomain _
  let Z : Over (Spec (CommRingCat.of k)) :=
    (algSpec (CommRingCat.of k)).obj (op ((CommAlgCat.nilradicalReduction k).obj B))
  let i : Z ⟶ Z₀ := c.2
  have : IsOpenImmersion i.left := ho
  have : IrreducibleSpace Z.left :=
    inferInstanceAs (IrreducibleSpace (PrimeSpectrum (B ⧸ nilradical B)))
  have : IsAffineHom Z.hom := inferInstanceAs (IsAffineHom (Spec.map _))
  have hZ : smoothSeparatedFiniteType k Z :=
    ⟨Over.w i ▸ inferInstance, inferInstance, inferInstance⟩
  obtain ⟨O, hO, hO'⟩ := f.left.isEmbedding.isInducing.isOpen_iff.1
    i.left.isOpenEmbedding.isOpen_range
  let U : X.obj.left.Opens := ⟨O, hO⟩ ⊓ f.left.coborderRange
  have hU : Set.range (i ≫ f).left = Set.range f.left ∩ U := by
    have h : Set.range (i ≫ f).left = O ∩ Set.range f.left :=
      (Set.range_comp f.left i.left).trans (hO' ▸ Set.image_preimage_eq_inter_range)
    rw [h]
    exact subset_antisymm (fun y hy => ⟨hy.2, hy.1, subset_coborder hy.2⟩)
      fun y hy => ⟨hy.2.1, hy.1⟩
  have hUι : Set.range (i ≫ f).left ⊆ Set.range U.ι :=
    (hU.trans_subset Set.inter_subset_right).trans_eq U.range_ι.symm
  let g : Z.left ⟶ U := IsOpenImmersion.lift U.ι (i ≫ f).left hUι
  have hg : g ≫ U.ι = (i ≫ f).left := IsOpenImmersion.lift_fac _ _ _
  have hr : Set.range g = U.ι ⁻¹' Set.range f.left := by
    have h : U.ι '' Set.range g = Set.range f.left ∩ U :=
      (Set.range_comp U.ι g).symm.trans
        ((congrArg (fun q : Z.left ⟶ _ => Set.range q) hg).trans hU)
    rw [← U.ι.isOpenEmbedding.injective.preimage_image (Set.range g), h, Set.preimage_inter]
    exact Set.inter_eq_left.2 fun y _ => y.2
  have hcl : IsClosed (Set.range g) := by
    have h : Set.range g = U.ι ⁻¹' closure (Set.range f.left) := hr.trans
      (subset_antisymm (Set.preimage_mono subset_closure) fun y hy =>
        (closure_inter_coborder (s := Set.range f.left)).le ⟨hy, y.2.2⟩)
    exact h ▸ isClosed_closure.preimage U.ι.continuous
  have : IsImmersion (i.left ≫ f.left) := inferInstance
  have : IsImmersion (g ≫ U.ι) := hg ▸ this
  have := IsImmersion.of_comp g U.ι
  exact ⟨U, ⟨Z, hZ⟩,
    ObjectProperty.homMk (Over.homMk g (((reassoc_of% hg) _).trans (Over.w (i ≫ f)))),
    hU.subset.trans Set.inter_subset_right ⟨q, rfl⟩,
    IsClosedImmersion.of_isPreimmersion g hcl, ‹_›, hr⟩

/-- Pullback of a crystal along a composite. -/
theorem nonempty_pull_comp_iso {A B C : Over (Spec (CommRingCat.of k))} (f : A ⟶ B) (g : B ⟶ C)
    {F : Transforms.Crystals (schemePoints C)} {G : Transforms.Crystals (schemePoints B)}
    {H : Transforms.Crystals (schemePoints A)} (e : (Crystals.pull (schemeMap g)).obj F ≅ G)
    (e' : (Crystals.pull (schemeMap f)).obj G ≅ H) :
    Nonempty ((Crystals.pull (schemeMap (f ≫ g))).obj F ≅ H) := by
  let i : Crystals.pull (schemeMap (f ≫ g)) ≅
      Crystals.pull (schemeMap g) ⋙ Crystals.pull (schemeMap f) :=
    eqToIso ((congrArg Crystals.pull (schemeMap_comp f g).symm).trans (Crystals.pull_comp _ _))
  exact ⟨i.app F ≪≫ (Crystals.pull (schemeMap f)).mapIso e ≪≫ e'⟩

variable
  [∀ X : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule X.obj)]
  {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
    HoCrystals (schemePrestack X.obj)}

variable (E) in
/-- The crystal of a module in one degree. -/
abbrev singleCrystal (M : DModule X.obj) (m : ℤ) : Transforms.Crystals (schemePoints X.obj) :=
  (Crystals.ofStable _).obj ((E X).obj ((DerivedCategory.singleFunctor _ m).obj M))

variable (hE : AreComparisons E) (m : ℤ)

include hE

/-- **The crystal of a module vanishes where the module does.** -/
theorem isZero_pull_singleCrystal {U : X.obj.left.Opens} (hM : IsZeroOn M.obj U)
    {Y : Over (Spec (CommRingCat.of k))} (v : Y ⟶ X.obj) (hv : Set.range v.left ⊆ U) :
    IsZero ((Crystals.pull (schemeMap v)).obj (singleCrystal E M m)) :=
  (isZero_pull_iff_homologyVanishes (schemeMap v) _).2 fun y n =>
    ((hE.isCrystalComparison X).vanishesOn_single (Iso.refl _) hM).homologyVanishes
      (((pointRange_classicalPointAt_dgPointsMap v y).le.trans
        (Set.image_subset_range _ _)).trans hv) n

/-- The crystal of the functions in one degree is a shift of the unit. -/
theorem nonempty_singleCrystal_structureSheaf_iso :
    Nonempty (singleCrystal E (DModule.structureSheaf X.obj) m ≅ (𝟙_ _)⟦-m⟧) := by
  have := quasicategory_dgAlgebra k
  let O := DModule.structureSheaf X.obj
  obtain ⟨u⟩ := hE.nonempty_unit X
  obtain ⟨j⟩ := nonempty_toColours_unitObject_iso (isCoCartesianFamily_moduleFamilyProj k)
    (schemePoints X.obj).deRham
  obtain ⟨i⟩ := StableHomotopy.nonempty_shift_iso (isStableCategory_qcoh _)
    ((hE.isCrystalComparison X).isShift (n := -m)
      (((DerivedCategory.singleFunctors _).shiftIso (-m) m 0 (by ring)).symm.app O) u
        (F' := ((E X).obj ((DerivedCategory.singleFunctor _ m).obj O)).as.as) (Iso.refl _))
  exact ⟨(Crystals.ofStable _).mapIso i.symm ≪≫ ((Crystals.ofStable _).commShiftIso (-m)).app _ ≪≫
    (shiftFunctor _ (-m)).mapIso j⟩

/-- The crystal of a module restricts along a smooth map to that of the inverse image. -/
theorem nonempty_pull_singleCrystal_iso (f : Z ⟶ X) [Smooth f.hom.left] :
    Nonempty ((Crystals.pull (schemeMap f.hom)).obj (singleCrystal E M m) ≅
      singleCrystal E ((transferDModule f.hom).obj M) m) := by
  have := hE.isLocalization X
  have := preservesFiniteLimits_transferDModule f.hom
  have := preservesFiniteColimits_transferDModule f.hom
  obtain ⟨i⟩ := hE.nonempty_pullback f
  obtain ⟨e⟩ := nonempty_mapDerivedCategory_transferDModule_iso f.hom i
  exact ⟨(underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback
    (deRhamMap (schemeMap f.hom)))).app _ ≪≫ (Crystals.ofStable _).mapIso (e.symm.app _ ≪≫
      (E Z).mapIso (((transferDModule f.hom).mapDerivedCategorySingleFunctor m).app M))⟩

variable [IsAlgClosed k]

/-- The crystal of the intermediate extension of a closed irreducible subvariety restricts to a
structure sheaf on it, shifted by the codimension. -/
theorem nonempty_pull_singleCrystal_iso_of_isClosedImmersion (g : Z ⟶ X)
    [IsClosedImmersion g.hom.left] [IrreducibleSpace Z.obj.left]
    (hM : IsIntermediateExtensionOfStructure X.obj (Set.range g.hom.left) M.obj) {p : ℕ × ℕ}
    {z : Z.obj.left} (hp : z ∈ dimensionPairLocus g.hom p) :
    Nonempty ((Crystals.pull (schemeMap g.hom)).obj (singleCrystal E M m) ≅
      (𝟙_ _)⟦(p.2 - p.1 - m : ℤ)⟧) := by
  have := (hE.isCrystalComparison Z).isEquivalence
  have := hE.isLocalization X
  have : QuasiCompact Z.obj.hom := Z.property.2.2
  obtain ⟨i⟩ := hE.nonempty_pullback g
  obtain ⟨e⟩ := nonempty_partCrystal_obj_iso g.hom (p := p) (m := m) (n := m - (p.2 - p.1))
    (add_sub_cancel _ _) ((qcQuasiIso X.obj).inverseImage (fromKFlat X.obj)) i
    (M := DModule.structureSheaf Z.obj) (fun V hV W hW => by
      have hV' : V = ⊥ := by
        by_contra h
        obtain ⟨y, hy⟩ := V.ne_bot_iff_nonempty.1 h
        obtain ⟨q, hq, hq'⟩ := nonempty_preirreducible_inter V.isOpen
          (dimensionPairLocus g.hom p).isOpen ⟨y, hy⟩ ⟨z, hp⟩
        exact (disjoint_iff.1 hV).le ⟨hq, hq'⟩
      exact ClassicalLanglands.subsingleton_sections_of_le_bot _ (hW.trans_eq hV'))
    (hM.nonempty_iso_pushforwardDModule g.hom) (Iso.refl _)
  obtain ⟨u⟩ := nonempty_singleCrystal_structureSheaf_iso hE (X := Z) (m - (p.2 - p.1))
  rw [neg_sub] at u
  exact ⟨(underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback
    (deRhamMap (schemeMap g.hom)))).app _ ≪≫ (Crystals.ofStable _).mapIso e ≪≫ u⟩

/-- The crystal of an intermediate extension near a point of the subvariety, which is there an
immersed smooth scheme, is on it the structure sheaf, shifted by the codimension. -/
theorem exists_immersion_pull_singleCrystal_iso {S : Set X.obj.left} (hS : IsLocallyClosed S)
    (hM : IsIntermediateExtensionOfStructure X.obj S M.obj) {x : X.obj.left} (hx : x ∈ S) :
    ∃ (U : X.obj.left.Opens) (Z : (smoothSeparatedFiniteType k).FullSubcategory) (g : Z ⟶ X),
      x ∈ U ∧ IsImmersion g.hom.left ∧ Set.range g.hom.left = S ∩ U ∧
        ∀ {p : ℕ × ℕ} {z : Z.obj.left}, z ∈ dimensionPairLocus g.hom p →
          ∀ {Y : Over (Spec (CommRingCat.of k))} [IsReduced Y.left] (v : Y ⟶ X.obj),
            Set.range v.left ⊆ S ∩ U →
              Nonempty ((Crystals.pull (schemeMap v)).obj (singleCrystal E M m) ≅
                (𝟙_ _)⟦(p.2 - p.1 - m : ℤ)⟧) := by
  obtain ⟨U, Z, g, hxU, _, _, hr⟩ := exists_irreducible_closedImmersion hS hM hx
  let j := openInclusion X U
  have : IsOpenImmersion j.hom.left := inferInstanceAs (IsOpenImmersion U.ι)
  have := SmoothCrystals.isNoetherian_of_smoothSeparatedFiniteType X.property
  have hM' : IsIntermediateExtensionOfStructure (restrictOpen X U).obj (Set.range g.hom.left)
      ((transferDModule j.hom).obj M).obj := hr ▸ hM.transferPullback j.hom
  have hi : IsImmersion (g ≫ j).hom.left :=
    inferInstanceAs (IsImmersion (g.hom.left ≫ j.hom.left))
  have hr' : Set.range (g ≫ j).hom.left = S ∩ U :=
    (Set.range_comp U.ι g.hom.left).trans ((congrArg (U.ι '' ·) hr).trans
      (Set.image_preimage_eq_inter_range.trans (congrArg (S ∩ ·) U.range_ι)))
  refine ⟨U, Z, g ≫ j, hxU, hi, hr', fun {p z} hp {Y} _ v hv => ?_⟩
  obtain ⟨e⟩ := nonempty_pull_singleCrystal_iso_of_isClosedImmersion hE m g hM' (p := p) (z := z)
    ⟨hp.1, ClassicalLanglands.preimage_le_dimensionLocus j.hom le_rfl hp.2⟩
  obtain ⟨e'⟩ := nonempty_pull_singleCrystal_iso hE m j (M := M)
  obtain ⟨t, rfl⟩ := exists_lift_over_of_range_subset (g ≫ j).hom v (hv.trans hr'.ge)
  obtain ⟨e⟩ := nonempty_pull_comp_iso g.hom j.hom e' e
  generalize (p.2 - p.1 - m : ℤ) = n at e ⊢
  exact nonempty_pull_comp_iso t (g.hom ≫ j.hom) e
    (((Crystals.pull (schemeMap t)).commShiftIso n).app _ ≪≫
      (shiftFunctor _ n).mapIso (Functor.Monoidal.εIso (Crystals.pull (schemeMap t))).symm)

/-- **The crystal of an intermediate extension** is a shifted structure sheaf near each point of the
subvariety. -/
theorem exists_pull_singleCrystal_iso {S : Set X.obj.left} (hS : IsLocallyClosed S)
    (hM : IsIntermediateExtensionOfStructure X.obj S M.obj) {x : X.obj.left} (hx : x ∈ S) :
    ∃ (U : X.obj.left.Opens) (n : ℤ), x ∈ U ∧
      ∀ {Y : Over (Spec (CommRingCat.of k))} [IsReduced Y.left] (v : Y ⟶ X.obj),
        Set.range v.left ⊆ S ∩ U →
          Nonempty ((Crystals.pull (schemeMap v)).obj (singleCrystal E M m) ≅ (𝟙_ _)⟦n⟧) := by
  obtain ⟨U, Z, g, hxU, -, hr, h⟩ := exists_immersion_pull_singleCrystal_iso hE m hS hM hx
  obtain ⟨z, -⟩ := hr.ge ⟨hx, hxU⟩
  obtain ⟨p, hp⟩ := TopologicalSpace.Opens.mem_iSup.1
    ((iSup_dimensionPairLocus g.hom).ge (TopologicalSpace.Opens.mem_top z))
  exact ⟨U, _, hxU, h hp⟩

/-- **The crystal of the intermediate extension of an irreducible subvariety** with an immersed
scheme of dimension `d` as an open part, in a variety of dimension `D`. -/
theorem exists_pull_singleCrystal_iso_of_range_eq {S : Set X.obj.left} (hS : IsLocallyClosed S)
    (hS' : IsPreirreducible S) (hM : IsIntermediateExtensionOfStructure X.obj S M.obj)
    {W : Over (Spec (CommRingCat.of k))} [Nonempty W.left] (f : W ⟶ X.obj) [IsImmersion f.left]
    {O : X.obj.left.Opens} (hf : Set.range f.left = S ∩ O) (d : ℕ)
    [SmoothOfRelativeDimension d W.hom] {D : ℕ} (hD : S ⊆ dimensionLocus X.obj D) {x : X.obj.left}
    (hx : x ∈ S) : ∃ U : X.obj.left.Opens, x ∈ U ∧
      ∀ {Y : Over (Spec (CommRingCat.of k))} [IsReduced Y.left] (v : Y ⟶ X.obj),
        Set.range v.left ⊆ S ∩ U → Nonempty
          ((Crystals.pull (schemeMap v)).obj (singleCrystal E M m) ≅ (𝟙_ _)⟦(D - d - m : ℤ)⟧) := by
  obtain ⟨U, Z, g, hxU, _, hr, h⟩ := exists_immersion_pull_singleCrystal_iso hE m hS hM hx
  have := SmoothOfRelativeDimension.smooth d W.hom
  have : IsReduced W.left := AlgebraicGeometry.isReduced_of_smooth W.hom
  have : IsReduced Z.obj.left := AlgebraicGeometry.isReduced_of_smooth Z.obj.hom
  obtain ⟨w⟩ := ‹Nonempty W.left›
  obtain ⟨y, hyS, hyU, hyO⟩ := hS' U O U.isOpen O.isOpen ⟨x, hx, hxU⟩ ⟨_, hf.subset ⟨w, rfl⟩⟩
  obtain ⟨z, rfl⟩ := hr.ge ⟨hyS, hyU⟩
  obtain ⟨w', hw'⟩ := hf.ge ⟨hyS, hyO⟩
  refine ⟨U, hxU, fun v => h (p := (d, D)) (z := z) ⟨?_, hD hyS⟩ v⟩
  refine mem_dimensionLocus_of_range_inter_eq f g.hom hw' (U := U ⊓ O) (hw' ▸ ⟨hyU, hyO⟩) ?_
    ((dimensionLocus_eq_top_of_smoothOfRelativeDimension d).ge trivial)
  rw [hf, hr]
  exact Set.ext fun y => ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.2⟩, fun h => ⟨⟨h.1.1, h.2.2⟩, h.2⟩⟩

end SatakeTheory.HeckeSlices

end
