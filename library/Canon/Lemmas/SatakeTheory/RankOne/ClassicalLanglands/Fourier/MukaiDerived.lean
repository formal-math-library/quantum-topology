import Canon.Lemmas.Algebra.Homology.DerivedCategory.Descend
import Canon.Lemmas.InfinityCat.LocalizationDescent
import Canon.Lemmas.SatakeTheory.RankOne.Algebra.Homology.MapBifunctorDegreeZero
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Fourier.MukaiTransform
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Fourier.TensorPullback
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.KFlatTensorFunctor
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.ModelBaseChange
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.ModelProjection
import Canon.Lemmas.SatakeTheory.RankOne.NerveFunctors

/-!
# The transform with an invertible kernel on derived categories of quasi-coherent modules

Let `D X`, `D Z`, `D Y` be localisations of K-flat complexes of quasi-coherent sheaves, `Lp` the
map induced by the inverse image along a flat `p : Z ⟶ X`, `Tp` the one induced by the tensor
product with an invertible `P` in degree zero and `R` a right adjoint of the one induced by the
inverse image along `f : Z ⟶ Y`. On all complexes of quasi-coherent modules `Lp ≫ Tp ≫ R` is
`ClassicalLanglands.mukaiTransform p P f V`, so if it is an equivalence of quasicategories the
functor which the transform induces on derived categories is an equivalence.

## Main definitions and results

* `AlgebraicGeometry.Scheme.kFlatTensorRight`: the tensor product with a fixed K-flat complex.
* `AlgebraicGeometry.Scheme.Modules.areNaturallyEquivalent_toKFlat_comp_tensorRight`: on all
  complexes it is the tensor product in each degree.
* `ClassicalLanglands.areNaturallyEquivalent_mukaiTransform`: the comparison of the transforms.
* `ClassicalLanglands.isEquivalence_descend_mukaiTransform`: the derived equivalence.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe w₁ w₂ u

noncomputable section

open CategoryTheory Limits TopologicalSpace SSet InfinityCat CobordismGeneral.Localisation

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

/-- The tensor product with a fixed K-flat complex of quasi-coherent sheaves on the right. -/
def kFlatTensorRight {X : Scheme.{u}} (Q : (isKFlatQuasicoherent X).FullSubcategory) :
    (isKFlatQuasicoherent X).FullSubcategory ⥤ (isKFlatQuasicoherent X).FullSubcategory :=
  Functor.prod' (𝟭 _) ((Functor.const _).obj Q) ⋙ kFlatTensor X

namespace Modules

open _root_.AlgebraicGeometry.Scheme.Modules

attribute [local instance 10000] preservesZero_ι

variable {Z : Scheme.{u}}

section OfKFlat

variable {τ : CochainComplex (qcProp Z).FullSubcategory ℤ ⥤
    CochainComplex (qcProp Z).FullSubcategory ℤ}
  {T : (isKFlatQuasicoherent Z).FullSubcategory ⥤ (isKFlatQuasicoherent Z).FullSubcategory}
  (g : ∀ K : (qcKFlat Z).FullSubcategory,
    ((qcProp Z).ι.mapHomologicalComplex (.up ℤ)).obj (τ.obj K.obj) ⟶
      (T.obj ((qcKFlatEquivalence Z).functor.obj K)).obj)
  (hg : ∀ {K K' : (qcKFlat Z).FullSubcategory} (φ : K ⟶ K'),
    ((qcProp Z).ι.mapHomologicalComplex (.up ℤ)).map (τ.map φ.hom) ≫ g K' =
      g K ≫ (T.map ((qcKFlatEquivalence Z).functor.map φ)).hom)

/-- Natural maps of complexes of modules into K-flat complexes, as maps of complexes of
quasi-coherent modules. -/
def toOfKFlat : (qcKFlat Z).ι ⋙ τ ⟶ ((qcKFlatEquivalence Z).functor ⋙ T) ⋙ ofKFlat Z where
  app K :=
    { f n := ObjectProperty.homMk ((g K).f n)
      comm' i j _ := InducedCategory.hom_ext ((g K).comm i j) }
  naturality _ _ φ := HomologicalComplex.hom_ext _ _ fun n => InducedCategory.hom_ext
    congr($(hg φ).f n)

/-- They are quasi-isomorphisms when the maps of complexes of modules are. -/
theorem quasiIso_toOfKFlat (h : ∀ K, QuasiIso (g K)) (K : (qcKFlat Z).FullSubcategory) :
    QuasiIso ((toOfKFlat g hg).app K) :=
  (quasiIso_qc_iff _).2 (h K :)

end OfKFlat

variable (P : Z.Modules) [P.IsQuasicoherent] {L : CochainComplex Z.Modules ℤ} (e : P ≅ L.X 0)
  (hL : ∀ n, n ≠ 0 → IsZero (L.X n)) (hLc : isKFlatQuasicoherent Z L)

/-- The tensor product with a module in each degree, compared with that of complexes. -/
def tensorSingle (K : CochainComplex (qcProp Z).FullSubcategory ℤ) :
    ((qcProp Z).ι.mapHomologicalComplex (.up ℤ)).obj
        (((qcTensorRight P).mapHomologicalComplex (.up ℤ)).obj K) ⟶
      tensorComplex (((qcProp Z).ι.mapHomologicalComplex (.up ℤ)).obj K) L :=
  SatakeTheory.RankOne.HomologicalComplex.mapBifunctorDegreeZero (tensorFunctor Z) e hL
    (((qcProp Z).ι.mapHomologicalComplex (.up ℤ)).obj K)

/-- The comparison is natural. -/
theorem tensorSingle_naturality {K K' : CochainComplex (qcProp Z).FullSubcategory ℤ} (φ : K ⟶ K') :
    ((qcProp Z).ι.mapHomologicalComplex (.up ℤ)).map
        (((qcTensorRight P).mapHomologicalComplex (.up ℤ)).map φ) ≫ tensorSingle P e hL K' =
      tensorSingle P e hL K ≫
        tensorComplexMap (((qcProp Z).ι.mapHomologicalComplex (.up ℤ)).map φ) (𝟙 L) :=
  SatakeTheory.RankOne.HomologicalComplex.mapBifunctorDegreeZero_naturality (tensorFunctor Z) e hL
    (((qcProp Z).ι.mapHomologicalComplex (.up ℤ)).map φ)

/-- The comparison is an isomorphism. -/
theorem isIso_tensorSingle (K : CochainComplex (qcProp Z).FullSubcategory ℤ) :
    IsIso (tensorSingle P e hL K) :=
  SatakeTheory.RankOne.HomologicalComplex.isIso_mapBifunctorDegreeZero (tensorFunctor Z) e hL
    (((qcProp Z).ι.mapHomologicalComplex (.up ℤ)).obj K)

variable [Z.IsSeparated] {ι : Type u} [LinearOrder ι] [Fintype ι] {U : ι → Z.Opens}
  (hU : ∀ i, IsAffineOpen (U i))

/-- A map which is `F` on replacements is `τ` everywhere, on abstract categories. -/
theorem areNaturallyEquivalent_of_replacements {A K : Type (u + 1)} [Category.{u} A]
    [Category.{u} K] {D : SSet.{u + 1}} [Quasicategory D] {loc : nerve K ⟶ D}
    {S : ObjectProperty A} (e : S.FullSubcategory ⥤ K) {R₀ : A ⥤ A} (hR₀ : ∀ a, S (R₀.obj a))
    (o : K ⥤ A) (ho : AreNaturallyEquivalent loc (nerveMap o ≫ nerveMap (S.lift R₀ hR₀ ⋙ e) ≫ loc))
    {W : MorphismProperty A}
    (hi : IsLocalizationAt (nerveEdges W) (nerveMap (S.lift R₀ hR₀ ⋙ e) ≫ loc))
    {F : K ⥤ K} {τ M : A ⥤ A} {T : D ⟶ D}
    (hT : AreNaturallyEquivalent (loc ≫ T) (nerveMap F ≫ loc))
    (η : S.ι ⋙ τ ⟶ (e ⋙ F) ⋙ o) (hη : ∀ a, W (η.app a)) (ρ : R₀ ⟶ M)
    (hρ : ∀ a, W (τ.map (ρ.app a))) (σ : 𝟭 A ⟶ M) (hσ : ∀ a, W (τ.map (σ.app a))) :
    AreNaturallyEquivalent ((nerveMap (S.lift R₀ hR₀ ⋙ e) ≫ loc) ≫ T)
      (nerveMap τ ≫ nerveMap (S.lift R₀ hR₀ ⋙ e) ≫ loc) := by
  have := (nerveQCat A).property
  have := (nerveQCat K).property
  let t := S.lift R₀ hR₀ ⋙ e
  have h₁ := natEquiv_nerveMap_comp_of_app hi.1
    (Functor.whiskerLeft (S.lift R₀ hR₀) η : R₀ ⋙ τ ⟶ t ⋙ F ⋙ o) fun a => hη _
  have h₂ := natEquiv_nerveMap_comp_of_app hi.1 (Functor.whiskerRight ρ τ) hρ
  have h₃ := natEquiv_nerveMap_comp_of_app hi.1 (Functor.whiskerRight σ τ) hσ
  have a₁ := hT.comp_left (nerveMap t)
  have a₂ := (ho.comp_left (nerveMap F)).comp_left (nerveMap t)
  rw [Category.assoc]
  exact a₁.trans (a₂.trans (areNaturallyEquivalent_of_natEquiv
    (natEquiv_trans (natEquiv_symm h₁) (natEquiv_trans h₂ (natEquiv_symm h₃)))))

include e hL in
/-- On all complexes of quasi-coherent modules, a map which is the tensor product with a module in
degree zero on K-flat complexes is the tensor product in each degree. -/
theorem areNaturallyEquivalent_toKFlat_comp_tensorRight (hUcov : ⨆ i, U i = ⊤)
    (hτ : (qcTensorRight P).PreservesHomology) {D : SSet.QCat.{u + 1}}
    {loc : nerveQCat (isKFlatQuasicoherent Z).FullSubcategory ⟶ D}
    (hloc : IsLocalizationAt (nerveEdges (kFlatQuasiIso Z)) loc.hom) {T : D ⟶ D}
    (hT : AreNaturallyEquivalent (loc.hom ≫ T.hom)
      (nerveMap (kFlatTensorRight ⟨L, hLc⟩) ≫ loc.hom)) :
    AreNaturallyEquivalent ((nerveMap (toKFlat hU) ≫ loc.hom) ≫ T.hom)
      (nerveMap ((qcTensorRight P).mapHomologicalComplex (.up ℤ)) ≫
        nerveMap (toKFlat hU) ≫ loc.hom) := by
  have := D.property
  exact areNaturallyEquivalent_of_replacements (qcKFlatEquivalence Z).functor
    (qcKFlat_kFlatReplacement hU) (ofKFlat Z)
    (kFlat_roundTrip hU hUcov hloc) (isLocalizationAt_nerveMap_toKFlat hU hUcov hloc) hT
    (toOfKFlat (fun K => tensorSingle P e hL K.obj) fun φ => tensorSingle_naturality P e hL φ.hom)
    (quasiIso_toOfKFlat _ _ fun K => have := isIso_tensorSingle P e hL K.obj; quasiIso_of_isIso _)
    (kFlatReplacementToSections hU)
    (fun K => by
      have := quasiIso_kFlatReplacementToSections hU K
      change QuasiIso (((qcTensorRight P).mapHomologicalComplex (.up ℤ)).map _)
      infer_instance)
    (toSectionsReplacement hU)
    (fun K => by
      have := quasiIso_toSectionsReplacement hU hUcov K
      change QuasiIso (((qcTensorRight P).mapHomologicalComplex (.up ℤ)).map _)
      infer_instance)

end Modules

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme

open AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry
open SatakeTheory.RankOne.AlgebraicGeometry.Scheme (kFlatPullback kFlatQuasiIso kFlatTensorRight)
open AlgebraicGeometry.Scheme (isKFlatQuasicoherent)
open AlgebraicGeometry.Scheme.Modules (qcProp cechFunctor qcPushforward qcPullback)
open SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules (qcTensorRight toKFlat)

namespace SatakeTheory.RankOne.ClassicalLanglands

variable {k : Type u} [CommRing k] {X Z : Over (Spec (CommRingCat.of k))} {p : Z ⟶ X}
  {P : Z.left.Modules} [P.IsQuasicoherent] {Y : Scheme.{u}} {f : Z.left ⟶ Y}
  [QuasiCompact f] [QuasiSeparated f] {ι : Type} [LinearOrder ι] [Fintype ι]
  {V : ι → Z.left.Opens} [∀ s : Finset ι, QuasiCompact (s.inf V).ι]

/-- The transform keeps quasi-isomorphisms. -/
theorem mapsQuasiIsos_mukaiTransform (hflat : Flat p.left) (hP : P.IsInvertible)
    (hVf : ∀ s : Finset ι, s.Nonempty → ∀ W : Y.Opens, IsAffineOpen W →
      IsAffineOpen (s.inf V ⊓ f ⁻¹ᵁ W)) :
    CochainComplex.MapsQuasiIsos (mukaiTransform p P f V) :=
  ⟨fun φ _ => quasiIso_map_mukaiTransform p P f V hflat hP hVf φ⟩

variable [X.left.IsSeparated] [Z.left.IsSeparated] [Y.IsSeparated] [CompactSpace X.left]
  [CompactSpace Z.left] [CompactSpace Y] [QuasiCompact p.left] [QuasiSeparated p.left]
  (hflat : Flat p.left) (hP : P.IsInvertible)
  (hPc : isKFlatQuasicoherent Z.left
    ((HomologicalComplex.single Z.left.Modules (.up ℤ) 0).obj P))
  (hVf : ∀ s : Finset ι, s.Nonempty → ∀ W : Y.Opens, IsAffineOpen W →
    IsAffineOpen (s.inf V ⊓ f ⁻¹ᵁ W))
  (hVcov : ⨆ i, V i = ⊤)
  {DX DY DZ : SSet.QCat.{u + 1}}
  {locX : nerveQCat (isKFlatQuasicoherent X.left).FullSubcategory ⟶ DX}
  {locY : nerveQCat (isKFlatQuasicoherent Y).FullSubcategory ⟶ DY}
  {locZ : nerveQCat (isKFlatQuasicoherent Z.left).FullSubcategory ⟶ DZ}
  (hlocX : IsLocalizationAt (nerveEdges (kFlatQuasiIso X.left)) locX.hom)
  (hlocY : IsLocalizationAt (nerveEdges (kFlatQuasiIso Y)) locY.hom)
  (hlocZ : IsLocalizationAt (nerveEdges (kFlatQuasiIso Z.left)) locZ.hom)
  {Lp : DX ⟶ DZ} {T : DZ ⟶ DZ} {Lf : DY ⟶ DZ} {R : DZ ⟶ DY}
  (hLp : AreNaturallyEquivalent (locX.hom ≫ Lp.hom)
    (nerveMap (kFlatPullback p.left) ≫ locZ.hom))
  (hT : AreNaturallyEquivalent (locZ.hom ≫ T.hom)
    (nerveMap (kFlatTensorRight ⟨_, hPc⟩) ≫ locZ.hom))
  (hLf : AreNaturallyEquivalent (locY.hom ≫ Lf.hom) (nerveMap (kFlatPullback f) ≫ locZ.hom))
  (adj : InfinityCat.Adjunction Lf R)

omit [CompactSpace X.left] [CompactSpace Y] in
include hflat hP hVf hVcov hlocY hlocZ hLp hT hLf adj in
/-- Inverse image, tensor product with `P` and direct image, on all complexes of quasi-coherent
modules, are the transform. -/
theorem areNaturallyEquivalent_mukaiTransform
    {ιX : Type u} [LinearOrder ιX] [Fintype ιX] {UX : ιX → X.left.Opens}
    (hX : ∀ i, IsAffineOpen (UX i)) (hXc : ⨆ i, UX i = ⊤)
    {ιY : Type u} [LinearOrder ιY] [Fintype ιY] {UY : ιY → Y.Opens}
    (hY : ∀ i, IsAffineOpen (UY i)) (hYc : ⨆ i, UY i = ⊤) :
    AreNaturallyEquivalent ((nerveMap (toKFlat hX) ≫ locX.hom) ≫ Lp.hom ≫ T.hom ≫ R.hom)
      (nerveMap (mukaiTransform p P f V) ≫ nerveMap (toKFlat hY) ≫ locY.hom) := by
  have := DX.property
  have := DY.property
  have := DZ.property
  have := (nerveQCat (CochainComplex (qcProp X.left).FullSubcategory ℤ)).property
  obtain ⟨nZ, UZ, hUZ, hUZc⟩ := Scheme.exists_finite_affine_cover Z.left
  let hZ (i : ULift.{u} (Fin nZ)) : IsAffineOpen (UZ i.down) := hUZ i.down
  have hZc : ⨆ i : ULift.{u} (Fin nZ), UZ i.down = ⊤ := (Equiv.ulift.iSup_comp).trans hUZc
  obtain ⟨L₀, R₀, hL₀, hR₀, ⟨adj₀⟩⟩ :=
    Scheme.Modules.exists_derivedAdjunction hZ hY hYc hZc f V hVf hVcov hlocZ hlocY
  have eR : AreNaturallyEquivalent R.hom R₀.hom :=
    adj.areNaturallyEquivalent_right adj₀ (areNaturallyEquivalent_of_natEquiv
      (natEquiv_of_comp hlocY DZ.property
        (natEquiv_of_areNaturallyEquivalent (hLf.trans hL₀.symm))))
  let lp := (qcPullback p.left).mapHomologicalComplex (ComplexShape.up ℤ)
  let τ := (qcTensorRight P).mapHomologicalComplex (ComplexShape.up ℤ)
  let rf := cechFunctor V ⋙ (qcPushforward f).mapHomologicalComplex (ComplexShape.up ℤ)
  have a₁ := (Scheme.Modules.areNaturallyEquivalent_toKFlat_comp_of_flat p.left hZ hX hZc hXc
    hlocZ hLp).comp_right (T.hom ≫ R.hom)
  have a₂ := ((Scheme.Modules.areNaturallyEquivalent_toKFlat_comp_tensorRight P
    (HomologicalComplex.singleObjXSelf (.up ℤ) 0 P).symm
    (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 P) hPc hZ hZc
    (preservesHomology_qcTensorRight P hP) hlocZ hT).comp_left (nerveMap lp)).comp_right R.hom
  have a₃ := ((eR.comp_left (nerveMap (toKFlat hZ) ≫ locZ.hom)).trans hR₀).comp_left
    (nerveMap lp ≫ nerveMap τ)
  let η : mukaiTransform p P f V ⟶ (lp ⋙ τ) ⋙ rf :=
    Functor.whiskerRight (NatTrans.mapHomologicalComplex (relativeTensorPullbackIso p P).hom
      (ComplexShape.up ℤ)) rf
  have hi := Scheme.Modules.isLocalizationAt_nerveMap_toKFlat hY hYc hlocY
  have a₄ := natEquiv_nerveMap_comp_of_app hi.1 η fun K => by
    let φ := (NatTrans.mapHomologicalComplex (relativeTensorPullbackIso p P).hom
      (ComplexShape.up ℤ)).app K
    have : IsIso φ :=
      have (n : ℤ) : IsIso (φ.f n) :=
        inferInstanceAs (IsIso ((relativeTensorPullbackIso p P).hom.app (K.X n)))
      HomologicalComplex.Hom.isIso_of_components φ
    exact (inferInstance : QuasiIso (rf.map φ))
  rw [nerveMap_comp_assoc (lp ⋙ τ) rf, nerveMap_comp_assoc lp τ] at a₄
  simp only [Category.assoc] at a₁ a₂ a₃ ⊢
  exact a₁.trans (a₂.trans (a₃.trans (areNaturallyEquivalent_of_natEquiv (natEquiv_symm a₄))))

variable [HasDerivedCategory.{w₁} (qcProp X.left).FullSubcategory]
  [HasDerivedCategory.{w₂} (qcProp Y).FullSubcategory]
  [CochainComplex.MapsQuasiIsos (mukaiTransform p P f V)]

include hflat hP hVf hVcov hlocX hlocY hlocZ hLp hT hLf adj in
/-- **The transform with an invertible kernel is an equivalence of derived categories** when
inverse image, tensor product with the kernel and derived direct image compose to an equivalence
of quasicategories. -/
theorem isEquivalence_descend_mukaiTransform
    (hΦ : InfinityCat.IsEquivalence (Lp.hom ≫ T.hom ≫ R.hom)) :
    (CochainComplex.descend (mukaiTransform p P f V)).IsEquivalence := by
  have := DX.property
  have := DY.property
  obtain ⟨nX, UX, hUX, hUXc⟩ := Scheme.exists_finite_affine_cover X.left
  obtain ⟨nY, UY, hUY, hUYc⟩ := Scheme.exists_finite_affine_cover Y
  let hX (i : ULift.{u} (Fin nX)) : IsAffineOpen (UX i.down) := hUX i.down
  let hY (i : ULift.{u} (Fin nY)) : IsAffineOpen (UY i.down) := hUY i.down
  have hXc : ⨆ i : ULift.{u} (Fin nX), UX i.down = ⊤ := (Equiv.ulift.iSup_comp).trans hUXc
  have hYc : ⨆ i : ULift.{u} (Fin nY), UY i.down = ⊤ := (Equiv.ulift.iSup_comp).trans hUYc
  exact InfinityCat.isEquivalence_of_isLocalizationAt
    (Scheme.Modules.isLocalizationAt_nerveMap_toKFlat hX hXc hlocX)
    (Scheme.Modules.isLocalizationAt_nerveMap_toKFlat hY hYc hlocY) (mukaiTransform p P f V) hΦ
    (areNaturallyEquivalent_mukaiTransform hflat hP hPc hVf hVcov hlocY hlocZ hLp hT hLf adj hX
      hXc hY hYc)
    DerivedCategory.Q DerivedCategory.Q _ (CochainComplex.descendFactors _)

end SatakeTheory.RankOne.ClassicalLanglands

end
