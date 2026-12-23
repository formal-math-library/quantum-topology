import Canon.Lemmas.ClassicalLanglands.KFlatFamily.Transports
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.InverseImageTensor.Lifts
import Canon.Lemmas.LanglandsSatake.ExteriorProduct.TensorStalkNatural

/-!
# Inverse images of complexes of D-modules as maps of tuples

The tensor product with the transfer bimodule along a map `f : Y ⟶ X` of smooth schemes takes
K-flat complexes of D-modules to such complexes, and the sections `1 ⊗ m` are a natural strongly
coCartesian map of tuples of length one over `f`.

Original citation: Hotta, Takeuchi, Tanisaki, D-modules, perverse sheaves, and representation theory.
See more: Mustaţă, D-modules and singularities, Remark 6.2, Definition 6.4; Schapira, An
introduction to D-modules, Definition 2.2.4; Schnell, Algebraic D-modules.

## Main definitions and results

* `SatakeTheory.transferKFlat`: inverse images of K-flat complexes of D-modules.
* `SatakeTheory.exists_transferTrans`: the natural map of tuples, strongly coCartesian over `f`.
-/

universe u

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry ClassicalLanglands
open AlgebraicGeometry.Scheme (GradedSection ComplexMultilinearMap KFlatTuple isKFlatQuasicoherent)

set_option backward.isDefEq.respectTransparency false

namespace DerivedGeometry.DModuleTuple

variable {k : Type u} [CommRing k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
  {X Y : P.FullSubcategory} (f : Y ⟶ X)

section Functor

variable (F : ∀ Z : P.FullSubcategory, (isKFlatDModuleComplex Z.obj).FullSubcategory ⥤
    (isKFlatQuasicoherent Z.obj.left).FullSubcategory)
  {K K' : (isKFlatDModuleComplex X.obj).FullSubcategory}
  {L L' : (isKFlatDModuleComplex Y.obj).FullSubcategory}
  (v : ∀ (ι : Type) [Fintype ι] [LinearOrder ι] [Unique ι], ComplexMultilinearMap f.hom.left
    (fun _ : ι => ((F X).obj K).obj) ((F Y).obj L).obj)
  (v' : ∀ (ι : Type) [Fintype ι] [LinearOrder ι] [Unique ι], ComplexMultilinearMap f.hom.left
    (fun _ : ι => ((F X).obj K').obj) ((F Y).obj L').obj)

/-- A multilinear map in one variable as a map of tuples of length one, for any functor to
complexes of quasi-coherent sheaves. -/
def unaryTupleHom :
    (⟨(singleObj X K).base, (singleObj X K).arity, fun i =>
          (F (singleObj X K).base).obj ((singleObj X K).complex i)⟩ : KFlatTuple P) ⟶
        ⟨(singleObj Y L).base, (singleObj Y L).arity, fun i =>
          (F (singleObj Y L).base).obj ((singleObj Y L).complex i)⟩ where
  base := f.hom
  index := some
  map j :=
    letI := KFlatTuple.uniqueFiber j
    v _

/-- It is universal if the multilinear map is. -/
theorem isUniversal_unaryTupleHom
    (hv : ∀ (ι : Type) [Fintype ι] [LinearOrder ι] [Unique ι], (v ι).IsUniversal) (j : Fin 1) :
    ((unaryTupleHom f F v).map j).IsUniversal :=
  @hv {i : Fin 1 // some i = some j} _ _ (KFlatTuple.uniqueFiber j)

/-- Squares of such maps commute if they do on values. -/
theorem unaryTupleHom_comp (χ : (F X).obj K ⟶ (F X).obj K') (ψ : (F Y).obj L ⟶ (F Y).obj L')
    (h : ∀ (ι : Type) [Fintype ι] [LinearOrder ι] [Unique ι] (U : X.obj.left.Opens)
      (x : ι → GradedSection ((F X).obj K).obj U) (q : ℤ),
      (ψ.hom.f q).app (f.hom.left ⁻¹ᵁ U) ((v ι).app U x q) =
        (v' ι).app U (fun a => (x a).mapHom χ.hom) q) :
    unaryTupleHom f F v ≫ KFlatTuple.ofHoms (X := (singleObj Y L).base)
        (K := fun i => (F (singleObj Y L).base).obj ((singleObj Y L).complex i))
        (L := fun i => (F (singleObj Y L').base).obj ((singleObj Y L').complex i)) (fun _ => ψ) =
      KFlatTuple.ofHoms (X := (singleObj X K).base)
        (K := fun i => (F (singleObj X K).base).obj ((singleObj X K).complex i))
        (L := fun i => (F (singleObj X K').base).obj ((singleObj X K').complex i)) (fun _ => χ) ≫
        unaryTupleHom f F v' :=
  KFlatTuple.comp_ofHoms_eq_ofHoms_comp (fun _ => χ) f.hom some
    (fun j => letI := KFlatTuple.uniqueFiber j; v _)
    (fun j => letI := KFlatTuple.uniqueFiber j; v' _) (fun _ => ψ)
    fun j U x q => @h {i : Fin 1 // some i = some j} _ _ (KFlatTuple.uniqueFiber j) U
      (fun a => x a.1) q

end Functor

/-- The maps in one variable `v` respect the connections. -/
def IsHorizontalUnary {X Y : Over (Spec (CommRingCat.of k))} {f : Y ⟶ X}
    {K : (isKFlatDModuleComplex X).FullSubcategory} {L : (isKFlatDModuleComplex Y).FullSubcategory}
    (v : ∀ (ι : Type) [Fintype ι] [LinearOrder ι] [Unique ι], ComplexMultilinearMap f.left
      (fun _ : ι => ((underlyingKFlat X).obj K).obj) ((underlyingKFlat Y).obj L).obj) : Prop :=
  ∀ (ι : Type) [Fintype ι] [LinearOrder ι] [Unique ι],
    IsHorizontalMultilinear (K := fun _ => K.obj) (L := L.obj) (v ι)

variable {K K' : (isKFlatDModuleComplex X.obj).FullSubcategory}
  {L L' : (isKFlatDModuleComplex Y.obj).FullSubcategory}
  (v : ∀ (ι : Type) [Fintype ι] [LinearOrder ι] [Unique ι], ComplexMultilinearMap f.hom.left
    (fun _ : ι => ((underlyingKFlat X.obj).obj K).obj) ((underlyingKFlat Y.obj).obj L).obj)
  (hv : IsHorizontalUnary v)
  (v' : ∀ (ι : Type) [Fintype ι] [LinearOrder ι] [Unique ι], ComplexMultilinearMap f.hom.left
    (fun _ : ι => ((underlyingKFlat X.obj).obj K').obj) ((underlyingKFlat Y.obj).obj L').obj)
  (hv' : IsHorizontalUnary v')

/-- A horizontal map in one variable, as a map of tuples of length one. -/
def unaryHom : singleObj X K ⟶ singleObj Y L :=
  ⟨unaryTupleHom f (fun Z => underlyingKFlat Z.obj) v,
    fun j => @hv {i : Fin 1 // some i = some j} _ _ (KFlatTuple.uniqueFiber j)⟩

/-- Squares of such maps commute if they do on values. -/
theorem unaryHom_comp (χ : K ⟶ K') (ψ : L ⟶ L')
    (h : ∀ (ι : Type) [Fintype ι] [LinearOrder ι] [Unique ι] (U : X.obj.left.Opens)
      (x : ι → GradedSection ((underlyingKFlat X.obj).obj K).obj U) (q : ℤ),
      (((underlyingKFlat Y.obj).map ψ).hom.f q).app (f.hom.left ⁻¹ᵁ U) ((v ι).app U x q) =
        (v' ι).app U (fun a => (x a).mapHom ((underlyingKFlat X.obj).map χ).hom) q) :
    unaryHom f v hv ≫ singleMap Y ψ = singleMap X χ ≫ unaryHom f v' hv' :=
  Subtype.ext (unaryTupleHom_comp f (fun Z => underlyingKFlat Z.obj) v v'
    ((underlyingKFlat X.obj).map χ) ((underlyingKFlat Y.obj).map ψ) h)

end DerivedGeometry.DModuleTuple

namespace DerivedGeometry.DModuleTuple

variable {k : Type u} [Field k] [CharZero k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
  {X Y : P.FullSubcategory} (f : Y ⟶ X)

/-- On smooth schemes such a map is strongly coCartesian if the multilinear map is universal. -/
theorem isStronglyCocartesian_unaryHom (hP : ∀ X, P X → Smooth X.hom)
    {K : (isKFlatDModuleComplex X.obj).FullSubcategory}
    {L : (isKFlatDModuleComplex Y.obj).FullSubcategory}
    (v : ∀ (ι : Type) [Fintype ι] [LinearOrder ι] [Unique ι], ComplexMultilinearMap f.hom.left
      (fun _ : ι => ((underlyingKFlat X.obj).obj K).obj) ((underlyingKFlat Y.obj).obj L).obj)
    (hv : IsHorizontalUnary v)
    (hu : ∀ (ι : Type) [Fintype ι] [LinearOrder ι] [Unique ι], (v ι).IsUniversal) :
    (proj.{u} (P := P)).IsStronglyCocartesian ((proj.{u} (P := P)).map (unaryHom f v hv))
      (unaryHom f v hv) :=
  isStronglyCocartesian_of_isUniversal hP _
    (isUniversal_unaryTupleHom f (fun Z => underlyingKFlat Z.obj) v hu)

end DerivedGeometry.DModuleTuple

namespace SatakeTheory

/-- Functors given by their maps of objects and arrows, and a natural transformation between them
given by its components. -/
theorem exists_natTrans_of_maps.{v₁, v₂, v₃, u₁, u₂, u₃} {A : Type u₁} [Category.{v₁} A]
    {B : Type u₂} [Category.{v₂} B] {C : Type u₃} [Category.{v₃} C] {objS : A → C}
    {mapS : ∀ K L : A, (K ⟶ L) → (objS K ⟶ objS L)} {idS compS} (R : A ⥤ B) {objT : B → C}
    {mapT : ∀ K L : B, (K ⟶ L) → (objT K ⟶ objT L)} {idT compT}
    (app : ∀ K, objS K ⟶ objT (R.obj K))
    (h : ∀ (K L : A) (φ : K ⟶ L), mapS K L φ ≫ app L =
      app K ≫ mapT (R.obj K) (R.obj L) (R.map φ))
    {Q : ∀ {a b : C}, (a ⟶ b) → Prop} (hQ : ∀ K, Q (app K)) :
    ∃ τ : CategoryTheory.Functor.mk objS (mapS _ _) idS compS ⟶
        R ⋙ CategoryTheory.Functor.mk objT (mapT _ _) idT compT, ∀ K, Q (τ.app K) :=
  ⟨{ app := app, naturality := fun K L φ => h K L φ }, hQ⟩

/-- A functor that carries one property to another, on the full subcategories. -/
def mapFullSubcategory {C D : Type*} [Category* C] [Category* D] {R : ObjectProperty C}
    {S : ObjectProperty D} (F : C ⥤ D) (h : ∀ {K}, R K → S (F.obj K)) :
    R.FullSubcategory ⥤ S.FullSubcategory :=
  S.lift (R.ι ⋙ F) fun K => h K.property

variable {k : Type u} [Field k] [CharZero k]

section Complex

variable {X Y : Over (Spec (CommRingCat.of k))} (f : Y ⟶ X)

/-- The inverse image of complexes of D-modules, term by term. -/
@[reducible] def transferComplex :
    CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ ⥤
      CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf Y)) ℤ :=
  (transferBimodule f).sheafTensorOnSheaves.mapHomologicalComplex (ComplexShape.up ℤ)

variable [Smooth X.hom]

/-- The map `f^*M → D_{Y→X} ⊗ f⁻¹M` of the underlying modules is natural. -/
theorem pullbackHom_transferUnit_naturality
    {M M' : SheafOfModules.{u} (differentialOperatorSheaf X)} (φ : M ⟶ M') :
    (Scheme.Modules.pullback f.left).map ((forgetAction X).map φ) ≫
        (transferUnit f M').pullbackHom =
      (transferUnit f M).pullbackHom ≫
        (forgetAction Y).map ((transferBimodule f).sheafTensorOnSheaves.map φ) := by
  refine ((Scheme.Modules.pullbackPushforwardAdjunction f.left).homEquiv _ _).injective ?_
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  simp only [DModuleMap.pullbackHom, Equiv.apply_symm_apply]
  refine Scheme.Modules.hom_ext _ _ fun U => ?_
  ext m
  exact (LanglandsSatake.map_transferUnitOn f φ le_rfl m).symm

/-- The inverse image as a module is that of the underlying module. -/
def transferUnderlyingIso (K : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ)
    (hK : ∀ n, isQuasicoherentDModule X (K.X n)) :
    ((Scheme.Modules.pullback f.left).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((forgetActionComplex X).obj K) ≅
      (forgetActionComplex Y).obj ((transferComplex f).obj K) :=
  HomologicalComplex.Hom.isoOfComponents (fun n =>
    have : ((forgetAction X).obj (K.X n)).IsQuasicoherent := hK n
    have := DModuleMap.isIso_pullbackHom_of_bijective
      (bijective_stalkBaseChange_transferUnit f (K.X n))
    asIso (transferUnit f (K.X n)).pullbackHom)
    fun i j _ => (pullbackHom_transferUnit_naturality f (K.d i j)).symm

/-- The inverse image of a K-flat complex of D-modules is one. -/
theorem isKFlatDModuleComplex_transferComplex
    {K : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ}
    (hK : isKFlatDModuleComplex X K) : isKFlatDModuleComplex Y ((transferComplex f).obj K) :=
  isKFlatQuasicoherent_of_iso (transferUnderlyingIso f K hK.1)
    (Scheme.isKFlatQuasicoherent_pullback f.left hK)

/-- Inverse images of K-flat complexes of D-modules. -/
def transferKFlat :
    (isKFlatDModuleComplex X).FullSubcategory ⥤ (isKFlatDModuleComplex Y).FullSubcategory :=
  mapFullSubcategory (transferComplex f) (isKFlatDModuleComplex_transferComplex f)

/-- The underlying complex of the inverse image. -/
def transferKFlatIso (K : (isKFlatDModuleComplex X).FullSubcategory) :
    ((Scheme.Modules.pullback f.left).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((underlyingKFlat X).obj K).obj ≅
      ((underlyingKFlat Y).obj ((transferKFlat f).obj K)).obj :=
  transferUnderlyingIso f K.obj K.property.1

/-- The sections `1 ⊗ m`, as a multilinear map in one variable. -/
def transferMultilinear (K : (isKFlatDModuleComplex X).FullSubcategory) (ι : Type) [Fintype ι]
    [LinearOrder ι] [Unique ι] :
    ComplexMultilinearMap f.left (fun _ : ι => ((underlyingKFlat X).obj K).obj)
      ((underlyingKFlat Y).obj ((transferKFlat f).obj K)).obj :=
  mapTarget (ComplexMultilinearMap.toPullback f.left fun _ => ((underlyingKFlat X).obj K).obj)
    (transferKFlatIso f K).hom

theorem isUniversal_transferMultilinear (K : (isKFlatDModuleComplex X).FullSubcategory) (ι : Type)
    [Fintype ι] [LinearOrder ι] [Unique ι] : (transferMultilinear f K ι).IsUniversal :=
  isUniversal_mapTarget (ComplexMultilinearMap.isUniversal_toPullback f.left
    fun _ => ((underlyingKFlat X).obj K).obj) (transferKFlatIso f K)

theorem transferMultilinear_app (K : (isKFlatDModuleComplex X).FullSubcategory) (ι : Type)
    [Fintype ι] [LinearOrder ι] [Unique ι] (U : X.left.Opens)
    (x : ι → GradedSection ((underlyingKFlat X).obj K).obj U) (n : ℤ) :
    (transferMultilinear f K ι).app U x n =
      (transferUnit f (K.obj.X n)).app U ((x default).component n) := by
  have h := ((Scheme.Modules.pullbackPushforwardAdjunction f.left).homEquiv_unit _ _ _).symm.trans
    (((Scheme.Modules.pullbackPushforwardAdjunction f.left).homEquiv _ _).apply_symm_apply
      (transferUnit f (K.obj.X n)).toDirectImage)
  exact congr(($h).app U ((x default).component n))

/-- The sections `1 ⊗ m` respect the connections. -/
theorem isHorizontalUnary_transferMultilinear (K : (isKFlatDModuleComplex X).FullSubcategory) :
    DModuleTuple.IsHorizontalUnary (transferMultilinear f K) := by
  intro ι _ _ _ U x n r c m hx U' h v hv
  rw [Fintype.sum_unique]
  simp only [transferMultilinear_app, Function.update_self]
  by_cases hn : (x default).1 = n
  · subst hn
    simp only [GradedSection.component_self]
    exact (transferUnit f (K.obj.X (x default).1)).app_derivative U (x default).2 (c default)
      (m default) (hx default) U' h v hv
  · simp only [GradedSection.component_of_ne _ hn,
      fun i => GradedSection.component_of_ne
        (⟨(x default).1, m default i⟩ : GradedSection ((forgetActionComplex X).obj K.obj) U) hn]
    refine ((congrArg (operatorSMul _ v) ((congrArg _ (map_zero _)).trans (map_zero _))).trans
      (operatorSMul_zero _ v)).trans ?_
    exact (Finset.sum_eq_zero fun i _ => (congrArg (functionSMul _ _)
      ((congrArg _ (map_zero _)).trans (map_zero _))).trans (functionSMul_zero _ _)).symm

/-- The sections `1 ⊗ m` are natural in the complex. -/
theorem transferMultilinear_naturality {K L : (isKFlatDModuleComplex X).FullSubcategory}
    (φ : K ⟶ L) (ι : Type) [Fintype ι] [LinearOrder ι] [Unique ι] (U : X.left.Opens)
    (x : ι → GradedSection ((underlyingKFlat X).obj K).obj U) (n : ℤ) :
    (((underlyingKFlat Y).map ((transferKFlat f).map φ)).hom.f n).app (f.left ⁻¹ᵁ U)
        ((transferMultilinear f K ι).app U x n) =
      (transferMultilinear f L ι).app U
        (fun a => (x a).mapHom ((underlyingKFlat X).map φ).hom) n := by
  rw [transferMultilinear_app, transferMultilinear_app]
  refine (LanglandsSatake.map_transferUnitOn f (φ.hom.f n) le_rfl _).trans ?_
  exact congrArg ((transferUnit f (L.obj.X n)).app U)
    (GradedSection.component_mapHom ((underlyingKFlat X).map φ).hom (x default) n).symm

end Complex

section Tuples

variable {P : ObjectProperty (Over (Spec (CommRingCat.of k)))} {X Y : P.FullSubcategory}
  (f : Y ⟶ X) [Smooth X.obj.hom]

open DModuleTuple

/-- The sections `1 ⊗ m`, as a map of tuples of length one over `f`. -/
def transferHom (K : (isKFlatDModuleComplex X.obj).FullSubcategory) :
    singleObj X K ⟶ singleObj Y ((transferKFlat f.hom).obj K) :=
  unaryHom f (transferMultilinear f.hom K) (isHorizontalUnary_transferMultilinear f.hom K)

theorem transferHom_naturality {K L : (isKFlatDModuleComplex X.obj).FullSubcategory}
    (φ : K ⟶ L) :
    singleMap X φ ≫ transferHom f L =
      transferHom f K ≫ singleMap Y ((transferKFlat f.hom).map φ) := by
  have h : CommSq (unaryHom f (transferMultilinear f.hom K) _) (singleMap X φ)
      (singleMap Y ((transferKFlat f.hom).map φ)) (unaryHom f (transferMultilinear f.hom L) _) :=
    ⟨unaryHom_comp f (transferMultilinear f.hom K)
      (isHorizontalUnary_transferMultilinear f.hom K) (transferMultilinear f.hom L)
      (isHorizontalUnary_transferMultilinear f.hom L) φ ((transferKFlat f.hom).map φ)
      (transferMultilinear_naturality f.hom φ)⟩
  exact (show CommSq (transferHom f K) (singleMap X φ) _ (transferHom f L) from h).w.symm

theorem isStronglyCocartesian_transferHom (hP : ∀ X, P X → Smooth X.hom)
    (K : (isKFlatDModuleComplex X.obj).FullSubcategory) :
    (proj.{u} (P := P)).IsStronglyCocartesian ((proj.{u} (P := P)).map (transferHom f K))
      (transferHom f K) :=
  isStronglyCocartesian_unaryHom f hP (transferMultilinear f.hom K)
    (isHorizontalUnary_transferMultilinear f.hom K) (isUniversal_transferMultilinear f.hom K)

/-- **Inverse images as natural strongly coCartesian maps of tuples of length one.** -/
theorem exists_transferTrans (hP : ∀ X, P X → Smooth X.hom) :
    ∃ τ : DModuleTuple.single X ⟶ transferKFlat f.hom ⋙ DModuleTuple.single Y,
      ∀ K, (proj.{u} (P := P)).map (τ.app K) ≍ ((f.op, 𝟙 (InfinityCat.FinPtd.of.{u + 1} 1)) :
          ((op X, InfinityCat.FinPtd.of 1) : _ × InfinityCat.FinPtd.{u + 1}) ⟶
            (op Y, InfinityCat.FinPtd.of 1)) ∧
        (proj.{u} (P := P)).IsStronglyCocartesian ((proj.{u} (P := P)).map (τ.app K)) (τ.app K) :=
  exists_natTrans_of_maps (objS := singleObj X) (mapS := @singleMap k _ P X)
    (idS := singleMap_id X) (compS := @singleMap_comp k _ P X) (transferKFlat f.hom)
    (objT := singleObj Y) (mapT := @singleMap k _ P Y) (idT := singleMap_id Y)
    (compT := @singleMap_comp k _ P Y) (transferHom f) (@transferHom_naturality k _ _ P X Y f _)
    (Q := fun {_ _} φ => (proj.{u} (P := P)).map φ ≍
        ((f.op, 𝟙 (InfinityCat.FinPtd.of.{u + 1} 1)) :
          ((op X, InfinityCat.FinPtd.of 1) : _ × InfinityCat.FinPtd.{u + 1}) ⟶
            (op Y, InfinityCat.FinPtd.of 1)) ∧
        (proj.{u} (P := P)).IsStronglyCocartesian ((proj.{u} (P := P)).map φ) φ)
    fun K => ⟨HEq.rfl, isStronglyCocartesian_transferHom f hP K⟩

end Tuples

end SatakeTheory

end
