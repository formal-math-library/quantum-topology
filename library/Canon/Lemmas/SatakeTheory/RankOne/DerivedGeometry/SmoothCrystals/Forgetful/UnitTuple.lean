import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.InverseImageTensor.Lifts

/-!
# The structure sheaf as the unit tuple of D-modules

The structure sheaf with its action, in degree zero, is a K-flat complex of D-modules, and on a
smooth scheme over a field of characteristic zero the function one is a coCartesian map to it from
the empty tuple.

## Main definitions and results

* `DerivedGeometry.structureKFlat`, `DerivedGeometry.DModuleTuple.unitMap`;
* `DerivedGeometry.DModuleTuple.isStronglyCocartesian_unitMap`.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry
open _root_.AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry CategoryTheory Opposite
  TopologicalSpace HomologicalComplex
open _root_.AlgebraicGeometry.Scheme (GradedSection ComplexMultilinearMap KFlatTuple unitComplex)

variable {k : Type u} [CommRing k]

attribute [local instance] sectionsAlgebra

/-- The function one, in the structure sheaf in degree zero. -/
def structureOne (X : Over (Spec (CommRingCat.of k))) (U : X.left.Opens) :
    DSections (((single _ (ComplexShape.up ℤ) 0).obj (structureModule X)).X 0) U :=
  (DModuleMap.ofHom (singleObjXSelf (ComplexShape.up ℤ) 0 (structureModule X)).inv).app U
    (1 : Γ(X.left, U))

/-- Vector fields kill the function one. -/
theorem operatorSMul_structureOne {X : Over (Spec (CommRingCat.of k))} {U U' : X.left.Opens}
    (h : U' ≤ U) {v : differentialOperatorsOn X U'} (hv : IsVectorField v) :
    operatorSMul _ v (restrictDSection _ h (structureOne X U)) = 0 := by
  let φ := DModuleMap.ofHom (singleObjXSelf (ComplexShape.up ℤ) 0 (structureModule X)).inv
  refine (φ.app_derivative U (1 : Γ(X.left, U)) (Fin.elim0 : Fin 0 → Γ(X.left, U)) Fin.elim0
    (fun V hV w hw => ?_) U' h v hv).trans (Finset.sum_empty)
  refine (congrArg (fun z => w.1 ⟨V, le_rfl⟩ z) (map_one (restrictSections X hV))).trans ?_
  exact (show w.1 ⟨V, le_rfl⟩ 1 = 0 by simpa using hw ⟨V, le_rfl⟩ 1 1).trans Finset.sum_empty.symm

/-- The underlying complex of the structure sheaf in degree zero. -/
def forgetStructureIso (X : Over (Spec (CommRingCat.of k))) :
    (forgetActionComplex X).obj ((single _ (ComplexShape.up ℤ) 0).obj (structureModule X)) ≅
      unitComplex X.left :=
  (singleMapHomologicalComplex (forgetAction X) (ComplexShape.up ℤ) 0).app (structureModule X) ≪≫
    (single _ (ComplexShape.up ℤ) 0).mapIso (forgetActionStructureModuleIso X)

/-- The structure sheaf in degree zero is a K-flat complex of D-modules. -/
def structureKFlat (X : Over (Spec (CommRingCat.of k))) :
    (isKFlatDModuleComplex X).FullSubcategory :=
  ⟨(single _ (ComplexShape.up ℤ) 0).obj (structureModule X),
    isKFlatQuasicoherent_of_iso (forgetStructureIso X).symm
      (Scheme.isKFlatQuasicoherent_single_unit X.left)⟩

/-- The function one corresponds to itself. -/
theorem forgetStructureIso_inv_one (X : Over (Spec (CommRingCat.of k))) (U : X.left.Opens) :
    ((forgetStructureIso X).inv.f 0).app U (Scheme.ComplexMultilinearMap.unitOne U) =
      structureOne X U := by
  have e : (forgetStructureIso X).inv.f 0 = (singleObjXSelf (ComplexShape.up ℤ) 0 _).hom ≫
      (forgetActionStructureModuleIso X).inv ≫
        (forgetAction X).map (singleObjXSelf (ComplexShape.up ℤ) 0 (structureModule X)).inv := by
    simp only [forgetStructureIso, Iso.trans_inv, comp_f, Iso.app_inv]
    erw [single_map_f_self, singleMapHomologicalComplex_inv_app_self]
    have aux : ∀ {A B C D E : X.left.Modules} (p : A ⟶ B) (f : B ⟶ C) (e : D ≅ C) (g : C ⟶ E),
        (p ≫ f ≫ e.inv) ≫ e.hom ≫ g = p ≫ f ≫ g := fun p f e g => by simp
    exact aux _ _ _ _
  rw [e]
  refine congrArg (fun z => ((forgetActionStructureModuleIso X).inv ≫
    (forgetAction X).map (singleObjXSelf (ComplexShape.up ℤ) 0 (structureModule X)).inv).app U z) ?_
  exact congrArg (fun t : SheafOfModules.unit X.left.ringCatSheaf ⟶
      SheafOfModules.unit X.left.ringCatSheaf => Scheme.Modules.Hom.app
        (M := SheafOfModules.unit X.left.ringCatSheaf)
        (N := SheafOfModules.unit X.left.ringCatSheaf) t U (1 : Γ(X.left, U)))
    (singleObjXSelf (ComplexShape.up ℤ) 0 (SheafOfModules.unit X.left.ringCatSheaf)).inv_hom_id

variable (X : Over (Spec (CommRingCat.of k))) {ι : Type} [Fintype ι] [LinearOrder ι] [IsEmpty ι]
  (K : ι → CochainComplex X.left.Modules ℤ)

/-- The map without variables with value the function one. -/
def structureNullary : ComplexMultilinearMap (𝟙 X : X ⟶ X).left K
    ((forgetActionComplex X).obj (structureKFlat X).obj) :=
  mapTarget (Scheme.ComplexMultilinearMap.toUnit (𝟙 X.left) K) (forgetStructureIso X).inv

/-- Its value is one. -/
theorem structureNullary_app (U : X.left.Opens) (x : ∀ a, GradedSection (K a) U) :
    (structureNullary X K).app U x 0 = structureOne X U :=
  (congrArg (((forgetStructureIso X).inv.f 0).app U)
    (show (Scheme.ComplexMultilinearMap.toUnit (𝟙 X.left) K).app U x 0 =
      Scheme.ComplexMultilinearMap.unitOne U
      by simp [Scheme.ComplexMultilinearMap.toUnit]; rfl)).trans (forgetStructureIso_inv_one X U)

/-- The map with value one is universal. -/
theorem isUniversal_structureNullary : (structureNullary X K).IsUniversal :=
  isUniversal_mapTarget (Scheme.ComplexMultilinearMap.isUniversal_toUnit (𝟙 X.left) K)
    (forgetStructureIso X).symm

/-- A map without variables with value the function one is horizontal. -/
theorem isHorizontalMultilinear_of_app_eq_one {Z : Over (Spec (CommRingCat.of k))} {f : X ⟶ Z}
    {K : ι → CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf Z)) ℤ}
    {φ : ComplexMultilinearMap f.left (fun a => (forgetActionComplex Z).obj (K a))
      ((forgetActionComplex X).obj (structureKFlat X).obj)}
    (hφ : ∀ U x, φ.app U x 0 = structureOne X (f.left ⁻¹ᵁ U)) :
    IsHorizontalMultilinear (f := f) (K := K) (L := (structureKFlat X).obj) φ := by
  intro U x n r c m _ U' h v hv
  refine Eq.trans ?_ ((congrArg (fun s : Finset _ => s.sum _) Finset.univ_eq_empty).trans
    Finset.sum_empty).symm
  by_cases hn : n = 0
  · subst hn
    exact (congrArg (fun z => operatorSMul _ v (restrictDSection _ h z)) (hφ U x)).trans
      (operatorSMul_structureOne h hv)
  · exact ((congrArg (fun z => operatorSMul _ v (restrictDSection _ h z))
      (φ.app_eq_zero U x n (by
        rw [Finset.univ_eq_empty, Finset.sum_empty]; exact Ne.symm hn))).trans
      (congrArg _ (map_zero _))).trans (operatorSMul_zero _ v)

namespace DModuleTuple

open _root_.DerivedGeometry.DModuleTuple

variable {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}

/-- The empty tuple on a scheme. -/
abbrev emptyTuple (X : P.FullSubcategory) : DModuleTuple P :=
  ⟨X, 0, Fin.elim0⟩

/-- The underlying complex of a K-flat complex of D-modules. Named, it is
compared by its scheme and complex, not by evaluating the functor. -/
def underlyingComplex (Y : P.FullSubcategory)
    (C : (isKFlatDModuleComplex Y.obj).FullSubcategory) : CochainComplex Y.obj.left.Modules ℤ :=
  ((underlyingKFlat Y.obj).obj C).obj

/-- A multilinear map to the underlying complex of `C`, as one to the entry of the tuple of
length one. -/
def toSingleEntry {Z : Over (Spec (CommRingCat.of k))} {X : P.FullSubcategory} {f : X.obj ⟶ Z}
    {J : Type} [Fintype J] [LinearOrder J] {K : J → CochainComplex Z.left.Modules ℤ}
    {C : (isKFlatDModuleComplex X.obj).FullSubcategory}
    (φ : ComplexMultilinearMap f.left K ((forgetActionComplex X.obj).obj C.obj)) (j : Fin 1) :
    ComplexMultilinearMap f.left K ((singleObj X C).toKFlatTuple.complex j).obj :=
  @_root_.id (ComplexMultilinearMap f.left K
      (underlyingComplex (singleObj X C).base ((singleObj X C).complex j)))
    (@_root_.id (ComplexMultilinearMap f.left K (underlyingComplex X C)) φ)

/-- It is universal if the map is. -/
theorem isUniversal_toSingleEntry {Z : Over (Spec (CommRingCat.of k))} {X : P.FullSubcategory}
    {f : X.obj ⟶ Z} {J : Type} [Fintype J] [LinearOrder J]
    {K : J → CochainComplex Z.left.Modules ℤ} {C : (isKFlatDModuleComplex X.obj).FullSubcategory}
    {φ : ComplexMultilinearMap f.left K ((forgetActionComplex X.obj).obj C.obj)}
    (h : φ.IsUniversal) (j : Fin 1) : (toSingleEntry φ j).IsUniversal :=
  @_root_.id (ComplexMultilinearMap.IsUniversal
      (T := underlyingComplex (singleObj X C).base ((singleObj X C).complex j))
      (toSingleEntry φ j))
    (@_root_.id (ComplexMultilinearMap.IsUniversal (T := underlyingComplex X C) φ) h)

/-- A horizontal map stays horizontal to the entry of the tuple of length one. -/
theorem isHorizontalMultilinear_toSingleEntry {Z : Over (Spec (CommRingCat.of k))}
    {X : P.FullSubcategory} {f : X.obj ⟶ Z} {J : Type} [Fintype J] [LinearOrder J]
    {K : J → CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf Z)) ℤ}
    {C : (isKFlatDModuleComplex X.obj).FullSubcategory}
    {φ : ComplexMultilinearMap f.left (fun a => (forgetActionComplex Z).obj (K a))
      ((forgetActionComplex X.obj).obj C.obj)}
    (h : IsHorizontalMultilinear (L := C.obj) φ) (j : Fin 1) :
    IsHorizontalMultilinear (L := ((singleObj X C).complex j).obj) (toSingleEntry φ j) :=
  h

/-- The map of tuples from the empty one to the structure sheaf, given by the function one. -/
def unitMap (X : P.FullSubcategory) : emptyTuple X ⟶ singleObj X (structureKFlat X.obj) :=
  ⟨{ base := 𝟙 X.obj
     index := Fin.elim0
     map := fun j =>
      haveI : IsEmpty {i : Fin 0 // Fin.elim0 (α := Option (Fin 1)) i = some j} :=
        ⟨fun i => i.1.elim0⟩
      toSingleEntry (structureNullary X.obj
        fun i : {i : Fin 0 // Fin.elim0 (α := Option (Fin 1)) i = some j} =>
          ((emptyTuple X).toKFlatTuple.complex i.1).obj) j },
    fun j =>
      haveI : IsEmpty {i : Fin 0 // Fin.elim0 (α := Option (Fin 1)) i = some j} :=
        ⟨fun i => i.1.elim0⟩
      isHorizontalMultilinear_toSingleEntry
        (isHorizontalMultilinear_of_app_eq_one X.obj (Z := (emptyTuple X).base.obj)
          (K := fun i : {i : Fin 0 // Fin.elim0 (α := Option (Fin 1)) i = some j} =>
            ((emptyTuple X).complex i.1).obj)
          fun U x => structureNullary_app X.obj _ U x) j⟩

end DModuleTuple

end SatakeTheory.RankOne.DerivedGeometry

namespace SatakeTheory.RankOne.DerivedGeometry.DModuleTuple

open _root_.DerivedGeometry.DModuleTuple
open _root_.AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open _root_.AlgebraicGeometry.Scheme (GradedSection ComplexMultilinearMap KFlatTuple)

variable {k : Type u} [Field k] [CharZero k]
  {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}

/-- On smooth schemes the function one is a coCartesian map from the empty tuple. -/
theorem isStronglyCocartesian_unitMap (hP : ∀ X, P X → Smooth X.hom) (X : P.FullSubcategory) :
    (proj (P := P)).IsStronglyCocartesian ((proj (P := P)).map (unitMap X)) (unitMap X) :=
  isStronglyCocartesian_of_isUniversal hP (unitMap X) fun j =>
    haveI : IsEmpty {i : Fin 0 // (unitMap X).1.index i = some j} := ⟨fun i => i.1.elim0⟩
    isUniversal_toSingleEntry (isUniversal_structureNullary X.obj _) j

end SatakeTheory.RankOne.DerivedGeometry.DModuleTuple
