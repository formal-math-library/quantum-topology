import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageProjectionStalk
import Canon.Lemmas.LanglandsSatake.ExteriorProduct.TensorStalkNatural
import Canon.Lemmas.SatakeTheory.Existence.InverseImage.FunctionStalk

/-!
# Inverse images of complexes of D-modules on stalks

The stalks of the inverse image of a D-module along a map to a smooth scheme are the base changes of
its stalks.  So quasi-isomorphisms of complexes with K-flat stalks have quasi-isomorphic inverse
images.

## Main results

* `SatakeTheory.quasiIso_transferComplex_map`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)
  [Smooth Y.hom] (x : X.left)

/-- The maps from the stalks of D-modules to those of their inverse images. -/
def transferStalkTrans : functionStalk Y (f.left x) ⟶
    ((transferBimodule f).sheafTensorOnSheaves ⋙ functionStalk X x) ⋙
      ModuleCat.restrictScalars (f.left.stalkMap x).hom where
  app M := ModuleCat.ofHom (R := Y.left.presheaf.stalk (f.left x))
    (X := (functionStalk Y (f.left x)).obj M)
    (Y := (ModuleCat.restrictScalars (f.left.stalkMap x).hom).obj
      ((functionStalk X x).obj ((transferBimodule f).sheafTensorOnSheaves.obj M)))
    { toFun := (transferUnit f M).stalkHom x
      map_add' := map_add _
      map_smul' := (transferUnit f M).stalkHom_smul x }
  naturality M N a := by
    ext y
    obtain ⟨V, hV, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.val.presheaf y
    refine (congrArg ((transferUnit f N).stalkHom x)
      (DerivedTensor.moduleStalk_map_germ a.val hV m)).trans ?_
    refine ((transferUnit f N).stalkHom_germ x hV _).trans ?_
    refine (congrArg (DerivedTensor.moduleGerm _ (f.left ⁻¹ᵁ V) x hV)
      (LanglandsSatake.map_transferUnitOn f a le_rfl m).symm).trans ?_
    refine (DerivedTensor.moduleStalk_map_germ
      ((transferBimodule f).sheafTensorOnSheaves.map a).val
      (show x ∈ f.left ⁻¹ᵁ V from hV) _).symm.trans ?_
    exact congrArg ((functionStalk X x).map ((transferBimodule f).sheafTensorOnSheaves.map a))
      ((transferUnit f M).stalkHom_germ x hV m).symm

/-- **The stalks of the inverse image of a D-module are base changes.** -/
theorem isBaseChangeMap_transferStalkTrans (M : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    (f.left.stalkMap x).hom.IsBaseChangeMap (semilinearApp (transferStalkTrans f x) M) := by
  let A := Y.left.presheaf.stalk (f.left x)
  let B := X.left.presheaf.stalk x
  let : Algebra A B := (f.left.stalkMap x).hom.toAlgebra
  let := stalkFunctionModule M (f.left x)
  let := stalkFunctionModule (transferPullback f M) x
  let My := ↑(TopCat.Presheaf.stalk M.val.presheaf (f.left x))
  have ht : (f.left.stalkMap x).hom.IsBaseChangeMap (TensorProduct.mk A B My 1).toAddMonoidHom :=
    .of_isBaseChange (TensorProduct.isBaseChange A My B) rfl fun _ => rfl
  refine ht.of_addEquiv (RingEquiv.refl _) (RingEquiv.refl _) (fun _ => rfl) (AddEquiv.refl _)
    (AddEquiv.ofBijective ((transferUnit f M).stalkBaseChange x)
      (bijective_stalkBaseChange_transferUnit f M x)) (fun _ _ => rfl) (fun b y => ?_) fun y => ?_
  · change (transferUnit f M).stalkBaseChange x (b • y) =
      stalkCoeff X x b • (transferUnit f M).stalkBaseChange x y
    induction y using TensorProduct.induction_on with
    | zero => simp only [smul_zero, map_zero]
    | add y y' hy hy' => simp only [smul_add, map_add, hy, hy']
    | tmul b' y =>
      rw [TensorProduct.smul_tmul', smul_eq_mul, DModuleMap.stalkBaseChange_tmul,
        DModuleMap.stalkBaseChange_tmul, map_mul, mul_smul]
  · refine Eq.symm (((transferUnit f M).stalkBaseChange_tmul x 1 y).trans ?_)
    rw [map_one, one_smul]
    rfl

/-- The functor `T` takes `a` to a quasi-isomorphism. -/
def IsQuasiIsoUnder {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    [CategoryWithHomology D] (T : C ⥤ D) [T.Additive] {K L : CochainComplex C ℤ} (a : K ⟶ L) :
    Prop :=
  QuasiIso ((T.mapHomologicalComplex _).map a)

omit [CharZero k] in
/-- Quasi-isomorphisms are seen on the stalks. -/
theorem quasiIso_iff_isQuasiIsoUnder {X : Over (Spec (CommRingCat.of k))}
    {K L : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ} (a : K ⟶ L) :
    QuasiIso a ↔ ∀ x, IsQuasiIsoUnder (functionStalk X x) a :=
  quasiIso_iff_functionStalk a

/-- A functor with base changes as stalks keeps quasi-isomorphisms of complexes with K-flat
stalks. -/
theorem isQuasiIsoUnder_of_isBaseChangeMap {C D I J : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [CategoryWithHomology C] [CategoryWithHomology D]
    {R : J → Type u} {S : I → Type u} [∀ y, CommRing (R y)] [∀ x, CommRing (S x)]
    {E : ∀ y, C ⥤ ModuleCat.{u} (R y)} {E' : ∀ x, D ⥤ ModuleCat.{u} (S x)}
    [∀ y, (E y).Additive] [∀ x, (E' x).Additive] (T : C ⥤ D) [T.Additive]
    (hE : ∀ {K L : CochainComplex C ℤ} (a : K ⟶ L), QuasiIso a ↔ ∀ y, IsQuasiIsoUnder (E y) a)
    (hE' : ∀ {K L : CochainComplex D ℤ} (a : K ⟶ L), QuasiIso a ↔ ∀ x, IsQuasiIsoUnder (E' x) a)
    {g : I → J} {φ : ∀ x, R (g x) →+* S x}
    (τ : ∀ x, E (g x) ⟶ (T ⋙ E' x) ⋙ ModuleCat.restrictScalars (φ x))
    (h : ∀ x M, (φ x).IsBaseChangeMap (semilinearApp (τ x) M)) {K L : CochainComplex C ℤ}
    (a : K ⟶ L) [ha : QuasiIso a]
    (hK : ∀ y, CochainComplex.IsKFlat (((E y).mapHomologicalComplex _).obj K))
    (hL : ∀ y, CochainComplex.IsKFlat (((E y).mapHomologicalComplex _).obj L)) :
    IsQuasiIsoUnder T a :=
  (hE' _).2 fun x => by
    have : QuasiIso _ := (hE a).1 ha (g x)
    exact quasiIso_of_isBaseChangeMap (τ x) a (fun n => h x _) (fun n => h x _) (hK _) (hL _)

/-- **Quasi-isomorphisms of complexes of D-modules with K-flat stalks have quasi-isomorphic inverse
images.** -/
theorem quasiIso_transferComplex_map
    {K L : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf Y)) ℤ} (a : K ⟶ L)
    [QuasiIso a]
    (hK : ∀ y, CochainComplex.IsKFlat (((functionStalk Y y).mapHomologicalComplex _).obj K))
    (hL : ∀ y, CochainComplex.IsKFlat (((functionStalk Y y).mapHomologicalComplex _).obj L)) :
    IsQuasiIsoUnder (transferBimodule f).sheafTensorOnSheaves a :=
  isQuasiIsoUnder_of_isBaseChangeMap _ (fun a => quasiIso_iff_isQuasiIsoUnder a)
    (fun a => quasiIso_iff_isQuasiIsoUnder a) (fun x => transferStalkTrans f x)
    (fun x M => isBaseChangeMap_transferStalkTrans f x M) a hK hL

end SatakeTheory
