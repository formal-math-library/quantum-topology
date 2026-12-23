import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.OriginComparison

/-!
# Values at the trivial torsor over the field

The value at the trivial torsor over the field of the sections of a complex of representations is a
functor of the underlying complex: linear maps that do not respect the coactions act on it as well.
So it is also the value of the complex with trivial coactions.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.originOperators`, `SatakeTheory.CoarseFunctor.nerveMap_originOperators`:
  the values.
* `SatakeTheory.CoarseFunctor.linearValue`: the values of linear maps.
* `SatakeTheory.CoarseFunctor.trivialValueIso`: the values do not depend on the coactions.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry DerivedGeometry.ComoduleComplex DerivedGeometry.TrivialTorsors
  DerivedGeometry.ComoduleTuple

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The extension to the resolved field of a linear map of complexes of representations. -/
def linearExtension {X Y : ComoduleTuple k H} (μ : X.toModuleTuple ⟶ Y.toModuleTuple) :
    extensionObj (origin k H) X ⟶ extensionObj (origin k H) Y where
  algHom := CommDGAlgCat.ofAlgebraMap (𝟙 (origin k H) : _ ⟶ _).base.hom
  indexHom := μ.indexHom
  maps j := twistMap (𝟙 (origin k H) : _ ⟶ _).base (pointHom (𝟙 (origin k H))) (μ.maps j)

theorem linearExtension_comp {X Y Z : ComoduleTuple k H} (μ : X.toModuleTuple ⟶ Y.toModuleTuple)
    (ν : Y.toModuleTuple ⟶ Z.toModuleTuple) :
    linearExtension (μ ≫ ν) = linearExtension μ ≫ linearExtension ν := by
  refine ModuleTuple.Hom.ext rfl rfl fun l x => ?_
  refine congrArg (fun G => G.toFun x) (eq_extend (G := MultilinearMap.comp
    (fun j => twistMap (𝟙 (origin k H) : _ ⟶ _).base (pointHom (𝟙 (origin k H))) (μ.maps j))
    (twistMap (𝟙 (origin k H) : _ ⟶ _).base (pointHom (𝟙 (origin k H))) (ν.maps l))
    (Koszul.isPreimage_fibre μ.indexHom ν.indexHom l)) fun y => ?_).symm
  rw [MultilinearMap.comp_toFun]
  have hv : MultilinearMap.values (fun j => twistMap (𝟙 (origin k H) : _ ⟶ _).base
        (pointHom (𝟙 (origin k H))) (μ.maps j)) (extensionTuple (origin k H).base y) =
      extensionTuple (origin k H).base (MultilinearMap.values μ.maps y) :=
    funext fun j => DGModule.Homog.ext rfl ((twistMap_apply _ _ _ y).trans
      ((Y.obj j).twist_counit _))
  rw [hv, twistMap_apply]
  exact (map_zsmul ((Z.obj l).twist (R := (origin k H).base) _) _ _).symm

theorem linearExtension_id (X : ComoduleTuple k H) :
    linearExtension (𝟙 X.toModuleTuple) = 𝟙 (extensionObj (origin k H) X) :=
  (twistedBaseChange k H).map_id (origin k H, X)

variable [CharZero k]

variable (k H) in
/-- The values at the trivial torsor over the field of the sections of complexes. -/
def originOperators : ComoduleTuple k H ⥤ SemifreeOperators (resolvedGround k).1 where
  obj X := ⟨X.index, ((originTuples k H).obj X).obj⟩
  map μ := ⟨((originTuples k H).map μ).hom, congrArg (fun f : (resolutions k H).obj (origin k H) ⟶
    (resolutions k H).obj (origin k H) => f.hom) ((resolutions k H).map_id (origin k H))⟩
  map_id X := by
    have h := congrArg InducedCategory.Hom.hom ((originTuples k H).map_id X)
    exact Subtype.ext h
  map_comp μ ν := by
    have h := congrArg InducedCategory.Hom.hom ((originTuples k H).map_comp μ ν)
    exact Subtype.ext h

variable (k H) in
/-- They are the values of the sections. -/
theorem nerveMap_originOperators :
    nerveMap (originOperators k H) ≫ constantForms (resolvedGround k) =
      toSections k H ≫ sectionsValue k H := by
  refine (cancel_mono (Mod (algebraVertex (resolvedGround k))).ι).1 ?_
  have h := ι₀_originHomotopy k H
  rw [originHomotopy, ι₀_nerveHomotopy_assoc] at h
  refine Eq.trans ?_ h
  rw [Category.assoc, SemifreeOperators.constantForms_ι]
  rfl

/-- **The value of a linear map** of complexes that need not respect the coactions. -/
def linearValue {X Y : ComoduleTuple k H} (μ : X.toModuleTuple ⟶ Y.toModuleTuple) :
    (originOperators k H).obj X ⟶ (originOperators k H).obj Y :=
  ⟨((ModuleTuple.toSemifreeTuples k).map (linearExtension μ)).hom,
    congrArg (fun f : (resolutions k H).obj (origin k H) ⟶
      (resolutions k H).obj (origin k H) => f.hom) ((resolutions k H).map_id (origin k H))⟩

theorem linearValue_comp {X Y Z : ComoduleTuple k H} (μ : X.toModuleTuple ⟶ Y.toModuleTuple)
    (ν : Y.toModuleTuple ⟶ Z.toModuleTuple) :
    linearValue (μ ≫ ν) = linearValue μ ≫ linearValue ν := by
  have h := congrArg InducedCategory.Hom.hom ((congrArg (ModuleTuple.toSemifreeTuples k).map
    (linearExtension_comp μ ν)).trans ((ModuleTuple.toSemifreeTuples k).map_comp _ _))
  exact Subtype.ext h

theorem originOperators_map {X Y : ComoduleTuple k H} (μ : X ⟶ Y) :
    (originOperators k H).map μ = linearValue μ.1 :=
  rfl

theorem linearValue_id (X : ComoduleTuple k H) :
    linearValue (𝟙 X.toModuleTuple) = 𝟙 ((originOperators k H).obj X) := by
  have h := congrArg InducedCategory.Hom.hom ((congrArg (ModuleTuple.toSemifreeTuples k).map
    (linearExtension_id X)).trans ((ModuleTuple.toSemifreeTuples k).map_id _))
  exact Subtype.ext h

variable (k H) in
/-- The complexes with trivial coactions. -/
abbrev trivialTuples : ComoduleTuple k H ⥤ ComoduleTuple k H :=
  restrict (Bialgebra.counitBialgHom k H) ⋙ restrict (Bialgebra.unitBialgHom k H)

/-- The identity map to a complex from the one with the trivial coaction. -/
def fromTrivial (X : ComoduleTuple k H) :
    ((trivialTuples k H).obj X).toModuleTuple ⟶ X.toModuleTuple :=
  𝟙 X.toModuleTuple

/-- The identity map from a complex to the one with the trivial coaction. -/
def toTrivial (X : ComoduleTuple k H) :
    X.toModuleTuple ⟶ ((trivialTuples k H).obj X).toModuleTuple :=
  𝟙 X.toModuleTuple

/-- The value of a complex is that of the complex with the trivial coaction. -/
def trivialValue (X : ComoduleTuple k H) :
    (originOperators k H).obj ((trivialTuples k H).obj X) ≅ (originOperators k H).obj X where
  hom := linearValue (fromTrivial X)
  inv := linearValue (toTrivial X)
  hom_inv_id := by
    have h : fromTrivial X ≫ toTrivial X = 𝟙 ((trivialTuples k H).obj X).toModuleTuple :=
      Category.comp_id (𝟙 X.toModuleTuple)
    rw [← linearValue_comp, h]
    exact linearValue_id _
  inv_hom_id := by
    have h : toTrivial X ≫ fromTrivial X = 𝟙 X.toModuleTuple :=
      Category.comp_id (𝟙 X.toModuleTuple)
    rw [← linearValue_comp, h]
    exact linearValue_id X

theorem trivialValue_naturality {X Y : ComoduleTuple k H} (μ : X ⟶ Y) :
    (originOperators k H).map ((trivialTuples k H).map μ) ≫ (trivialValue Y).hom =
      (trivialValue X).hom ≫ (originOperators k H).map μ := by
  have h : ((trivialTuples k H).map μ).1 ≫ fromTrivial Y = fromTrivial X ≫ μ.1 :=
    (Category.comp_id μ.1).trans (Category.id_comp μ.1).symm
  have h₁ := linearValue_comp ((trivialTuples k H).map μ).1 (fromTrivial Y)
  have h₂ := linearValue_comp (fromTrivial X) μ.1
  rw [originOperators_map, originOperators_map, trivialValue, trivialValue, ← h₁, ← h₂, h]

variable (k H) in
/-- **The values do not depend on the coactions.** -/
def trivialValueIso : trivialTuples k H ⋙ originOperators k H ≅ originOperators k H :=
  NatIso.ofComponents (fun X => trivialValue X) fun μ => trivialValue_naturality μ

end SatakeTheory.CoarseFunctor

end
