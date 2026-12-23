import Canon.Lemmas.RefinedNotions.ConstantModules.Comparison
import Canon.Lemmas.RefinedNotions.ConstantModules.EquivalentCategories
import Canon.Lemmas.RefinedNotions.ConstantModules.KFlatTuples
import Canon.Lemmas.RefinedNotions.ConstantModules.Proofs.DerivedCategory
import Canon.Lemmas.RefinedNotions.ConstantModules.Proofs.OnePosition
import Canon.Lemmas.RefinedNotions.ConstantModules.SemifreeTuples
import Canon.Lemmas.RefinedNotions.ConstantModules.SingleTuples

/-!
# Modules over a constant simplicial algebra

The fibre of the family of modules at a commutative algebra `A`, taken as a constant simplicial
algebra, is the derived infinity-category of `A` with its tensor product: the symmetric monoidal
localisation of the K-flat complexes of `A`-modules at the quasi-isomorphisms.

## Main results

* `RefinedNotions.ConstantModules.exists_isSymMonFunctor_kFlat`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat InfinityCat.RelativeLocalization DerivedGeometry
  ComplementaryLemmas.TensorComplexes CobordismGeneral.Localisation SatakeTheory Operators

namespace RefinedNotions.ConstantModules

attribute [local instance] complexSymmetric

section Single

variable (X : Type (u + 1)) [Category.{u} X]

/-- The objects of a category as families with one member. -/
abbrev constantFamily : X ⥤ (Fin 1 → X) := Functor.pi' fun _ => 𝟭 X

instance : (constantFamily X).IsEquivalence where
  faithful := ⟨fun h => congrFun h 0⟩
  full := ⟨fun f => ⟨f 0, funext fun a => by obtain rfl := Fin.fin_one_eq_zero a; rfl⟩⟩
  essSurj := ⟨fun Y => ⟨Y 0, ⟨eqToIso (funext fun a => congrArg Y (Fin.fin_one_eq_zero a).symm)⟩⟩⟩

end Single

variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)

/-- The functor to K-flat complexes on tuples with one position. -/
theorem single_comp_fibreFunctor :
    (constantFamily _ ⋙ tupleFunctor (CommDGAlgCat.ofAlgebra k A) 1) ⋙
        fibreFunctor (toKFlatTuples A) (toKFlatTuples_comp_positions A) =
      semifreeToKFlat A ⋙ singleFibre (kFlat A).FullSubcategory :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun M N f => by
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact Subtype.ext (toKFlatTuples_semifreeSingle f)

variable {B : SSet.{u + 1}} [Quasicategory B]

/-- A localisation of the tuples of K-flat complexes with one position is one of the K-flat
complexes. -/
theorem isLocalizationAt_singleFibre_comp
    {l : nerve ((positions (kFlat A).FullSubcategory).Fiber (FinPtd.of 1)) ⟶ B}
    (hl : IsLocalizationAt
      (nerveEdges ((tupleClass (kFlatQuasiIso A)).inverseImage Functor.Fiber.fiberInclusion)) l) :
    IsLocalizationAt (nerveEdges (kFlatQuasiIso A)) (nerveMap (singleFibre _) ≫ l) := by
  have hW : ((tupleClass (kFlatQuasiIso A)).inverseImage Functor.Fiber.fiberInclusion).inverseImage
      (singleFibre (kFlat A).FullSubcategory) = kFlatQuasiIso A := by
    ext K L f
    exact tupleClass_singleTuple_map (kFlatQuasiIso A) f
  have hS := isStableVertical_tupleClass (kFlatQuasiIso A)
  exact hW ▸ (isLocalizationAt_nerveMap_equivalence_iff (singleFibre _)
    (fun _ _ f _ => mem_of_isIso_fibre hS f) fun _ _ _ f g hf hg => hS.comp _ _ hf hg).2 hl

/-- **Semifree and K-flat complexes have the same localisation**, on tuples with one position. -/
theorem isLocalizationAt_fibreFunctor
    {l : nerve ((positions (kFlat A).FullSubcategory).Fiber (FinPtd.of 1)) ⟶ B}
    (hl : IsLocalizationAt
      (nerveEdges ((tupleClass (kFlatQuasiIso A)).inverseImage Functor.Fiber.fiberInclusion)) l) :
    IsLocalizationAt (nerveEdges ((verticalQuasiIsos (CommDGAlgCat.ofAlgebra k A)).inverseImage
      Functor.Fiber.fiberInclusion))
        (nerveMap (fibreFunctor (toKFlatTuples A) (toKFlatTuples_comp_positions A)) ≫ l) := by
  let R := CommDGAlgCat.ofAlgebra k A
  let V := (verticalQuasiIsos R).inverseImage
    (Functor.Fiber.fiberInclusion : (SemifreeOperators.toFinPtd R).Fiber (FinPtd.of.{u + 1} 1) ⥤ _)
  have hV : V.inverseImage (constantFamily _ ⋙ tupleFunctor R 1) =
      SemifreeModuleCat.quasiIsomorphisms R.obj := by
    ext M N f
    exact (verticalQuasiIsos_familyMap_iff _).trans ⟨fun h => h 0, fun h _ => h⟩
  have hS := isStableVertical_verticalQuasiIsos R
  refine (isLocalizationAt_nerveMap_equivalence_iff (T := V) (constantFamily _ ⋙ tupleFunctor R 1)
    (fun _ _ f _ => mem_of_isIso_fibre hS f) fun _ _ _ f g hf hg => hS.comp _ _ hf hg).1 ?_
  rw [hV]
  refine (congrArg (IsLocalizationAt _) ?_).mp
    (isLocalizationAt_semifreeToKFlat (k := k) A (isLocalizationAt_singleFibre_comp A hl))
  exact (congrArg (fun G => nerveMap G ≫ l) (single_comp_fibreFunctor A)).symm

/-- **The modules over `A` are the derived infinity-category of `A` with its tensor product.** The
fibre of the family of modules at the constant simplicial algebra `A` is the symmetric monoidal
localisation of the K-flat complexes of `A`-modules at the quasi-isomorphisms, and its underlying
infinity-category is `D(A)`, in which a complex is its fibrant resolution. For `A = k` this is the
fibre at the ground ring, the infinity-category of `k`-modules. -/
theorem exists_isSymMonFunctor_kFlat :
    ∃ (T : nerve (SymmetricOperators (kFlat A).FullSubcategory) ⟶
        (InfinityCat.fibre (simplicialModuleFamilyProj k ≫ fst _ NFin.{u + 1})
          (nerveEquiv.symm ((SimplicialObject.const _).obj A)) : SSet.{u + 1}))
      (l : nerve (kFlat A).FullSubcategory ⟶
        (underlying (algebraModulesProj ((SimplicialObject.const _).obj A)) : SSet.{u + 1}))
      (E : (underlying (algebraModulesProj ((SimplicialObject.const _).obj A)) : SSet.{u + 1}) ⟶
        derivedInfinityCategory (ModuleCat.{u} A))
      (F : (kFlat A).FullSubcategory ⥤ (IsFibrantComplex (ModuleCat.{u} A)).FullSubcategory)
      (η : (kFlat A).ι ⋙ (ChainComplex.cochainComplexEquivalence (ModuleCat.{u} A)).inverse ⟶
        F ⋙ (IsFibrantComplex (ModuleCat.{u} A)).ι),
      -- `T` keeps tensor products, and on single complexes it is the localisation `l`
      IsSymMonFunctor (operatorProj (positions (kFlat A).FullSubcategory))
        (algebraModulesProj ((SimplicialObject.const _).obj A)) T ∧
      l ≫ (underlying (algebraModulesProj ((SimplicialObject.const _).obj A))).ι =
        nerveMap (singleTuple _) ≫ T ∧
      IsLocalizationAt (nerveEdges (kFlatQuasiIso A)) l ∧
      -- the underlying infinity-category is `D(A)`, a complex being its fibrant resolution
      IsEquivalence E ∧ (∀ K, QuasiIso (η.app K)) ∧
      AreNaturallyEquivalent (l ≫ E) (nerveMap F ≫ derivedOfFibrant (ModuleCat.{u} A)) := by
  let R := CommDGAlgCat.ofAlgebra k A
  have hq := isSymmetricMonoidal_algebraModulesProj ((SimplicialObject.const _).obj A)
  have := hq.1.1
  have := quasicategory_fibre (algebraModulesProj ((SimplicialObject.const _).obj A))
    (NFin.pt.{u + 1} 1)
  obtain ⟨l₀, hl₀ι, hl₀⟩ := exists_isLocalizationAt_semifreeSingle A
  obtain ⟨T, l₁, hT, -, hl₁ι, hl₁, -⟩ := exists_comparison (isOperatorCategory_toFinPtd R)
    (isOperatorCategory_positions (kFlat A).FullSubcategory) (isStableVertical_verticalQuasiIsos R)
    (isStableVertical_tupleClass (kFlatQuasiIso A)) verticalQuasiIsos_of_componentHom
    (tupleClass_of_componentHom (kFlatQuasiIso A)) (toKFlatTuples A)
    (toKFlatTuples_comp_positions A) (fun _ _ => isUniversalArrow_toKFlatTuples_map)
    (fun _ _ _ => isLocalizationAt_fibreFunctor A) hq (isSymMonFunctor_toModules A)
    (isLocalizationAt_of_modules hq (isSymMonFunctor_toModules A) hl₀ι hl₀)
  have hl := isLocalizationAt_singleFibre_comp A hl₁
  obtain ⟨E, F, η, hE, hη, hEF⟩ := exists_isEquivalence_derivedInfinityCategory A hl
  refine ⟨T, _, E, F, η, hT, ?_, hl, hE, hη, hEF⟩
  exact (Category.assoc _ _ _).trans (congrArg (nerveMap (singleFibre _) ≫ ·) hl₁ι)

end RefinedNotions.ConstantModules
