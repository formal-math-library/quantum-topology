import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.TupleLocalization
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.DModuleTensor
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.Proofs.FamilyTensor
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.TensorTuples

/-!
# The crystal of a tensor product of D-modules

A family of crystals of D-modules that comes from a map of fibrations over schemes and finite sets
keeps tensor products: the crystal of the tensor product of two K-flat complexes of quasi-coherent
D-modules is the tensor product of their crystals, naturally in both.

## Main results

* `SatakeTheory.nonempty_foldHom_iso`: for natural coCartesian maps over the fold map.
* `SatakeTheory.exists_kFlatTensor_iso`: for the tensor product over the functions.
-/

universe u

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.SymmetricMonoidalInfinityCategory
  DerivedGeometry DerivedGeometry.Prestack AlgebraicGeometry Opposite
open LanglandsSpectral (sheafTensor)

noncomputable section

namespace SatakeTheory

section Pairs

variable {A B D E : Type*} [Category* A] [Category* B] [Category* D] [Category* E]

/-- A pair of objects as a family. -/
def pairFamily : A × A ⥤ (Fin 2 → A) where
  obj K := ![K.1, K.2]
  map φ := Fin.cons φ.1 (Fin.cons φ.2 fun i => i.elim0)
  map_id _ := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  map_comp _ _ := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

/-- A functor of families of two objects as a functor of pairs. -/
theorem nonempty_pairFamily_iso {R : (Fin 2 → A) ⥤ D} {F : D ⥤ E} {F' : A ⥤ B} {T : B × B ⥤ E}
    (i : Nonempty (R ⋙ F ≅ (Pi.eval _ 0 ⋙ F').prod' (Pi.eval _ 1 ⋙ F') ⋙ T)) :
    Nonempty ((pairFamily ⋙ R) ⋙ F ≅ F'.prod F' ⋙ T) :=
  i.map fun i => NatIso.ofComponents (fun K => i.app (pairFamily.obj K)) fun f =>
    i.hom.naturality (pairFamily.map f)

end Pairs

variable {k : Type u} [Field k] [CharZero k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
  {X : P.FullSubcategory} {G : P.FullSubcategory ⥤ Prestack k}
  {Φ : (familyPairs (DModuleTuple.proj (P := P)) G : SSet.{u + 1}) ⟶ moduleFamily k}
  {Λ : ∀ X, (dModuleOver X).toSSet ⟶ QCohTensor (G.obj X)}

/-- A functor of two K-flat complexes of D-modules with natural coCartesian maps over the fold map
gives the tensor product of crystals. -/
theorem nonempty_foldHom_iso (hP : ∀ X, P X → Smooth X.hom)
    (h : IsFamilyOver DModuleTuple.proj G Φ Λ)
    {s : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶ (dModuleOver X).toSSet}
    (hs : s ≫ (operatorFibre DModuleTuple.proj X).ι = nerveMap (DModuleTuple.single X))
    {l : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶ QCoh (G.obj X)}
    (hl : l ≫ (QCoh (G.obj X)).ι = s ≫ Λ X)
    {R : (Fin 2 → (isKFlatDModuleComplex X.obj).FullSubcategory) ⥤
      (isKFlatDModuleComplex X.obj).FullSubcategory}
    (hR : ∃ μ : ∀ K, (⟨X, 2, K⟩ : DModuleTuple P) ⟶ ⟨X, 1, fun _ => R.obj K⟩,
      (∀ K, (DModuleTuple.proj.{u} (P := P)).IsStronglyCocartesian
        ((𝟙 (op X), FinPtd.fold.{u + 1} 2) :
          ((op X, FinPtd.of 2) : _ × FinPtd.{u + 1}) ⟶ (op X, FinPtd.of 1)) (μ K)) ∧
      ∀ {K L : Fin 2 → (isKFlatDModuleComplex X.obj).FullSubcategory} (φ : K ⟶ L),
        DModuleTuple.tupleMap φ ≫ μ L = μ K ≫ DModuleTuple.tupleMap (K := fun _ : Fin 1 => R.obj K)
          (L := fun _ => R.obj L) fun _ => R.map φ) :
    Nonempty (R ⋙ nerveToColours (sheafTensor (G.obj X)) l ≅
      (Pi.eval _ 0 ⋙ nerveToColours (sheafTensor (G.obj X)) l).prod'
        (Pi.eval _ 1 ⋙ nerveToColours (sheafTensor (G.obj X)) l) ⋙ tensor _) :=
  hR.elim fun μ hμ => nonempty_familyTensor_iso_of_powers h (DModuleTuple.mk X)
    (@DModuleTuple.tupleMap k _ P X)
    (fun _ K => DModuleTuple.tupleMap_id K) (fun _ {_ _ _} => DModuleTuple.tupleMap_comp)
    (fun _ _ => rfl) (fun _ {_ _} _ => HEq.rfl) DModuleTuple.slot
    (fun _ _ f a => DModuleTuple.tupleMap_slot f a)
    (fun K a => DModuleTuple.isStronglyCocartesian_slot hP K a) μ (fun _ _ f => hμ.2 f) hμ.1
    (fun _ => rfl) (fun _ _ φ => heq_of_eq (DModuleTuple.singleMap_eq_tupleMap X φ)) hs hl

/-- **The crystal of a tensor product of D-modules is the tensor product of the crystals**, for
K-flat complexes. -/
theorem exists_kFlatTensor_iso [Smooth X.obj.hom] (hP : ∀ X, P X → Smooth X.hom)
    (h : IsFamilyOver DModuleTuple.proj G Φ Λ)
    {s : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶ (dModuleOver X).toSSet}
    (hs : s ≫ (operatorFibre DModuleTuple.proj X).ι = nerveMap (DModuleTuple.single X))
    {l : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶ QCoh (G.obj X)}
    (hl : l ≫ (QCoh (G.obj X)).ι = s ≫ Λ X) :
    ∃ m : (isKFlatDModuleComplex X.obj).FullSubcategory ×
        (isKFlatDModuleComplex X.obj).FullSubcategory ⥤
          (isKFlatDModuleComplex X.obj).FullSubcategory,
      IsTotalTensor m ∧ Nonempty (m ⋙ nerveToColours (sheafTensor (G.obj X)) l ≅
        (nerveToColours (sheafTensor (G.obj X)) l).prod
          (nerveToColours (sheafTensor (G.obj X)) l) ⋙ tensor _) :=
  (nonempty_dModuleProduct X.obj).elim fun t => t.exists_kFlatTensor.elim fun R hR =>
    ⟨pairFamily ⋙ R, ⟨nonempty_pairFamily_iso hR.1⟩,
      nonempty_pairFamily_iso (nonempty_foldHom_iso hP h hs hl (exists_foldHom hP hR.2))⟩

end SatakeTheory

end
