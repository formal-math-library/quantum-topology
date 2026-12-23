import Canon.Lemmas.LanglandsStatement.DimensionPart
import Canon.Lemmas.MainEquivalence.Averaging.QuasicoherentComplexes
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.UniversalArrow
import Canon.Lemmas.SatakeTheory.Existence.InverseImage.EmbeddingUnit

/-!
# Dualities by one functional

A functional on the maps between two objects of a linear category pairs the maps from the first
object to any third one with the maps from there to the second object.  Linear functors that are
fully faithful on the objects in question keep and reflect perfect pairings.  So a duality for
holonomic complexes of D-modules is one for complexes of quasi-coherent D-modules.

## Main results

* `SatakeTheory.MainEquivalence.bijective_functional_iff`: linear functors.
* `SatakeTheory.MainEquivalence.exists_functional_of_isEquivalence`: linear equivalences.
* `SatakeTheory.MainEquivalence.exists_functional_quasicoherent`: quasi-coherent D-modules.
* `SatakeTheory.MainEquivalence.exists_functional_structureSheaf`: the functions.
-/

noncomputable section

universe w w' u

open CategoryTheory AlgebraicGeometry DerivedCategory DerivedGeometry ClassicalLanglands
  LanglandsStatement

namespace SatakeTheory.MainEquivalence

section Linear

variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D] [Preadditive C]
  [Preadditive D] [Linear k C] [Linear k D] (F : C ⥤ D) [F.Additive] [F.Linear k] {O L : C}
  {O' L' : D} (e : F.obj O ≅ O') (l : F.obj L ≅ L')

/-- A linear functor that is fully faithful on the objects in question keeps and reflects dualities
by a functional. -/
theorem bijective_functional_iff {N : C} {N' : D} (i : F.obj N ≅ N')
    (h : Function.Bijective (F.map : (O ⟶ N) → _)) (h' : Function.Bijective (F.map : (N ⟶ L) → _))
    {ν : Module.Dual k (O ⟶ L)} {ν' : Module.Dual k (O' ⟶ L')}
    (hν : ∀ f, ν' (Linear.homCongr k e l (F.map f)) = ν f) :
    Function.Bijective (fun y : O ⟶ N => ν.comp (Linear.leftComp k L y)) ↔
      Function.Bijective fun y : O' ⟶ N' => ν'.comp (Linear.leftComp k L' y) := by
  let a := (LinearEquiv.ofBijective (F.mapLinearMap k) h).trans (Linear.homCongr k e i)
  let b := (LinearEquiv.ofBijective (F.mapLinearMap k) h').trans (Linear.homCongr k i l)
  have key : (fun y : O ⟶ N => ν.comp (Linear.leftComp k L y)) =
      b.dualMap ∘ (fun y : O' ⟶ N' => ν'.comp (Linear.leftComp k L' y)) ∘ a :=
    funext fun y => LinearMap.ext fun z => (hν (y ≫ z)).symm.trans <| congrArg ν' <|
      show _ = Linear.homCongr k e i (F.map y) ≫ Linear.homCongr k i l (F.map z) by
        simp [Linear.homCongr_apply]
  rw [key, Function.Bijective.of_comp_iff' b.dualMap.bijective,
    Function.Bijective.of_comp_iff _ a.bijective]

include e l in
/-- Dualities by a functional go over along linear equivalences. -/
theorem exists_functional_of_isEquivalence [F.IsEquivalence] (ν : Module.Dual k (O ⟶ L)) :
    ∃ ν' : Module.Dual k (O' ⟶ L'), ∀ {N : C} {N' : D} (_ : F.obj N ≅ N'),
      Function.Bijective (fun y : O ⟶ N => ν.comp (Linear.leftComp k L y)) →
        Function.Bijective fun y : O' ⟶ N' => ν'.comp (Linear.leftComp k L' y) :=
  have h (X Y : C) := (Functor.FullyFaithful.ofFullyFaithful F).map_bijective X Y
  let b := (LinearEquiv.ofBijective (F.mapLinearMap k) (h O L)).trans (Linear.homCongr k e l)
  ⟨ν.comp b.symm.toLinearMap, fun i => (bijective_functional_iff F e l i (h O _) (h _ L)
    fun f => congrArg ν (b.symm_apply_apply f)).1⟩

end Linear

/-- Exact functors keep objects in degree zero. -/
theorem nonempty_mapDerivedCategory_single {C D : Type*} [Category* C] [Category* D] [Abelian C]
    [Abelian D] [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] (F : C ⥤ D) [F.Additive]
    [Limits.PreservesFiniteLimits F] [Limits.PreservesFiniteColimits F] {M : C} {N : D}
    (i : F.obj M ≅ N) :
    Nonempty (F.mapDerivedCategory.obj ((singleFunctor C 0).obj M) ≅ (singleFunctor D 0).obj N) :=
  ⟨(F.mapDerivedCategorySingleFunctor 0).app M ≪≫ (singleFunctor D 0).mapIso i⟩

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [IsSeparated X.hom] [QuasiCompact X.hom] [HasDerivedCategory.{w} (DModule X)]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- **A duality for holonomic complexes** of D-modules is one for the complexes of quasi-coherent
D-modules. -/
theorem exists_functional_quasicoherent {O : DerivedCategory (DModule X)}
    (hO : TStructure.t.bounded O)
    {O' : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (e : (isQuasicoherentDModule X).ι.mapDerivedCategory.obj O ≅ O') {n : ℤ}
    {t : Module.Dual k (O' ⟶ O'⟦n⟧)} (ht : ∀ N, holonomicComplexes X N →
      Function.Bijective fun y : O' ⟶ N => t.comp (Linear.leftComp k _ y)) :
    ∃ ν : Module.Dual k (O ⟶ O⟦n⟧), ∀ N : DerivedCategory (DModule X),
      holonomicComplexes X ((isQuasicoherentDModule X).ι.mapDerivedCategory.obj N) →
        Function.Bijective fun y : O ⟶ N => ν.comp (Linear.leftComp k _ y) := by
  let F : DerivedCategory (DModule X) ⥤ _ := (isQuasicoherentDModule X).ι.mapDerivedCategory
  let l := (F.commShiftIso n).app O ≪≫ (shiftFunctor _ n).mapIso e
  refine ⟨t.comp ((Linear.homCongr k e l).toLinearMap.comp (F.mapLinearMap k)), fun N hN => ?_⟩
  have hN' : TStructure.t.bounded N := bounded_of_mapDerivedCategory hN.1
  exact (bijective_functional_iff F e l (Iso.refl _) (bijective_map_dModule hO hN')
    (bijective_map_dModule hN' (TStructure.t.bounded.le_shift n _ hO)) fun _ => rfl).2 (ht _ hN)

/-- The duality with the functions on a scheme of pure dimension. -/
theorem exists_functional_structureSheaf {d : ℕ} [SmoothOfRelativeDimension d X.hom] {n : ℤ}
    {t : Module.Dual k ((singleFunctor _ 0).obj (structureModuleOfDim X d) ⟶
      ((singleFunctor _ 0).obj (structureModuleOfDim X d))⟦n⟧)}
    (ht : ∀ N, holonomicComplexes X N → Function.Bijective
      fun y : (singleFunctor _ 0).obj (structureModuleOfDim X d) ⟶ N =>
        t.comp (Linear.leftComp k _ y)) :
    ∃ ν : Module.Dual k ((singleFunctor _ 0).obj (DModule.structureSheaf X) ⟶
        ((singleFunctor _ 0).obj (DModule.structureSheaf X))⟦n⟧), ∀ N : DerivedCategory (DModule X),
      holonomicComplexes X ((isQuasicoherentDModule X).ι.mapDerivedCategory.obj N) →
        Function.Bijective fun y : (singleFunctor _ 0).obj (DModule.structureSheaf X) ⟶ N =>
          ν.comp (Linear.leftComp k _ y) :=
  have := isIso_sectionsSupportedInι (structureModule X) (dimensionLocus_eq_top X d)
  let i : (isQuasicoherentDModule X).ι.obj (DModule.structureSheaf X) ≅ structureModuleOfDim X d :=
    (asIso (sectionsSupportedInι (structureModule X) (dimensionLocus X d))).symm
  exists_functional_quasicoherent (bounded_singleFunctor_obj 0 (DModule.structureSheaf X))
    (nonempty_mapDerivedCategory_single (C := DModule X) _ i).some ht

end SatakeTheory.MainEquivalence

end
