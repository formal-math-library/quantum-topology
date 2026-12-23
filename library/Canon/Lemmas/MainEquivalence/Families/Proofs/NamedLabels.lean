import Canon.Lemmas.MainEquivalence.Families.Proofs.AloneReadings

/-!
# Modules with names for their labels, on bundles with points

A module with finitely many labels may name them by the elements of a finite set.  The readings of a
family on bundles with points that are made for modules without colours, and for operators with a
chosen module, agree at these modules.

## Main definitions and results

* `SatakeTheory.MainEquivalence.NamedLabels`: modules with names for their labels.
* `SatakeTheory.MainEquivalence.NamedLabels.toBase_readBundles`: both readings agree at them.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  ClassicalLanglands LanglandsStatement LanglandsSpectral DerivedGeometry LanglandsTheory
  LanglandsTheory.Hecke SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre
open LanglandsStatement.HeckeActionOperad (moduleObject toFinPtd)

namespace SatakeTheory.MainEquivalence

/-- Modules with names in `ι` for their labels. -/
@[reducible] def NamedLabels (ι : Type) : Type (u + 1) :=
  InducedCategory (BaseSlots.{u} ι) fun x : ULift.{u + 1} (Σ n, Fin n → ι) =>
    (BaseSlots.relabel x.down.2).obj (BaseSlots.moduleAlone x.down.1)

namespace NamedLabels

variable (ι : Type)

/-- Modules without colours. -/
@[reducible] def toBase : NamedLabels.{u} ι ⥤ BaseSlots.{u} ι :=
  inducedFunctor _

/-- Their labels. -/
def toModule : NamedLabels.{u} ι ⥤ ModuleSlots.{u} ι where
  obj x := ⟨moduleObject x.down.1, x.down.2⟩
  map f := ⟨(BaseSlots.forget ι).map f.hom, fun (p : Fin 1) _ =>
    Subsingleton.elim (α := Fin 1) _ _, fun i => f.hom.hom.2 .module .module rfl i⟩

variable (m : ℕ)

/-- The operations at the module. -/
@[reducible]
def operations : KeptOperation ((ModuleSlots.position.{u} (Fin m)).along (toModule (Fin m))) ⥤
    BaseSlots.Operations.{u} (Fin m) :=
  KeptOperation.toWhole _ ⋙ InfinityCat.Operation.along (toBase (Fin m))
    (BaseSlots.forget (Fin m) ⋙ toFinPtd)

section Tuples

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} (L : StackLine (bunStack X (hopfGroup k H)))

theorem operations_parts : (operations m).prod (𝟭 (rootedTuples L m).obj) ⋙
      BaseSlots.parts L m =
    (KeptOperation.along (ModuleSlots.position.{u} (Fin m)) (toModule (Fin m))).prod (𝟭 _) ⋙
      (ModuleSlots.labels m).tuples L ⋙ NamedModule.moduleParts L := by
  exact CategoryTheory.Functor.hext (fun z => rfl) fun z z' f => heq_of_eq
    (IdlePart.Hom.ext (InfinityCat.Operation.Hom.ext rfl rfl) rfl)

end Tuples

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} [ConnectedSpace (PrimeSpectrum H)]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  (hH : HopfAlgebra.IsReductive k H) (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

variable {m} in
/-- **The points at the module.** -/
theorem operations_points : nerveMap (operations.{u} m) ▷ _ ≫ BaseSlots.points hH χ hχ m =
    nerveMap (KeptOperation.along (ModuleSlots.position.{u} (Fin m)) (toModule (Fin m))) ▷ _ ≫
      (ModuleSlots.labels m).points χ hχ := by
  have e : (operations m).prod (𝟭 (rootedTuples L m).obj) ⋙ BaseSlots.chains hH χ hχ m =
      (KeptOperation.along (ModuleSlots.position.{u} (Fin m)) (toModule (Fin m))).prod (𝟭 _) ⋙
        (ModuleSlots.labels m).chains χ hχ :=
    (congrArg (· ⋙ IdlePart.chains hH χ hχ) (operations_parts m L)).trans
      (congrArg ((KeptOperation.along (ModuleSlots.position.{u} (Fin m)) (toModule (Fin m))).prod
        (𝟭 _) ⋙ (ModuleSlots.labels m).tuples L ⋙ ·) (NamedModule.moduleParts_chains hH χ hχ))
  have h₀ : ((operations m).prod (𝟭 (rootedTuples L m).obj) ⋙ BaseSlots.chains hH χ hχ m) ⋙
      HeckeChain.toBase χ hχ = (operations m ⋙ InfinityCat.Operation.along (BaseSlots.forget _)
        toFinPtd).prod (rootedTuples L m).p :=
    congrArg ((operations m).prod (𝟭 (rootedTuples L m).obj) ⋙ ·)
      (BaseSlots.chains_comp hH χ hχ m)
  have h := map_chainPoints (isPullback_globalChains χ hχ) (BaseSlots.chains_comp hH χ hχ m)
    (operations m) (BasedFunctor.id _) h₀ rfl rfl
  have e' : KeptOperation.along (ModuleSlots.position.{u} (Fin m)) (toModule (Fin m)) ⋙
      (ModuleSlots.labels m).operation ⋙ ModuleOperation.toOperation =
        operations m ⋙ InfinityCat.Operation.along (BaseSlots.forget _) toFinPtd := rfl
  have h' := map_chainPoints (isPullback_globalChains χ hχ)
    ((ModuleSlots.labels m).chains_comp χ hχ)
    (KeptOperation.along (ModuleSlots.position.{u} (Fin m)) (toModule (Fin m)))
    (BasedFunctor.id _) h₀ e' e.symm
  exact h.trans h'.symm

variable {χ hχ m} {Q : SSet.{u + 1}} {q : Q ⟶ nerve HeckeActionOperad.{u + 1}}
  (hq : IsCoCartesianFibration q) {F : Q ⟶ globalHeckeSheaves χ hχ}
  (hF : F ≫ globalProjection χ hχ = q)

/-- **At modules with named labels both readings agree.** -/
theorem toBase_readBundles :
    moveBase (κ' := toBase (Fin m) ⋙ BaseSlots.forget (Fin m)) (indexFunctor q)
        (toBase (Fin m)) rfl ⋙ readBundles hH hq hF m =
      moveBase (κ' := toBase (Fin m) ⋙ BaseSlots.forget (Fin m)) (indexFunctor q)
        (toModule (Fin m)) rfl ⋙ ModuleSlots.read m hF hq := by
  have e : toModule (Fin m) ⋙ (Functor.const _).obj (FinPtd.of 1) =
      (toBase (Fin m) ⋙ BaseSlots.forget (Fin m)) ⋙ toFinPtd := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun x y f => ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    funext (p : Fin 1)
    obtain rfl : p = ModuleOperation.modulePosition (moduleObject.{u + 1} x.down.1) :=
      Subsingleton.elim (α := Fin 1) _ _
    exact (ModuleOperation.positionsMap_modulePosition
      ((BaseSlots.forget (Fin m)).map ((toBase (Fin m)).map f))).symm
  have hω : (nerveMap (KeptOperation.along (ModuleSlots.position.{u} (Fin m))
      (toModule (Fin m))) ▷ _ ≫ (ModuleSlots.labels m).points χ hχ) ≫ globalOperations χ hχ =
        fst _ _ ≫ nerveMap (KeptOperation.toWhole _ ⋙ InfinityCat.Operation.along
          (toModule (Fin m) ⋙ ModuleSlots.forget (Fin m)) toFinPtd) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (chainPoints_operation _
      ((ModuleSlots.labels m).chains_comp χ hχ))).trans (whiskerRight_fst_assoc _ _ _))
  have hβ : (nerveMap (KeptOperation.along (ModuleSlots.position.{u} (Fin m))
      (toModule (Fin m))) ▷ _ ≫ (ModuleSlots.labels m).points χ hχ) ≫ globalAlgebras χ hχ =
        snd _ _ ≫ Prestack.dgPoints.algebra _ :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (chainPoints_algebra _
      ((ModuleSlots.labels m).chains_comp χ hχ))).trans (whiskerRight_snd_assoc _ _ _))
  have h₁ := moveBase_readPositions_eq hF hq (toModule (Fin m)) (ModuleSlots.position.{u} (Fin m))
    (a := (ModuleSlots.labels m).points χ hχ) (chainPoints_operation _ _) (chainPoints_algebra _ _)
    hω hβ rfl
  have h₂ := moveBase_familyReading hF hq (toBase (Fin m))
    (a := BaseSlots.points hH χ hχ m) (chainPoints_operation _ _) (chainPoints_algebra _ _)
    ((ModuleSlots.position.{u} (Fin m)).along (toModule (Fin m))) e hω hβ
    (operations_points hH χ hχ)
  exact h₂.trans h₁.symm

end NamedLabels

end SatakeTheory.MainEquivalence

end
