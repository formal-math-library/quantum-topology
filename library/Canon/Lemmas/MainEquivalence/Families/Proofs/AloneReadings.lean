import Canon.Lemmas.MainEquivalence.Families.Proofs.LabelledSheaves
import Canon.Lemmas.MainEquivalence.Families.Proofs.ModuleComponents

/-!
# Modules without colours have one reading

The sheaves on the automorphic spaces of operators without Hecke colours are read on bundles with
points at all positions, those of operators with colours at the module.  Both readings agree at
modules without colours, naturally in the labels.

## Main definitions and results

* `SatakeTheory.MainEquivalence.familyReading_eq_partialReading`: readings at all positions.
* `SatakeTheory.MainEquivalence.NamedModule`: names for the labels of a module.
* `SatakeTheory.MainEquivalence.NamedModule.toBase_readBundles`: both readings agree.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory
  SSet InfinityCat ClassicalLanglands LanglandsStatement LanglandsSpectral DerivedGeometry
  LanglandsTheory LanglandsTheory.Hecke SatakeTheory.CoarseFunctor InfinityCat.Operators
open SatakeTheory.ModuleFibre
open Simplicial
open CategoryTheory.Functor (BaseChange)
open InfinityCat.SegalFibration (mapHo mapHo_comp)
open LanglandsStatement.HeckeActionOperad (moduleObject toFinPtd)

namespace SatakeTheory.MainEquivalence

section Positions

variable {O D : Type w} [Category.{0} O] [Category.{0} D] {Ψ : D ⥤ O} {π : O ⥤ FinPtd.{w}}
  {B E W Z : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {b : Z ⟶ B}
  {p : E ⟶ B ⊗ NFin.{w}}

/-- An embedding of all positions keeps them. -/
theorem eq_allPositions {F : D ⥤ FinPtd.{w}} (ι : PositionEmbedding F F (𝟭 FinPtd.{w})) :
    ι = allPositions F := by
  obtain ⟨f, hf, h⟩ := ι
  obtain rfl : f = fun _ a => a := funext fun X => (hf X).eq_id
  rfl

/-- **All positions are read.** -/
theorem familyReading_eq_partialReading {Φ : D ⥤ FinPtd.{w}}
    (ι : PositionEmbedding Φ (Ψ ⋙ π) (𝟭 FinPtd.{w})) (e : Φ = Ψ ⋙ π)
    {a : nerve (Operation (Ψ ⋙ π)) ⊗ Z ⟶ W} {a' : nerve (KeptOperation ι) ⊗ Z ⟶ W}
    (hω : a ≫ ω = fst _ _ ≫ nerveMap (Operation.along Ψ π)) (hβ : a ≫ β = snd _ _ ≫ b)
    (hω' : a' ≫ ω = fst _ _ ≫ nerveMap (KeptOperation.toWhole ι ⋙ Operation.along Ψ π))
    (hβ' : a' ≫ β = snd _ _ ≫ b) (h : a' = nerveMap (KeptOperation.toWhole ι) ▷ Z ≫ a) :
    familyReading p a hω hβ = partialReading ι p a' hω' hβ' := by
  subst e h
  obtain rfl := eq_allPositions ι
  refine correspondenceFamily.span_congr _ p _ _ _ ?_ _ _
  rw [familyReading.points, partialPoints, lift_whiskerRight_assoc]

end Positions

section Reading

variable {k : Type u} [Field k] [CharZero k] {O D D' : Type (u + 1)} [Category.{0} O]
  [Category.{0} D] [Category.{0} D'] {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ DGAlgebra k} {𝒳 : SSet.{u + 1}} {q : 𝒳 ⟶ nerve O}
  {j : 𝒳 ⟶ correspondenceFamily ω β (moduleFamilyProj k)}
  (hj : j ≫ correspondenceFamily.proj ω β (moduleFamilyProj k) = q) {Y : Prestack k} {κ : D ⥤ O}
  (hq : IsCoCartesianFibration q) (T : D' ⥤ D)

/-- Readings at some operators. -/
theorem moveBase_readPositions_eq {Φ : D ⥤ FinPtd.{u + 1}}
    (ι : PositionEmbedding Φ (κ ⋙ π) (𝟭 FinPtd.{u + 1}))
    {a : nerve (KeptOperation ι) ⊗ (Prestack.dgPoints Y : SSet.{u + 1}) ⟶ W}
    (hω : a ≫ ω = fst _ _ ≫ nerveMap (KeptOperation.toWhole ι ⋙ Operation.along κ π))
    (hβ : a ≫ β = snd _ _ ≫ Prestack.dgPoints.algebra Y)
    {a' : nerve (KeptOperation (ι.along T)) ⊗ (Prestack.dgPoints Y : SSet.{u + 1}) ⟶ W}
    (hω' : a' ≫ ω = fst _ _ ≫
      nerveMap (KeptOperation.toWhole (ι.along T) ⋙ Operation.along (T ⋙ κ) π))
    (hβ' : a' ≫ β = snd _ _ ≫ Prestack.dgPoints.algebra Y)
    (h : nerveMap (KeptOperation.along ι T) ▷ _ ≫ a = a') :
    moveBase (κ := κ) (κ' := T ⋙ κ) (indexFunctor q) T rfl ⋙ readPositions hj ι hω hβ hq =
      readPositions hj (ι.along T) hω' hβ' hq := by
  have h₁ := moveBase_readPositions hj ι hω hβ hq T hω' hβ' (t := 𝟙 Y) (by
    rw [Prestack.dgPointsMap_id, MonoidalCategory.whiskerLeft_id, Category.id_comp, h])
  rwa [mapHo_pullValues_id] at h₁

/-- **Readings at all positions** of some operators. -/
theorem moveBase_familyReading {a : nerve (Operation (κ ⋙ π)) ⊗
      (Prestack.dgPoints Y : SSet.{u + 1}) ⟶ W}
    (hω : a ≫ ω = fst _ _ ≫ nerveMap (Operation.along κ π))
    (hβ : a ≫ β = snd _ _ ≫ Prestack.dgPoints.algebra Y) {Φ : D' ⥤ FinPtd.{u + 1}}
    (ι : PositionEmbedding Φ ((T ⋙ κ) ⋙ π) (𝟭 FinPtd.{u + 1})) (e : Φ = (T ⋙ κ) ⋙ π)
    {a' : nerve (KeptOperation ι) ⊗ (Prestack.dgPoints Y : SSet.{u + 1}) ⟶ W}
    (hω' : a' ≫ ω = fst _ _ ≫ nerveMap (KeptOperation.toWhole ι ⋙ Operation.along (T ⋙ κ) π))
    (hβ' : a' ≫ β = snd _ _ ≫ Prestack.dgPoints.algebra Y)
    (h : nerveMap (KeptOperation.toWhole ι ⋙ Operation.along T (κ ⋙ π)) ▷ _ ≫ a = a') :
    moveBase (κ := κ) (κ' := T ⋙ κ) (indexFunctor q) T rfl ⋙ baseChangeHo κ hq ⋙
        mapHo (overOperators hj κ ≫ familyReading (moduleFamilyProj k) a hω hβ) =
      readPositions hj ι hω' hβ' hq := by
  let A := nerveMap (Operation.along T (κ ⋙ π)) ▷ (Prestack.dgPoints Y : SSet.{u + 1}) ≫ a
  have hA : A ≫ ω = fst _ _ ≫ nerveMap (Operation.along (T ⋙ κ) π) := by
    rw [Category.assoc, hω, whiskerRight_fst_assoc]
    rfl
  have hA' : A ≫ β = snd _ _ ≫ Prestack.dgPoints.algebra Y := by
    rw [Category.assoc, hβ, whiskerRight_snd_assoc]
  have h₀ := familyReading_square (p := moduleFamilyProj k) hω hβ T hA hA' (𝟙 _)
    (Category.id_comp _) (by rw [MonoidalCategory.whiskerLeft_id, Category.id_comp])
  have h₁ := moveBase_reading hq (F := T) rfl (R := overOperators hj κ ≫ familyReading _ a hω hβ)
    (R' := overOperators hj (T ⋙ κ) ≫ familyReading _ A hA hA') (t := 𝟙 _) (by
      rw [constantFamily_pullback_id, Category.comp_id] at h₀
      rw [← Category.assoc, overOperators_along, Category.assoc, h₀, Category.comp_id])
  rw [FreeSections.mapHo_id, familyReading_eq_partialReading ι e hA hA' hω' hβ'
    (h.symm.trans ((congrArg (· ≫ a) (comp_whiskerRight (nerveMap (KeptOperation.toWhole ι))
      (nerveMap (Operation.along T (κ ⋙ π))) _)).trans (Category.assoc _ _ _)))] at h₁
  exact h₁

end Reading

/-- Names in `ι` for the labels of a module. -/
@[reducible] def NamedModule (n : ℕ) (ι : Type) : Type (u + 1) :=
  InducedCategory (BaseSlots.{u} ι) fun x : ULift.{u + 1} (Fin n → ι) =>
    (BaseSlots.relabel x.down).obj (BaseSlots.moduleAlone n)

namespace NamedModule

variable (n : ℕ) (ι : Type) {κ : Type}

/-- Modules without colours. -/
@[reducible] def toBase : NamedModule.{u} n ι ⥤ BaseSlots.{u} ι :=
  inducedFunctor _

/-- Their labels. -/
def toModule : NamedModule.{u} n ι ⥤ ModuleSlots.{u} ι where
  obj x := ⟨moduleObject n, x.down⟩
  map f := ⟨(BaseSlots.forget ι).map f.hom, fun (p : Fin 1) _ =>
    Subsingleton.elim (α := Fin 1) _ _, fun i => f.hom.hom.2 .module .module rfl i⟩

variable {n ι} in
/-- Other names. -/
def relabel (φ : ι → κ) : NamedModule.{u} n ι ⥤ NamedModule.{u} n κ where
  obj x := ⟨fun i => φ (x.down i)⟩
  map f := InducedCategory.homMk ((BaseSlots.relabel φ).map f.hom)

variable (m : ℕ)

/-- The operations at the module. -/
@[reducible]
def operations : KeptOperation ((ModuleSlots.position.{u} (Fin m)).along (toModule n (Fin m))) ⥤
    BaseSlots.Operations.{u} (Fin m) :=
  KeptOperation.toWhole _ ⋙ InfinityCat.Operation.along (toBase n (Fin m))
    (BaseSlots.forget (Fin m) ⋙ toFinPtd)

section Tuples

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} (L : StackLine (bunStack X (hopfGroup k H)))

/-- Tuples of operations, as parts with the module as output. -/
def moduleParts : IdleTuple L ⥤ IdlePart L where
  obj t := ⟨t.operation.src, t.operation.tgt, t.operation.hom, .module, t.isIdle, t.root, t.points⟩
  map f := ⟨IdleTuple.Hom.operation f, IdleTuple.Hom.root f, IdleTuple.Hom.points_eq f⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem operations_parts : (operations n m).prod (𝟭 (rootedTuples L m).obj) ⋙
      BaseSlots.parts L m =
    (KeptOperation.along (ModuleSlots.position.{u} (Fin m)) (toModule n (Fin m))).prod (𝟭 _) ⋙
      (ModuleSlots.labels m).tuples L ⋙ moduleParts L := by
  refine CategoryTheory.Functor.ext (fun z => rfl) fun z z' f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact IdlePart.Hom.ext rfl rfl

end Tuples

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} [ConnectedSpace (PrimeSpectrum H)]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  (hH : HopfAlgebra.IsReductive k H) (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

theorem moduleParts_chains :
    moduleParts L ⋙ IdlePart.chains hH χ hχ = IdleTuple.chains L ⋙ Collage.inclLeft := by
  refine CategoryTheory.Functor.ext (fun z => rfl) fun z z' f => ?_
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

variable {m} in
/-- **The points at the module.** -/
theorem operations_points : nerveMap (operations.{u} n m) ▷ _ ≫ BaseSlots.points hH χ hχ m =
    nerveMap (KeptOperation.along (ModuleSlots.position.{u} (Fin m)) (toModule n (Fin m))) ▷ _ ≫
      (ModuleSlots.labels m).points χ hχ := by
  have e : (operations n m).prod (𝟭 (rootedTuples L m).obj) ⋙ BaseSlots.chains hH χ hχ m =
      (KeptOperation.along (ModuleSlots.position.{u} (Fin m)) (toModule n (Fin m))).prod (𝟭 _) ⋙
        (ModuleSlots.labels m).chains χ hχ :=
    (congrArg (· ⋙ IdlePart.chains hH χ hχ) (operations_parts n m L)).trans
      (congrArg ((KeptOperation.along (ModuleSlots.position.{u} (Fin m)) (toModule n (Fin m))).prod
        (𝟭 _) ⋙ (ModuleSlots.labels m).tuples L ⋙ ·) (moduleParts_chains hH χ hχ))
  have h₀ : ((operations n m).prod (𝟭 (rootedTuples L m).obj) ⋙ BaseSlots.chains hH χ hχ m) ⋙
      HeckeChain.toBase χ hχ = (operations n m ⋙ InfinityCat.Operation.along (BaseSlots.forget _)
        toFinPtd).prod (rootedTuples L m).p :=
    congrArg ((operations n m).prod (𝟭 (rootedTuples L m).obj) ⋙ ·)
      (BaseSlots.chains_comp hH χ hχ m)
  have h := map_chainPoints (isPullback_globalChains χ hχ) (BaseSlots.chains_comp hH χ hχ m)
    (operations n m) (BasedFunctor.id _) h₀ rfl rfl
  have e' : KeptOperation.along (ModuleSlots.position.{u} (Fin m)) (toModule n (Fin m)) ⋙
      (ModuleSlots.labels m).operation ⋙ ModuleOperation.toOperation =
        operations n m ⋙ InfinityCat.Operation.along (BaseSlots.forget _) toFinPtd := rfl
  have h' := map_chainPoints (isPullback_globalChains χ hχ)
    ((ModuleSlots.labels m).chains_comp χ hχ)
    (KeptOperation.along (ModuleSlots.position.{u} (Fin m)) (toModule n (Fin m)))
    (BasedFunctor.id _) h₀ e' e.symm
  exact h.trans h'.symm

variable {χ hχ m} {Q : SSet.{u + 1}} {q : Q ⟶ nerve HeckeActionOperad.{u + 1}}
  (hq : IsCoCartesianFibration q) {F : Q ⟶ globalHeckeSheaves χ hχ}
  (hF : F ≫ globalProjection χ hχ = q)

/-- **At modules without colours both readings agree.** -/
theorem toBase_readBundles :
    moveBase (κ' := toBase n (Fin m) ⋙ BaseSlots.forget (Fin m)) (indexFunctor q)
        (toBase n (Fin m)) rfl ⋙ readBundles hH hq hF m =
      moveBase (κ' := toBase n (Fin m) ⋙ BaseSlots.forget (Fin m)) (indexFunctor q)
        (toModule n (Fin m)) rfl ⋙ ModuleSlots.read m hF hq := by
  have e : toModule n (Fin m) ⋙ (Functor.const _).obj (FinPtd.of 1) =
      (toBase n (Fin m) ⋙ BaseSlots.forget (Fin m)) ⋙ toFinPtd := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun x y f => ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    funext (p : Fin 1)
    obtain rfl : p = ModuleOperation.modulePosition (moduleObject.{u + 1} n) :=
      Subsingleton.elim (α := Fin 1) _ _
    exact (ModuleOperation.positionsMap_modulePosition
      ((BaseSlots.forget (Fin m)).map ((toBase n (Fin m)).map f))).symm
  have hω : (nerveMap (KeptOperation.along (ModuleSlots.position.{u} (Fin m))
      (toModule n (Fin m))) ▷ _ ≫ (ModuleSlots.labels m).points χ hχ) ≫ globalOperations χ hχ =
        fst _ _ ≫ nerveMap (KeptOperation.toWhole _ ⋙ InfinityCat.Operation.along
          (toModule n (Fin m) ⋙ ModuleSlots.forget (Fin m)) toFinPtd) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (chainPoints_operation _
      ((ModuleSlots.labels m).chains_comp χ hχ))).trans (whiskerRight_fst_assoc _ _ _))
  have hβ : (nerveMap (KeptOperation.along (ModuleSlots.position.{u} (Fin m))
      (toModule n (Fin m))) ▷ _ ≫ (ModuleSlots.labels m).points χ hχ) ≫ globalAlgebras χ hχ =
        snd _ _ ≫ Prestack.dgPoints.algebra _ :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (chainPoints_algebra _
      ((ModuleSlots.labels m).chains_comp χ hχ))).trans (whiskerRight_snd_assoc _ _ _))
  have h₁ := moveBase_readPositions_eq hF hq (toModule n (Fin m)) (ModuleSlots.position.{u} (Fin m))
    (a := (ModuleSlots.labels m).points χ hχ) (chainPoints_operation _ _) (chainPoints_algebra _ _)
    hω hβ rfl
  have h₂ := moveBase_familyReading hF hq (toBase n (Fin m))
    (a := BaseSlots.points hH χ hχ m) (chainPoints_operation _ _) (chainPoints_algebra _ _)
    ((ModuleSlots.position.{u} (Fin m)).along (toModule n (Fin m))) e hω hβ
    (operations_points n hH χ hχ)
  exact h₂.trans h₁.symm

end NamedModule

end SatakeTheory.MainEquivalence

end
