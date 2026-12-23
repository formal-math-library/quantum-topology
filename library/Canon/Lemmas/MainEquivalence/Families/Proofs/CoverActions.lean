import Canon.Lemmas.MainEquivalence.Families.Proofs.ComposedComparisons
import Canon.Lemmas.MainEquivalence.Families.Proofs.CoverChains
import Canon.Lemmas.MainEquivalence.Families.Proofs.ModuleComponents
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.PairAction

/-!
# Actions of colours at pairs of bundles over a cover

A Hecke colour with permuted labels acts on a module with these labels.  Pairs of bundles over a
cover with labelled points that agree off these points are points at which the module beside the
colour, the colour, the module and the action of the colour are read, with the permutations.

## Main definitions

* `SatakeTheory.MainEquivalence.PartTuple.all`: a tuple with all of its positions.
* `SatakeTheory.MainEquivalence.startMarks`, `SatakeTheory.MainEquivalence.finishMarks`: the labels of
  the modules.
* `SatakeTheory.MainEquivalence.LabelParts.start`, `SatakeTheory.MainEquivalence.LabelParts.colour`,
  `SatakeTheory.MainEquivalence.LabelParts.module`, `SatakeTheory.MainEquivalence.LabelParts.finish`:
  the tuples of positions that are read.
* `SatakeTheory.MainEquivalence.coverAction`: the points of the pairs.
-/

noncomputable section

universe u w

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory
  SSet InfinityCat ClassicalLanglands LanglandsStatement LanglandsSpectral DerivedGeometry
  LanglandsTheory
open DerivedGeometry.ClassicalPrestack (fiberProduct deRhamMap)
open SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel LanglandsTheory.Hecke
open LanglandsStatement.HeckeActionOperad (positionsMap toFinPtd)
open ModuleOperation (modulePosition)

namespace SatakeTheory.MainEquivalence

namespace PartTuple

variable {D : Type w} [Category.{0} D] {F : D ⥤ FinPtd.{w}}

/-- A tuple with all of its positions. -/
def all (X : D) : PartTuple F where
  whole := X
  part := F.obj X
  select := 𝟙 _
  position := id
  strictMono := strictMono_id
  select_eq_some := ⟨fun h => (Option.some_injective _ h).symm, fun h => congrArg some h.symm⟩

/-- A map from a tuple with all of its positions. -/
def fromAll {X : D} {y : PartTuple F} (f : X ⟶ y.whole) : all X ⟶ y :=
  homMk f fun _ h => nomatch h

end PartTuple

variable {n : ℕ}

theorem positionsMap_permuteBeside (σ : Equiv.Perm (Fin (n + 1))) (p) :
    positionsMap (permuteBeside.{u + 1} σ) p = some p := by
  induction p using Fin.addCases with
  | left a =>
    refine (Fin.addCases_left _).trans ((if_neg Bool.false_ne_true).trans ?_)
    exact congrArg some (congrArg (Fin.castAdd _) (Subsingleton.elim (α := Fin 1) _ _))
  | right i =>
    obtain rfl : i = Fin.last _ := Subsingleton.elim (α := Fin 1) _ _
    exact ModuleOperation.positionsMap_modulePosition _

theorem positionsMap_permuteModule (σ : Equiv.Perm (Fin (n + 1))) (p) :
    positionsMap (permuteModule.{u + 1} σ) p = some p := by
  obtain rfl : p = modulePosition (HeckeActionOperad.moduleObject.{u + 1} (n + 1)) :=
    Subsingleton.elim (α := Fin 1) _ _
  exact ModuleOperation.positionsMap_modulePosition _

/-- The permutations keep the positions. -/
theorem map_labelsAction (σ : Equiv.Perm (Fin (n + 1))) (e : Ends.{u + 1}) :
    toFinPtd.map (((labelsAction n).act σ).app e) = 𝟙 _ := by
  obtain ⟨i⟩ := e
  match i with
  | 0 => exact funext fun p => positionsMap_permuteBeside σ⁻¹ p
  | 1 => exact funext fun p => positionsMap_permuteModule σ⁻¹ p

variable (n) in
/-- The labels of the module beside the colour. -/
noncomputable def startMarks : Deck.Marks (labelsAction.{u + 1} n) ⟨0⟩ where
  mark := id
  idle σ p h := Option.some_injective _ ((positionsMap_permuteBeside σ⁻¹ p).symm.trans h)
  mark_label σ i := σ.apply_symm_apply i

variable (n) in
/-- The labels of the module on which the colour acts. -/
noncomputable def finishMarks : Deck.Marks (labelsAction.{u + 1} n) ⟨1⟩ where
  mark := id
  idle σ p h := Option.some_injective _ ((positionsMap_permuteModule σ⁻¹ p).symm.trans h)
  mark_label σ i := σ.apply_symm_apply i

variable (n) in
/-- The permutations, with the positions that are read. -/
@[reducible] def partsAction : Deck.Action (Equiv.Perm (Fin (n + 1)))
    (Deck.Marks.parts (Ends.arrow (colourAction.{u + 1} n id)) ⋙ Ends.arrow (colourAction n id)) :=
  (labelsAction n).along (Deck.Marks.parts (Ends.arrow (colourAction n id)))

namespace LabelParts

variable (n)

/-- The module and the colour beside it. -/
@[reducible] def start : PartTuple (Ends.arrow (colourAction.{u + 1} n id) ⋙ toFinPtd) :=
  PartTuple.all ⟨0⟩

/-- The colour. -/
@[reducible] def colour : PartTuple (Ends.arrow (colourAction.{u + 1} n id) ⋙ toFinPtd) :=
  PartTuple.atPosition ⟨0⟩ (Fin.castAdd 1 (0 : Fin 1))

/-- The module beside the colour. -/
@[reducible] def module : PartTuple (Ends.arrow (colourAction.{u + 1} n id) ⋙ toFinPtd) :=
  Deck.Marks.modulePart (Ends.arrow (colourAction.{u + 1} n id)) ⟨0⟩

/-- The module on which the colour acts. -/
@[reducible] def finish : PartTuple (Ends.arrow (colourAction.{u + 1} n id) ⋙ toFinPtd) :=
  Deck.Marks.modulePart (Ends.arrow (colourAction.{u + 1} n id)) ⟨1⟩

variable {n} {𝒴 : Type*} [Category* 𝒴] {Q : 𝒴 ⥤ HeckeActionOperad.{u + 1}}
  {A : Deck.ActedOver Q fun σ : Equiv.Perm (Fin (n + 1)) => permuteBeside.{u + 1} σ⁻¹}
  {B : Deck.ActedOver Q fun σ : Equiv.Perm (Fin (n + 1)) => permuteModule.{u + 1} σ⁻¹}

variable (A) in
/-- The colour is forgotten. -/
@[reducible] def toModule : (Deck.ActedOver.lift (h := partsAction n) (e := start n) A).obj ⟶
    (Deck.ActedOver.lift (h := partsAction n) (e := module n) A).obj :=
  Deck.ActedOver.liftMap (h := partsAction n) (x := start n) (y := module n)
    (PartTuple.fromAll (𝟙 _)) (𝟙 A.obj) (IsHomLift.id A.obj_eq)

variable (A) in
/-- The module is forgotten. -/
@[reducible] def toColour : (Deck.ActedOver.lift (h := partsAction n) (e := start n) A).obj ⟶
    (Deck.ActedOver.lift (h := partsAction n) (e := colour n) A).obj :=
  Deck.ActedOver.liftMap (h := partsAction n) (x := start n) (y := colour n)
    (PartTuple.fromAll (𝟙 _)) (𝟙 A.obj) (IsHomLift.id A.obj_eq)

/-- The action of the colour. -/
@[reducible] def toFinish {f : A.obj ⟶ B.obj} (hf : Q.IsHomLift (colourAction n id) f) :
    (Deck.ActedOver.lift (h := partsAction n) (e := start n) A).obj ⟶
      (Deck.ActedOver.lift (h := partsAction n) (e := finish n) B).obj :=
  Deck.ActedOver.liftMap (h := partsAction n) (x := start n) (y := finish n)
    (PartTuple.fromAll (Ends.isInitial.{u + 1}.to ⟨1⟩)) f hf

end LabelParts

section Cover

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S R : CommAlgCat.{u} k} {U U' : Over (Spec (CommRingCat.of k))}
  {p : U ⟶ (algSpec (.of k)).obj (op S)} {v : U ⟶ X} [Mono (lift v p)]
  {φ : (affineBase R).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}
  {p' : U' ⟶ (algSpec (.of k)).obj (op R)} {q : U' ⟶ U}
  {hq : IsPullback q p' p ((algSpec (.of k)).map (affineMap φ).op)}
  {z : Fin (n + 1) → ((algSpec (.of k)).obj (op R) ⟶ X)}
  {d : graphsComplement (fun i : ULift.{u} (Fin (n + 1)) => z i.down) ⟶ U'}
  {hd : d ≫ lift (q ≫ v) p' = graphsComplementι _}
  {b : Equiv.Perm (Fin (n + 1)) →
    ((affineBase R).toBasedCategory ⥤ᵇ (affineBase R).toBasedCategory)}
  {hb : ∀ σ τ, (b σ).comp (b τ) = b (σ * τ)} {hφ : ∀ σ, (b σ).comp φ = φ}
  {hz : ∀ σ j, (algSpec (.of k)).map (affineMap (b σ)).op ≫ z j = z (σ j)}
  (hp : ∀ {a b : HeckeChain χ hχ} (φ : a ⟶ b),
    (HeckeChain.toBase χ hχ).IsStronglyCocartesian ((HeckeChain.toBase χ hχ).map φ) φ)
  (E : Deck.BaseImages (coverChains χ hχ hq d hd hb hφ hz))

/-- **The points of the pairs over the cover**, with the permutations. -/
def coverAction : Deck.PointAction (π := toFinPtd) (partsAction n)
    (partPositions (Ends.arrow (colourAction n id)) toFinPtd) (globalOperations χ hχ)
    (globalAlgebras χ hχ)
    fun σ => deRhamMap (moveFirst (pairsToBase (p := p) (v := v) L) (hφ σ)) :=
  Deck.PointAction.ofPoints (a := Deck.actedPoints (isPullback_globalChains χ hχ) hp E)
    (chainPoints_operation _ _) (chainPoints_algebra _ _)
    (fun σ => Deck.translate_actedPoints (isPullback_globalChains χ hχ) hp E
      (s := moveFirst (pairsToBase L) (hφ σ)) rfl)
    map_labelsAction _ _

end Cover

end SatakeTheory.MainEquivalence

end
