import Canon.LanglandsStatement.SatakeFunctor.AutomorphicFamily
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.SignOperations

/-!
# The chains at which the sign of an exchange is seen

Two steps move apart on the disc around a point of the curve.  Their joins in both orders have one
output there.  At the point the joins are parts of the convolution of the steps, and on the
punctured disc they are parts of one chain with labels apart.  Seen from it the two orders differ
by automorphisms of the steps, which are joined to the identity, and by a sign of the root of the
output.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.3.

## Main definitions

* `SatakeTheory.JoinedChains`: two steps with their joins over an algebra.
* `SatakeTheory.IsJoinedToId`: automorphisms of a chain that are joined to the identity.
* `SatakeTheory.SignDiagram`: the chains with the sign.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  LanglandsStatement.FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

namespace SatakeTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- A map of chains with roots lies over maps of operations and algebras. -/
abbrev IsMapOverParts {ρ ρ' : FactorisationOperation.{u + 1}} {R R' : CommAlgCat.{u} k}
    (f : ρ ⟶ ρ') (φ : R ⟶ R') {C C' : RootedChainPoint.{u, u + 1} k H X} (m : C ⟶ C') : Prop :=
  (RootedChainPoint.toBase k H X).IsHomLift (Prod.mkHom f φ) m

variable (k H X) in
/-- Two steps over an algebra, their joins in both orders and the common output. -/
structure JoinedChains (R : CommAlgCat.{u} k) where
  /-- The steps. -/
  step (a : Fin 2) : RootedChainPoint.{u, u + 1} k H X
  /-- The joins. -/
  join (i : Fin 2) : RootedChainPoint.{u, u + 1} k H X
  /-- The output. -/
  two : RootedChainPoint.{u, u + 1} k H X
  /-- The steps of the joins. -/
  toStep (i a : Fin 2) : join i ⟶ step a
  /-- The outputs of the joins. -/
  toTwo (i : Fin 2) : join i ⟶ two
  isMapOver_toStep (i a : Fin 2) : IsMapOverParts (joinToStep i a) (𝟙 R) (toStep i a)
  isMapOver_toTwo (i : Fin 2) : IsMapOverParts (joinToTwo i) (𝟙 R) (toTwo i)

/-- A map of steps and their joins over a map of algebras. -/
structure JoinedChains.Hom {R R' : CommAlgCat.{u} k} (C : JoinedChains k H X R)
    (C' : JoinedChains k H X R') (φ : R ⟶ R') where
  /-- The maps of the steps. -/
  step (a : Fin 2) : C.step a ⟶ C'.step a
  /-- The maps of the joins. -/
  join (i : Fin 2) : C.join i ⟶ C'.join i
  /-- The map of the outputs. -/
  two : C.two ⟶ C'.two
  isMapOver_step (a : Fin 2) : IsMapOverParts (𝟙 (partAt (𝟙 (steps 2)) a)) φ (step a)
  isMapOver_join (i : Fin 2) :
    IsMapOverParts (𝟙 (partAt (SatakeTheory.join i) (0 : Fin 1))) φ (join i)
  isMapOver_two : IsMapOverParts (𝟙 (partAt (𝟙 (single twoLabels)) (0 : Fin 1))) φ two
  toStep_comm (i a : Fin 2) : C.toStep i a ≫ step a = join i ≫ C'.toStep i a
  toTwo_comm (i : Fin 2) : C.toTwo i ≫ two = join i ≫ C'.toTwo i

/-- An automorphism of a chain over a field is joined to the identity by an automorphism over a
localisation of the line. -/
def IsJoinedToId {C : RootedChainPoint.{u, u + 1} k H X} (m : C ⟶ C) : Prop :=
  ∃ (K : Type u) (_ : Field K) (_ : Algebra k K) (f : Polynomial K)
    (P : RootedChainPoint.{u, u + 1} k H X) (eK : C.chain.algebra ≅ CommAlgCat.of k K)
    (eP : P.chain.algebra ≅ CommAlgCat.of k (Localization.Away f)) (β : C ⟶ P) (e : Fin 2 → (P ⟶ C))
    (g : P ⟶ P), f ≠ 0 ∧ (∀ i, β ≫ e i = 𝟙 C) ∧
      (∀ i, (e i).chain.operation ≫ β.chain.operation = 𝟙 P.chain.operation) ∧
      (∀ c, eP.hom.hom (β.chain.map.hom (eK.inv.hom c)) =
        algebraMap (Polynomial K) _ (Polynomial.C c)) ∧
      g.chain.operation = 𝟙 _ ∧ g.chain.map = 𝟙 _ ∧ g ≫ e 0 = e 0 ∧ g ≫ e 1 = e 1 ≫ m

variable (k H X)

/-- **The chains at which the sign of an exchange is seen**: two steps moving apart on the disc
around a point, with their joins, their convolution at the point and the chain with labels apart
on the punctured disc.  The parity of the sign is that of `d`. -/
structure SignDiagram (d : ℤ) where
  /-- The field of functions at the point. -/
  point : CommAlgCat.{u} k
  /-- The functions on the disc. -/
  disc : CommAlgCat.{u} k
  /-- The functions on the punctured disc. -/
  punctured : CommAlgCat.{u} k
  isField_point : IsField point
  isField_punctured : IsField punctured
  /-- The value at the point. -/
  eval : disc ⟶ point
  /-- Restriction to the punctured disc. -/
  restrict : disc ⟶ punctured
  /-- The coordinate. -/
  coordinate : disc
  coordinate_mem : coordinate ∈ nonZeroDivisors disc
  surjective_eval : Function.Surjective eval.hom
  ker_eval : RingHom.ker eval.hom = Ideal.span {coordinate}
  isLocalization : letI := restrict.hom.toRingHom.toAlgebra
    IsLocalization.Away coordinate punctured
  /-- The two points of the disc. -/
  lift (a : Fin 2) : point ⟶ disc
  lift_eval (a : Fin 2) : lift a ≫ eval = 𝟙 point
  /-- The steps and their joins at the point. -/
  atPoint : JoinedChains k H X point
  /-- The steps and their joins on the disc. -/
  onDisc : JoinedChains k H X disc
  /-- The steps and their joins on the punctured disc. -/
  offPoint : JoinedChains k H X punctured
  /-- The maps to the point. -/
  evalHom : onDisc.Hom atPoint eval
  /-- The maps to the punctured disc. -/
  restrictHom : onDisc.Hom offPoint restrict
  /-- The steps on the disc are those at the point, moved. -/
  liftStep (a : Fin 2) : atPoint.step a ⟶ onDisc.step a
  isMapOver_liftStep (a : Fin 2) :
    IsMapOverParts (𝟙 (partAt (𝟙 (steps 2)) a)) (lift a) (liftStep a)
  liftStep_eval (a : Fin 2) : liftStep a ≫ evalHom.step a = 𝟙 _
  /-- The steps at the point are exchanged. -/
  swapStep (a : Fin 2) : atPoint.step a ⟶ atPoint.step (Equiv.swap 0 1 a)
  isMapOver_swapStep (a : Fin 2) : IsMapOverParts (stepSwap a) (𝟙 point) (swapStep a)
  /-- The convolution of the steps at the point. -/
  convolved : RootedChainPoint.{u, u + 1} k H X
  /-- The output at the point, with its labels brought together. -/
  merged : RootedChainPoint.{u, u + 1} k H X
  /-- The output of the convolution. -/
  one : RootedChainPoint.{u, u + 1} k H X
  /-- The joins as parts of the convolution. -/
  convolvedToJoin (i : Fin 2) : convolved ⟶ atPoint.join i
  /-- The output of the joins as part of the convolution. -/
  convolvedToMerged (i : Fin 2) : convolved ⟶ merged
  /-- The output of the joins. -/
  mergedToTwo : merged ⟶ atPoint.two
  /-- The output of the convolution. -/
  mergedToOne : merged ⟶ one
  isMapOver_convolvedToJoin (i : Fin 2) :
    IsMapOverParts (convolveToJoin i) (𝟙 point) (convolvedToJoin i)
  isMapOver_convolvedToMerged (i : Fin 2) :
    IsMapOverParts (convolveToMerge i) (𝟙 point) (convolvedToMerged i)
  isMapOver_mergedToTwo : IsMapOverParts mergeToTwo (𝟙 point) mergedToTwo
  isMapOver_mergedToOne : IsMapOverParts mergeToOne (𝟙 point) mergedToOne
  convolvedToJoin_toTwo (i : Fin 2) :
    convolvedToJoin i ≫ atPoint.toTwo i = convolvedToMerged i ≫ mergedToTwo
  convolvedToMerged_toOne :
    convolvedToMerged 1 ≫ mergedToOne = convolvedToMerged 0 ≫ mergedToOne
  convolvedToJoin_toStep (a : Fin 2) : convolvedToJoin 1 ≫ atPoint.toStep 1 a ≫ swapStep a =
    convolvedToJoin 0 ≫ atPoint.toStep 0 (Equiv.swap 0 1 a)
  /-- The joins on the punctured disc, with labels apart. -/
  apart : RootedChainPoint.{u, u + 1} k H X
  /-- The output with its labels made apart. -/
  separated : RootedChainPoint.{u, u + 1} k H X
  /-- The output with labels apart. -/
  output : RootedChainPoint.{u, u + 1} k H X
  /-- The joins as parts of the chain with labels apart. -/
  apartToJoined (i : Fin 2) : apart ⟶ offPoint.join i
  /-- The output of the joins as part of the chain with labels apart. -/
  apartToSeparated (i : Fin 2) : apart ⟶ separated
  /-- The output of the joins. -/
  separatedToTwo : separated ⟶ offPoint.two
  /-- The output with labels apart. -/
  separatedToOutput : separated ⟶ output
  isMapOver_apartToJoined (i : Fin 2) :
    IsMapOverParts (apartToJoin i) (𝟙 punctured) (apartToJoined i)
  isMapOver_apartToSeparated (i : Fin 2) :
    IsMapOverParts (apartToSeparate i) (𝟙 punctured) (apartToSeparated i)
  isMapOver_separatedToTwo : IsMapOverParts separateToTwo (𝟙 punctured) separatedToTwo
  isMapOver_separatedToOutput : IsMapOverParts separateToApart (𝟙 punctured) separatedToOutput
  apartToJoined_toTwo (i : Fin 2) :
    apartToJoined i ≫ offPoint.toTwo i = apartToSeparated i ≫ separatedToTwo
  /-- The sign of the root of the output. -/
  sign : output ⟶ output
  sign_eq_id (h : Even d) : sign = 𝟙 output
  isNegation_sign (h : Odd d) : RootedChainPoint.IsNegation sign
  apartToSeparated_toOutput : apartToSeparated 1 ≫ separatedToOutput =
    apartToSeparated 0 ≫ separatedToOutput ≫ sign
  /-- The automorphisms of the steps. -/
  turn (a : Fin 2) : offPoint.step a ⟶ offPoint.step a
  isJoinedToId_turn (a : Fin 2) : IsJoinedToId (turn a)
  apartToJoined_toStep (a : Fin 2) : apartToJoined 1 ≫ offPoint.toStep 1 a =
    apartToJoined 0 ≫ offPoint.toStep 0 a ≫ turn a

end SatakeTheory
