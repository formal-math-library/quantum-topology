import Canon.LanglandsStatement.HeckeActionOperad.Action

/-!
# The laws of a Hecke action

The laws of `LanglandsStatement.IsHeckeAction.Laws`, one by one.
-/

universe u

open CategoryTheory CartesianMonoidalCategory Limits Simplicial InfinityCat AlgebraicGeometry
  ClassicalLanglands

namespace LanglandsStatement.IsHeckeAction

namespace Laws

variable {A R : SSet.{u + 1}} {q : A ⟶ nerve HeckeActionOperad.{u + 1}}
  {qR : R ⟶ nerve FactorisationOperad.{u + 1}} {colours : A ⟶ R} {units : ℕ → R _⦋0⦌ → Prop}
  (h : Laws q qR colours units)

include h

/-- The colours of an object over a tuple lie over the colours of the tuple. -/
theorem colours_comp : colours ≫ qR = q ≫ nerveMap HeckeActionOperad.algebraPart :=
  h.fst

/-- The map to the fibre product of the bases is an isofibration. -/
theorem isIsofibration : IsIsofibration (pullback.lift colours q h.colours_comp :
    A ⟶ pullback qR (nerveMap HeckeActionOperad.algebraPart)) :=
  h.snd.1

/-- Every operation on colours has a functor, and composites have composite functors. -/
theorem isCoCartesianFibration_colours : IsCoCartesianFibration qR :=
  h.snd.2.1

/-- An object over a tuple of colours is a tuple of objects, one over each member. -/
theorem segal_colours {P : FactorisationOperad.{u + 1}}
    {Y : Fin P.index.card → FactorisationOperad.{u + 1}} (f : ∀ i, P ⟶ Y i)
    (hf : IsOperatorTuple FactorisationOperad.toFinPtd f) :
    ∃ F : ∀ i, (fibre qR (nerveEquiv.symm P) : SSet.{u + 1}) ⟶ fibre qR (nerveEquiv.symm (Y i)),
      (∀ i, IsAssociatedFunctor qR (nerve.edgeMk (f i)) (F i)) ∧ IsEquivalence (Pi.lift F) :=
  h.snd.2.2.1 f hf

/-- Every operation on the module has a functor, and composites have composite functors. -/
theorem isCoCartesianFibration : IsCoCartesianFibration q :=
  h.snd.2.2.2.1

/-- The colours of a value are the value of the colours. -/
theorem isCoCartesianEdge_colours (e : A _⦋1⦌) (he : IsCoCartesianEdge q e) :
    IsCoCartesianEdge qR (colours.app _ e) :=
  h.snd.2.2.2.2.1 e he

/-- An object over a tuple is one over its colours, one over its scalars and one over the module
alone. -/
theorem segal : ∃ (C : SSet.{u + 1}) (qC : C ⟶ NFin.{u + 1}) (scalars : A ⟶ C)
    (hC : scalars ≫ qC = q ≫ nerveMap HeckeActionOperad.scalarPart),
    IsSymmetricMonoidal qC ∧
    (∀ e : A _⦋1⦌, IsCoCartesianEdge q e → IsCoCartesianEdge qC (scalars.app _ e)) ∧
    ∀ {X : HeckeActionOperad.{u + 1}} {n : ℕ} (f : X ⟶ HeckeActionOperad.moduleObject n),
      (∀ a, f.act a = none) → (∀ i, f.scalars i ≠ .marked ()) → Function.Bijective f.label →
        ∃ F : (fibre q (nerveEquiv.symm X) : SSet.{u + 1}) ⟶
            fibre q (nerveEquiv.symm (HeckeActionOperad.moduleObject n)),
          IsAssociatedFunctor q (nerve.edgeMk f) F ∧ IsEquivalence
            (lift (fibreMapOver (nerveMap HeckeActionOperad.algebraPart) colours h.colours_comp _)
              (lift (fibreMapOver (nerveMap HeckeActionOperad.scalarPart) scalars hC _) F)) :=
  h.snd.2.2.2.2.2.1

/-- A unit for `n` is an object over one Hecke colour with `n + 1` labels. -/
theorem colour_of_units (n : ℕ) (v : R _⦋0⦌) (hv : units n v) :
    qR.app _ v = nerveEquiv.symm (HeckeActionOperad.heckeObject.{u + 1} n).points :=
  h.snd.2.2.2.2.2.2.1 n v hv

/-- The units act by pullback along the projection. -/
theorem unit : IsUnitalAt q colours units :=
  h.snd.2.2.2.2.2.2.2

end Laws

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio @χ}
  {R : SSet.{u + 1}} {S : R ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {q : pullback (globalAutomorphicFamily.keepColours @χ hχ) S ⟶ nerve HeckeActionOperad.{u + 1}}
  {qR : R ⟶ nerve FactorisationOperad.{u + 1}}
  {colours : pullback (globalAutomorphicFamily.keepColours @χ hχ) S ⟶ R}
  {units : ℕ → R _⦋0⦌ → Prop} (h : IsHeckeAction q qR colours units)

include h

/-- A Hecke action satisfies the laws of an action. -/
theorem laws : Laws q qR colours units :=
  h.2.2.2.2

/-- In a Hecke action every operation has a functor. -/
theorem isCoCartesianFibration : IsCoCartesianFibration q :=
  h.laws.isCoCartesianFibration

/-- The units of a Hecke action act by pullback along the projection. -/
theorem unit : IsUnitalAt q colours units :=
  h.laws.unit

end LanglandsStatement.IsHeckeAction
