import Canon.LanglandsStatement.RanPrestack
import Canon.LanglandsStatement.SatakeFunctor.RepresentationPoints
import Canon.Lemmas.LanglandsTheory.RanTuples.Spread.Chains
import Canon.Lemmas.LanglandsStatement.RepresentationPointsFixtures

/-!
# The tuples of points at a colour with one cluster

Over the identity of a colour with `n + 1` labels in one cluster, of either kind, the tuples over
the operations are the points of the de Rham stack of tuples of points of the curve.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.1.

## Main definitions and results

* `SatakeTheory.oneColour`: the colour, as a tuple of colours.
* `SatakeTheory.oneColourTuples`, `SatakeTheory.isPullback_oneColourTuples`: the tuples.
-/

universe u

open CategoryTheory Limits Opposite Simplicial DerivedGeometry InfinityCat AlgebraicGeometry
  ClassicalLanglands LanglandsStatement LanglandsTheory.RanTuples
  LanglandsStatement.RepresentationPointsFixtures
open scoped MonoidalCategory

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (n : ℕ) (b : Bool)

/-- A colour with `n + 1` labels in one cluster. -/
abbrev oneColour : FactorisationOperad.{u + 1} :=
  ⟨FinPtd.of 1, fun _ => FactorisationColour.whole n b⟩

/-- Its identity operation. -/
abbrev oneOperation : FactorisationOperation.{u + 1} :=
  identityOperation (FactorisationColour.whole n b)

/-- An algebra with the identity operation of the colour. -/
abbrev atColour : CommAlgCat.{u} k ⥤ OperationWithAlgebra k :=
  Functor.prod' ((Functor.const _).obj (oneOperation n b)) (𝟭 _)

/-- An animated algebra with the identity operation of the colour. -/
abbrev atColourChains :
    animatedAlgebras k ⟶ nerve FactorisationOperation.{u + 1} ⊗ animatedAlgebras k :=
  CartesianMonoidalCategory.lift (SSet.const (ComposableArrows.mk₀ (oneOperation n b))) (𝟙 _)

/-- Its chains. -/
theorem atColourChains_reducedChains :
    atColourChains n b ≫ reducedChains (k := k) =
      animatedAlgebras.reducedPiZero k ≫ nerveMap (atColour n b) := by
  ext d z
  rfl

/-- The tuples of points as tuples over the identity operation. -/
def oneColourTupleFunctor :
    (tupleFunctor X (ULift.{u} (Fin (n + 1)))).Elements ⥤ (operationTupleFunctor X).Elements where
  obj e := ⟨(oneOperation n b, e.1), ⟨⟨fun i => e.2.down ⟨i⟩, fun _ _ h => absurd trivial h⟩⟩⟩
  map f := ⟨(𝟙 _, f.1), congrArg ULift.up (Subtype.ext (funext fun i =>
    congrFun (congrArg ULift.down f.2) ⟨i⟩))⟩
  map_id _ := CategoryOfElements.ext _ _ _ rfl
  map_comp _ _ := CategoryOfElements.ext _ _ _ (Prod.ext (Category.id_comp _).symm rfl)

theorem oneColourTupleFunctor_π :
    oneColourTupleFunctor X n b ⋙ CategoryOfElements.π (operationTupleFunctor X) =
      CategoryOfElements.π (tupleFunctor X (ULift.{u} (Fin (n + 1)))) ⋙ atColour n b :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq rfl

instance : (atColour (k := k) n b).Faithful where
  map_injective h := congrArg Prod.snd h

/-- The chains of tuples over the identity operation are those of the tuples of points. -/
theorem isPullback_oneColourTupleFunctor :
    IsPullback (nerveMap (oneColourTupleFunctor X n b))
      (nerveMap (CategoryOfElements.π (tupleFunctor X (ULift.{u} (Fin (n + 1))))))
      (nerveMap (CategoryOfElements.π (operationTupleFunctor X))) (nerveMap (atColour n b)) := by
  refine isPullback_nerveMap (oneColourTupleFunctor_π X n b) (fun _ _ h => congrArg Prod.snd h)
    ?_ ?_ ?_
  · rintro ⟨R, ⟨x⟩⟩ ⟨R', ⟨x'⟩⟩ h
    obtain rfl : R = R' := congrArg (fun e : (operationTupleFunctor X).Elements => e.1.2) h
    have h' := eq_of_heq (Sigma.mk.inj h).2
    exact congrArg (Sigma.mk R) (congrArg ULift.up (funext fun i =>
      congrFun (congrArg (fun z => z.down.1) h') i.down))
  · rintro ⟨⟨ρ, R⟩, x⟩ R' h
    obtain ⟨rfl, rfl⟩ : ρ = oneOperation n b ∧ R = R' := Prod.ext_iff.1 h
    exact ⟨⟨R, ⟨fun i => x.down.1 i.down⟩⟩, rfl⟩
  · intro a c g f h
    refine ⟨⟨g, congrArg ULift.up (funext fun i => ?_)⟩, rfl⟩
    have h' : f.1 = (𝟙 _, g) := h.trans ((Category.id_comp _).trans (Category.comp_id _))
    exact congrFun (congrArg (fun z => z.down.1)
      ((congrArg (fun q => (operationTupleFunctor X).map q _) h').symm.trans f.2)) i.down

/-- **The tuples of points of the curve as tuples over the identity of the colour.** -/
def oneColourTuples :
    (tuplesDeRham X (ULift.{u} (Fin (n + 1)))).points ⟶ (operationTuples X).left :=
  chainsLift (atColourChains_reducedChains n b) (oneColourTupleFunctor_π X n b)

/-- **They are all tuples over the identity of the colour.** -/
theorem isPullback_oneColourTuples :
    IsPullback (oneColourTuples X n b) (tuplesDeRham X (ULift.{u} (Fin (n + 1)))).proj
      (operationTuples X).hom (atColourChains n b) :=
  isPullback_chainsLift _ _ (isPullback_oneColourTupleFunctor X n b)

end SatakeTheory

end
