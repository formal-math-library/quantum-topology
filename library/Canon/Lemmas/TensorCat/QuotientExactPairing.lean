/-
The quotient functor of a tensor ideal carries exact pairings to exact pairings.
-/
import Canon.TensorCat.QuotientMonoidal
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Exact pairings in the quotient by a tensor ideal

Let `I` be a tensor ideal of a linear monoidal category `C`.  The quotient functor is monoidal,
so it carries a duality to a duality: for an exact pairing of `X` with `Y`, the classes of its
coevaluation and of its evaluation are the coevaluation and the evaluation of an exact pairing
of the class of `X` with the class of `Y`
(`TensorIdeal.exists_exactPairing_quotientFunctor_obj`).  The zero morphism is the coevaluation
of an exact pairing only for a zero object (`ExactPairing.id_eq_zero_of_coevaluation_eq_zero`).
-/

universe w v u

namespace CategoryTheory

open MonoidalCategory

/-- In a monoidal category whose tensor product is additive, an exact pairing of `X` with `Y`
whose coevaluation is zero forces the identity of `Y` to be zero. -/
theorem ExactPairing.id_eq_zero_of_coevaluation_eq_zero {C : Type u} [Category.{v} C]
    [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C] {X Y : C} (e : ExactPairing X Y)
    (h : e.coevaluation' = 0) : 𝟙 Y = 0 := by
  have h1 := e.coevaluation_evaluation'
  rw [h, MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp] at h1
  have h2 : (ρ_ Y).hom = 0 := by
    have h3 := congrArg (fun f => f ≫ (λ_ Y).hom) h1
    simpa using h3.symm
  rw [← (ρ_ Y).inv_hom_id, h2, Limits.comp_zero]

namespace TensorIdeal

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (I : TensorIdeal k C)

/-- The quotient functor of a tensor ideal carries an exact pairing to an exact pairing: the
classes of the coevaluation and of the evaluation of an exact pairing of `X` with `Y` are the
coevaluation and the evaluation of an exact pairing of the class of `X` with the class of
`Y`. -/
theorem exists_exactPairing_quotientFunctor_obj {X Y : C} (p : ExactPairing X Y) :
    ∃ e : ExactPairing (I.quotientFunctor.obj X) (I.quotientFunctor.obj Y),
      e.coevaluation' = I.quotientFunctor.map p.coevaluation' ∧
        e.evaluation' = I.quotientFunctor.map p.evaluation' := by
  refine ⟨{ coevaluation' := I.quotientFunctor.map p.coevaluation'
            evaluation' := I.quotientFunctor.map p.evaluation'
            coevaluation_evaluation' := ?_
            evaluation_coevaluation' := ?_ }, rfl, rfl⟩
  · change I.quotientFunctor.map (Y ◁ p.coevaluation') ≫
      I.quotientFunctor.map (α_ _ _ _).inv ≫ I.quotientFunctor.map (p.evaluation' ▷ Y) =
      I.quotientFunctor.map (ρ_ _).hom ≫ I.quotientFunctor.map (λ_ _).inv
    simp only [← Functor.map_comp]
    exact congrArg I.quotientFunctor.map p.coevaluation_evaluation'
  · change I.quotientFunctor.map (p.coevaluation' ▷ X) ≫
      I.quotientFunctor.map (α_ _ _ _).hom ≫ I.quotientFunctor.map (X ◁ p.evaluation') =
      I.quotientFunctor.map (λ_ _).hom ≫ I.quotientFunctor.map (ρ_ _).inv
    simp only [← Functor.map_comp]
    exact congrArg I.quotientFunctor.map p.evaluation_coevaluation'

end TensorIdeal

end CategoryTheory
