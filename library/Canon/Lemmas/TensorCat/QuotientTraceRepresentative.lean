/-
The trace of a class in the quotient of a linear monoidal category by a tensor ideal, for any
braiding, duals and twist of the quotient that are known on representatives.
-/
import Canon.Lemmas.TensorCat.QuotientExactPairing
import Canon.Lemmas.TensorCat.RibbonDual

/-!
# The trace in a quotient by a tensor ideal, on representatives

Let `J` be a tensor ideal of a linear monoidal category `A` and let the quotient `J.Quotient`
carry a braiding, right duals and an automorphism `θ` of its identity functor.  Nothing is
assumed of these but what they are on one object: if `X` has a right dual `X'` in `A`, the
braiding of the classes of `X` and `X'` is the class of a morphism `b` and the component of `θ`
at the class of `X` is the class of `t`, then the trace with respect to `θ` of the class of an
endomorphism `f` of `X` is the class of the loop
`𝟙 ⟶ X ⊗ X' ⟶ X ⊗ X' ⟶ X' ⊗ X ⟶ 𝟙` made of the coevaluation, `t ∘ f`, `b` and the evaluation
(`CategoryTheory.TensorIdeal.ribbonTrace_quotientFunctor_map`).  The duals of the quotient play
no part: a trace can be computed with any right dual, and the class of `X'` is one.
-/

universe w v u

namespace CategoryTheory.TensorIdeal

open MonoidalCategory

variable {k : Type w} [Field k] {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] (J : TensorIdeal k A)

/-- **The trace in a quotient by a tensor ideal, on representatives.**  For any braiding, right
duals and automorphism `θ` of the identity functor of the quotient: if the braiding of the
classes of `X` and of a right dual `X'` of `X` is the class of `b` and the component of `θ` at
the class of `X` is the class of `t`, then the trace of the class of an endomorphism `f` of `X`
is the class of the loop made of the coevaluation of `X`, then `t ∘ f` on the left factor, `b`,
and the evaluation of `X`. -/
theorem ribbonTrace_quotientFunctor_map [BraidedCategory J.Quotient]
    [RightRigidCategory J.Quotient] (θ : 𝟭 J.Quotient ≅ 𝟭 J.Quotient) {X X' : A}
    [p : ExactPairing X X'] (f t : X ⟶ X) (b : X ⊗ X' ⟶ X' ⊗ X)
    (hb : (β_ (J.quotientFunctor.obj X) (J.quotientFunctor.obj X')).hom =
      J.quotientFunctor.map b)
    (ht : θ.hom.app (J.quotientFunctor.obj X) = J.quotientFunctor.map t) :
    TensorCat.ribbonTrace θ (J.quotientFunctor.map f) =
      J.quotientFunctor.map (η_ X X' ≫ (f ≫ t) ▷ X' ≫ b ≫ ε_ X X') := by
  obtain ⟨e, he, he'⟩ := J.exists_exactPairing_quotientFunctor_obj p
  rw [TensorCat.ribbonTrace_eq_of_exactPairing θ _ (J.quotientFunctor.obj X')
    (J.quotientFunctor.map f), hb, ht]
  change e.coevaluation' ≫ _ ≫ _ ≫ e.evaluation' = _
  rw [he, he']
  simp only [Functor.map_comp, J.quotientFunctor_map_whiskerRight]
  rfl

end CategoryTheory.TensorIdeal
