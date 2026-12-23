/-
The pentagonators of a tricategory with one object are those of a monoidal bicategory.
-/
import Canon.StatementNotions.Dicategory.Tricategory.Pentagonator

/-!
# Pentagonators with one object

The composition of 1-morphisms of a tricategory with one object is the tensor product of a monoidal
bicategory. The pentagonators of the two are the same.
-/

universe w v u

open CategoryTheory Bicategory

namespace StatementNotions

/-- With one object, a `StatementNotions.TricategoryPentagonator` is a pentagonator of the monoidal
bicategory whose tensor product is the composition of 1-morphisms: there is a bijection between the
two that keeps the components. -/
theorem exists_equiv_monoidal_pentagonator {M : Type u} [Bicategory.{w, v} M]
    (S : TensorAssociator M) :
    ∃ e : @TricategoryPentagonator PUnit.{1} (fun _ _ => M) _ (fun _ _ _ => S.tensor)
        (fun _ _ _ _ => S.associator) ≃ Bicategory.Pentagonator S,
      ∀ p A B C D, (e p).app A B C D = @p.app ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩ A B C D :=
  ⟨{ toFun p := ⟨p.app (a := ⟨⟩) (b := ⟨⟩) (c := ⟨⟩) (d := ⟨⟩) (e := ⟨⟩), p.naturality⟩
     invFun p := ⟨p.app, p.naturality⟩ }, fun _ _ _ _ _ => rfl⟩

end StatementNotions
