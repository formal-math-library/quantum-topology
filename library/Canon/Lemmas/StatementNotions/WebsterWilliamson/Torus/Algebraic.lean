import Canon.Lemmas.StatementNotions.WebsterWilliamson.AlgebraicQuotient
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Torus.ClassifyingStack

/-!
# The classifying stack of the multiplicative group is algebraic
-/

open CategoryTheory

namespace WebsterWilliamson.QuotientStack

variable (k : Type) [Field k]

/-- A functor with one point over every algebra is the functor of points of the base field. -/
theorem nonempty_corepresentableBy_of_unique {P : CommAlgCat.{0} k ⥤ Type}
    (hP : ∀ A, Nonempty (P.obj A)) (hP' : ∀ A, Subsingleton (P.obj A)) :
    Nonempty (P.CorepresentableBy (.of k k)) :=
  ⟨corepresentableByOfExistsUnique (hP _).some fun _ _ ↦ ⟨CommAlgCat.ofHom (Algebra.ofId k _),
    (hP' _).elim _ _, fun _ _ ↦ CommAlgCat.hom_ext (Subsingleton.elim _ _)⟩⟩

instance : (multiplicativeStack k).IsAlgebraic := by
  obtain ⟨h⟩ := nonempty_corepresentableBy_splitTorus (k := k) Unit
  obtain ⟨h'⟩ := nonempty_corepresentableBy_of_unique k (P := (multiplicativeStack k).space)
    (fun A ↦ ⟨(⟨nofun, fun _ h ↦ h.elim⟩ : openPoints (ι := Empty) ∅ A)⟩)
      fun _ ↦ ⟨fun _ _ ↦ Subtype.ext (funext nofun)⟩
  exact .of_corepresentableBy h h'

end WebsterWilliamson.QuotientStack
