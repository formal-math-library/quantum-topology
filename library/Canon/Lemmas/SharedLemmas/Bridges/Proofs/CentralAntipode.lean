import Canon.CategoryTheory.Monad.CentralHopfMonad.Proofs.Existence
import Canon.Lemmas.CategoryTheory.CentralMonad.CentralizerOfConjCoend
import Canon.Lemmas.CategoryTheory.HopfMonadAntipodes

/-!
# The antipodes of the central monad and antipodes of bimonads

The proof that the central monad is a Hopf monad writes down two families of morphisms,
`CategoryTheory.CentralMonad.antipode` and `CategoryTheory.CentralMonad.antipode'`, from the duals
of the free central objects. The official notions are the structures
`CategoryTheory.Monad.LeftAntipode` and `CategoryTheory.Monad.RightAntipode` of any monad with an
opmonoidal functor. At the central monad the two families are the only antipodes: a family
satisfies the official axioms exactly when it is the first, or the second on the other side. The
first notions take a family of conjugation coends, and every such family comes from a centralizer,
so this covers all their values.
-/

namespace SharedLemmas

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- Every family of conjugation coends is the family of a centralizer. -/
theorem conjCoend_centralizerOfConjCoend (K : ∀ V : C, ConjCoend V) :
    (CentralMonad.centralizerOfConjCoend K).conjCoend = K := by
  funext V
  have key : ∀ {u : ∀ Y : C, V ⊗ Y ⟶ Y ⊗ (K V).T} (_ : u = (K V).u) h₁ h₂ h₃,
      (⟨(K V).T, u, h₁, h₂, h₃⟩ : ConjCoend V) = K V := by
    rintro _ rfl _ _ _
    rfl
  refine key (funext fun Y => ?_) _ _ _
  refine Eq.trans (congrArg _ ?_) (CentralMonad.bend_unbend (K V) Y)
  exact Iso.inv_hom_id_assoc _ _

variable {Z : Centralizer C} (s : Z.Structure)

/-- A family is a left antipode of the central monad exactly when it is the one given by the duals
of the free central objects. -/
theorem exists_leftAntipode_app_eq_iff
    (a : ∀ X : C, s.toMonad.obj (s.toMonad.obj X)ᘁ ⟶ Xᘁ) :
    (∃ t : s.toMonad.LeftAntipode, t.app = a) ↔ a = CentralMonad.antipode Z.conjCoend := by
  refine ⟨?_, fun h => ⟨s.leftAntipode, h.symm⟩⟩
  rintro ⟨t, rfl⟩
  exact funext fun X => t.app_unique s.leftAntipode X

/-- A family is a right antipode of the central monad exactly when it is the one given by the
duals of the free central objects on the other side. -/
theorem exists_rightAntipode_app_eq_iff
    (a : ∀ X : C, s.toMonad.obj (ᘁ(s.toMonad.obj X)) ⟶ (ᘁX)) :
    (∃ t : s.toMonad.RightAntipode, t.app = a) ↔ a = CentralMonad.antipode' Z.conjCoend := by
  refine ⟨?_, fun h => ⟨s.rightAntipode, h.symm⟩⟩
  rintro ⟨t, rfl⟩
  exact funext fun X => t.app_unique s.rightAntipode X

end SharedLemmas
