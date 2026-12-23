import Canon.Other.Proofs.Lemmas.Category.Linear.YonedaOp
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.DiscModels.TupleTensor

/-!
# Maps out of a tensor product of a tuple

An object `N` gives the functor of `r` variables which takes a tuple to the maps from its tensor
product into `N`, with values in the opposite of the category of modules. It is linear and
preserves colimits in each variable, and renumbering, merging and padding with the unit carry
these functors to one another.

## Main definitions

* `Canon.DiscTuple.tensorYoneda`: maps from the tensor product of a tuple;
* `Canon.DiscTuple.tensorYonedaCompIso`: change of variables.
-/

open CategoryTheory Limits MonoidalCategory Opposite

noncomputable section

namespace Canon.DiscTuple

universe w v u

attribute [local instance] ModuleActions.linearOpposite

variable (k : Type w) [CommRing k] (A : Type u) [Category.{v} A] [Preadditive A] [Linear k A]

variable [MonoidalCategory A]

/-- Maps from the tensor product of a tuple into an object. -/
def tensorYoneda (r : ℕ) : Aᵒᵖ ⥤ (Fin r → A) ⥤ (ModuleCat.{v} k)ᵒᵖ :=
  linearYonedaOp k A ⋙ (Functor.whiskeringLeft _ _ _).obj (tensor A r)

variable {k A}

/-- Maps into a subobject are some of the maps into the object. -/
instance epi_tensorYoneda_map_app {r : ℕ} {N' N : A} (ι : N' ⟶ N) [Mono ι] (Z : Fin r → A) :
    Epi (((tensorYoneda k A r).map ι.op).app Z) :=
  epi_linearYonedaOp_map_app ι _

/-- A change of variables which keeps tensor products keeps maps out of them. -/
def tensorYonedaCompIso {r n : ℕ} (Q : (Fin r → A) ⥤ (Fin n → A))
    (e : Q ⋙ tensor A n ≅ tensor A r) :
    tensorYoneda k A n ⋙ (Functor.whiskeringLeft _ _ _).obj Q ≅ tensorYoneda k A r :=
  Functor.isoWhiskerLeft (linearYonedaOp k A) ((Functor.whiskeringLeft _ _ _).mapIso e)

variable [BraidedCategory A] [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)]

theorem isMulticocontinuous_tensorYoneda {r : ℕ} (N : Aᵒᵖ) :
    IsMulticocontinuous ((tensorYoneda k A r).obj N) := fun X i =>
  have := isMulticocontinuous_tensor r X i
  inferInstanceAs
    (PreservesColimitsOfSize.{v, v} ((update X i ⋙ tensor A r) ⋙ (linearYonedaOp k A).obj N))

variable [MonoidalPreadditive A]

omit [BraidedCategory A] [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)] in
theorem additive_tensorYoneda {r : ℕ} (N : Aᵒᵖ) (X : Fin r → A) (i : Fin r) :
    (update X i ⋙ (tensorYoneda k A r).obj N).Additive :=
  have := additive_tensor X i
  inferInstanceAs ((update X i ⋙ tensor A r) ⋙ (linearYonedaOp k A).obj N).Additive

variable [MonoidalLinear k A]

omit [BraidedCategory A] [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)] in
theorem linear_tensorYoneda {r : ℕ} (N : Aᵒᵖ) (X : Fin r → A) (i : Fin r) :
    haveI := additive_tensorYoneda (k := k) N X i
    (update X i ⋙ (tensorYoneda k A r).obj N).Linear k :=
  have := additive_tensor X i
  have := linear_tensor k X i
  inferInstanceAs (((update X i ⋙ tensor A r) ⋙ (linearYonedaOp k A).obj N).Linear k)

end Canon.DiscTuple

end
