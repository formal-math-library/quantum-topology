/-
Tensoring with a vector space has a cocontinuous right adjoint only for finite-dimensional
spaces.
-/
import Canon.Lemmas.PrTensor.CompactProjective
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Right adjoints of tensoring with a vector space

The functor `V ⊗ -` on the category of vector spaces over a field `k` always has a right
adjoint, the internal Hom out of `V`. That right adjoint preserves small colimits only when
`V` is finite-dimensional. Hence for `V` of infinite dimension the cocontinuous functor
`V ⊗ -` has no cocontinuous right adjoint: it has no right adjoint among cocontinuous
functors.

* `PrTensorLemmas.finite_of_tensorLeft_adjunction_preservesColimits`
* `PrTensorLemmas.not_exists_adjunction_tensorLeft_finsupp`
-/

universe u

namespace PrTensorLemmas

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory

variable (k : Type u) [Field k]

/-- If `V ⊗ -` on vector spaces has a right adjoint that preserves small colimits, then `V`
is finite-dimensional: a right adjoint is unique, so it is the functor `Hom(V, -)`, and that
functor preserves small colimits only for `V` of finite dimension. -/
theorem finite_of_tensorLeft_adjunction_preservesColimits (V : ModuleCat.{u} k)
    (G : ModuleCat.{u} k ⥤ ModuleCat.{u} k) (adj : tensorLeft V ⊣ G)
    [PreservesColimitsOfSize.{u, u} G] : Module.Finite k V := by
  have e : G ≅ (linearCoyoneda k (ModuleCat.{u} k)).obj (op V) :=
    adj.rightAdjointUniq (ihom.adjunction V)
  exact finite_of_preservesColimits_linearCoyoneda k V (preservesColimits_of_natIso e)

/-- Tensoring with the space of finitely supported sequences has no right adjoint that
preserves small colimits. -/
theorem not_exists_adjunction_tensorLeft_finsupp :
    ¬ ∃ (G : ModuleCat.{u} k ⥤ ModuleCat.{u} k)
      (_ : tensorLeft (ModuleCat.of k (ℕ →₀ k)) ⊣ G), PreservesColimitsOfSize.{u, u} G := by
  rintro ⟨G, adj, hG⟩
  exact not_finite_finsupp_nat k (finite_of_tensorLeft_adjunction_preservesColimits k _ G adj)

end PrTensorLemmas
