/-
Isomorphisms of balanced functors in the proofs on the Morita theory of tensor categories.
-/
import Canon.Lemmas.Links3.Proofs.TensorMorita.RelativeTensor
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.RelativeProduct

/-!
# Isomorphisms of balanced functors

The proofs make an isomorphism of balanced functors from an isomorphism of the underlying functors
of two variables that commutes with the balancings.  Over a field and for categories in the same
universes it is the official isomorphism, and its two directions are the official balanced
transformations over the two directions of the given isomorphism.

## Main results

In the namespace `Published3.Links.BalancedIso`:

* `mapIso_isoOfComm`: the isomorphism of the proofs is the official one.
* `eq_isoOfComm_hom_iff`, `eq_isoOfComm_inv_iff`: its directions as balanced transformations.
-/

universe w v u

namespace Published3.Links.BalancedIso

open CategoryTheory MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]
  {F G : Canon.BalancedFunctor k C M N L} (e : F.toFunctor ≅ G.toFunctor)
  (h : ∀ m c n, (F.balance m c n).hom ≫ (e.hom.app m).app (c ⊙ₗ n) =
    (e.hom.app (m ⊙ᵣ c)).app n ≫ (G.balance m c n).hom)

/-- **The isomorphism of balanced functors of the proofs** over an isomorphism of functors is the
official one. -/
theorem mapIso_isoOfComm :
    (BalancedFunctor.otherEquivalence k C M N L).inverse.mapIso
        (Canon.BalancedFunctor.isoOfComm e h) =
      BalancedFunctor.isoMk (F := .ofOther F) (G := .ofOther G) e h :=
  rfl

/-- **The isomorphism of the proofs** is the only official balanced transformation over the given
isomorphism of functors. -/
theorem eq_isoOfComm_hom_iff (θ : BalancedFunctor.Hom (.ofOther F) (.ofOther G)) :
    θ = balancedTransformationEquivHom F G (Canon.BalancedFunctor.isoOfComm e h).hom ↔
      θ.natTrans = e.hom :=
  BalancedFunctor.Hom.ext_iff

/-- The inverse of the isomorphism of the proofs is the only official balanced transformation over
the inverse of the given isomorphism of functors. -/
theorem eq_isoOfComm_inv_iff (θ : BalancedFunctor.Hom (.ofOther G) (.ofOther F)) :
    θ = balancedTransformationEquivHom G F (Canon.BalancedFunctor.isoOfComm e h).inv ↔
      θ.natTrans = e.inv :=
  BalancedFunctor.Hom.ext_iff

end Published3.Links.BalancedIso
