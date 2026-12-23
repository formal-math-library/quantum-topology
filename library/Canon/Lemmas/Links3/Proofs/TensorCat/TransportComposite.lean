import Canon.Lemmas.Links3.Proofs.TensorCat.FiniteBimodules
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.RelativeProduct.Composite

/-!
# The composite built from balanced pairs

The proofs compose an `S`-`T`-bimodule category `M` with a `T`-`U`-bimodule category `N` on the
modules over the endomorphism algebra of a balanced pair of projective generators.  They transport
the outer actions of `S` and `U` to these modules, and show that the universal balanced functor
respects them.  The result is an official composite of `M` and `N`: the bimodule category of the
composite is the transported one, and its product functor, with the balancing and the lineators, is
the transported balanced functor.

## Main definition

* `Published3.Links.TransportComposite.modules`: the transported bimodule category.

## Main result

* `Published3.Links.TransportComposite.exists_composite`
-/

universe w

open CategoryTheory MonoidalCategory TensorCat Canon Canon.BalancedPair
open Published3.Links.FiniteBimodules
open scoped MonoidalLeftAction MonoidalRightAction

noncomputable section

namespace Published3.Links.TransportComposite

attribute [local instance] BalancedPair.leftAction BalancedPair.rightAction
  MonoidalLeftAction.monoidalOppositeLeftAction

variable {k : Type w} [Field k] {S T U : Canon.FiniteTensorCat.{w, w, w + 1} k}
  {M : Canon.FiniteBimoduleCat.{w, w, w + 1} k S.carrier T.carrier}
  {N : Canon.FiniteBimoduleCat.{w, w, w + 1} k T.carrier U.carrier}
  [∀ m : M.carrier, (MonoidalRightAction.actionLeft T.carrier m).Additive]
  [∀ m : M.carrier, (MonoidalRightAction.actionLeft T.carrier m).PreservesEpimorphisms]
  [∀ c : T.carrier, (MonoidalRightAction.actionRight M.carrier c).Additive]
  [∀ c : T.carrier, (MonoidalRightAction.actionRight M.carrier c).Linear k]
  [∀ c : T.carrier, (MonoidalLeftAction.actionLeft N.carrier c).Additive]
  [∀ c : T.carrier, (MonoidalLeftAction.actionLeft N.carrier c).Linear k]
  {x : BalancedPair k T.carrier M.carrier N.carrier} [Projective x.fst] [Projective x.snd]
  (h : RestrictsUniquely (toModules x)
    (rightExactLinearFunctors k (M := FGModuleCat.{w} (EndAlgebra x))))
  (L : ActionExtension (toModules x)
    (rightExactLinearFunctors k (M := FGModuleCat.{w} (EndAlgebra x))) S.carrier)
  (R : ActionExtension (toModules x)
    (rightExactLinearFunctors k (M := FGModuleCat.{w} (EndAlgebra x))) U.carrierᴹᵒᵖ)

/-- The modules over the endomorphisms of a balanced pair, with the transported outer actions. -/
def modules : Canon.FiniteBimoduleCat.{w, w, w + 1} k S.carrier U.carrier :=
  letI := L.toAction h
  letI := transportRightAction h R
  letI := transportBimodule h L R
  haveI := FiniteAlgebraModules.isFiniteCategory k (EndAlgebra x)
  { carrier := FGModuleCat.{w} (EndAlgebra x) }

/-- **The constructed composite is an official one**: for a pair of projective generators, the
universal balanced functor of the proofs, between bimodule categories with the transported actions,
is the product functor of an official composite of `M` and `N`, with its balancing and
lineators. -/
theorem exists_composite
    (hU : ∀ m : M.carrier, ∃ (n : ℕ) (s : Fin n → (x.fst ⟶ m)), ∀ {Z : M.carrier}
      (f g : m ⟶ Z), (∀ i, s i ≫ f = s i ≫ g) → f = g)
    (hV : ∀ y : N.carrier, ∃ (n : ℕ) (s : Fin n → (x.snd ⟶ y)), ∀ {Z : N.carrier}
      (f g : y ⟶ Z), (∀ i, s i ≫ f = s i ≫ g) → f = g) :
    (bimodule (modules h L R)).toOther.bimodule = transportBimodule h L R ∧
      ∃ c : FinBimodCat.Composite (bimodule M) (bimodule N) (bimodule (modules h L R)),
        c.toOther = transportBalanced h L R :=
  ⟨rfl, FinBimodCat.Composite.ofOther (M := bimodule M) (N := bimodule N)
    (P := bimodule (modules h L R)) (transportBalanced h L R)
    (isRelativeTensor_toModulesBalanced x hU hV), rfl⟩

end Published3.Links.TransportComposite
