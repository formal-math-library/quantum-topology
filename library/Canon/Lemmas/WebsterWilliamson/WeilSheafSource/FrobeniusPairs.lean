import Canon.Lemmas.WebsterWilliamson.Variety.EtaleSite
import Canon.Lemmas.WebsterWilliamson.WeilSheafSource.FrobeniusOver
import Mathlib.CategoryTheory.Endofunctor.Algebra

/-!
# `ℓ`-adic sheaves with their Frobenius maps

Let `X₀` be a scheme over a finite field with `q` elements, and let `X` be its base change to an
algebraic closure. The Frobenius morphism `Fr : X ⟶ X` raises the coordinates to the power `q`. An
`ℓ`-adic sheaf on `X₀` gives an `ℓ`-adic sheaf `M` on `X` with an isomorphism `F* : Fr^* M ≅ M`
(Beilinson, Bernstein and Deligne, *Faisceaux pervers*, 5.1.1). The pairs `(M, F*)` form a category,
as in 5.1.2 there.

## Main definitions

* `WebsterWilliamson.geometricFrobenius p X F`: the Frobenius morphism of the base change.
* `WebsterWilliamson.ellAdicSheaf ℓ R X`: the constructible `ℓ`-adic sheaves of `R`-modules on `X`.
* `WebsterWilliamson.FrobeniusPair ℓ R p X F`: the pairs `(M, F*)`.
-/

open CategoryTheory Limits Opposite AlgebraicGeometry

noncomputable section

namespace WebsterWilliamson

open SmallSite

section

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Fintype k] [CharP k p]
  (X : Over (Spec (.of k))) (F : Type) [Field F] [Algebra k F]

/-- The Frobenius morphism of the base change of `X` to the extension field `F`: it raises the
coordinates of `X` to the power `q`, the number of elements of `k`, and it is linear over `F`. -/
def geometricFrobenius : baseChange X F ⟶ baseChange X F :=
  pullback.map _ _ _ _ (Scheme.frobeniusOver p X.hom) (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans (frobeniusOver_comp_self p X.hom).symm) (by simp)

end

variable (ℓ : ℕ) (R : Type) [CommRing R]

/-- The constructible `ℓ`-adic sheaves of `R`-modules on a scheme: the projective systems of
constructible sheaves on its étale site, where the `m`-th sheaf is the quotient of the next one by
`ℓ ^ m`. -/
def ellAdicSheaf (X : Scheme.{0}) : ObjectProperty (ℕᵒᵖ ⥤ EtaleDuality.EtaleSheaf R X) := fun M ↦
  IsAdic ℓ M ∧ ∀ m, constructibleEtaleSheaf R X (M.obj m)

/-- The inverse image of projective systems of sheaves on the étale site. -/
abbrev systemPull {X Y : Scheme.{0}} (f : Y ⟶ X) :
    (ℕᵒᵖ ⥤ EtaleDuality.EtaleSheaf R X) ⥤ ℕᵒᵖ ⥤ EtaleDuality.EtaleSheaf R Y :=
  (Functor.whiskeringRight ℕᵒᵖ _ _).obj (EtaleDuality.EtaleSheaf.pull R f)

/-- The pairs `(M, F*)` of a constructible `ℓ`-adic sheaf `M` on the base change of a scheme `X` over
a finite field to an extension field `F`, and an isomorphism `F* : Fr^* M ≅ M`, where `Fr` is the
Frobenius morphism. A morphism of pairs is a morphism of sheaves that commutes with `F*`. -/
abbrev FrobeniusPair (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Fintype k] [CharP k p]
    (X : Over (Spec (.of k))) (F : Type) [Field F] [Algebra k F] : Type _ :=
  ObjectProperty.FullSubcategory fun V : Endofunctor.Algebra
    (systemPull R (geometricFrobenius p X F)) ↦ IsIso V.str ∧ ellAdicSheaf ℓ R _ V.a

end WebsterWilliamson
