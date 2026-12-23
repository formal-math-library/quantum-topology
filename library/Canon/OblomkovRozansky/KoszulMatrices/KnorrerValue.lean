import Canon.FurtherTheory.OblomkovRozansky.KnorrerFunctor
import Canon.OblomkovRozansky.KoszulMatrices.Presentation
import Canon.OblomkovRozansky.KoszulMatrices.Twist

/-!
# Values of the Knörrer functor on Koszul matrices

The unit and the crossings of Oblomkov and Rozansky are the values of the Knörrer functor on Koszul
matrices over the reduced space.  The action of the tori on the generators is given separately.

## Main definitions

* `FurtherNotions.KnorrerMatrix.IsShiftedValue`: the value on a Koszul matrix, shifted by a degree.
* `FurtherNotions.KnorrerMatrix.IsKnorrerValue`: the value on a Koszul matrix, up to a character.
* `FurtherNotions.KnorrerMatrix.ExistsBoth`: there is an object with two properties.
-/

noncomputable section

open CategoryTheory MatrixFactorization FurtherTheory OblomkovRozansky

namespace FurtherNotions.KnorrerMatrix

variable {n : ℕ}

/-- The shift by the degree `q^i t^j` of `T_sc`.  Functions `f` of this degree are those with
`f (s z) = λ^i μ^j f z`, so that vectors of this degree are multiplied by `(λ^i μ^j)⁻¹`. -/
abbrev degreeShift {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {ℓ : ℕ}
    {S : BorelSpace G R₀ n ℓ} {F : S.Point → ℂ} (i j : ℤ) :
    MixedFactorization S F ⥤ MixedFactorization S F :=
  characterTwist ((scaleCharacter G n ℓ ^ i * muCharacter G n ℓ ^ j)⁻¹.comp (strongProj G n ℓ))
    (inv_mem (mul_mem (zpow_mem scaleCharacter_mem i) (zpow_mem muCharacter_mem j))).2.1

/-- Up to homotopy `X` is `Φ_n (T K)`, the value of the Knörrer functor on the shift `T K` by the
degree `q^i t^j` of the factorization `K` of the Koszul matrix with the columns `a` and `b` on the
reduced space.  The tori act on the generators of `K` by some weights, and `1` is even and
invariant. -/
def IsShiftedValue (i j : ℤ) (a b : Root n 1 → (reducedSpace n).Point → ℂ)
    (X : MixedFactorization (configurationSpace n 2) (potential n)) : Prop :=
  ∃ (K : MixedFactorization (reducedSpace n) fun z => -reducedPotential n z)
    (w : Root n 1 → StrongGroup Unit n 2 → ℂˣ),
    Nonempty (KoszulPresentation a b (weightAction w) K) ∧
    Nonempty ((knorrerFunctor n).obj ((Quotient.functor _).obj ((degreeShift i j).obj K)) ≅
      (Quotient.functor _).obj X)

/-- Up to homotopy `X` is the value of the Knörrer functor on the Koszul matrix with the columns `a`
and `b` on the reduced space.  The tori act by some weights on the generators, and by some character
on the products of no generators. -/
def IsKnorrerValue (a b : Root n 1 → (reducedSpace n).Point → ℂ)
    (X : MixedFactorization (configurationSpace n 2) (potential n)) : Prop :=
  ∃ (K : MixedFactorization (reducedSpace n) fun z => -reducedPotential n z)
    (w : Root n 1 → StrongGroup Unit n 2 → ℂˣ) (χ : EquivGroup Unit n 2 →* ℂˣ)
    (hχ : (fun h => (χ h : ℂ)) ∈ equivGroupRing unitFunctions n 2),
    Nonempty (KoszulPresentation a b (weightAction w) K) ∧
    Nonempty ((knorrerFunctor n).obj
      ((Quotient.functor _).obj ((characterTwist χ hχ).obj K)) ≅ (Quotient.functor _).obj X)

/-- Some object has both properties. -/
def ExistsBoth {α : Type*} (Q P : α → Prop) : Prop :=
  ∃ X, Q X ∧ P X

/-- Such an object. -/
def ExistsBoth.choose {α : Type*} {Q P : α → Prop} (h : ExistsBoth Q P) : α :=
  Exists.choose h

theorem ExistsBoth.choose_spec {α : Type*} {Q P : α → Prop} (h : ExistsBoth Q P) : P h.choose :=
  (Exists.choose_spec h).2

end FurtherNotions.KnorrerMatrix
