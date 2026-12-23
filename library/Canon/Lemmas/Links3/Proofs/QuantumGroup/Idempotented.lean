import Canon.Bridge.Proofs.QuantumGroup.Idempotented
import Canon.Lemmas.Links3.Proofs.QuantumGroup.RootDatum
import Canon.QuantumGroup.IdempotentedBar
import Canon.QuantumGroup.IdempotentedCategory

/-!
# The idempotented quantum group

For a root datum of `Canon.RootDatum` the weight spaces of the idempotented quantum group, its
integral form, its bar involution and its products of divided powers are the official ones, and
the categories with these spaces as morphisms are isomorphic.

## Main definitions and results

* `homEquiv`, `integralEquiv`: the weight spaces of `U̇` and of `AU̇`.
* `integralEquiv_dividedMonomial`: products of divided powers.
* `mem_integralForm_iff`: the integral form.
* `homEquiv_idempotentedBar`: the bar involution.
* `rationalFunctor`, `integralFunctor`: the isomorphisms of categories.
-/

noncomputable section

namespace Published3.Links.Idempotented

open CategoryTheory QuantumGroup RootDatum

variable {I X : Type*} [AddCommGroup X] {D : Canon.CartanDatum I} (R : Canon.RootDatum D X)

/-! ### Weight spaces and the bar involution -/

/-- The weight spaces `1_μ U̇ 1_λ` are isomorphic over `ℚ(q)`. -/
def homEquiv (lam mu : X) : R.IdempotentedHom lam mu ≃ₗ[RatFunc ℚ]
    Udot.Hom (cartanDatum D) R.root (coroot R) lam mu :=
  Udot.ofOther (cartanDatum D) R.root (coroot R) (coroot_root R) lam mu

/-- The bar involutions of the free algebras on the letters `E_i`, `F_i` agree. -/
theorem symm_barWord (x : Canon.RootDatum.FreeWord I) :
    freeWordEquiv.symm (Canon.RootDatum.barWord x) = LusztigFree.bar (freeWordEquiv.symm x) := by
  induction x using MonoidAlgebra.induction_on with
  | of m =>
    have hm : MonoidAlgebra.of (RatFunc ℚ) _ m = Canon.RootDatum.word (FreeMonoid.toList m) := rfl
    rw [hm, Canon.RootDatum.barWord_word, freeWordEquiv_symm_word, Udot.bar_word]
  | add y z hy hz => rw [map_add, map_add, hy, hz, map_add, map_add]
  | smul c y hy =>
    rw [LinearMap.map_smulₛₗ, map_smul, hy, map_smul, LusztigFree.bar_smul]
    rfl

/-- **The bar involution.**  The isomorphism of weight spaces carries one bar involution to the
other. -/
theorem homEquiv_idempotentedBar {lam mu : X} (x : R.IdempotentedHom lam mu) :
    homEquiv R lam mu (R.idempotentedBar lam mu x) =
      Udot.bar (cartanDatum D) R.root (coroot R) lam mu (homEquiv R lam mu x) := by
  obtain ⟨x, rfl⟩ := R.toHom_surjective _ _ x
  exact Subtype.ext (congrArg (UdotOver.mkFrom _ _ _ _ _ _) (symm_barWord x.1))

/-! ### The integral form -/

/-- **The integral form.**  The isomorphism of weight spaces carries one integral form onto the
other. -/
theorem mem_integralForm_iff {lam mu : X} (x : R.IdempotentedHom lam mu) :
    x ∈ R.integralForm lam mu ↔ homEquiv R lam mu x ∈
      AUdotOver.homSubmodule (cartanDatum D) R.root (coroot R) (RatFunc ℚ) Udot.indeterminate
        lam mu :=
  AUdot.ofOther_mem_iff (cartanDatum D) R.root (coroot R) (coroot_root R) x

/-- **The integral weight spaces.**  An element of the weight space lies in the integral form if and
only if it comes from the integral weight space `1_μ (AU̇) 1_λ`. -/
theorem mem_integralForm_iff_exists {lam mu : X} (x : R.IdempotentedHom lam mu) :
    x ∈ R.integralForm lam mu ↔ ∃ y : AUdot.Hom (cartanDatum D) R.root (coroot R) lam mu,
      (show AUdotOver.homSubmodule (cartanDatum D) R.root (coroot R) (RatFunc ℚ)
        Udot.indeterminate lam mu from y).1 = homEquiv R lam mu x := by
  rw [mem_integralForm_iff]
  exact ⟨fun h => ⟨⟨_, h⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ Subtype.property _⟩

/-- The integral weight spaces `1_μ (AU̇) 1_λ` are isomorphic. -/
def integralEquiv (lam mu : X) :
    R.integralForm lam mu ≃+ AUdot.Hom (cartanDatum D) R.root (coroot R) lam mu :=
  AUdot.ofOther (cartanDatum D) R.root (coroot R) (coroot_root R) lam mu

/-- **Products of divided powers.**  The isomorphism of integral weight spaces carries the product
of divided powers of a signed sequence to the product of divided powers of the same sequence. -/
theorem integralEquiv_dividedMonomial (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + Udot.wtDiv R.root w = mu)
    (hw' : lam + R.seqWeight (Canon.expandDivided (signedPowers w)) = mu) :
    integralEquiv R lam mu ⟨R.dividedMonomial (signedPowers w) hw',
        R.dividedMonomial_mem_integralForm _ _⟩ =
      AUdot.divWord (cartanDatum D) R.root (coroot R) w lam mu hw :=
  AUdot.ofOther_dividedMonomial (cartanDatum D) R.root (coroot R) (coroot_root R) w lam mu hw hw'

/-! ### The categories -/

/-- Lusztig's category over `ℚ(q)`: the functor that keeps the weights and is the isomorphism of
weight spaces on morphisms. -/
def rationalFunctor : @Functor X R.udotCategory
    (LusztigCategory.linear (cartanDatum D) R.root (coroot R) 0) _ :=
  letI := R.udotCategory
  { obj := LusztigCategory.of 0 (cartanDatum D) R.root (coroot R)
    map := fun {lam mu} f => homEquiv R lam mu f
    map_id := fun lam =>
      Udot.ofOther_idempotent (cartanDatum D) R.root (coroot R) (coroot_root R) lam
    map_comp := fun f g =>
      Udot.ofOther_mul (cartanDatum D) R.root (coroot R) (coroot_root R) g f }

/-- Lusztig's category over `ℤ[q, q⁻¹]`: the functor that keeps the weights and is the isomorphism
of integral weight spaces on morphisms. -/
def integralFunctor : @Functor X R.integralUdotCategory
    (LusztigCategory.linear (cartanDatum D) R.root (coroot R) 1) _ :=
  letI := R.integralUdotCategory
  { obj := LusztigCategory.of 1 (cartanDatum D) R.root (coroot R)
    map := fun {lam mu} f => integralEquiv R lam mu f
    map_id := fun lam =>
      AUdot.ofOther_idempotent (cartanDatum D) R.root (coroot R) (coroot_root R) lam
    map_comp := fun f g =>
      AUdot.ofOther_mul (cartanDatum D) R.root (coroot R) (coroot_root R) g f }

/-- **The category `U̇`.**  The functor is an isomorphism of linear categories over `ℚ(q)`: it is
bijective on objects and on morphisms and respects sums and multiples of morphisms. -/
theorem rationalFunctor_isIso :
    letI := R.udotCategory
    letI := R.udotPreadditive
    letI := R.udotLinear
    Function.Bijective (rationalFunctor R).obj ∧ (rationalFunctor R).Full ∧
      (rationalFunctor R).Faithful ∧ (rationalFunctor R).Additive ∧
        Functor.Linear (RatFunc ℚ) (rationalFunctor R) := by
  let := R.udotCategory
  let := R.udotPreadditive
  let := R.udotLinear
  exact ⟨Function.bijective_id, ⟨fun {lam mu} f => (homEquiv R lam mu).surjective f⟩,
    ⟨fun {lam mu} _ _ h => (homEquiv R lam mu).injective h⟩,
    ⟨fun {lam mu f g} => map_add (homEquiv R lam mu) f g⟩,
    ⟨fun {lam mu} f r => map_smul (homEquiv R lam mu) r f⟩⟩

/-- **The category `AU̇`.**  The functor is an isomorphism of preadditive categories: it is
bijective on objects and on morphisms and respects sums of morphisms.  It also respects the
multiples of morphisms by Laurent polynomials in `q`. -/
theorem integralFunctor_isIso :
    letI := R.integralUdotCategory
    letI := R.integralUdotPreadditive
    letI := R.integralUdotLinear
    Function.Bijective (integralFunctor R).obj ∧ (integralFunctor R).Full ∧
      (integralFunctor R).Faithful ∧ (integralFunctor R).Additive ∧
        ∀ (lam mu : X) (p : LaurentPolynomial ℤ) (f : lam ⟶ mu),
          (integralFunctor R).map (AUdot.toIntegralLaurent p • f) =
            p • (integralFunctor R).map f := by
  let := R.integralUdotCategory
  let := R.integralUdotPreadditive
  let := R.integralUdotLinear
  exact ⟨Function.bijective_id, ⟨fun {lam mu} f => (integralEquiv R lam mu).surjective f⟩,
    ⟨fun {lam mu} _ _ h => (integralEquiv R lam mu).injective h⟩,
    ⟨fun {lam mu f g} => map_add (integralEquiv R lam mu) f g⟩, fun lam mu p f =>
    AUdot.ofOther_smul (cartanDatum D) R.root (coroot R) (coroot_root R) p f⟩

end Published3.Links.Idempotented
