import Canon.Lemmas.MainEquivalence.Frame.CharacteristicPrimes
import Canon.Lemmas.MainEquivalence.ProjectiveLine.FreeGenerator

/-!
# Characteristic varieties of maps between objects

Let an algebra of operators act on the right on an object and a second algebra on another one. The
maps between them have a characteristic variety. It depends on the objects up to isomorphism. For a
free generator the maps are the values of a functor.

## Main definitions

* `CategoryTheory.ActionHom.primes`: the characteristic variety.
* `CategoryTheory.translateAction`: the action on the translates of an object.

## Main results

* `CategoryTheory.ActionHom.primes_eq_of_iso`: isomorphic objects.
* `CategoryTheory.IsFreeGenerator.characteristicPrimes_eq`: free generators.
-/

noncomputable section

open scoped TensorProduct

namespace CategoryTheory

variable {k A D C T : Type*} [Field k] [Ring A] [Algebra k A] [Ring D] [Algebra k D] [Category* C]
  [Preadditive C] [Linear k C] [CommRing T] {n : ℕ} (Φ : DifferentialFrame T (A ⊗[k] D) n)

namespace ActionHom

variable {X G G' : C} (ρ : D →ₐ[k] (End X)ᵐᵒᵖ) {α : A →ₐ[k] End G} {α' : A →ₐ[k] End G'}

/-- **The characteristic variety of the maps** between objects on which algebras act. -/
abbrev primes (α : A →ₐ[k] End G) : Set (PrimeSpectrum (MvPolynomial (Fin n) T)) :=
  Φ.characteristicPrimes (ActionHom ρ α)

/-- Maps to isomorphic objects. -/
def isoEquiv (e : G ≅ G') (he : ∀ a, α a ≫ e.hom = e.hom ≫ α' a) :
    ActionHom ρ α ≃ₗ[A ⊗[k] D] ActionHom ρ α' where
  __ := linearMap (Preadditive.rightComp X e.hom) (fun a (x : X ⟶ G) => (Category.assoc _ _ _).trans
    ((congrArg (x ≫ ·) (he a)).trans (Category.assoc _ _ _).symm)) fun _ _ => Category.assoc _ _ _
  invFun (x : X ⟶ G') := x ≫ e.inv
  left_inv (x : X ⟶ G) := (Category.assoc _ _ _).trans
    ((congrArg (x ≫ ·) e.hom_inv_id).trans (Category.comp_id x))
  right_inv (x : X ⟶ G') := (Category.assoc _ _ _).trans
    ((congrArg (x ≫ ·) e.inv_hom_id).trans (Category.comp_id x))

/-- **Isomorphic objects** have maps with the same characteristic variety. -/
theorem primes_eq_of_iso [IsNoetherianRing T] (e : G ≅ G')
    (he : ∀ a, α a ≫ e.hom = e.hom ≫ α' a) : primes Φ ρ α = primes Φ ρ α' :=
  (isoEquiv ρ e he).characteristicPrimes_eq

end ActionHom

variable [HasShift C ℤ]

/-- **A free generator**: the characteristic variety of the maps from it is that of the value of the
functor. -/
theorem IsFreeGenerator.characteristicPrimes_eq [IsNoetherianRing T] {H : C ⥤ ModuleCat D}
    [H.Additive] [H.Linear k] {V : C} {e : H.obj V} (h : IsFreeGenerator H e) {Y : C}
    {β : A →ₐ[k] End Y} [Module (A ⊗[k] D) (H.obj Y)]
    (hβ : ∀ a P (y : H.obj Y), (a ⊗ₜ[k] P : A ⊗[k] D) • y = P • (H.map (β a)).hom y) :
    Φ.characteristicPrimes (H.obj Y) = ActionHom.primes Φ (h.action (k := k)) β :=
  (h.actionHomEquiv hβ).symm.characteristicPrimes_eq

variable [∀ d : ℤ, (shiftFunctor C d).Additive] [∀ d : ℤ, (shiftFunctor C d).Linear k] {F : C}

/-- The action of an algebra on the translates of an object. -/
abbrev translateAction (α : A →ₐ[k] End F) (d : ℤ) : A →ₐ[k] End (F⟦d⟧) :=
  ((shiftFunctor C d).mapEndAlgHom F).comp α

end CategoryTheory

end
