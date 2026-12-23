/-
Existence and uniqueness of the extended Reshetikhin–Turaev theory.
-/
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.OrientedTheory

/-!
# Existence and uniqueness of the extended Reshetikhin–Turaev theory

Over an algebraically closed field a modular category without anomaly has one extended theory on
oriented bordisms up to equivalence, and the category on the circle determines this theory.

## Main results

* `ReshetikhinTuraev.IsExtendedTheory.exists_and_isEquivalentTo`: existence and uniqueness.
* `ReshetikhinTuraev.IsExtendedTheory.of_hasCircleCategory`: the circle determines the theory.
-/

open CategoryTheory Bicategory BordismB

universe v u

namespace ReshetikhinTuraev.IsExtendedTheory

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type u} [Category.{v} A] [Preadditive A]
  [Linear k A] [MonoidalCategory A] [BraidedCategory A] [RightRigidCategory A] {θ : 𝟭 A ≅ 𝟭 A}
  {D : k}

/-- **Existence and uniqueness.**  Every modular category without anomaly over an algebraically
closed field has an extended Reshetikhin–Turaev theory, and any two are equivalent. -/
theorem exists_and_isEquivalentTo (V : FinSemisimpleLinCat.DeligneSymMonBicat.{0, v, u} k)
    (h : HasTrivialAnomaly k θ D) :
    (∃ Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat,
        IsExtendedTheory A θ D Z) ∧
      ∀ Z Z' : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat,
        IsExtendedTheory A θ D Z → IsExtendedTheory A θ D Z' → Z.IsEquivalentTo Z' :=
  ⟨exists_isExtendedTheory V h, fun _ _ => isEquivalentTo⟩

/-- **The circle determines the theory.**  A homomorphism with a modular category without anomaly on
the circle is its extended theory: it has the state spaces on closed surfaces and the surgery values
on closed 3-manifolds. -/
theorem of_hasCircleCategory {V : FinSemisimpleLinCat.DeligneSymMonBicat.{0, v, u} k}
    {Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat}
    (h : HasTrivialAnomaly k θ D) (hZ : HasCircleCategory A θ Z) : IsExtendedTheory A θ D Z :=
  isExtendedTheory_iff_hasCircleCategory.2 ⟨h, hZ⟩

end ReshetikhinTuraev.IsExtendedTheory
