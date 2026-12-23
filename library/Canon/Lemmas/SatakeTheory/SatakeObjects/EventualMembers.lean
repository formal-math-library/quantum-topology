import Canon.Lemmas.CategoryTheory.StableSystem.Limits
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts

/-!
# Properties of the members of stable systems

A property of objects at each level gives the property of stable systems that it holds for the
members from some level on. When it is closed under isomorphisms and biproducts at each level, the
latter is closed under finite products.

## Main definitions and results

* `SatakeTheory.holdsEventually`, with `SatakeTheory.isClosedUnderFiniteProducts_holdsEventually`.
-/

universe w v u

open CategoryTheory Limits StableSystem StableSystemCat
open scoped ZeroObject

namespace SatakeTheory

variable (R : Type w) [CommRing R] {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
  [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)] (F : ∀ n, C n ⥤ C (n + 1))
  [∀ n, (F n).Additive] [∀ n, (F n).Linear R] (Q : ∀ n, ObjectProperty (C n))

/-- The members have a given property from some level on. -/
def holdsEventually : ObjectProperty (StableSystemCat R F) :=
  fun A => ∃ m, ∀ n, m ≤ n → Q n (StableSystem.obj A n)

variable [∀ n, (Q n).IsClosedUnderIsomorphisms]

instance isClosedUnderIsomorphisms_holdsEventually :
    (holdsEventually R F Q).IsClosedUnderIsomorphisms where
  of_iso {A B} e := fun ⟨m, h⟩ => by
    obtain ⟨m', h'⟩ := exists_iso_of_iso e
    exact ⟨max m m', fun n hn => (Q n).prop_of_iso (h' n ((le_max_right _ _).trans hn)).some
      (h n ((le_max_left _ _).trans hn))⟩

variable [∀ n, HasZeroObject (C n)] [∀ n, HasBinaryBiproducts (C n)]

/-- **Closure under finite products**, from closure under biproducts at each level. -/
theorem isClosedUnderFiniteProducts_holdsEventually (h0 : ∀ n, Q n 0)
    (h : ∀ n (A B : C n), Q n A → Q n B → Q n (A ⊞ B)) :
    (holdsEventually R F Q).IsClosedUnderFiniteProducts := by
  have := hasFiniteBiproducts (R := R) (F := F)
  have : (holdsEventually R F Q).ContainsZero :=
    ⟨⟨_, isZero_zeroSystem (R := R) (F := F), 0, fun n _ => h0 n⟩⟩
  have : (holdsEventually R F Q).IsClosedUnderBinaryProducts := ⟨by
    rintro X ⟨p⟩
    obtain ⟨a, ha⟩ := p.prop_diag_obj ⟨.left⟩
    obtain ⟨b, hb⟩ := p.prop_diag_obj ⟨.right⟩
    let A := p.diag.obj ⟨.left⟩
    let B := p.diag.obj ⟨.right⟩
    have e : X ≅ (biprodBicone (R := R) A B).pt := IsLimit.conePointsIsoOfNatIso p.isLimit
      (isBilimitBiprodBicone (R := R) A B).isLimit (diagramIsoPair p.diag)
    refine (holdsEventually R F Q).prop_of_iso e.symm ⟨max a b, fun n hn => ?_⟩
    exact h n _ _ (ha n ((le_max_left _ _).trans hn)) (hb n ((le_max_right _ _).trans hn))⟩
  exact ObjectProperty.IsClosedUnderFiniteProducts.mk'

end SatakeTheory
