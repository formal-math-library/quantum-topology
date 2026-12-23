import Canon.Lemmas.LanglandsTheory.Kashiwara.Proofs.Closed
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.CrystalWindow

/-!
# Points that lift along a morphism of prestacks

A morphism of prestacks in groupoids that is an embedding on reduced points, such as that of the
Grassmannians of an isogeny, is studied through the points over fields that lift along it.

## Main definitions

* `MainEquivalence.pointsOff Φ`: the points that do not lift along `Φ` at any point over a field.
* `MainEquivalence.LiftsGenerically Φ`: points over domains lift generically or not at all.
* `MainEquivalence.IsSeenAtFields P`: crystals that vanish over extensions of all points over fields
  are zero.
-/

universe u

open CategoryTheory Limits DerivedGeometry LanglandsStatement
open LanglandsTheory.Kashiwara (zeroCrystals)
open SatakeTheory (HoCrystals)

namespace MainEquivalence

variable {k : Type u} [Field k] {E P : ClassicalPrestack k}
  (Φ : E.toBasedCategory ⥤ᵇ P.toBasedCategory)

/-- The points that do not lift along `Φ` at any point over a field. -/
def pointsOff : Set P.obj :=
  {a | ∀ b : E.obj, IsField (E.p.obj b) → IsEmpty (a ⟶ Φ.obj b)}

/-- Points over domains of finite type with finite rational fibres do not lift at any field over the
field of fractions, or lift after an extension that is generically finite. -/
def LiftsGenerically : Prop :=
  ∀ a : P.obj, IsDomain (P.p.obj a) → Algebra.FiniteType k (P.p.obj a) →
    HasFiniteRationalFibres P a →
      (∀ (b : P.obj) (φ : a ⟶ b), IsField (P.p.obj b) → Function.Injective (P.p.map φ).hom →
        b ∈ pointsOff Φ) ∨
      ∃ (c : E.obj) (n : a ⟶ Φ.obj c), IsDomain (E.p.obj c) ∧ Algebra.FiniteType k (E.p.obj c) ∧
        HasFiniteRationalFibres E c ∧ ringKrullDim (E.p.obj c) = ringKrullDim (P.p.obj a) ∧
        Function.Injective (P.p.map n).hom

variable (P) in
/-- A crystal is zero if all points over fields have extensions to fields under which it
vanishes. -/
def IsSeenAtFields [CharZero k] : Prop :=
  ∀ C : HoCrystals P, (∀ a : P.obj, IsField (P.p.obj a) → ∃ b : P.obj, IsField (P.p.obj b) ∧
    Nonempty (a ⟶ b) ∧ C.as.as ∈ zeroCrystals P {c | Nonempty (b ⟶ c)}) → IsZero C

end MainEquivalence
