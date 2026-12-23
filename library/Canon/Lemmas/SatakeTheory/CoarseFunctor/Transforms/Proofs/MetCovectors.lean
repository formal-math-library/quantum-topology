import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.Characteristic

/-!
# Characteristic covectors of direct images along a factor of a product

A characteristic covector of the direct image of a crystal `G` from `X × Q` to `X` may come from a
characteristic covector of the product of `G` with a crystal on `Q`.  If it comes from finitely many
points only, and from `G` itself, then it may be a characteristic covector of the direct image.

## Main definitions

* `SatakeTheory.Transforms.IsMet`, `SatakeTheory.Transforms.IsHit`: the two ways to come from `X × Q`.
* `SatakeTheory.Transforms.HasUpperBound`, `SatakeTheory.Transforms.HasLowerBound`: the two statements.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.ClassicalPrestack
  SatakeTheory.CoarseFunctor
open AlgebraicGeometry (Spec Scheme)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k]

/-- The points of the space of a scheme under a point with values in an algebra. -/
def support {Q : Over (Spec (.of k))} (q : (schemePoints Q).obj) : Set Q.left :=
  Set.range q.2.left

/-- The character of an algebra at a point whose image lies over a point with a character. -/
def pointCharacter {E X : ClassicalPrestack k} (s : E.toBasedCategory ⥤ᵇ X.toBasedCategory)
    {A : Type u} [CommRing A] [Algebra k A] {x : X.obj} (χ : A →ₐ[k] X.p.obj x) {e : E.obj}
    (m : x ⟶ s.obj e) : A →ₐ[k] E.p.obj e :=
  (algebraIso s e).toAlgHom.comp ((X.p.map m).hom.comp χ)

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

section Met

variable {E X Y : ClassicalPrestack k} (s : E.toBasedCategory ⥤ᵇ X.toBasedCategory)
  (t : E.toBasedCategory ⥤ᵇ Y.toBasedCategory) {A : Type u} [CommRing A] [Algebra k A]
  {G : Crystals E} (α : A →ₐ[k] End G) {x : X.obj} (χ : A →ₐ[k] X.p.obj x) (ξ : Covector x)
  (e : E.obj)

/-- A crystal on a product has a characteristic covector at a point whose component at the first
factor is a given covector. -/
def IsMet : Prop :=
  ∃ (m : x ⟶ s.obj e) (_ : IsField (E.p.obj e)) (_ : IsDomain (E.p.obj e))
    (ξ' : Covector (s.obj e)) (η : Covector (t.obj e)), ξ.IsExtension m ξ' ∧
      Crystals.IsCharacteristic α (pointCharacter s χ m) (ξ'.pullback s + η.pullback t)

/-- A crystal on a product has the pullback of a given covector of the first factor as a
characteristic covector at a point. -/
def IsHit : Prop :=
  ∃ (m : x ⟶ s.obj e) (_ : IsField (E.p.obj e)) (_ : IsDomain (E.p.obj e))
    (ξ' : Covector (s.obj e)), ξ.IsExtension m ξ' ∧
      Crystals.IsCharacteristic α (pointCharacter s χ m) (ξ'.pullback s)

end Met

variable (k) in
/-- Characteristic covectors of direct images along a factor come from the product. -/
def HasUpperBound (Q : Over (Spec (.of k))) : Prop :=
  ∀ ⦃E X : ClassicalPrestack k⦄ (s : E.toBasedCategory ⥤ᵇ X.toBasedCategory)
    (t : E.toBasedCategory ⥤ᵇ (schemePoints Q).toBasedCategory), IsProduct s t →
    X.HasFibreProducts → ∀ {A : Type u} [CommRing A] [Algebra k A] [IsNoetherianRing A]
      {G : Crystals E} {α : A →ₐ[k] End G} {V : Crystals X} {β : A →ₐ[k] End V}, IsPushed s α β →
    ∀ {x : X.obj} [IsDomain (X.p.obj x)] {χ : A →ₐ[k] X.p.obj x} {ξ : Covector x},
      IsField (X.p.obj x) → Crystals.IsCharacteristic β χ ξ → ∃ (K : Crystals (schemePoints Q))
        (e : E.obj), IsMet s t (tensorAction ((Crystals.pull t).obj K) α) χ ξ e

variable (k) in
/-- A covector of a factor that comes from finitely many points of the product is a characteristic
covector of the direct image. -/
def HasLowerBound (Q : Over (Spec (.of k))) : Prop :=
  ∀ ⦃E X : ClassicalPrestack k⦄ (s : E.toBasedCategory ⥤ᵇ X.toBasedCategory)
    (t : E.toBasedCategory ⥤ᵇ (schemePoints Q).toBasedCategory), IsProduct s t →
    X.HasFibreProducts → ∀ {A : Type u} [CommRing A] [Algebra k A] [IsNoetherianRing A]
      {G : Crystals E} {α : A →ₐ[k] End G} {V : Crystals X} {β : A →ₐ[k] End V}, IsPushed s α β →
    ∀ {x : X.obj} [IsDomain (X.p.obj x)] {χ : A →ₐ[k] X.p.obj x} {ξ : Covector x},
      IsField (X.p.obj x) → Crystals.HasChartAt x → ∀ S : Set Q.left, S.Finite →
        (∀ (K : Crystals (schemePoints Q)) (e : E.obj),
          IsMet s t (tensorAction ((Crystals.pull t).obj K) α) χ ξ e → support (t.obj e) ⊆ S) →
        (∃ e, IsHit s α χ ξ e) → Crystals.IsCharacteristic β χ ξ

end SatakeTheory.Transforms

end
