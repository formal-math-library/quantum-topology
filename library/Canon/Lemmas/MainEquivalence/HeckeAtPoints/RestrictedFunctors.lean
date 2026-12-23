import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.Whiskering

/-!
# Restriction of functors to a point

Let `D₁` be the sheaves on the product of a space with a curve and `D₀` those on the space.
Exterior products with the skyscraper sheaf at a point of the curve embed `D₀` in `D₁`, and the
tensor product with this sheaf only depends on the restriction to the point.  So a functor that is
compatible with operations along the curve is compatible with their restrictions to the point.

## Main results

* `CategoryTheory.Functor.nonempty_iso_of_skyscraper`
-/

namespace CategoryTheory.Functor

variable {D₀ D₁ Q₀ Q₁ : Type*} [Category* D₀] [Category* D₁] [Category* Q₀] [Category* Q₁]

/-- **Operations along a curve and at a point.**  Here `p` and `p'` are inverse images, `r` and `r'`
restrictions to the point, `t` and `t'` tensor products with the skyscraper sheaf. -/
theorem nonempty_iso_of_skyscraper {e : Q₀ ⥤ D₀} {e₁ : Q₁ ⥤ D₁} {p : D₀ ⥤ D₁} {r : D₁ ⥤ D₀}
    {t : D₁ ⥤ D₁} (hp : (p ⋙ t).FullyFaithful) (hr : r ⋙ p ⋙ t ≅ t) {p' : Q₀ ⥤ Q₁}
    {r' : Q₁ ⥤ Q₀} {t' : Q₁ ⥤ Q₁} (hr' : r' ⋙ p' ⋙ t' ≅ t') {a : D₀ ⥤ D₁} {v : Q₁ ⥤ Q₁}
    {v₀ : Q₀ ⥤ Q₀} (hv : (p' ⋙ v) ⋙ r' ≅ v₀) (h : p' ⋙ t' ⋙ e₁ ≅ e ⋙ p ⋙ t)
    (h' : (p' ⋙ v) ⋙ t' ⋙ e₁ ≅ e ⋙ a ⋙ t) : Nonempty (e ⋙ a ⋙ r ≅ v₀ ⋙ e) :=
  ⟨(hp.whiskeringRight _).preimageIso <|
    isoWhiskerLeft (e ⋙ a) hr ≪≫ h'.symm ≪≫
      isoWhiskerLeft (p' ⋙ v) (isoWhiskerRight hr'.symm e₁) ≪≫
        isoWhiskerRight hv (p' ⋙ t' ⋙ e₁) ≪≫ isoWhiskerLeft v₀ h⟩

end CategoryTheory.Functor
