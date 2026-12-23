import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PullbackColours

/-!
# Direct images of sheaves as couniversal arrows

A sheaf on the target of a map of prestacks is the direct image of a sheaf on the source if it has a
couniversal arrow from its pullback.  Such arrows restrict along squares.  Arrows to the pullbacks
of one sheaf are jointly epic if they detect the equality of arrows out of it.

## Main definitions

* `SatakeTheory.MainEquivalence.IsDirectImage`: direct images.
* `SatakeTheory.MainEquivalence.pullImage`, `SatakeTheory.MainEquivalence.restrictImage`: restrictions.
* `CategoryTheory.AreJointlyEpic`: arrows that are epic together.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsSpectral

/-- Arrows to the values of functors at one object are **jointly epic** if they detect the equality
of arrows out of the object. -/
def CategoryTheory.AreJointlyEpic {C I : Type*} [Category* C] {D : I → Type*}
    [∀ i, Category* (D i)] {F : ∀ i, C ⥤ D i} {M : C} {N : ∀ i, D i}
    (w : ∀ i, N i ⟶ (F i).obj M) : Prop :=
  ∀ ⦃M' : C⦄ (φ φ' : M ⟶ M'), (∀ i, w i ≫ (F i).map φ = w i ≫ (F i).map φ') → φ = φ'

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X Y X' Y' : Prestack k} {p : X ⟶ Y} {u : X' ⟶ X}
  {M : sheafColours Y} {R : sheafColours X}

variable (p) in
/-- The arrow `a` presents `M` as the **direct image** of `R` along `p`. -/
def IsDirectImage (a : (colourPullback p).obj M ⟶ R) : Prop :=
  ∀ N, Function.Bijective fun φ : N ⟶ M => (colourPullback p).map φ ≫ a

/-- Pullback along a composite is the composite of the pullbacks, on objects. -/
theorem colourPullback_obj_of_comp {p' : X' ⟶ Y} (w : u ≫ p = p') (M : sheafColours Y) :
    (colourPullback p').obj M = (colourPullback u).obj ((colourPullback p).obj M) := by
  subst w
  exact Subtype.ext (congrArg (fun f : _ ⟶ _ =>
    (SSet.Truncated.mapHomotopyCategory ((SSet.truncation 2).map f)).obj M.1)
      (Prestack.pullback_comp u p))

/-- The restriction of an arrow from a pullback. -/
def restrictImage {p' : X' ⟶ Y} (w : u ≫ p = p') (a : (colourPullback p).obj M ⟶ R) :
    (colourPullback p').obj M ⟶ (colourPullback u).obj R :=
  eqToHom (colourPullback_obj_of_comp w M) ≫ (colourPullback u).map a

/-- The restriction of an arrow from a pullback along a square. -/
def pullImage {p' : X' ⟶ Y'} {v : Y' ⟶ Y} (w : u ≫ p = p' ≫ v)
    (a : (colourPullback p).obj M ⟶ R) :
    (colourPullback p').obj ((colourPullback v).obj M) ⟶ (colourPullback u).obj R :=
  eqToHom (colourPullback_obj_eq w M).symm ≫ (colourPullback u).map a

end SatakeTheory.MainEquivalence

end
