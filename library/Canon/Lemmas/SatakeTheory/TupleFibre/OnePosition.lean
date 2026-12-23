import Canon.Lemmas.LanglandsTheory.LevelFibre.IdentityPoints
import Canon.Lemmas.SatakeTheory.TupleFibre.Positions
import Canon.Lemmas.SatakeTheory.TupleFibre.SpaceSections

/-!
# The fibre over a tuple with one position

Sections along a space with a map from the points over the identity of a tuple with one position
are objects of the fibre over the tuple, with these sections as their value at the position.

## Main results

* `SatakeTheory.comp_valueAt_eq`
* `SatakeTheory.exists_vertexSections_of_one`
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat
open LanglandsTheory.Sections (positionPoints toParts)
open LanglandsSpectral (constantChain vertexSections vertexFamily toFibre)

noncomputable section

namespace SatakeTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W K : SSet.{w}}

/-- **The value at a position** of sections over a tuple that are restricted from a space. -/
theorem comp_valueAt_eq {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
    {σ₀ : ComposableArrows O 0} {a : K ⟶ B} {i : partPoints ω (constantChain σ₀ 0) ⟶ K}
    {R : (underlying (coCartesianSectionsProj p (a ▷ NFin.{w})) : SSet.{w}) ⟶
      vertexSections ω β p σ₀}
    (hR : partPoints ω (constantChain σ₀ 0) ◁ R ≫ vertexFamily ω β p σ₀ =
      i ▷ _ ≫ MarkedPair.sectionFamily p (a ▷ NFin.{w}) (NFin.pt 1))
    {r : Fin (π.obj (σ₀.obj 0)).card} {j : positionPoints ω σ₀ r ⟶ K}
    (hj : j ≫ a = pullback.snd _ _ ≫ β) (h : toParts ω σ₀ r ≫ i = j) :
    R ≫ valueAt ω β p σ₀ r = positionSections p j hj := by
  refine MarkedPair.sectionsAt_hom_ext ?_
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, valueAt_family, whisker_exchange_assoc, hR,
    positionSections_family, ← comp_whiskerRight_assoc, h]

variable {X : O} {r : Fin (π.obj X).card} (hr : ∀ s, s = r) (ω : W ⟶ nerve (Operation π))
  (β : W ⟶ B) (p : E ⟶ B ⊗ NFin.{w}) (a : K ⟶ B)
  (j : pullback (SSet.const (nerveEquiv.symm (Operation.identity X r)) :
    Δ[0] ⟶ nerve (Operation π)) ω ⟶ K)
  (hj : j ≫ a = pullback.snd _ _ ≫ β)

/-- **Sections along a space in the fibre over a tuple with one position** have these sections as
their value at the position. -/
theorem exists_vertexSections_of_one {j' : positionPoints ω (ComposableArrows.mk₀ X) r ⟶ K}
    (hj' : j' ≫ a = pullback.snd _ _ ≫ β)
    (h : toParts ω (ComposableArrows.mk₀ X) r ≫ partPoints.toIdentity hr ω 0 ≫ j = j') :
    ∃ R : (underlying (coCartesianSectionsProj p (a ▷ NFin.{w})) : SSet.{w}) ⟶
        vertexSections ω β p (ComposableArrows.mk₀ X),
      R ≫ toFibre ω β p (ComposableArrows.mk₀ X) =
        correspondenceFamily.sectionsToFibre hr ω β p a j hj ∧
      R ≫ valueAt ω β p (ComposableArrows.mk₀ X) r = positionSections p j' hj' := by
  obtain ⟨R, hR⟩ := LanglandsTheory.LevelFibre.exists_restrictToTuple hr ω β p a j hj
  exact ⟨R, LanglandsTheory.LevelFibre.restrictToTuple_toFibre hr ω β p a j hj hR,
    comp_valueAt_eq hR hj' h⟩

end SatakeTheory

end
