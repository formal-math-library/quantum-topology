import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.KeptValues
import Canon.Lemmas.SatakeTheory.TupleFibre.SpaceSections

/-!
# Values at the kept positions that are sections along a space

## Main results

* `SatakeTheory.comp_valueAt_of_keepSections`
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat InfinityCat.MarkedPair LanglandsTheory
open LanglandsSpectral (vertexSections keepSections)
open LanglandsTheory.Sections (positionPoints)

noncomputable section

namespace SatakeTheory

variable {O O' : Type w} [Category.{0} O] [Category.{0} O'] {π : O ⥤ FinPtd.{w}}
  {π' : O' ⥤ FinPtd.{w}} {Φ : O ⥤ O'} (ι : PositionEmbedding Φ π π') {B E W W' K L : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {ω' : W' ⟶ nerve (Operation π')} {β' : W' ⟶ B}
  {p : E ⟶ B ⊗ NFin.{w}} (α : pullback (nerveMap (KeptOperation.toKept ι)) ω' ⟶ W)
  (hω : α ≫ ω = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι))
  (hβ : α ≫ β = pullback.snd _ _ ≫ β') {σ₀ : ComposableArrows O 0}
  {r : Fin (π'.obj ((σ₀ ⋙ Φ).obj 0)).card} [IsIso (keptPositionPoints ι α hω σ₀ r)]

/-- **The value at a kept position** is given by sections along a space when that of the restriction
to the kept parts is and all points there are kept. -/
theorem comp_valueAt_of_keepSections {a : L ⟶ vertexSections ω β p σ₀} {b : K ⟶ B}
    {N : L ⟶ (underlying (coCartesianSectionsProj p (b ▷ NFin.{w})) : SSet.{w})}
    {j' : positionPoints ω' (σ₀ ⋙ Φ) r ⟶ K} (hj' : j' ≫ b = pullback.snd _ _ ≫ β')
    (h : (a ≫ keepSections ι p α hω hβ σ₀) ≫ valueAt ω' β' p (σ₀ ⋙ Φ) r =
      N ≫ positionSections p j' hj')
    {j : positionPoints ω σ₀ (keptPosition ι σ₀ r) ⟶ K} (hj : j ≫ b = pullback.snd _ _ ≫ β)
    (e : keptPositionPoints ι α hω σ₀ r ≫ j = j') :
    a ≫ valueAt ω β p σ₀ (keptPosition ι σ₀ r) = N ≫ positionSections p j hj := by
  refine sectionsAt_hom_ext ((cancel_epi (keptPositionPoints ι α hω σ₀ r ▷ L)).1 ?_)
  rw [← whiskerLeft_comp_restriction (q := p) _ _ (keptPositionPoints_base ι α hω hβ σ₀ r),
    Category.assoc, ← keepSections_valueAt (hβ := hβ), ← Category.assoc, h,
    MonoidalCategory.whiskerLeft_comp,
    Category.assoc, positionSections_family, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    positionSections_family, whisker_exchange_assoc, whisker_exchange_assoc,
    ← comp_whiskerRight_assoc, e]

end SatakeTheory

end
