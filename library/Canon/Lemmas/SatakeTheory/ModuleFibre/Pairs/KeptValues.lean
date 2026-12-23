import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Forgetting.KeptColourSections
import Canon.Lemmas.SatakeTheory.TupleFibre.Positions

/-!
# Values at the kept positions of a tuple

The restriction of sections over a tuple to the kept parts has at each kept position the restriction
of the value there.

## Main results

* `SatakeTheory.keepSections_valueAt`
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat InfinityCat.MarkedPair LanglandsTheory
open LanglandsSpectral (constantChain vertexBase vertexSections vertexFamily keepSections
  whiskerLeft_keepSections keepPoints keepPoints_base)
open LanglandsTheory.Sections (positionPoints positionBase toParts)

noncomputable section

namespace SatakeTheory

/-- The family of the restrictions of a family of sections. -/
theorem whiskerLeft_comp_restriction {X S K C L : SSet.{w}} {q : X ⟶ S} {u : C ⟶ S} {v : K ⟶ S}
    (F : L ⟶ sectionsOver q v) (r : C ⟶ K) (h : r ≫ v = u) :
    C ◁ (F ≫ restriction q r h) ≫ sectionFamily q _ _ = r ▷ L ≫ K ◁ F ≫ sectionFamily q _ _ := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, restriction_family,
    whisker_exchange_assoc]

variable {O O' : Type w} [Category.{0} O] [Category.{0} O'] {π : O ⥤ FinPtd.{w}}
  {π' : O' ⥤ FinPtd.{w}} {Φ : O ⥤ O'} (ι : PositionEmbedding Φ π π') {B E W W' : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {ω' : W' ⟶ nerve (Operation π')} {β' : W' ⟶ B}
  (p : E ⟶ B ⊗ NFin.{w}) (α : pullback (nerveMap (KeptOperation.toKept ι)) ω' ⟶ W)
  (hω : α ≫ ω = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι))
  (hβ : α ≫ β = pullback.snd _ _ ≫ β') (σ₀ : ComposableArrows O 0)
  (a : Fin (π'.obj ((σ₀ ⋙ Φ).obj 0)).card)

/-- The kept points at a position among all points there. -/
def keptPositionPoints :
    positionPoints ω' (σ₀ ⋙ Φ) a ⟶ positionPoints ω σ₀ (keptPosition ι σ₀ a) :=
  keptPointsAt ι α hω (keptOperationAt ι σ₀ a)

theorem keptPositionPoints_toParts :
    keptPositionPoints ι α hω σ₀ a ≫ toParts ω σ₀ (keptPosition ι σ₀ a) =
      toParts ω' (σ₀ ⋙ Φ) a ≫ keepPoints ι α hω σ₀ 0 :=
  keptPointsAt_toParts ι α hω σ₀ a

include hβ in
/-- The kept points at a position lie over the base. -/
theorem keptPositionPoints_base :
    keptPositionPoints ι α hω σ₀ a ≫ positionBase ω β σ₀ (keptPosition ι σ₀ a) =
      positionBase ω' β' (σ₀ ⋙ Φ) a := by
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [keptPositionPoints_toParts, Category.assoc]
  exact congrArg (toParts ω' (σ₀ ⋙ Φ) a ≫ ·) (keepPoints_base ι α hω hβ σ₀ 0)

/-- **The value at a kept position** of the restriction to the kept parts. -/
theorem keepSections_valueAt :
    keepSections ι p α hω hβ σ₀ ≫ valueAt ω' β' p (σ₀ ⋙ Φ) a =
      valueAt ω β p σ₀ (keptPosition ι σ₀ a) ≫
        restriction p (keptPositionPoints ι α hω σ₀ a)
          (keptPositionPoints_base ι α hω hβ σ₀ a) := by
  refine sectionsAt_hom_ext ?_
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, valueAt_family, whisker_exchange_assoc,
    whiskerLeft_keepSections, ← comp_whiskerRight_assoc]
  rw [whiskerLeft_comp_restriction, valueAt_family, ← comp_whiskerRight_assoc,
    keptPositionPoints_toParts]

end SatakeTheory

end
