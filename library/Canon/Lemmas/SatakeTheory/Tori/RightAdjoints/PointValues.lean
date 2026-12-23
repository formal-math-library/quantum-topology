import Canon.Lemmas.SatakeTheory.GivenTransport.SpaceTransformation

/-!
# Sections at a position as sections along the points there

## Main definitions

* `SatakeTheory.PositionValue.ofPoints`: the value of a family at a position, as sections along the
  points at the position.
-/

universe v w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat LanglandsSpectral
open LanglandsTheory.Sections (positionPoints)

noncomputable section

namespace SatakeTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W L : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}} {σ₀ : ComposableArrows O 0}

/-- Sections along the points at a position are the sections at the position. -/
instance isIso_positionSections_id (r : Fin (π.obj (σ₀.obj 0)).card) :
    IsIso (positionSections (ω := ω) (β := β) (σ₀ := σ₀) (r := r) p (𝟙 _) (Category.id_comp _)) :=
  MarkedPair.isIso_of_restrict_id (by
    rw [MarkedPair.baseAt_fst, MarkedPair.baseAt, lift_whiskerRight, Category.id_comp]
    exact (Category.id_comp _).symm.trans (comp_lift_eq_positionBase _ (Category.id_comp _)))
    (positionSections_family p (𝟙 _) (Category.id_comp _))

/-- The value of a family at a position, as sections along the points there. -/
def PositionValue.ofPoints (a : L ⟶ (vertexSections ω β p σ₀ : SSet.{w}))
    (r : Fin (π.obj (σ₀.obj 0)).card) : PositionValue a r where
  space := positionPoints ω σ₀ r
  base := pullback.snd _ _ ≫ β
  map := 𝟙 _
  map_base := Category.id_comp _
  sections := (a ≫ valueAt ω β p σ₀ r) ≫ inv (positionSections p (𝟙 _) (Category.id_comp _))
  valueAt_eq := by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

variable {a : L ⟶ (vertexSections ω β p σ₀ : SSet.{w})} {r : Fin (π.obj (σ₀.obj 0)).card}

/-- It preserves small colimits if the value does. -/
theorem PositionValue.preservesSmallColimits_ofPoints [Quasicategory (B ⊗ NFin.{w})]
    (hp : InnerFibration p) (h : SSet.PreservesSmallColimits.{v} (a ≫ valueAt ω β p σ₀ r)) :
    SSet.PreservesSmallColimits.{v} (PositionValue.ofPoints a r).sections :=
  have := MarkedPair.quasicategory_sectionsOver hp (LanglandsTheory.Sections.positionBase ω β σ₀ r)
  have : Quasicategory (underlying (coCartesianSectionsProj p
      (((pullback.snd _ _ : positionPoints ω σ₀ r ⟶ W) ≫ β) ▷ NFin.{w})) : SSet.{w}) :=
    MarkedPair.quasicategory_sectionsAt hp
  PresentableObj.preservesSmallColimits_comp h
    (isEquivalence_of_isIso (inv (positionSections p (𝟙 _) (Category.id_comp _)))
      ).preservesSmallColimits

/-- It is constant up to equivalence if the value is. -/
theorem PositionValue.exists_const_ofPoints
    (h : ∃ y, AreNaturallyEquivalent (a ≫ valueAt ω β p σ₀ r) (SSet.const y)) :
    ∃ y, AreNaturallyEquivalent (PositionValue.ofPoints a r).sections (SSet.const y) := by
  obtain ⟨y, hy⟩ := h
  exact ⟨_, Eq.mp (congrArg (AreNaturallyEquivalent _) (const_comp _ _)) (hy.comp_right
    (inv (positionSections p (𝟙 (positionPoints ω σ₀ r)) (Category.id_comp _))))⟩

end SatakeTheory

end
