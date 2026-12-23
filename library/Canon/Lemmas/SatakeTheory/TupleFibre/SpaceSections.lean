import Canon.Lemmas.LanglandsTheory.Family.NegationHomotopy
import Canon.Lemmas.LanglandsTheory.Family.PositionRegions

/-!
# Sections at a position of a tuple from sections along a space

A map over the base from the points at a position of a tuple to a simplicial set `K` takes
coCartesian sections along `K` to sections at the position.  This is an equivalence exactly when
sections descend along the map.

## Main definitions and results

* `SatakeTheory.positionSections`: the functor to the sections at the position.
* `SatakeTheory.isEquivalence_positionSections`: it is an equivalence when sections descend.
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat InfinityCat.MarkedPair
open LanglandsSpectral (vertexBase)
open LanglandsTheory.Sections (positionPoints positionBase toParts)

noncomputable section

namespace SatakeTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W K : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} (p : E ⟶ B ⊗ NFin.{w}) {σ₀ : ComposableArrows O 0}
  {r : Fin (π.obj (σ₀.obj 0)).card} {a : K ⟶ B} (j : positionPoints ω σ₀ r ⟶ K)
  (hj : j ≫ a = pullback.snd _ _ ≫ β)

include hj in
/-- The points at a position lie over `K` and the pointed set with one point. -/
theorem comp_lift_eq_positionBase :
    j ≫ lift a (SSet.const (NFin.pt 1)) = positionBase ω β σ₀ r := by
  rw [positionBase, LanglandsTheory.vertexBase_eq]
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp only [Category.assoc, lift_fst, hj, Category.comp_id]
    exact (pullback.lift_snd_assoc _ _ _ _).symm
  · simp only [Category.assoc, lift_snd, SSet.comp_const]

/-- **Sections along `K` give sections at the position.** -/
def positionSections :
    (underlying (coCartesianSectionsProj p (a ▷ NFin.{w})) : SSet.{w}) ⟶
      sectionsOver p (positionBase ω β σ₀ r) :=
  (exists_restrict (q := p) (g := a ▷ NFin.{w}) (t := NFin.pt 1)
    (g' := fst _ Δ[0] ≫ positionBase ω β σ₀ r) (t' := stdSimplex.obj₀Equiv.symm 0) j
    (by rw [baseAt_fst, baseAt, lift_whiskerRight, Category.id_comp,
      comp_lift_eq_positionBase j hj])).choose

/-- Their family is the restriction of the family along `K`. -/
theorem positionSections_family :
    positionPoints ω σ₀ r ◁ positionSections p j hj ≫ sectionFamily p _ _ =
      j ▷ _ ≫ sectionFamily p (a ▷ NFin.{w}) (NFin.pt 1) :=
  (exists_restrict (q := p) (g := a ▷ NFin.{w}) (t := NFin.pt 1)
    (g' := fst _ Δ[0] ≫ positionBase ω β σ₀ r) (t' := stdSimplex.obj₀Equiv.symm 0) j
    (by rw [baseAt_fst, baseAt, lift_whiskerRight, Category.id_comp,
      comp_lift_eq_positionBase j hj])).choose_spec

variable {p}

/-- The values of the sections at the position are those along `K`. -/
theorem sectionValue_positionSections
    (N : (underlying (coCartesianSectionsProj p (a ▷ NFin.{w})) : SSet.{w}) _⦋0⦌) :
    LanglandsTheory.sectionValue ((positionSections p j hj).app _ N) =
      j ≫ lift (𝟙 K) (SSet.const N) ≫ sectionFamily p (a ▷ NFin.{w}) (NFin.pt 1) := by
  rw [LanglandsTheory.sectionValue, comp_lift_assoc, Category.comp_id, SSet.comp_const,
    ← SSet.const_comp, ← lift_whiskerLeft_assoc, positionSections_family, lift_whiskerRight_assoc,
    Category.id_comp]

/-- **The sections along `K` are those at the position** when sections descend. -/
theorem isEquivalence_positionSections (hp : InnerFibration p)
    (hd : Descends p (lift a (SSet.const (NFin.pt 1))) j) :
    IsEquivalence (positionSections p j hj) :=
  (Descends.iff_isEquivalence hp (by rw [baseAt, lift_whiskerRight, Category.id_comp])
    (by rw [baseAt_fst, comp_lift_eq_positionBase j hj]) (positionSections_family p j hj)).2 hd

end SatakeTheory

end
