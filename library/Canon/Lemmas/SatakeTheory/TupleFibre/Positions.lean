import Canon.Lemmas.InfinityCat.EquivalenceFactors
import Canon.Lemmas.LanglandsTheory.Family.PositionRegions
import Canon.Lemmas.LanglandsTheory.LevelFibre.Equivalence

/-!
# The fibre over a tuple as the product of sections at its positions

CoCartesian sections on the points over a tuple are families of coCartesian sections on the points
at each of its positions.  So functors into categories equivalent to the latter, one for each
position, give a functor into the fibre over the tuple of a family on correspondences, with these
values, and this is an equivalence from the product of the categories.

See more: Lurie, *Higher algebra*, 2.1.1.

## Main definitions and results

* `SatakeTheory.valueAt`: the value at a position.
* `SatakeTheory.exists_hom_vertexSections`, `SatakeTheory.vertexSections_hom_ext`: sections over a
  tuple are families of sections at its positions.
* `SatakeTheory.isEquivalence_of_valueAt`: the fibre over the tuple.
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat InfinityCat.MarkedPair
open LanglandsSpectral (constantChain vertexBase vertexSections vertexFamily tupleFibre toFibre)
open LanglandsTheory.Sections (positionPoints positionBase toParts toParts_bijective)

noncomputable section

namespace SatakeTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W L : SSet.{w}}
  (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B) (p : E ⟶ B ⊗ NFin.{w}) (σ₀ : ComposableArrows O 0)

/-- The value of a section over a tuple at a position. -/
def valueAt (r : Fin (π.obj (σ₀.obj 0)).card) :
    vertexSections ω β p σ₀ ⟶ sectionsOver p (positionBase ω β σ₀ r) :=
  restriction p (toParts ω σ₀ r) rfl

variable {ω β p σ₀}

/-- The family of the value at a position is the restriction of the family. -/
theorem valueAt_family (r : Fin (π.obj (σ₀.obj 0)).card) :
    positionPoints ω σ₀ r ◁ valueAt ω β p σ₀ r ≫ sectionFamily p _ _ =
      toParts ω σ₀ r ▷ _ ≫ vertexFamily ω β p σ₀ :=
  restriction_family (q := p) (toParts ω σ₀ r) rfl

/-- Sections over a tuple are determined by their values at its positions. -/
theorem vertexSections_hom_ext {F G : L ⟶ vertexSections ω β p σ₀}
    (h : ∀ r, F ≫ valueAt ω β p σ₀ r = G ≫ valueAt ω β p σ₀ r) : F = G := by
  refine sectionsAt_hom_ext (whiskerRight_comp_jointly_injective
    (fun r : ULift.{w} (Fin (π.obj (σ₀.obj 0)).card) => toParts ω σ₀ r.down)
    (toParts_bijective ω σ₀) fun r => ?_)
  have key : ∀ F : L ⟶ vertexSections ω β p σ₀, toParts ω σ₀ r.down ▷ L ≫
      partPoints ω (constantChain σ₀ 0) ◁ F ≫ vertexFamily ω β p σ₀ =
        positionPoints ω σ₀ r.down ◁ (F ≫ valueAt ω β p σ₀ r.down) ≫ sectionFamily p _ _ :=
    fun F => by
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, valueAt_family,
        ← whisker_exchange_assoc]
  rw [key F, key G, h r.down]

/-- **Sections at the positions of a tuple are the values of a section over it.** -/
theorem exists_hom_vertexSections
    (F : ∀ r : Fin (π.obj (σ₀.obj 0)).card, L ⟶ sectionsOver p (positionBase ω β σ₀ r)) :
    ∃ G : L ⟶ vertexSections ω β p σ₀, ∀ r, G ≫ valueAt ω β p σ₀ r = F r := by
  have hs := fun r => whiskerLeft_sectionFamily_spec (F r)
  obtain ⟨H, hH⟩ := exists_whiskerRight_comp_eq
    (fun r : ULift.{w} (Fin (π.obj (σ₀.obj 0)).card) => toParts ω σ₀ r.down)
    (toParts_bijective ω σ₀) (L := L) fun r => positionPoints ω σ₀ r.down ◁ F r.down ≫
      sectionFamily p _ _
  have hHp : H ≫ p = fst _ _ ≫ vertexBase ω β σ₀ :=
    whiskerRight_comp_jointly_injective
      (fun r : ULift.{w} (Fin (π.obj (σ₀.obj 0)).card) => toParts ω σ₀ r.down)
      (toParts_bijective ω σ₀) fun r => by
        rw [← Category.assoc, hH, (hs r.down).1, baseAt_fst, whiskerRight_fst_assoc]
  obtain ⟨G, hG⟩ := exists_hom_sectionsAt (q := p)
    (g := fst (partPoints ω (constantChain σ₀ 0)) Δ[0] ≫ vertexBase ω β σ₀)
    (t := stdSimplex.obj₀Equiv.symm 0) H (by rw [hHp, baseAt_fst]) fun e y => by
      obtain ⟨⟨r, e⟩, rfl⟩ := (toParts_bijective ω σ₀ _).2 e
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app (hH r) (op ⦋1⦌))
        ((e, L.σ 0 y) : (positionPoints ω σ₀ r.down ⊗ L).obj _)
      exact (congrArg (IsCoCartesianEdge p) h).mpr ((hs r.down).2 e y)
  refine ⟨G, fun r => sectionsAt_hom_ext ?_⟩
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, valueAt_family, whisker_exchange_assoc,
    hG]
  exact hH ⟨r⟩

variable (ω β p σ₀)

/-- **The sections over a tuple are the product of the sections at its positions.** -/
theorem isIso_lift_valueAt : IsIso (Pi.lift (valueAt ω β p σ₀)) := by
  obtain ⟨G, hG⟩ := exists_hom_vertexSections (ω := ω) (β := β) (p := p) (σ₀ := σ₀)
    (Pi.π fun r => (sectionsOver p (positionBase ω β σ₀ r) : SSet.{w}))
  refine ⟨G, vertexSections_hom_ext fun r => ?_, Pi.hom_ext _ _ fun r => ?_⟩
  · rw [Category.assoc, hG, Pi.lift_π, Category.id_comp]
  · rw [Category.assoc, Pi.lift_π, hG, Category.id_comp]

variable {ω β p σ₀}

/-- **A functor to the sections over a tuple is an equivalence** when its source is the product of
infinity-categories equivalent to the sections at the positions and these equivalences are its
values. -/
theorem isEquivalence_of_valueAt (hp : InnerFibration p) {P : SSet.{w}}
    {S : Fin (π.obj (σ₀.obj 0)).card → SSet.{w}} {pr : ∀ r, P ⟶ S r}
    (hpr : IsEquivalence (Pi.lift pr)) {ρ : ∀ r, S r ⟶ sectionsOver p (positionBase ω β σ₀ r)}
    (hρ : ∀ r, IsEquivalence (ρ r)) {G : P ⟶ vertexSections ω β p σ₀}
    (hG : ∀ r, G ≫ valueAt ω β p σ₀ r = pr r ≫ ρ r) : IsEquivalence G := by
  have := isIso_lift_valueAt ω β p σ₀
  have := quasicategory_sectionsOver hp (vertexBase ω β σ₀)
  have := fun r => quasicategory_sectionsOver hp (positionBase ω β σ₀ r)
  exact isEquivalence_of_factors hpr (isEquivalence_of_isIso _) (Equiv.refl _) ρ hρ fun r => by
    rw [hG r]
    exact areNaturallyEquivalent_refl _

end SatakeTheory

end
