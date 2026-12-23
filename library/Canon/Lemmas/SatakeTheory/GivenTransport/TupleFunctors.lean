import Canon.Lemmas.SatakeTheory.GivenTransport.TupleObjects
import Canon.Lemmas.SatakeTheory.PowerFamily.FunctorFamilies

/-!
# Functors to the sections over a tuple

A functor from `L` to the coCartesian sections over a tuple is an object over the tuple of the
family of functors from `L`.

## Main results

* `SatakeTheory.exists_tupleObject`, `SatakeTheory.diagram_tupleObject`
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat LanglandsSpectral LanglandsTheory
open LanglandsTheory.Sections (positionPart positionPoints toParts toParts_bijective)

noncomputable section

namespace SatakeTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W L : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}} {σ₀ : ComposableArrows O 0}
  [Quasicategory (B ⊗ NFin.{w})] (hp : IsCoCartesianFibration p)

/-- **Functors from `L` to the sections over a tuple** are objects over it. -/
theorem exists_tupleObject (a : L ⟶ (vertexSections ω β p σ₀ : SSet.{w})) :
    ∃ v : (vertexSections ω β (powerProj p L) σ₀) _⦋0⦌,
      lift (𝟙 L) (SSet.const v) ≫ evalSectionsAt L _ hp _ = a := by
  obtain ⟨h, hh⟩ := exists_evalSectionsAt_eq hp (fst L Δ[0] ≫ a)
  refine ⟨SSet.yonedaEquiv h, ?_⟩
  rw [← Equiv.symm_apply_apply SSet.yonedaEquiv h, whiskerLeft_yonedaEquiv_symm_comp] at hh
  simpa using lift (𝟙 L) (SSet.stdSimplex.isTerminalObj₀.from L) ≫= hh

/-- The family of the functor at a position. -/
theorem diagram_tupleObject (v : (vertexSections ω β (powerProj p L) σ₀) _⦋0⦌)
    (r : Fin (π.obj (σ₀.obj 0)).card) :
    toParts ω σ₀ r ▷ L ≫
        _ ◁ (lift (𝟙 L) (SSet.const v) ≫ evalSectionsAt L _ hp _) ≫ vertexFamily ω β p σ₀ =
      lift (snd _ L) (fst _ L) ≫
        relativeDiagrams.diagram (toParts ω σ₀ r ≫ vertexValues v) := by
  have h := whiskerLeft_evalSectionsAt_family (L := L) hp
    (𝟙 (vertexSections ω β (powerProj p L) σ₀ : SSet.{w}))
  rw [MonoidalCategory.whiskerLeft_id, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    Category.id_comp] at h
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  refine (congrArg (toParts ω σ₀ r ▷ L ≫ _ ◁ lift (𝟙 L) (SSet.const v) ≫ ·) h).trans ?_
  rw [← Category.assoc (toParts ω σ₀ r), relativeDiagrams.diagram_natural]
  rfl

/-- An object of sections at a position with the functor of an object over the tuple has the family
of the latter at the position. -/
theorem familyAt_eq_vertexValues (v : (vertexSections ω β (powerProj p L) σ₀) _⦋0⦌)
    (r : Fin (π.obj (σ₀.obj 0)).card)
    {y : (sectionsOn (powerProj p L) (partSpace.base ω β (tuplePart r))) _⦋0⦌}
    (hy₁ : pointedSetAt _ _ y = positionsVertex (tuplePart r))
    (hy : partSpace ω (tuplePart r) ◁ functorAt hp y ≫ familiesMap p _ = toParts ω σ₀ r ▷ L ≫
      _ ◁ (lift (𝟙 L) (SSet.const v) ≫ evalSectionsAt L _ hp _) ≫ vertexFamily ω β p σ₀) :
    familyAt y = toParts ω σ₀ r ≫ vertexValues v := by
  obtain ⟨s₀, hs₀, -, hs₀r⟩ := exists_toFamily_app_eq v
  refine familyAt_eq_of_functorAt hp ?_ (hy.trans (diagram_tupleObject hp v r))
  refine (congrArg (· ≫ powerProj p L) (hs₀r r).symm).trans ((Category.assoc _ _ _).trans ?_)
  rw [hs₀.1, hy₁]
  exact toPoints_base _

end SatakeTheory

end
