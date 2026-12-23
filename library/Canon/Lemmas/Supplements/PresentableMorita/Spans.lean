import Canon.Lemmas.FurtherTheory.FusionLoops.Pinned.PairArrow
import Canon.Lemmas.HigherCat.DiagramCospan
import Canon.Lemmas.HigherCat.HomotopyPullbackPasting
import Canon.Lemmas.HigherCat.VertexPower
import Canon.Lemmas.Supplements.CobordismAction.ComponentEquivalence
import Canon.Lemmas.FurtherProofs.SimplicialSpaces.FullyFaithful

/-!
# Spans of natural equivalences onto path components

Weakly equivalent diagrams of spaces receive natural weak equivalences from a third one, the
homotopy fibre product over a diagram to which both map.  Hence a zigzag of natural weak
equivalences that ends in a natural equivalence onto path components can be replaced by a span.

## Main results

* `CobordismProgram.AreWeaklyEquivalent.exists_span`: for weakly equivalent diagrams.
* `Supplements.exists_span_isComponentEquivalence`: for equivalences onto path components.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory HigherCat HomotopicalAlgebra
  CobordismSingularities.Pullback FurtherTheory.FusionLoops.HigherCat
open scoped SSet.modelCategoryQuillen

namespace HigherCat

/-- The projections of the homotopy fibre product of two weak equivalences to a Kan complex are
weak equivalences. -/
theorem isWeakEquivalence_hoPullback_fst_and_snd {X Y Z : SSet.{u}} [SSet.KanComplex Z]
    {a : X ⟶ Z} {b : Y ⟶ Z} (ha : IsWeakEquivalence a) (hb : IsWeakEquivalence b) :
    IsWeakEquivalence (hoPullback.fst a b) ∧ IsWeakEquivalence (hoPullback.snd a b) := by
  have := fibration_hoPullback_fst_snd (𝟙 Z) (𝟙 Z)
  have hab : IsWeakEquivalence (a ⊗ₘ b) := by
    rw [MonoidalCategory.tensorHom_def]
    exact (ha.tensor_right _).comp (hb.tensor_left _)
  have h := ((isHomotopyPullback_iff_of_isWeakEquivalence_right _ _ _ hab).1
    (FurtherProofs.FiniteSets.isHomotopyPullback_of_fibration
      (FurtherProofs.FiniteSets.isPullback_hoPullback_map a b (𝟙 Z) (𝟙 Z)))).2
  have h₁ := h.comp (isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence (𝟙 Z)
    (isWeakEquivalence_id Z))
  have h₂ := h.comp (isWeakEquivalence_hoPullback_snd_of_isWeakEquivalence
    (isWeakEquivalence_id Z) (𝟙 Z))
  rw [hoPullback.map_fst] at h₁
  rw [hoPullback.map_snd] at h₂
  have key := And.intro (ha.of_comp_right h₁) (hb.of_comp_right h₂)
  rwa [Category.comp_id, Category.comp_id] at key

end HigherCat

/-- Weakly equivalent diagrams have natural weak equivalences from a third diagram. -/
theorem CobordismProgram.AreWeaklyEquivalent.exists_span {D : Type*} [Category* D]
    {F G : D ⥤ SSet.{u}} (h : AreWeaklyEquivalent F G) :
    ∃ (M : D ⥤ SSet.{u}) (a : M ⟶ F) (b : M ⟶ G),
      (∀ d, IsWeakEquivalence (a.app d)) ∧ ∀ d, IsWeakEquivalence (b.app d) := by
  obtain ⟨P, a, b, ha, hb⟩ := h.exists_cospan
  let η : P ⟶ P ⋙ SSet.toTop ⋙ TopCat.toSSet := Functor.whiskerLeft P sSetTopAdj.unit
  have hη (d : D) : IsWeakEquivalence (η.app d) :=
    Realization.isWeakEquivalence_sSetTopAdj_unit (P.obj d)
  have (d : D) : SSet.KanComplex ((P ⋙ SSet.toTop ⋙ TopCat.toSSet).obj d) :=
    inferInstanceAs (SSet.KanComplex (TopCat.toSSet.obj (SSet.toTop.obj (P.obj d))))
  have key (d : D) := isWeakEquivalence_hoPullback_fst_and_snd (a := (a ≫ η).app d)
    (b := (b ≫ η).app d) ((ha d).comp (hη d)) ((hb d).comp (hη d))
  exact ⟨_, hoPullbackFunctor.fst (a ≫ η) (b ≫ η), hoPullbackFunctor.snd (a ≫ η) (b ≫ η),
    fun d => (key d).1, fun d => (key d).2⟩

namespace Supplements

/-- A weak equivalence followed by an equivalence onto path components is one. -/
theorem IsComponentEquivalence.comp_left {X Y Z : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hg : IsComponentEquivalence g) (hf : IsWeakEquivalence f) :
    IsComponentEquivalence (f ≫ g) := by
  obtain ⟨V, w, j, rfl, hw, hj⟩ := hg
  exact ⟨V, f ≫ w, j, Category.assoc _ _ _, hf.comp hw, hj⟩

/-- A zigzag of natural weak equivalences followed by a natural equivalence onto path components
can be replaced by a span that meets the same path components. -/
theorem exists_span_isComponentEquivalence {D : Type*} [Category* D] {G H K : D ⥤ SSet.{u}}
    (h : CobordismProgram.AreWeaklyEquivalent G H) {β : H ⟶ K}
    (hβ : ∀ d, IsComponentEquivalence (β.app d)) :
    ∃ (M : D ⥤ SSet.{u}) (a : M ⟶ G) (b : M ⟶ K), (∀ d, IsWeakEquivalence (a.app d)) ∧
      (∀ d, IsComponentEquivalence (b.app d)) ∧
        ∀ d, Set.range (SSet.mapπ₀ (b.app d)) = Set.range (SSet.mapπ₀ (β.app d)) := by
  obtain ⟨M, a, b, ha, hb⟩ := h.exists_span
  refine ⟨M, a, b ≫ β, ha, fun d => (hβ d).comp_left (hb d), fun d => ?_⟩
  rw [← (hb d).bijective_mapπ₀.surjective.range_comp (SSet.mapπ₀ (β.app d))]
  exact congrArg Set.range (funext fun x => SSet.mapπ₀_comp_apply (b.app d) (β.app d) x)

end Supplements
