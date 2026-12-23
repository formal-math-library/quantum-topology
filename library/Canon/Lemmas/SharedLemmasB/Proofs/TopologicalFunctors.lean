import Canon.AlgebraicTopology.SimplicialCategory.DwyerKan
import Canon.CategoryTheory.Enriched.Singular
import Canon.Lemmas.Checks.Proofs.HigherCat.TopologicalHomotopyCategories

/-!
# Dwyer–Kan equivalences of simplicial categories and of Segal spaces

The library calls a simplicial functor a Dwyer–Kan equivalence,
`CategoryTheory.EnrichedFunctor.IsDwyerKanEquivalence`, and also a map of simplicial spaces,
`HigherCat.IsDwyerKanEquivalence`.  A topological category is an example of both: it has a
simplicial category of singular simplices of arrows, and a nerve, which is a Segal space.  For
continuous functors of topological categories the two notions agree.

## Main result

* `SharedLemmasB.TopologicalFunctors.isDwyerKanEquivalence_iff`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat NUpleSimplicialSpace
open Checks.TopologicalCategories SimplicialCategory

namespace SharedLemmasB.TopologicalFunctors

attribute [local instance] arrowSpace

/-- A topological category as a category enriched in topological spaces. -/
noncomputable abbrev enrichment (C : Type u) [SmallCategory C] [TopologicalCategory C] :
    EnrichedCategory TopCat.{u} C where
  Hom x y := TopCat.of (x ⟶ y)
  id x := TopCat.ofHom ⟨fun _ => 𝟙 x, continuous_const⟩
  comp x y z := TopCat.ofHom ⟨fun p => p.1 ≫ p.2, TopologicalCategory.continuous_comp x y z⟩
  id_comp _ _ := by ext; exact Category.id_comp _
  comp_id _ _ := by ext; exact Category.comp_id _
  assoc _ _ _ _ := by ext p; exact Category.assoc p.1 p.2.1 p.2.2

attribute [local instance] enrichment

variable {C D : Type u} [SmallCategory C] [TopologicalCategory C] [SmallCategory D]
  [TopologicalCategory D]

/-- A continuous functor as an enriched functor. -/
noncomputable def enriched (F : C ⥤ D) (hF : ∀ x y : C, Continuous (F.map : (x ⟶ y) → _)) :
    EnrichedFunctor TopCat.{u} C D where
  obj := F.obj
  map x y := TopCat.ofHom ⟨F.map, hF x y⟩
  map_id x := by ext; exact F.map_id x
  map_comp x y z := by ext p; exact F.map_comp p.1 p.2

/-- The functor of singular simplicial categories that a continuous functor induces. -/
noncomputable def singFunctor (F : C ⥤ D) (hF : ∀ x y : C, Continuous (F.map : (x ⟶ y) → _)) :
    EnrichedFunctor SSet.{u} (SingularSimplicialCategory C) (SingularSimplicialCategory D) :=
  (enriched F hF).transportEnrichment TopCat.toSSet

/-- The objects of the homotopy category of the singular simplicial category. -/
def object (x : C) : HomotopyCategory (SingularSimplicialCategory C) := x

/-- An arrow as an arrow of the homotopy category of the singular simplicial category. -/
noncomputable def homotopyClass {x y : C} (f : x ⟶ y) : object x ⟶ object y :=
  TopCat.zerothHomotopyEquiv (X := TopCat.of (x ⟶ y)) (.mk f)

/-- Two arrows have the same class when a path joins them. -/
theorem homotopyClass_eq_iff {x y : C} (f g : x ⟶ y) :
    homotopyClass f = homotopyClass g ↔ Joined f g :=
  (TopCat.zerothHomotopyEquiv (X := TopCat.of (x ⟶ y))).injective.eq_iff.trans Quotient.eq

/-- Every arrow of the homotopy category is the class of an arrow. -/
theorem surjective_homotopyClass (x y : C) :
    Function.Surjective (homotopyClass : (x ⟶ y) → (object x ⟶ object y)) := fun a => by
  obtain ⟨c, hc⟩ := (TopCat.zerothHomotopyEquiv (X := TopCat.of (x ⟶ y))).surjective a
  induction c using Quotient.inductionOn with | h f => ?_
  exact ⟨f, hc⟩

/-- The class of an identity. -/
theorem homotopyClass_id (x : C) : homotopyClass (𝟙 x) = 𝟙 (object x) := rfl

/-- The class of a composite. -/
theorem homotopyClass_comp {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    homotopyClass (f ≫ g) = homotopyClass f ≫ homotopyClass g := by
  refine congrArg SSet.π₀.mk (ULift.down_injective ?_)
  refine Eq.trans ?_ (congrArg (· ≫ eComp TopCat.{u} x y z) (TopCat.toSSet_μ_app_down
    (TopCat.of (x ⟶ y)) (TopCat.of (y ⟶ z)) (op ⦋0⦌)
      (TopCat.toSSetObj₀Equiv.symm f, TopCat.toSSetObj₀Equiv.symm g))).symm
  rfl

/-- Objects are isomorphic in the homotopy category when they are equivalent: there are arrows
between them whose composites are joined to the identities by paths. -/
theorem nonempty_iso_iff (x y : C) : Nonempty (object x ≅ object y) ↔
    ∃ (f : x ⟶ y) (g : y ⟶ x), Joined (f ≫ g) (𝟙 x) ∧ Joined (g ≫ f) (𝟙 y) := by
  simp only [← homotopyClass_eq_iff, homotopyClass_comp, homotopyClass_id]
  constructor
  · rintro ⟨e⟩
    obtain ⟨f, hf⟩ := surjective_homotopyClass x y e.hom
    obtain ⟨g, hg⟩ := surjective_homotopyClass y x e.inv
    exact ⟨f, g, by rw [hf, hg, e.hom_inv_id], by rw [hf, hg, e.inv_hom_id]⟩
  · rintro ⟨f, g, h, h'⟩
    exact ⟨⟨homotopyClass f, homotopyClass g, h, h'⟩⟩

/-- **Dwyer–Kan equivalences of topological categories.** A continuous functor induces a Dwyer–Kan
equivalence of singular simplicial categories exactly when it induces one of nerves. -/
theorem isDwyerKanEquivalence_iff {C D : Type} [SmallCategory C] [TopologicalCategory C]
    [SmallCategory D] [TopologicalCategory D] (F : C ⥤ D)
    (hF : ∀ x y : C, Continuous (F.map : (x ⟶ y) → _)) :
    (singFunctor F hF).IsDwyerKanEquivalence ↔
      HigherCat.IsDwyerKanEquivalence (ofSimplicial.map (singNerveMap F hF)) := by
  refine Iff.trans ?_ (Checks.TopologicalCategories.isDwyerKanEquivalence_iff F hF).symm
  constructor
  · refine fun h => ⟨fun d => ?_, fun x y => ?_⟩
    · obtain ⟨c, e⟩ := h.essSurj.mem_essImage (object d)
      exact ⟨c, (nonempty_iso_iff (F.obj c) d).1 e⟩
    · exact FoundationalLemmas.OmegaExamples.isWeakHomotopyEquiv_of_singular _
        ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).1 (h.isWeakEquivalence x y))
  · refine fun h => ⟨⟨fun d => ?_⟩, fun x y => ?_⟩
    · obtain ⟨c, e⟩ := h.1 d
      exact ⟨object c, (nonempty_iso_iff (F.obj c) d).2 e⟩
    · exact FurtherNotions.isWeakEquivalence_toSSet_map (h.2 x y)

end SharedLemmasB.TopologicalFunctors
