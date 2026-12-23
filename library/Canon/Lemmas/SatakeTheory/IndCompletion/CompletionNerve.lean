import Canon.Lemmas.FoundationalLemmas.FullyFaithful.MapSpaceComparison
import Canon.Lemmas.HigherCat.Nerve
import Canon.Lemmas.InfinityCat.FullyFaithfulHo
import Canon.Lemmas.InfinityCat.Monadicity.UniversalArrowTransport
import Canon.Lemmas.InfinityCat.NerveUniversalArrow
import Canon.Lemmas.SatakeTheory.IndCompletion.CardinalGeneration
import Canon.Lemmas.SatakeTheory.IndCompletion.CompactNerve
import Canon.SatakeTheory.CardinalIndCompletion

/-!
# Completions under `κ`-filtered colimits of nerves of categories

For a regular cardinal `κ` the nerve of a functor `F : C ⥤ D` exhibits a completion under
`κ`-filtered colimits exactly when `D` has these colimits, `F` is fully faithful with
`κ`-presentable values, and no proper class of objects of `D` that is closed under `κ`-filtered
colimits contains the values of `F`.

## Main results

* `SatakeTheory.IndCompletion.isFullyFaithful_nerveMap_iff`: the nerve of a functor is fully faithful
  exactly when the functor is.
* `SatakeTheory.IndCompletion.isCardinalIndCompletion_nerveMap_iff_functor`
-/

universe v u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace SatakeTheory.IndCompletion

variable {C D : Type (max u v)} [Category.{v} C] [Category.{v} D]

/-- Edges with one class in the homotopy category of the nerve of a category name one morphism. -/
theorem homEquiv_eq_of_homMk_eq {x y : (nerve C) _⦋0⦌} {e e' : Edge x y}
    (h : Truncated.HomotopyCategory.homMk e.toTruncated =
      Truncated.HomotopyCategory.homMk e'.toTruncated) : nerve.homEquiv e = nerve.homEquiv e' :=
  (homotopyFunctor_map (𝟙 (nerve C)) e).symm.trans
    ((congrArg (homotopyFunctor (𝟙 (nerve C))).map h).trans (homotopyFunctor_map (𝟙 (nerve C)) e'))

/-- A map of simplicial sets carries the edge of a vertex of a mapping space to that of its
image. -/
theorem vertexEdge_mapSpaceMap {A B : SSet.{u}} (G : A ⟶ B) {x y : A _⦋0⦌}
    (v : (SSet.mapSpace A x y) _⦋0⦌) :
    InfinityCat.MapSpace.vertexEdge ((InfinityCat.mapSpaceMap G x y).app _ v) =
      (InfinityCat.MapSpace.vertexEdge v).map G := by
  refine Edge.ext ?_
  refine Eq.trans (congrArg SSet.yonedaEquiv ?_) (SSet.yonedaEquiv_comp _ _)
  rw [← const_comp, ← Category.comp_id (𝟙 Δ[1]), ← lift_whiskerRight, Category.assoc,
    InfinityCat.whiskerRight_mapSpaceMap_comp_eval, Category.assoc, Category.comp_id]

/-- **The nerve of a functor is fully faithful exactly when the functor is.** -/
theorem isFullyFaithful_nerveMap_iff (F : C ⥤ D) :
    SSet.Quasicategory.IsFullyFaithful (nerveMap F) ↔ F.Full ∧ F.Faithful := by
  constructor
  · intro h
    have := InfinityCat.faithful_mapHomotopyCategory_of_isFullyFaithful h
    refine ⟨⟨fun {a b} m => ?_⟩, ⟨fun {a b f g} hfg => ?_⟩⟩
    · let E := nerve.homEquiv (x := (nerveMap F).app (op ⦋0⦌) (nerveEquiv.symm a))
        (y := (nerveMap F).app (op ⦋0⦌) (nerveEquiv.symm b))
      obtain ⟨e, he⟩ := InfinityCat.exists_homMk_map_eq_of_isFullyFaithful h (E.symm m)
      exact ⟨nerve.homEquiv e, (HigherCat.homEquiv_map_nerveMap F e).symm.trans
        ((homEquiv_eq_of_homMk_eq he).trans (E.apply_symm_apply m))⟩
    · let E := nerve.homEquiv (x := nerveEquiv.symm a) (y := nerveEquiv.symm b)
      have e := (Truncated.mapHomotopyCategory ((truncation 2).map (nerveMap F))).map_injective
        (a₁ := Truncated.HomotopyCategory.homMk (E.symm f).toTruncated)
        (a₂ := Truncated.HomotopyCategory.homMk (E.symm g).toTruncated)
        (congrArg (fun d : Edge _ _ => Truncated.HomotopyCategory.homMk d.toTruncated)
          (nerve.homEquiv.injective ((HigherCat.homEquiv_map_nerveMap F (E.symm f)).trans
            (((congrArg F.map (E.apply_symm_apply f)).trans
              (hfg.trans (congrArg F.map (E.apply_symm_apply g)).symm)).trans
                (HigherCat.homEquiv_map_nerveMap F (E.symm g)).symm))))
      exact (E.apply_symm_apply f).symm.trans
        ((homEquiv_eq_of_homMk_eq e).trans (E.apply_symm_apply g))
  · rintro ⟨_, _⟩
    rw [FoundationalLemmas.FullyFaithful.isFullyFaithful_iff_infinityCat]
    refine InfinityCat.isFullyFaithful_iff.2 fun x y => ?_
    have he (e : Edge x y) : nerve.homEquiv (e.map (nerveMap F)) = F.map (nerve.homEquiv e) :=
      HigherCat.homEquiv_map_nerveMap F e
    have hinj {A : SSet.{max u v}} {a b : A _⦋0⦌} {v w : (SSet.mapSpace A a b) _⦋0⦌}
        (h : InfinityCat.MapSpace.vertexEdge v = InfinityCat.MapSpace.vertexEdge w) : v = w :=
      SSet.yonedaEquiv.symm.injective (SSet.mapSpace.edge_bijective.1
        ((InfinityCat.MapSpace.vertexEdge_eq_edge v).symm.trans
          (h.trans (InfinityCat.MapSpace.vertexEdge_eq_edge w))))
    have := InfinityCat.MapSpace.isIso_of_bijective_vertices
      (InfinityCat.mapSpaceMap (nerveMap F) x y)
      ⟨fun v w h => hinj (nerve.homEquiv.injective (F.map_injective ((he _).symm.trans
        ((congrArg nerve.homEquiv ((vertexEdge_mapSpaceMap _ v).symm.trans
          ((congrArg InfinityCat.MapSpace.vertexEdge h).trans (vertexEdge_mapSpaceMap _ w)))).trans
            (he _))))), fun w => by
        obtain ⟨m, hm⟩ := F.map_surjective (nerve.homEquiv (InfinityCat.MapSpace.vertexEdge w))
        obtain ⟨v, hv⟩ := InfinityCat.MapSpace.exists_vertexEdge_eq (nerve.homEquiv.symm m)
        refine ⟨v, hinj ((vertexEdge_mapSpaceMap _ v).trans (nerve.homEquiv.injective ?_))⟩
        rw [he, hv]
        exact (congrArg F.map (Equiv.apply_symm_apply _ _)).trans hm⟩
    exact ⟨inv (InfinityCat.mapSpaceMap (nerveMap F) x y),
      ⟨RelativeMorphism.Homotopy.ofEq (congrArg _ (IsIso.hom_inv_id _))⟩,
      ⟨RelativeMorphism.Homotopy.ofEq (congrArg _ (IsIso.inv_hom_id _))⟩⟩

/-- **Completions of categories.**  The nerve of a functor exhibits a completion under `κ`-filtered
colimits exactly when the functor does so in the sense of category theory. -/
theorem isCardinalIndCompletion_nerveMap_iff_functor {κ : Cardinal.{v}} [Fact κ.IsRegular]
    (F : C ⥤ D) : IsCardinalIndCompletion κ (nerveMap F) ↔
      CategoryTheory.HasCardinalFilteredColimits D κ ∧ (F.Full ∧ F.Faithful) ∧
        (∀ X, IsCardinalPresentable (F.obj X) κ) ∧ ∀ P : ObjectProperty D, (∀ X, P (F.obj X)) →
          (∀ (J : Type v) [SmallCategory J] [CategoryTheory.IsCardinalFiltered J κ],
            P.IsClosedUnderColimitsOfShape J) → P = ⊤ := by
  have hv (a : (nerve C) _⦋0⦌) : (nerveMap F).app _ a = nerveEquiv.symm (F.obj (nerveEquiv a)) :=
    nerveEquiv.injective rfl
  have hS : (Set.range fun a : (nerve C) _⦋0⦌ => (nerveMap F).app _ a) =
      {x : (nerve D) _⦋0⦌ | (fun Y => ∃ X, F.obj X = Y) (nerveEquiv x)} := by
    ext x
    exact ⟨fun ⟨a, ha⟩ => ⟨nerveEquiv a, congrArg nerveEquiv ha⟩,
      fun ⟨X, hX⟩ => ⟨nerveEquiv.symm X, nerveEquiv.injective hX⟩⟩
  have hgen := generatesUnderCardinalFilteredColimits_nerve_iff (κ := κ) (D := D)
    fun Y => ∃ X, F.obj X = Y
  rw [← hS] at hgen
  have hcomp := isCardinalCompact_nerve_iff_isCardinalPresentable.{v, u} (κ := κ) (D := D)
  have hcol := hasCardinalFilteredColimits_nerve_iff.{v, u} (κ := κ) (D := D)
  have hff := isFullyFaithful_nerveMap_iff.{v, u} F
  constructor
  · rintro ⟨_, _, h₁, h₂, h₃, h₄⟩
    exact ⟨hcol.1 h₁, hff.1 h₂, fun X => (hcomp _).1 (hv (nerveEquiv.symm X) ▸ h₃ _),
      fun P hP => hgen.1 h₄ P fun Y ⟨X, hX⟩ => hX ▸ hP X⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨inferInstance, inferInstance, hcol.2 h₁, hff.2 h₂,
      fun a => (hv a).symm ▸ (hcomp _).2 (h₃ _), hgen.2 fun P hP => h₄ P fun X => hP _ ⟨X, rfl⟩⟩

end SatakeTheory.IndCompletion
