import Canon.Lemmas.InfinityCat.ComponentsProduct
import Canon.Lemmas.InfinityCat.SectionsRestrictionMaps
import Canon.Lemmas.LanglandsTheory.Rigidity.MapSpaceVertices
import Canon.Lemmas.LanglandsTheory.Rigidity.Proofs.DiscreteMapSpaces
import Canon.Lemmas.SSet.DiscreteOfNullSpheres

/-!
# Functors between discrete mapping spaces

If the spheres of dimension at least one fill in a mapping space of a quasicategory and in that of
the images under a functor, the functor is a homotopy equivalence on this mapping space as soon as
it is bijective on the morphisms of the homotopy category.

## Main results

* `SatakeTheory.isHomotopyEquivalence_mapSpaceMap_of_discrete`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace SatakeTheory

/-- A map of Kan complexes without spheres of positive dimension is a homotopy equivalence if it is
bijective on components. -/
theorem isWeakEquivalence_of_bijective_mapπ₀ {X Y : SSet.{u}} [KanComplex X] [KanComplex Y]
    {f : X ⟶ Y}
    (hX : ∀ (n : ℕ) (s : (∂Δ[n + 2] : SSet.{u}) ⟶ X), ∃ t : Δ[n + 2] ⟶ X, ∂Δ[n + 2].ι ≫ t = s)
    (hY : ∀ (n : ℕ) (s : (∂Δ[n + 2] : SSet.{u}) ⟶ Y), ∃ t : Δ[n + 2] ⟶ Y, ∂Δ[n + 2].ι ≫ t = s)
    (hf : Function.Bijective (mapπ₀ f)) : HigherCat.IsWeakEquivalence f := by
  have h₁ := (isHomotopyEquivalence_componentsUnit ⟨X, ‹_›⟩ hX).isWeakEquivalence
  have h₂ := (isHomotopyEquivalence_componentsUnit ⟨Y, ‹_›⟩ hY).isWeakEquivalence
  let c : (SimplicialObject.const (Type u)).obj (π₀ X) ⟶
      (SimplicialObject.const (Type u)).obj (π₀ Y) :=
    (SimplicialObject.const (Type u)).map (Equiv.ofBijective _ hf).toIso.hom
  have e : f ≫ toConstπ₀ Y = toConstπ₀ X ≫ c := by
    ext d x
    change NerveComponents.comp Y (f.app d x) = mapπ₀ f (NerveComponents.comp X x)
    let φ : d ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ d.unop 0).op
    rw [← NerveComponents.comp_map φ, ← NerveComponents.comp_map φ, NerveComponents.comp_vertex,
      NerveComponents.comp_vertex, ← NatTrans.naturality_apply]
    rfl
  have h := h₁.comp (HigherCat.isWeakEquivalence_of_isIso c)
  exact h₂.of_comp_right (e ▸ h)

variable {C D : SSet.{u}} [Quasicategory C] [Quasicategory D]

/-- **A functor is a homotopy equivalence on a discrete mapping space with discrete image** if it is
bijective on the morphisms of the homotopy category. -/
theorem isHomotopyEquivalence_mapSpaceMap_of_discrete (F : C ⟶ D) {x y : C _⦋0⦌}
    (hC : ∀ (n : ℕ) (β : (∂Δ[n + 2] : SSet.{u}) ⟶ C.mapSpace x y),
      ∃ σ : Δ[n + 2] ⟶ C.mapSpace x y, ∂Δ[n + 2].ι ≫ σ = β)
    (hD : ∀ (n : ℕ) (β : (∂Δ[n + 2] : SSet.{u}) ⟶ D.mapSpace (F.app _ x) (F.app _ y)),
      ∃ σ : Δ[n + 2] ⟶ D.mapSpace (F.app _ x) (F.app _ y), ∂Δ[n + 2].ι ≫ σ = β)
    (h : Function.Bijective ((mapHomotopyCategory ((truncation 2).map F)).map :
      (HomotopyCategory.mk (V := (truncation 2).obj C) x ⟶ HomotopyCategory.mk y) → _)) :
    InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap F x y) := by
  have := underObjects.kanComplex_mapSpace (C := C) x y
  have := underObjects.kanComplex_mapSpace (C := D) (F.app _ x) (F.app _ y)
  have hedge : ∀ v : (C.mapSpace x y) _⦋0⦌,
      mapSpace.edge (SSet.const ((mapSpaceMap F x y).app _ v) : Δ[0] ⟶ _) =
        (mapSpace.edge (SSet.const v : Δ[0] ⟶ _)).map F := fun v => by
    rw [← LanglandsTheory.edge_comp_mapSpaceMap, const_comp]
  have hmk : ∀ {E : SSet.{u}} [Quasicategory E] {a b : E _⦋0⦌} (v w : (E.mapSpace a b) _⦋0⦌),
      HomotopyCategory.homMk (mapSpace.edge (SSet.const v : Δ[0] ⟶ _)).toTruncated =
        HomotopyCategory.homMk (mapSpace.edge (SSet.const w : Δ[0] ⟶ _)).toTruncated →
      π₀.mk v = π₀.mk w := fun v w h => by
    obtain ⟨H⟩ := LanglandsTheory.nonempty_homotopy_of_homMk_edge_eq h
    have := mapπ₀_eq_of_homotopy H (π₀.mk (stdSimplex.obj₀Equiv.symm 0))
    rwa [mapπ₀_mk, mapπ₀_mk, SSet.const_app_vertex, SSet.const_app_vertex] at this
  refine MapSpace.isHomotopyEquivalence_of_isWeakEquivalence
    (isWeakEquivalence_of_bijective_mapπ₀ hC hD ⟨fun a b hab => ?_, fun b => ?_⟩)
  · obtain ⟨v, rfl⟩ := π₀.mk_surjective a
    obtain ⟨w, rfl⟩ := π₀.mk_surjective b
    obtain ⟨e⟩ := exists_edge_of_π₀_eq hab
    have h' := LanglandsTheory.homMk_edge_eq_of_edge (𝟙 _) e
    simp only [Category.comp_id, hedge] at h'
    exact hmk v w (h.1 ((Truncated.mapHomotopyCategory_homMk _ _).trans
      (h'.trans (Truncated.mapHomotopyCategory_homMk _ _).symm)))
  · obtain ⟨w, rfl⟩ := π₀.mk_surjective b
    obtain ⟨m, hm⟩ := h.2 (HomotopyCategory.homMk
      (mapSpace.edge (SSet.const w : Δ[0] ⟶ _)).toTruncated)
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq m
    obtain ⟨g, rfl⟩ := mapSpace.edge_bijective.2 e
    obtain ⟨v, rfl⟩ : ∃ v, SSet.const v = g :=
      ⟨yonedaEquiv g, yonedaEquiv.injective (yonedaEquiv_const _)⟩
    refine ⟨π₀.mk v, hmk _ _ ?_⟩
    rw [hedge]
    exact (Truncated.mapHomotopyCategory_homMk _ _).symm.trans hm

end SatakeTheory
