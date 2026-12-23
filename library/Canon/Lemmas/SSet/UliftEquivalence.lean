import Canon.InfinityCat.Equivalence
import Canon.Lemmas.SSet.UliftUniverse

/-!
# Equivalences in a larger universe

Lifting simplicial sets to a larger universe preserves invertible edges, natural equivalences
and equivalences of infinity-categories.

## Main results

* `SSet.Ulift.isEquivalence_map`: the lift of an equivalence is an equivalence.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite InfinityCat

namespace SSet.Ulift

variable {X Y : SSet.{u}}

/-- An edge in the larger universe. -/
def edgeUp {x y : X _⦋0⦌} (f : Edge x y) :
    Edge (X := uliftFunctor.{v}.obj X) (ULift.up x) (ULift.up y) :=
  Edge.mk (ULift.up f.edge) (congrArg ULift.up f.src_eq) (congrArg ULift.up f.tgt_eq)

/-- An invertible edge stays invertible in the larger universe. -/
theorem isInvertibleEdge_edgeUp {x y : X _⦋0⦌} {f : Edge x y} (h : IsInvertibleEdge f) :
    IsInvertibleEdge (edgeUp.{v} f) := by
  obtain ⟨g, l, ⟨c⟩, ⟨d⟩⟩ := h
  exact ⟨edgeUp g, edgeUp l,
    ⟨Edge.CompStruct.mk (ULift.up c.simplex) (congrArg ULift.up c.d₂) (congrArg ULift.up c.d₀)
      (congrArg ULift.up c.d₁)⟩,
    ⟨Edge.CompStruct.mk (ULift.up d.simplex) (congrArg ULift.up d.d₂) (congrArg ULift.up d.d₀)
      (congrArg ULift.up d.d₁)⟩⟩

/-- Naturally equivalent maps stay so in the larger universe. -/
theorem areNaturallyEquivalent_map {f g : X ⟶ Y} (h : AreNaturallyEquivalent f g) :
    AreNaturallyEquivalent (uliftFunctor.{v}.map f) (uliftFunctor.{v}.map g) := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  refine ⟨(uliftFunctor.{v}.obj X ◁ (simplexIso.{v} ⦋1⦌).inv) ≫ (tensorIso.{v} X Δ[1]).inv ≫
    uliftFunctor.{v}.map H, ?_, ?_, fun k => ?_⟩
  · rw [← h₀]
    rfl
  · rw [← h₁]
    rfl
  · exact isInvertibleEdge_edgeUp.{v} (hH k.down)

/-- The lift of an equivalence of infinity-categories is an equivalence. -/
theorem isEquivalence_map {F : X ⟶ Y} (h : IsEquivalence F) :
    IsEquivalence (uliftFunctor.{v}.map F) := by
  obtain ⟨hX, hY, G, h₁, h₂⟩ := h
  refine ⟨inferInstance, inferInstance, uliftFunctor.{v}.map G, ?_, ?_⟩
  · simpa only [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_comp] using
      areNaturallyEquivalent_map.{v} h₁
  · simpa only [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_comp] using
      areNaturallyEquivalent_map.{v} h₂

end SSet.Ulift
