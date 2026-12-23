import Canon.Bridge.Proofs.InfinityCat.StableTriangulated
import Canon.Lemmas.InfinityCat.ExactOfPreservesColimits
import Mathlib.CategoryTheory.Triangulated.Pretriangulated

/-!
# The cofibre of an edge

In a stable quasicategory every edge has a cofibre: an object that is zero only when the edge is
invertible, and that exact functors inverting the edge send to zero.

## Main results

* `SatakeTheory.exists_cofibre`
-/

universe w u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SSet Simplicial InfinityCat
  InfinityFoundations
open SSet.Truncated (HomotopyCategory)

namespace SatakeTheory

/-- **Cofibres**: every edge of a stable quasicategory has an object that is zero only when the edge
is invertible, and that functors preserving small colimits send to zero when they invert it. -/
theorem exists_cofibre [UnivLE.{w, u}] {C : SSet.{u}} (hC : IsStableCategory C)
    (hc : SSet.IsCocomplete.{w} C) {x y : C _⦋0⦌} (e : Edge x y) :
    ∃ z : C _⦋0⦌, (IsZero (hoObj z) → InfinityCat.IsInvertibleEdge e) ∧
      ∀ {D : SSet.{u}} (_ : IsStableCategory D) {F : C ⟶ D}, SSet.PreservesSmallColimits.{w} F →
        InfinityCat.IsInvertibleEdge (e.map F) → IsZero (hoObj (F.app _ z)) := by
  have := hC.quasicategory
  obtain ⟨_, _, _, _, _, φ, -, hdC⟩ := exists_isTriangulated_hoFunctor C hC
  obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle (C := hoFunctor.obj C)
    (HomotopyCategory.homMk e.toTruncated)
  obtain ⟨z, rfl⟩ := HomotopyCategory.mk_surjective (V := (truncation 2).obj C) Z
  have hiff : ∀ {D : SSet.{u}} [Quasicategory D] {a b : D _⦋0⦌} (l : Edge a b),
      InfinityCat.IsInvertibleEdge l ↔ IsIso (HomotopyCategory.homMk l.toTruncated) := fun l =>
    (isInvertibleEdge_iff_edge l).trans (SSet.isInvertibleEdge_iff_isIso_homMk l)
  refine ⟨z, fun hz => (hiff e).2 ((Triangle.isZero₃_iff_isIso₁ _ hT).1 hz),
    fun {D} hD F hF he => ?_⟩
  have := hD.quasicategory
  obtain ⟨_, _, _, _, _, ψ, -, hdD⟩ := exists_isTriangulated_hoFunctor D hD
  obtain ⟨_, _⟩ := exists_isTriangulated_of_preservesSmallColimits hF hD.exists_zero φ ψ
    hC.exists_zero (hasColimitsOfShape_of_isCocomplete hc fun _ => inferInstance) hdC hdD
  have hT' := (hoFunctor.map F).toFunctor.map_distinguished _ hT
  exact (Triangle.isZero₃_iff_isIso₁ _ hT').2 ((hiff (e.map F)).1 he)

end SatakeTheory
