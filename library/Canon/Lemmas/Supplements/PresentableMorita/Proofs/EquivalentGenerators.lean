import Canon.Lemmas.InfinityCat.Generation.ClosureImage
import Canon.Lemmas.InfinityCat.Monadicity.ComparisonCriterion
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.FreeCocompletion

/-!
# Generators of equivalent infinity-categories

## Main results

* `Supplements.nonempty_iso_of_app`: equivalences reflect equivalent objects.
* `Supplements.generated_of_isEquivalence`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open CobordismGeneral.Localisation

namespace Supplements

/-- Naturally equivalent functors have equivalent values. -/
theorem nonempty_iso_of_areNaturallyEquivalent {A B : SSet.{u}} [Quasicategory B] {f g : A ⟶ B}
    (h : AreNaturallyEquivalent f g) (a : A _⦋0⦌) :
    Nonempty (hoObj (f.app _ a) ≅ hoObj (g.app _ a)) := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  have he : InfinityCat.IsInvertibleEdge (MapEdge.component H h₀ h₁ a) :=
    isInvertibleEdge_of_edge_eq
      (f := Edge.mk' (SSet.yonedaEquiv (lift (const a) (𝟙 Δ[1]) ≫ H))) rfl (hH a)
  have := (SSet.isInvertibleEdge_iff_isIso_homMk _).1 ((isInvertibleEdge_iff_edge _).1 he)
  exact ⟨@asIso _ _ _ _ _ this⟩

/-- **Equivalences reflect equivalent objects.** -/
theorem nonempty_iso_of_app {A B : SSet.{u}} {e : A ⟶ B} (he : InfinityCat.IsEquivalence e)
    {a a' : A _⦋0⦌} (i : hoObj (e.app _ a) ≅ hoObj (e.app _ a')) :
    Nonempty (hoObj a ≅ hoObj a') := by
  obtain ⟨_, _, γ, h₁, -⟩ := he
  obtain ⟨j⟩ := nonempty_iso_of_areNaturallyEquivalent h₁ a
  obtain ⟨j'⟩ := nonempty_iso_of_areNaturallyEquivalent h₁ a'
  obtain ⟨k⟩ := nonempty_hoIso_map γ ⟨i⟩
  exact ⟨j ≪≫ k ≪≫ j'.symm⟩

/-- Every object of the target of an equivalence is equivalent to a value. -/
theorem exists_iso_app {A B : SSet.{u}} {e : A ⟶ B} (he : InfinityCat.IsEquivalence e)
    (b : B _⦋0⦌) : ∃ a : A _⦋0⦌, Nonempty (hoObj (e.app _ a) ≅ hoObj b) := by
  obtain ⟨_, _, γ, -, h₂⟩ := he
  exact ⟨γ.app _ b, nonempty_iso_of_areNaturallyEquivalent h₂ b⟩

/-- **Generators lift along equivalences.** -/
theorem generated_of_isEquivalence {A B : SSet.{u}} {e : A ⟶ B}
    (he : InfinityCat.IsEquivalence e) {G : Set (B _⦋0⦌)}
    (hG : ∀ b, b ∈ Generation.smallColimitClosure.{w} B G) {G' : Set (A _⦋0⦌)}
    (h : ∀ a, ∀ b ∈ G, Nonempty (hoObj (e.app _ a) ≅ hoObj b) → a ∈ G') (a : A _⦋0⦌) :
    a ∈ Generation.smallColimitClosure.{w} A G' := by
  obtain ⟨_, _, γ, h₁, h₂⟩ := id he
  have hγ : InfinityCat.IsEquivalence γ := ⟨‹_›, ‹_›, e, h₂.symm, h₁.symm⟩
  have H := Generation.app_mem_smallColimitClosure.{w} (f := γ) hγ.preservesSmallColimits (G' := G')
    (fun b hb => Generation.subset_smallColimitClosure
      (h _ b hb (nonempty_iso_of_areNaturallyEquivalent h₂ b))) (hG (e.app _ a))
  obtain ⟨i⟩ := nonempty_iso_of_areNaturallyEquivalent h₁ a
  obtain ⟨d, hd⟩ := exists_isInvertibleEdge_of_iso i.symm
  exact Generation.isReplete_smallColimitClosure d hd H

end Supplements
