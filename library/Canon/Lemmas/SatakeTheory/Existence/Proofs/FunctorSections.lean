import Canon.Lemmas.SatakeTheory.Existence.Proofs.UniqueSections

/-!
# Sections from functors to the homotopy category

A family over the nerve of a category has a homotopy category over this category.  A functor from
the base to it, over the base, comes from a section of the family as soon as its values have
discrete mapping spaces.

## Main result

* `SatakeTheory.exists_section_of_functor`.
-/

universe v u

open CategoryTheory SSet Simplicial Opposite InfinityCat
open SSet.Truncated (HomotopyCategory)

namespace SatakeTheory

variable {B : Type u} [Category.{v} B] {D : SSet.{max u v}} [Quasicategory D]

/-- **Sections from functors.**  A functor from a category to the homotopy category of a simplicial
set over its nerve, whose values have discrete mapping spaces, comes from a section. -/
theorem exists_section_of_functor (q : D ⟶ nerve B)
    (F : B ⥤ ((truncation 2).obj D).HomotopyCategory)
    (hF : ∀ {b b' : B} (m : b ⟶ b'), (indexFunctor q).IsHomLift m (F.map m))
    (hfill : ∀ (b b' : B) (x y : D _⦋0⦌), F.obj b = HomotopyCategory.mk x →
      F.obj b' = HomotopyCategory.mk y → ∀ (n : ℕ)
      (β : (∂Δ[n + 2] : SSet.{max u v}) ⟶ D.mapSpace x y),
      ∃ σ : Δ[n + 2] ⟶ D.mapSpace x y, ∂Δ[n + 2].ι ≫ σ = β) :
    ∃ S : nerve B ⟶ D, S ≫ q = 𝟙 _ ∧
      (∀ x : (nerve B) _⦋0⦌, HomotopyCategory.mk (S.app _ x) = F.obj (nerveEquiv x)) ∧
      ∀ {x y : (nerve B) _⦋0⦌} (a : Edge x y),
        Arrow.mk (HomotopyCategory.homMk (a.map S).toTruncated) =
          Arrow.mk (F.map (nerve.homEquiv a)) := by
  let K : B → D _⦋0⦌ := fun b => (F.obj b).as.as
  have hK : ∀ b, F.obj b = HomotopyCategory.mk (K b) := fun b => rfl
  have key : ∀ {b b' : B} (m : b ⟶ b'), ∃ e : Edge (K b) (K b'),
      HomotopyCategory.homMk e.toTruncated = F.map m := fun m => TwoCells.exists_homMk_eq _
  choose t ht using @key
  obtain ⟨S, h₁, h₂, h₃⟩ := exists_section_of_classes q (Set.range K)
    (fun x ⟨b, hb⟩ y ⟨b', hb'⟩ => hfill b b' x y (hb ▸ hK b) (hb' ▸ hK b')) K
    (fun b => ⟨b, rfl⟩) t (fun m => by
      have : (indexFunctor q).IsHomLift m (HomotopyCategory.homMk (t m).toTruncated) := by
        rw [ht]
        exact hF m
      exact app_edge_of_isHomLift q (t m) m)
    (fun b => (ht _).trans (F.map_id b)) fun m m' => by
      rw [ht, ht, ht]
      exact (F.map_comp m m').symm
  refine ⟨S, h₁, fun x => congrArg HomotopyCategory.mk (h₂ x), fun a => (h₃ a).trans ?_⟩
  rw [ht]
  rfl

end SatakeTheory
