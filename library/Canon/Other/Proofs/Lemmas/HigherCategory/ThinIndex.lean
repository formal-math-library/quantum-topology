import Canon.Other.Proofs.HigherCategory.SimplicialSpace.MappingSpace
import Canon.Other.Proofs.Lemmas.HigherCategory.KanExtensionProperty

/-!
# Diagrams on an indexing category equivalent to a point

When all sets of morphisms of the index have exactly one element, a diagram is injectively fibrant
as soon as its levels are Kan complexes. A map between simplicial sets with one simplex in each
dimension is a weak equivalence.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace Canon

/-- On a nonempty index with one morphism between any two objects, a diagram of Kan complexes is
injectively fibrant. -/
theorem isInjectivelyFibrant_of_unique_hom {J : Type} [SmallCategory J] [Nonempty J]
    (hne : ∀ a b : J, Nonempty (a ⟶ b)) [∀ a b : J, Subsingleton (a ⟶ b)] (Y : J ⥤ SSet.{u})
    (hY : ∀ j, SSet.KanComplex (Y.obj j)) : IsInjectivelyFibrant Y := by
  intro A B i hi hw u
  obtain ⟨j₀⟩ := ‹Nonempty J›
  let e : ∀ a b : J, a ⟶ b := fun a b ↦ (hne a b).some
  have := (NatTrans.mono_iff_mono_app i).1 hi j₀
  have := hY j₀
  obtain ⟨v, hv⟩ := exists_extension_of_isWeakEquivalence (i.app j₀) (hw j₀) (u.app j₀)
  refine ⟨{ app := fun j ↦ B.map (e j j₀) ≫ v ≫ Y.map (e j₀ j), naturality := fun j k a ↦ ?_ },
    NatTrans.ext (funext fun j ↦ ?_)⟩
  · rw [← B.map_comp_assoc, Category.assoc, Category.assoc, ← Y.map_comp,
      Subsingleton.elim (a ≫ e k j₀) (e j j₀), Subsingleton.elim (e j₀ j ≫ a) (e j₀ k)]
  · show i.app j ≫ B.map (e j j₀) ≫ v ≫ Y.map (e j₀ j) = u.app j
    rw [← i.naturality_assoc, ← Category.assoc (i.app j₀), hv, u.naturality_assoc, ← Y.map_comp,
      Subsingleton.elim (e j j₀ ≫ e j₀ j) (𝟙 j), Y.map_id, Category.comp_id]

/-- A map between simplicial sets with exactly one simplex in each dimension is a weak
equivalence. -/
theorem IsWeakEquivalence.of_unique {X Y : SSet.{u}} (f : X ⟶ Y) (hX : ∀ l, Nonempty (X.obj l))
    [∀ l, Subsingleton (X.obj l)] [∀ l, Subsingleton (Y.obj l)] : IsWeakEquivalence f := by
  have : ∀ l, IsIso (f.app l) := fun l ↦ (isIso_iff_bijective _).2
    ⟨fun _ _ _ ↦ Subsingleton.elim _ _,
      fun y ↦ ⟨(hX l).some, Subsingleton.elim _ _⟩⟩
  have : IsIso f := NatIso.isIso_of_isIso_app f
  exact .of_isIso f

end Canon
