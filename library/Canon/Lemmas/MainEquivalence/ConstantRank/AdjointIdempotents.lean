import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-!
# Idempotents and the images of a right adjoint

Let a functor `e` be bijective on the maps from an object `O` to the images of a right adjoint of
`F`.  By the Yoneda lemma an idempotent of `e O` acts on the maps to their images through an
idempotent of `F O`.

## Main results

* `SatakeTheory.MainEquivalence.comp_eq_zero_or_comp_eq_self`: if `F O` has no idempotents but zero
  and the identity, the idempotent acts as one of them.
-/

open CategoryTheory Limits

namespace SatakeTheory.MainEquivalence

/-- **Idempotents act as zero or as the identity** on the maps to the images of a right adjoint of
`F` if `F O` has no other idempotents. -/
theorem comp_eq_zero_or_comp_eq_self {B C D : Type*} [Category* B] [Category* C] [Category* D]
    [HasZeroMorphisms B] [HasZeroMorphisms C] [HasZeroMorphisms D] {F : C ⥤ B} {G : B ⥤ C}
    [G.PreservesZeroMorphisms] (adj : F ⊣ G) {e : C ⥤ D} [e.PreservesZeroMorphisms] {O : C}
    (he : ∀ M, Function.Bijective (e.map : (O ⟶ G.obj M) → _))
    (hO : ∀ r : F.obj O ⟶ F.obj O, r ≫ r = r → r = 0 ∨ r = 𝟙 _) {p : e.obj O ⟶ e.obj O}
    (hp : p ≫ p = p) :
    (∀ M (a : e.obj O ⟶ e.obj (G.obj M)), p ≫ a = 0) ∨
      ∀ M (a : e.obj O ⟶ e.obj (G.obj M)), p ≫ a = a := by
  obtain ⟨r, hr⟩ := (he _).2 (p ≫ e.map (adj.unit.app O))
  obtain ⟨r, rfl⟩ := (adj.homEquiv O _).surjective r
  have key {M} (g : F.obj O ⟶ M) :
      p ≫ e.map (adj.homEquiv _ _ g) = e.map (adj.homEquiv _ _ (r ≫ g)) := by
    rw [adj.homEquiv_naturality_right, e.map_comp, hr, adj.homEquiv_unit, e.map_comp,
      Category.assoc]
  have hM {M} (a : e.obj O ⟶ e.obj (G.obj M)) : ∃ g, e.map (adj.homEquiv O M g) = a := by
    obtain ⟨a, rfl⟩ := (he M).2 a
    exact ⟨_, congrArg e.map ((adj.homEquiv O M).apply_symm_apply a)⟩
  refine (hO r ((adj.homEquiv O _).injective ((he _).1 ?_))).imp (fun h₀ M a => ?_) fun h₀ M a => ?_
  · rw [← key, hr, ← Category.assoc, hp]
  · obtain ⟨g, rfl⟩ := hM a
    rw [key, h₀, zero_comp, adj.homEquiv_unit, G.map_zero, comp_zero, e.map_zero]
  · obtain ⟨g, rfl⟩ := hM a
    rw [key, h₀, Category.id_comp]

/-- If the unit of an adjunction is zero at an object, then so is the image of the object. -/
theorem id_eq_zero_of_unit_eq_zero {B C : Type*} [Category* B] [Category* C] [HasZeroMorphisms B]
    [HasZeroMorphisms C] {F : C ⥤ B} {G : B ⥤ C} (adj : F ⊣ G) {O : C}
    (h : adj.unit.app O = 0) : 𝟙 (F.obj O) = 0 := by
  have := adj.isLeftAdjoint
  rw [← adj.left_triangle_components, h, F.map_zero, zero_comp]

end SatakeTheory.MainEquivalence
