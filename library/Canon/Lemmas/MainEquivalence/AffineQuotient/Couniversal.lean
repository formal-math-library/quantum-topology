import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.HomCongr

/-!
# Couniversal arrows of composites

Let `H` be a functor `F` followed by a functor `G`.  An object with a couniversal arrow for one of
them has one for `H`, if the other one is full and faithful on the maps to the object.

## Main results

* `MainEquivalence.exists_couniversal_of_bijective_map`
* `MainEquivalence.exists_couniversal_of_comp_equivalence`
-/

open CategoryTheory

namespace MainEquivalence

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] {F : C ⥤ D} {G : D ⥤ E}
  {H : C ⥤ E} (c : F ⋙ G ≅ H) {T : C}

include c

/-- Composites with an equivalence keep the maps to an object if the first functor does. -/
theorem bijective_map_of_comp_equivalence [G.IsEquivalence]
    (hF : ∀ N, Function.Bijective (F.map : (N ⟶ T) → _)) (N : C) :
    Function.Bijective (H.map : (N ⟶ T) → _) := by
  have h : Function.Bijective (G.map ∘ F.map : (N ⟶ T) → _) :=
    (Functor.FullyFaithful.ofFullyFaithful G).homEquiv.bijective.comp (hF N)
  refine (congrArg Function.Bijective (funext fun φ => ?_)).mp
    (((c.app N).homCongr (c.app T)).bijective.comp h)
  exact NatIso.naturality_1 c φ

/-- **Couniversal arrows of the second functor** are couniversal for the composite if the first
functor keeps the maps to the object. -/
theorem exists_couniversal_of_bijective_map {A : E}
    (hF : ∀ N, Function.Bijective (F.map : (N ⟶ T) → _))
    {α : G.obj (F.obj T) ⟶ A} (hα : ∀ N, Function.Bijective fun φ : N ⟶ F.obj T => G.map φ ≫ α) :
    ∃ β : H.obj T ⟶ A, ∀ N, Function.Bijective fun φ : N ⟶ T => H.map φ ≫ β := by
  refine ⟨c.inv.app T ≫ α, fun N => ?_⟩
  refine (congrArg Function.Bijective (funext fun φ => ?_)).mp
    (((c.app N).homCongr (Iso.refl A)).bijective.comp ((hα _).comp (hF N)))
  have := c.inv.naturality φ
  simp_all [Iso.homCongr]

/-- **Couniversal arrows of the first functor** give those of its composite with an equivalence. -/
theorem exists_couniversal_of_comp_equivalence [G.IsEquivalence] {A : D} {B : E} (i : G.obj A ≅ B)
    {α : F.obj T ⟶ A} (hα : ∀ N, Function.Bijective fun φ : N ⟶ T => F.map φ ≫ α) :
    ∃ β : H.obj T ⟶ B, ∀ N, Function.Bijective fun φ : N ⟶ T => H.map φ ≫ β := by
  refine ⟨c.inv.app T ≫ G.map α ≫ i.hom, fun N => ?_⟩
  refine (congrArg Function.Bijective (funext fun φ => ?_)).mp
    (((c.app N).homCongr i).bijective.comp
      ((Functor.FullyFaithful.ofFullyFaithful G).homEquiv.bijective.comp (hα N)))
  have := c.inv.naturality φ
  simp_all [Iso.homCongr]

end MainEquivalence
