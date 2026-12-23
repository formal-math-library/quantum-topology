import Canon.Lemmas.TensorCat.SimpleClassSum
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Direct sums over the classes of simple objects, on a system of representatives

A direct sum `⨁ F a.out` over the isomorphism classes `a` of simple objects, where `F` is a
construction on objects that respects isomorphisms, is isomorphic to the direct sum `⨁ F (S i)`
over any system `S` of representatives of the simple objects
(`TensorCat.SimpleClass.nonempty_biproduct_out_iso`). The constructions `X ↦ X ⊗ X'`, for a
right dual `X'` of `X`, respect isomorphisms
(`TensorCat.nonempty_tensor_dual_iso_of_iso`).
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

section Biproduct

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- A direct sum over the classes of simple objects of a construction `F` that respects
isomorphisms is isomorphic to the direct sum of `F` over any system of representatives: a
family of simple objects, pairwise non-isomorphic, containing an isomorphic copy of every
simple object. -/
theorem SimpleClass.nonempty_biproduct_out_iso {ι : Type w} (S : ι → C) [∀ i, Simple (S i)]
    (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hsurj : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i))
    (F : C → C) (hF : ∀ X Y : C, Nonempty (X ≅ Y) → Nonempty (F X ≅ F Y))
    [HasBiproduct fun a : SimpleClass C => F a.out] [HasBiproduct fun i => F (S i)] :
    Nonempty ((⨁ fun a : SimpleClass C => F a.out) ≅ ⨁ fun i => F (S i)) :=
  ⟨(biproduct.whiskerEquiv (f := fun i => F (S i)) (g := fun a : SimpleClass C => F a.out)
    (SimpleClass.equivOfComplete S hinj hsurj)
    fun i => (hF _ _ (SimpleClass.nonempty_out_mk_iso (S i))).some).symm⟩

end Biproduct

section Dual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Isomorphic objects have isomorphic tensor products with their right duals, whichever
right duals are taken. -/
theorem nonempty_tensor_dual_iso_of_iso {X Y X' Y' : C} [ExactPairing X X'] [ExactPairing Y Y']
    (h : Nonempty (X ≅ Y)) : Nonempty (X ⊗ X' ≅ Y ⊗ Y') := by
  obtain ⟨e⟩ := h
  exact ⟨e ⊗ᵢ rightDualIso (inferInstance : ExactPairing X X') (exactPairingCongrLeft e)⟩

end Dual

end TensorCat
