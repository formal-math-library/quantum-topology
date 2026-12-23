import Canon.Lemmas.TensorCat.ModuleSubcategory
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Vector spaces of dimension at most one

The full subcategory of vector spaces over a field `k` on the spaces of dimension at most one
is a `k`-linear category with finite-dimensional morphism spaces in which every object is zero
or simple, yet it is not abelian: the one-dimensional space has no direct sum with itself.
-/

universe u

open CategoryTheory CategoryTheory.Limits

namespace TensorCat.ModuleSub

variable (k : Type u) [Field k]

/-- The property of vector spaces of being finite-dimensional of dimension at most one. -/
def dimLEOne : ObjectProperty (ModuleCat.{u} k) :=
  fun V => Module.Finite k V ∧ Module.finrank k V ≤ 1

/-- Dimension at most one passes to subspaces and quotients. -/
theorem dimLEOne_isSubquotientClosed : IsSubquotientClosed (dimLEOne k) where
  zero := ⟨inferInstanceAs (Module.Finite k PUnit), by
    show Module.finrank k PUnit ≤ 1
    rw [Module.finrank_zero_of_subsingleton]
    exact zero_le_one⟩
  sub := fun M hM N => by
    have := hM.1
    exact ⟨inferInstanceAs (Module.Finite k N), (Submodule.finrank_le N).trans hM.2⟩
  quot := fun M hM N => by
    have := hM.1
    exact ⟨inferInstanceAs (Module.Finite k (M ⧸ N)), (Submodule.finrank_quotient_le N).trans hM.2⟩

/-- The line `k`, as an object of the category of spaces of dimension at most one. -/
def dimLEOneLine : (dimLEOne k).FullSubcategory :=
  ⟨ModuleCat.of k k, ⟨inferInstanceAs (Module.Finite k k), by
    show Module.finrank k k ≤ 1
    simp⟩⟩

/-- Morphism spaces between spaces of dimension at most one are finite-dimensional. -/
theorem dimLEOne_finite_hom (X Y : (dimLEOne k).FullSubcategory) : Module.Finite k (X ⟶ Y) := by
  have := X.property.1
  have := Y.property.1
  have h1 : Module.Finite k (X.obj →ₗ[k] Y.obj) := inferInstance
  have h2 : Module.Finite k (X.obj ⟶ Y.obj) := h1.equiv ModuleCat.homLinearEquiv.symm
  exact h2.equiv InducedCategory.homLinearEquiv.symm

/-- Every space of dimension at most one has finite length. -/
theorem dimLEOne_isFiniteLength (X : (dimLEOne k).FullSubcategory) : IsFiniteLength k X.obj := by
  have := X.property.1
  exact isFiniteLength_iff_isNoetherian_isArtinian.2 ⟨inferInstance, inferInstance⟩

/-- An object of the category of spaces of dimension at most one is zero or simple. -/
theorem dimLEOne_isZero_or_simple (X : (dimLEOne k).FullSubcategory) : IsZero X ∨ Simple X := by
  have hfin := X.property.1
  rcases Nat.lt_or_ge (Module.finrank k X.obj) 1 with h | h
  · left
    rw [isZero_iff_subsingleton]
    exact (Module.finrank_zero_iff (R := k) (M := X.obj)).1 (by omega)
  · right
    have h1 : Module.finrank k X.obj = 1 := le_antisymm X.property.2 h
    have : IsSimpleModule k X.obj :=
      (isSimpleModule_iff ..).mpr (is_simple_module_of_finrank_eq_one h1)
    exact simple_of_isSimpleModule (dimLEOne_isSubquotientClosed k) X

/-- The line has no direct sum with itself among the spaces of dimension at most one. -/
theorem dimLEOne_not_hasBinaryBiproduct :
    ¬ HasBinaryBiproduct (dimLEOneLine k) (dimLEOneLine k) := by
  intro h
  let L := dimLEOneLine k
  have hfin := (L ⊞ L).property.1
  have hB : Module.finrank k (L ⊞ L).obj ≤ 1 := (L ⊞ L).property.2
  let φ : (L ⊞ L).obj →ₗ[k] k × k :=
    LinearMap.prod (biprod.fst : L ⊞ L ⟶ L).hom.hom (biprod.snd : L ⊞ L ⟶ L).hom.hom
  have hsurj : Function.Surjective φ := by
    rintro ⟨a, b⟩
    refine ⟨(biprod.inl : L ⟶ L ⊞ L).hom.hom a + (biprod.inr : L ⟶ L ⊞ L).hom.hom b, ?_⟩
    have h1 := congrArg (fun t : L ⟶ L => t.hom.hom a) (biprod.inl_fst (X := L) (Y := L))
    have h2 := congrArg (fun t : L ⟶ L => t.hom.hom a) (biprod.inl_snd (X := L) (Y := L))
    have h3 := congrArg (fun t : L ⟶ L => t.hom.hom b) (biprod.inr_fst (X := L) (Y := L))
    have h4 := congrArg (fun t : L ⟶ L => t.hom.hom b) (biprod.inr_snd (X := L) (Y := L))
    have e1 : (biprod.fst : L ⊞ L ⟶ L).hom.hom ((biprod.inl : L ⟶ L ⊞ L).hom.hom a) = a := h1
    have e2 : (biprod.snd : L ⊞ L ⟶ L).hom.hom ((biprod.inl : L ⟶ L ⊞ L).hom.hom a) = 0 := h2
    have e3 : (biprod.fst : L ⊞ L ⟶ L).hom.hom ((biprod.inr : L ⟶ L ⊞ L).hom.hom b) = 0 := h3
    have e4 : (biprod.snd : L ⊞ L ⟶ L).hom.hom ((biprod.inr : L ⟶ L ⊞ L).hom.hom b) = b := h4
    rw [map_add]
    refine Prod.ext ?_ ?_
    · show (biprod.fst : L ⊞ L ⟶ L).hom.hom ((biprod.inl : L ⟶ L ⊞ L).hom.hom a) +
        (biprod.fst : L ⊞ L ⟶ L).hom.hom ((biprod.inr : L ⟶ L ⊞ L).hom.hom b) = a
      rw [e1, e3]
      exact add_zero a
    · show (biprod.snd : L ⊞ L ⟶ L).hom.hom ((biprod.inl : L ⟶ L ⊞ L).hom.hom a) +
        (biprod.snd : L ⊞ L ⟶ L).hom.hom ((biprod.inr : L ⟶ L ⊞ L).hom.hom b) = b
      rw [e2, e4]
      exact zero_add b
  have h2 : Module.finrank k (k × k) ≤ Module.finrank k (L ⊞ L).obj :=
    LinearMap.finrank_le_finrank_of_surjective hsurj
  have h3 : Module.finrank k (k × k) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  omega

/-- The category of spaces of dimension at most one does not have binary direct sums. -/
theorem dimLEOne_not_hasBinaryBiproducts : ¬ HasBinaryBiproducts (dimLEOne k).FullSubcategory :=
  fun h => dimLEOne_not_hasBinaryBiproduct k (h.has_binary_biproduct _ _)

end TensorCat.ModuleSub
