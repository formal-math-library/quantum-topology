/-
The equivalence with families of vector spaces given by a complete orthogonal family.
-/
import Canon.Lemmas.Semisimple.HomFamily
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.CategoryTheory.Equivalence

/-!
# A complete orthogonal family gives an equivalence with families of vector spaces

Let `X : I → C` be a finite Hom-orthogonal family with scalar endomorphisms in a linear category
with finite biproducts, every object being a finite direct sum of members. A functor isomorphic
to `Z ↦ (X i ⟶ Z)_i` is an equivalence, and it carries the sum of `n i` copies of the `X i` to
any family of spaces of dimensions `n`.

## Main statements

* `CategoryTheory.Semisimple.isEquivalence_of_homFamily`: the equivalence.
* `CategoryTheory.Semisimple.nonempty_obj_biproduct_iso`: the quasi-inverse on objects.
-/

open CategoryTheory Limits Module

namespace CategoryTheory.Semisimple

universe v u w

variable {k : Type} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {I : Type w} [Fintype I] {X : I → C} (F : C ⥤ (I → FGModuleCat.{v} k))
  (e : ∀ Z i, (F.obj Z i) ≃ₗ[k] (X i ⟶ Z))

include e in
/-- The functor `Z ↦ (X i ⟶ Z)_i` takes the sum of `n i` copies of the `X i` to every family of
spaces of dimensions `n`. -/
theorem nonempty_obj_biproduct_iso [HasFiniteBiproducts C] (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) (h0 : ∀ i, 𝟙 (X i) ≠ 0)
    (W : I → FGModuleCat.{v} k) (n : I → ℕ) (hn : ∀ i, finrank k (W i) = n i) :
    Nonempty (F.obj (⨁ fun t : (Σ j, Fin (n j)) => X t.1) ≅ W) := by
  have h : ∀ i, finrank k (F.obj (⨁ fun t : (Σ j, Fin (n j)) => X t.1) i) = finrank k (W i) :=
    fun i => by rw [(e _ i).finrank_eq, finrank_hom_biproduct o hs h0, hn]
  exact ⟨CategoryTheory.Pi.isoMk fun i => (LinearEquiv.ofFinrankEq _ _ (h i)).toFGModuleCatIso⟩

variable (he : ∀ {Z W : C} (f : Z ⟶ W) i (u : F.obj Z i),
  e W i ((F.map f i).hom.hom u) = e Z i u ≫ f)

include he in
/-- A functor isomorphic to `Z ↦ (X i ⟶ Z)_i` is an equivalence when the family is complete,
orthogonal and has scalar endomorphisms. -/
theorem isEquivalence_of_homFamily [HasFiniteBiproducts C] (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) (h0 : ∀ i, 𝟙 (X i) ≠ 0)
    (hd : ∀ Z, Nonempty (Decomposition X Z)) : F.IsEquivalence where
  faithful := ⟨fun {Z W f g} hfg => (hd Z).some.hom_ext fun i u => by
    have h := he f i ((e Z i).symm u)
    rw [hfg, he g i, LinearEquiv.apply_symm_apply] at h
    exact h.symm⟩
  full := ⟨fun {Z W} g => by
    obtain ⟨f, hf⟩ := (hd Z).some.exists_comp_eq o hs fun i =>
      (e W i).toLinearMap ∘ₗ (g i).hom.hom ∘ₗ (e Z i).symm.toLinearMap
    refine ⟨f, funext fun i => FGModuleCat.hom_ext (LinearMap.ext fun u => (e W i).injective ?_)⟩
    rw [he, hf]
    simp⟩
  essSurj := ⟨fun W => ⟨_, nonempty_obj_biproduct_iso F e o hs h0 W _ fun _ => rfl⟩⟩

end CategoryTheory.Semisimple
