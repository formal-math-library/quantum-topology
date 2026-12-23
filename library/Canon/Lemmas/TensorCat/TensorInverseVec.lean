/-
Tensor inverses among finite-dimensional vector spaces and group representations.
-/
import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.TensorCat.Vec
import Mathlib.RepresentationTheory.FDRep

/-!
# Tensor inverses of vector spaces and of representations

In Mathlib's terms alone: a finite-dimensional vector space, or a finite-dimensional
representation of a group, has a two-sided inverse for the tensor product (up to isomorphism)
exactly when it has dimension one.

* `TensorCat.fgModuleCat_exists_tensorInverse_iff`: the case of vector spaces. The dimension
  is multiplicative, and a line is isomorphic to the unit object.
* `TensorCat.fdRep_exists_tensorInverse_iff`: the case of representations. The inverse of a
  one-dimensional representation is its dual; the evaluation and coevaluation are
  isomorphisms because they are so after forgetting the action.
* `TensorCat.fdRep_simple_of_finrank_eq_one`: a one-dimensional representation is simple.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory Module

universe v u

variable {k : Type u} [Field k]

/-- A finite-dimensional vector space with a right tensor inverse has dimension one. -/
theorem fgModuleCat_finrank_eq_one_of_tensorIso {V W : FGModuleCat.{u} k}
    (e : V ⊗ W ≅ 𝟙_ (FGModuleCat.{u} k)) : finrank k V = 1 := by
  have h : finrank k (V ⊗ W : FGModuleCat.{u} k) = finrank k (𝟙_ (FGModuleCat.{u} k)) :=
    LinearEquiv.finrank_eq (FGModuleCat.isoToLinearEquiv e)
  have h₁ : finrank k (V ⊗ W : FGModuleCat.{u} k) = finrank k V * finrank k W :=
    Module.finrank_tensorProduct
  have h₂ : finrank k (𝟙_ (FGModuleCat.{u} k)) = 1 := Module.finrank_self k
  rw [h₁, h₂] at h
  exact Nat.eq_one_of_mul_eq_one_right h

/-- A one-dimensional vector space is isomorphic to the unit object. -/
theorem fgModuleCat_nonempty_iso_tensorUnit_of_finrank_eq_one {V : FGModuleCat.{u} k}
    (h : finrank k V = 1) : Nonempty (V ≅ 𝟙_ (FGModuleCat.{u} k)) := by
  have := fgModuleCat_simple_of_finrank_eq_one h
  exact fgModuleCat_simple_iso V

/-- A finite-dimensional vector space has a two-sided tensor inverse exactly when it has
dimension one. -/
theorem fgModuleCat_exists_tensorInverse_iff (V : FGModuleCat.{u} k) :
    (∃ W : FGModuleCat.{u} k, Nonempty (V ⊗ W ≅ 𝟙_ (FGModuleCat.{u} k)) ∧
      Nonempty (W ⊗ V ≅ 𝟙_ (FGModuleCat.{u} k))) ↔ finrank k V = 1 := by
  constructor
  · rintro ⟨W, ⟨e⟩, -⟩
    exact fgModuleCat_finrank_eq_one_of_tensorIso e
  · intro h
    obtain ⟨i⟩ := fgModuleCat_nonempty_iso_tensorUnit_of_finrank_eq_one h
    exact ⟨𝟙_ _, ⟨tensorIsoUnitOfIso i (λ_ _)⟩, ⟨tensorIsoUnitOfIso' i (λ_ _)⟩⟩

section FDRep

variable {G : Type v} [Group G]

/-- The functor forgetting the action of a group on a finite-dimensional representation
reflects isomorphisms. -/
theorem fdRep_forget_reflectsIsomorphisms :
    (Action.forget (FGModuleCat.{u} k) G).ReflectsIsomorphisms :=
  ⟨fun f h => by
    have : IsIso f.hom := h
    exact Action.isIso_of_hom_isIso f⟩

/-- A finite-dimensional representation of a group has a two-sided tensor inverse exactly
when it has dimension one. -/
theorem fdRep_exists_tensorInverse_iff (V : FDRep k G) :
    (∃ W : FDRep k G, Nonempty (V ⊗ W ≅ 𝟙_ (FDRep k G)) ∧ Nonempty (W ⊗ V ≅ 𝟙_ (FDRep k G))) ↔
      finrank k V = 1 := by
  constructor
  · rintro ⟨W, ⟨e⟩, -⟩
    exact fgModuleCat_finrank_eq_one_of_tensorIso
      (Functor.Monoidal.mapTensorIsoUnit (Action.forget (FGModuleCat.{u} k) G) e)
  · intro h
    have := fdRep_forget_reflectsIsomorphisms (k := k) (G := G)
    obtain ⟨Z, ⟨e₁⟩, ⟨e₂⟩⟩ := (fgModuleCat_exists_tensorInverse_iff
      ((Action.forget (FGModuleCat.{u} k) G).obj V)).2 h
    obtain ⟨hε, hη⟩ := ExactPairing.isIso_of_map_tensorIso (Action.forget (FGModuleCat.{u} k) G)
      (X := V) (Y := Vᘁ) e₁ e₂
    exact ⟨Vᘁ, ⟨(asIso (η_ V Vᘁ)).symm⟩, ⟨asIso (ε_ V Vᘁ)⟩⟩

/-- A one-dimensional representation of a group is a simple object of the category of
finite-dimensional representations. -/
theorem fdRep_simple_of_finrank_eq_one {V : FDRep k G} (h : finrank k V = 1) : Simple V := by
  have := fdRep_forget_reflectsIsomorphisms (k := k) (G := G)
  have : Simple ((Action.forget (FGModuleCat.{u} k) G).obj V) :=
    fgModuleCat_simple_of_finrank_eq_one h
  exact Functor.simple_of_simple_obj (Action.forget (FGModuleCat.{u} k) G) V

end FDRep

end TensorCat
