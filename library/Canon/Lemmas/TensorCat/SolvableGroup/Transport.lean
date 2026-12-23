import Canon.TensorCat.Functor
import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.TensorCat.FusionCoeffValues
import Mathlib.CategoryTheory.Monoidal.Skeleton

/-!
# The group of invertible objects along tensor equivalences

The group of isomorphism classes of invertible objects of a monoidal category `A` is
`(Skeleton A)ˣ`, the group of units of Mathlib's monoid of isomorphism classes of objects.

* `TensorCat.nonempty_mulEquiv_units_skeleton`: tensor equivalent categories have isomorphic
  groups of classes of invertible objects.
* `TensorCat.subsingleton_units_skeleton_of_isTensorEquivalent_fgModuleCat`: a category
  tensor equivalent to the vector spaces has no invertible object other than the unit.
-/

universe w v v₂ u₁ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

variable (k : Type w) [Field k]

/-- Tensor equivalent categories have isomorphic groups of classes of
invertible objects. -/
theorem nonempty_mulEquiv_units_skeleton {A : Type u₁} [Category.{v} A] [Preadditive A]
    [Linear k A] [MonoidalCategory A] {B : Type u₂} [Category.{v₂} B] [Preadditive B]
    [Linear k B] [MonoidalCategory B] (e : IsTensorEquivalent k A B) :
    Nonempty ((Skeleton A)ˣ ≃* (Skeleton B)ˣ) := by
  obtain ⟨F, _, -, _⟩ := e
  have : F.asEquivalence.functor.Monoidal := inferInstanceAs F.Monoidal
  exact ⟨Units.mapEquiv (Skeleton.mulEquiv F.asEquivalence)⟩

/-- In a category tensor equivalent to the vector spaces every
invertible object is isomorphic to the unit object. -/
theorem subsingleton_units_skeleton_of_isTensorEquivalent_fgModuleCat {A : Type u₁}
    [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
    (e : IsTensorEquivalent k A (FGModuleCat.{w} k)) : Subsingleton (Skeleton A)ˣ := by
  obtain ⟨F, _, -, _⟩ := e
  suffices h : ∀ u : (Skeleton A)ˣ, u = 1 from ⟨fun a b => by rw [h a, h b]⟩
  intro u
  obtain ⟨X, hX⟩ := Quotient.exists_rep (u : Skeleton A)
  change toSkeleton X = (u : Skeleton A) at hX
  have hu : IsUnit (toSkeleton X) := by
    rw [hX]
    exact u.isUnit
  obtain ⟨Y, ⟨e₁⟩, ⟨e₂⟩⟩ := (isUnit_toSkeleton_iff X).1 hu
  have := fgModuleCat_simple_unit k
  have hs : Simple (F.obj X) := simple_of_tensorIso_unit (Y := F.obj Y)
    (Functor.Monoidal.μIso F X Y ≪≫ F.mapIso e₁ ≪≫ (Functor.Monoidal.εIso F).symm)
    (Functor.Monoidal.μIso F Y X ≪≫ F.mapIso e₂ ≪≫ (Functor.Monoidal.εIso F).symm)
  obtain ⟨i⟩ := fgModuleCat_simple_iso_unit k (F.obj X)
  have j : X ≅ 𝟙_ A := F.preimageIso (i ≪≫ Functor.Monoidal.εIso F)
  refine Units.ext ?_
  rw [← hX]
  exact Quotient.sound ⟨j⟩

end TensorCat
