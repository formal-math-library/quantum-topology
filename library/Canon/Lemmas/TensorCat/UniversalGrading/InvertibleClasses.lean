/-
The classes of invertible objects in the dual description of the universal grading group.
-/
import Canon.Lemmas.TensorCat.SimpleGroup
import Canon.Lemmas.TensorCat.Subcategory
import Canon.Lemmas.TensorCat.SubcategoryCentralizer
import Canon.Lemmas.TensorCat.UniversalGrading.CharacterDual
import Canon.TensorCat.MaximalPointed

/-!
# The character group of the classes of invertible objects

* `TensorCat.centralizer_maximalPointedSubcategory_iff`: an object centralizes the maximal
  pointed subcategory exactly when it centralizes every invertible object.
* `TensorCat.exists_mulEquiv_monoidHom_unitsSkeleton`: the form of
  `TensorCat.exists_mulEquiv_monoidHom_of_degree` for the group of units of the monoid of
  isomorphism classes of objects, with the kernel given as the centralizer of the maximal
  pointed subcategory.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace TensorCat

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C] [BraidedCategory C]

/-- An object centralizes the maximal pointed subcategory exactly when it centralizes every
invertible object. -/
theorem centralizer_maximalPointedSubcategory_iff (X : C) :
    centralizer (maximalPointedSubcategory k C) X ↔ ∀ g : C, IsInvertible g → Centralize g X := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  refine ⟨fun h g hg => (h g fun P _ hP => hP _ hg).symm, fun h Y hY => ?_⟩
  have hP : IsFusionSubcategory k (centralizer fun Z : C => Z = X) :=
    IsThickMonoidal.isFusionSubcategory k _
  exact ((hY _ hP fun g hg Z hZ => hZ ▸ h g hg) X rfl).symm

/-- In a braided fusion category with trivial Müger centre over an algebraically closed field
of characteristic zero, a surjective multiplicative degree whose classes of degree `1` are those
centralizing the maximal pointed subcategory has as its group the character group of the group
of isomorphism classes of invertible objects, by the scalars of the double braidings. -/
theorem exists_mulEquiv_monoidHom_unitsSkeleton [IsAlgClosed k] [CharZero k] {U : Type*}
    [Group U] (hC : HasTrivialMugerCenter C) (d : SimpleClass C → U) (hd : Function.Surjective d)
    (hmul : ∀ (a b c : SimpleClass C) (f : c.out ⟶ a.out ⊗ b.out), f ≠ 0 → d c = d a * d b)
    (hone : ∀ a : SimpleClass C,
      d a = 1 ↔ centralizer (maximalPointedSubcategory k C) a.out) :
    ∃ e : U ≃* ((Skeleton C)ˣ →* kˣ), ∀ (a : SimpleClass C) (g : (Skeleton C)ˣ),
      ((e (d a) g : kˣ) : k) = monodromyScalar k ((fromSkeleton C).obj g.1) a.out := by
  refine exists_mulEquiv_monoidHom_of_degree hC d hd hmul
    (fun a => (hone a).trans (centralizer_maximalPointedSubcategory_iff k a.out))
    (fun x : (Skeleton C)ˣ => (fromSkeleton C).obj x.1) (fun x => ?_) (fun x y => ?_)
    (fun x ⟨e⟩ => ?_) (fun g hg => ?_)
  · refine (exists_exactPairing_isIso_iff _).2 ((isUnit_toSkeleton_iff _).1 ?_)
    rw [toSkeleton_fromSkeleton_obj]
    exact x.isUnit
  · refine Quotient.exact (s := isIsomorphicSetoid C) ?_
    change toSkeleton _ = toSkeleton _
    rw [toSkeleton_fromSkeleton_obj, Skeleton.toSkeleton_tensorObj, toSkeleton_fromSkeleton_obj,
      toSkeleton_fromSkeleton_obj, Units.val_mul]
  · refine Units.ext ?_
    rw [← toSkeleton_fromSkeleton_obj x.1]
    exact Quotient.sound ⟨e⟩
  · have hu : IsUnit (toSkeleton g) :=
      (isUnit_toSkeleton_iff g).2 ((exists_exactPairing_isIso_iff g).1 hg)
    refine ⟨hu.unit, Quotient.exact (s := isIsomorphicSetoid C) ?_⟩
    change toSkeleton g = toSkeleton _
    rw [toSkeleton_fromSkeleton_obj]
    rfl

end TensorCat
