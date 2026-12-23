/-
Fusion categories all of whose fusion subcategories are solvable.
-/
import Canon.Lemmas.DrinfeldCenter.Factorization
import Canon.Lemmas.Ostrik.Morita
import Canon.Lemmas.TensorCat.NilpotentSubcategory
import Canon.Lemmas.TensorCat.SolvableExtension

/-!
# Hereditarily solvable categories

A linear monoidal category is hereditarily solvable (`TensorCat.IsHereditarilySolvable`) when
the full subcategory on every class of objects that contains the unit object and is closed
under tensor products, retracts and direct sums of two objects is solvable. In a fusion
category these classes are the fusion subcategories.

* `TensorCat.IsHereditarilySolvable.isSolvable_of_fullyFaithful`,
  `TensorCat.IsHereditarilySolvable.of_fullyFaithful`: a fusion category with a fully faithful
  linear monoidal functor to a hereditarily solvable category is solvable, and hereditarily
  solvable.
* `TensorCat.IsHereditarilySolvable.of_grading`: a fusion category graded by a finite solvable
  group whose component of degree `1` is hereditarily solvable is hereditarily solvable.
* `TensorCat.IsHereditarilySolvable.of_isTensorEquivalent_vec`: a solvable category tensor
  equivalent to the vector spaces is hereditarily solvable.
-/

universe w v u u₂ x

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

/-- Every fusion subcategory of `D` (the full subcategory on a class of objects that contains
the unit object and is closed under tensor products, retracts and direct sums of two objects)
is solvable. -/
def IsHereditarilySolvable (k : Type w) [Field k] (D : Type u) [Category.{v} D] [Preadditive D]
    [Linear k D] [MonoidalCategory D] : Prop :=
  ∀ (Q : ObjectProperty D) [IsThickMonoidal Q], IsSolvable k Q.FullSubcategory

variable (k : Type w) [Field k] [IsAlgClosed k]

/-- A fusion category with a fully faithful linear monoidal functor to a category all of whose
fusion subcategories are solvable is solvable: it is tensor equivalent to the essential image
of the functor. -/
theorem IsHereditarilySolvable.isSolvable_of_fullyFaithful {X : Type u₂} [Category.{v} X]
    [Preadditive X] [Linear k X] [MonoidalCategory X] [IsFusion k X] {D : Type u}
    [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    (h : IsHereditarilySolvable k D) (F : X ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k]
    [F.Full] [F.Faithful] : IsSolvable k X := by
  have hbi : HasFiniteBiproducts X := IsLocallyFinite.hasFiniteBiproducts k X
  have hic : IsIdempotentComplete X := by
    let := IsLocallyFinite.toAbelian k X
    infer_instance
  have hbin : HasBinaryBiproducts X := hasBinaryBiproducts_of_finite_biproducts X
  have hQ : IsThickMonoidal F.essImage := isThickMonoidal_essImage F
  exact IsSolvable.of_isTensorEquivalent' k (h F.essImage)
    (SubcategoryLift.isTensorEquivalent F.essImage F (fun Y => F.obj_mem_essImage Y)
      (fun Y hY => hY))

/-- Hereditary solvability passes to the source of a fully faithful linear monoidal functor
from a fusion category. -/
theorem IsHereditarilySolvable.of_fullyFaithful {X : Type u₂} [Category.{v} X]
    [Preadditive X] [Linear k X] [MonoidalCategory X] [IsFusion k X] {D : Type u}
    [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    (h : IsHereditarilySolvable k D) (F : X ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k]
    [F.Full] [F.Faithful] : IsHereditarilySolvable k X := by
  intro Q hQ
  have : IsFusion k Q.FullSubcategory := IsThickMonoidal.isFusion_fullSubcategory k Q
  exact h.isSolvable_of_fullyFaithful k (Q.ι ⋙ F)

/-- A fusion category graded by a finite solvable group is hereditarily solvable as soon as
its component of degree `1` is: a fusion subcategory is graded by a subgroup, with component
of degree `1` a fusion subcategory of the component. -/
theorem IsHereditarilySolvable.of_grading [CharZero k] {G : Type x} [Group G] [Finite G]
    (hG : Group.IsSolvable G) {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [IsFusion k C] (γ : Grading G C)
    (h : IsHereditarilySolvable k (γ.component 1).FullSubcategory) :
    IsHereditarilySolvable k C := by
  intro P hP
  have : IsFusion k P.FullSubcategory := IsThickMonoidal.isFusion_fullSubcategory k P
  have h1 : ¬ IsZero (𝟙_ C) := by
    have := IsFusion.simple_unit k C
    exact Simple.not_isZero _
  obtain ⟨H, γ', P', hP', -, he⟩ := γ.exists_restrict_of_isThickMonoidal h1
    (fun X Y hX hY => not_isZero_tensor_of_isFusion k hX hY) P
    (IsTensorEquivalent.refl (k := k) (C := (γ.component 1).FullSubcategory))
  have hH : Group.IsSolvable H := inferInstance
  exact IsSolvable.of_grading k hH γ' (IsSolvable.of_isTensorEquivalent' k (h P') he.symm)

/-- A solvable category tensor equivalent to the vector spaces is hereditarily solvable: its
only fusion subcategory is the whole category. -/
theorem IsHereditarilySolvable.of_isTensorEquivalent_vec {A : Type u} [Category.{v} A]
    [Preadditive A] [Linear k A] [MonoidalCategory A] (hA : IsSolvable k A)
    (h : IsTensorEquivalent k A (FGModuleCat.{w} k)) : IsHereditarilySolvable k A := by
  intro P hP
  exact IsSolvable.of_isTensorEquivalent' k hA
    (isTensorEquivalent_fullSubcategory_of_forall P
      (IsThickMonoidal.prop_of_isTensorEquivalent_vec P h)).symm

end TensorCat
