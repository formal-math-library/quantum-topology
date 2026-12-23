/-
The two presentations of the split Grothendieck group of an additive category with shifts.
-/
import Canon.Lemmas.CategoryTheory.GradedSplitGrothendieck
import Canon.Lemmas.KTheory.Shift

/-!
# The split Grothendieck group of a category with shifts, presented in two ways

Let `C` be an additive category with additive shift functors `⟦n⟧`, `n ∈ ℤ`.  The group
`KTheory.SplitK0 C` has one generator over `ℤ` for each object and one relation for each
decomposition into a biproduct; the Laurent polynomials act on it through the shifts
(`KTheory.SplitK0.laurentAction`).  The module `CategoryTheory.GradedSplitGrothendieckGroup C` has
one generator over the Laurent polynomials for each object, and the relations identify in addition
the class of a shifted object with a power of the variable times the class of the object.  The two
modules are the same.

## Main results

* `SharedLemmasB.GradedSplitK0.equiv`: the isomorphism of modules over the Laurent polynomials.
* `SharedLemmasB.GradedSplitK0.existsUnique_linearEquiv`: it is the only linear isomorphism that
  sends the class of every object to its class.
* `SharedLemmasB.GradedSplitK0.of_eq_of_iff`: two objects have the same class over the Laurent
  polynomials exactly when they become isomorphic after adding a common summand.
-/

open CategoryTheory CategoryTheory.Limits KTheory
open scoped LaurentPolynomial

universe v u

namespace SharedLemmasB.GradedSplitK0

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable (C : Type u) [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]

/-- The linear map from the module with generators over the Laurent polynomials to the group with
generators over the integers; it keeps the classes of the objects. -/
noncomputable def toSplitK0 : GradedSplitGrothendieckGroup C →ₗ[ℤ[T;T⁻¹]] SplitK0 C :=
  GradedSplitGrothendieckGroup.lift SplitK0.of (fun _ _ _ e => SplitK0.of_eq_add_of_iso e)
    fun f s => (SplitK0.T_smul_of s f).symm

/-- The homomorphism in the other direction; it keeps the classes of the objects as well. -/
noncomputable def ofSplitK0 : SplitK0 C →+ GradedSplitGrothendieckGroup C :=
  SplitK0.lift GradedSplitGrothendieckGroup.of
    fun _ _ _ ⟨e⟩ => GradedSplitGrothendieckGroup.of_eq_add_of_iso e

variable {C}

/-- The linear map sends the class of an object to its class. -/
@[simp]
theorem toSplitK0_of (f : C) : toSplitK0 C (GradedSplitGrothendieckGroup.of f) = SplitK0.of f :=
  GradedSplitGrothendieckGroup.lift_of _ _ _ f

omit [∀ n : ℤ, (shiftFunctor C n).Additive] in
/-- The homomorphism in the other direction sends the class of an object to its class. -/
@[simp]
theorem ofSplitK0_of (f : C) : ofSplitK0 C (SplitK0.of f) = GradedSplitGrothendieckGroup.of f :=
  SplitK0.lift_of _ _ f

variable (C)

/-- The two presentations of the split Grothendieck group of an additive category with shifts give
isomorphic modules over the Laurent polynomials. -/
noncomputable def equiv : GradedSplitGrothendieckGroup C ≃ₗ[ℤ[T;T⁻¹]] SplitK0 C where
  __ := toSplitK0 C
  invFun := ofSplitK0 C
  left_inv x := by
    have h : (ofSplitK0 C).comp (toSplitK0 C).toAddMonoidHom = AddMonoidHom.id _ :=
      AddMonoidHom.eq_of_eqOn_dense GradedSplitGrothendieckGroup.closure_range_of
        (by rintro _ ⟨f, rfl⟩; simp)
    exact DFunLike.congr_fun h x
  right_inv x := by
    have h : (toSplitK0 C).toAddMonoidHom.comp (ofSplitK0 C) = AddMonoidHom.id _ :=
      SplitK0.hom_ext fun f => by simp
    exact DFunLike.congr_fun h x

variable {C}

/-- The isomorphism of the two presentations sends the class of an object to its class. -/
@[simp]
theorem equiv_of (f : C) : equiv C (GradedSplitGrothendieckGroup.of f) = SplitK0.of f :=
  toSplitK0_of f

variable (C) in
/-- There is exactly one isomorphism of modules over the Laurent polynomials between the two
presentations that sends the class of every object to its class. -/
theorem existsUnique_linearEquiv :
    ∃! e : GradedSplitGrothendieckGroup C ≃ₗ[ℤ[T;T⁻¹]] SplitK0 C,
      ∀ f : C, e (GradedSplitGrothendieckGroup.of f) = SplitK0.of f :=
  ⟨equiv C, equiv_of, fun _ he => LinearEquiv.toLinearMap_injective
    (GradedSplitGrothendieckGroup.linearMap_ext fun f => (he f).trans (equiv_of f).symm)⟩

/-- Two objects have the same class over the Laurent polynomials exactly when they become
isomorphic after adding a common summand: the relations for the shifts identify no further
objects. -/
theorem of_eq_of_iff {f g : C} :
    (GradedSplitGrothendieckGroup.of f = GradedSplitGrothendieckGroup.of g) ↔
      ∃ h : C, Nonempty (f ⊞ h ≅ g ⊞ h) := by
  rw [← (equiv C).injective.eq_iff, equiv_of, equiv_of, SplitK0.of_eq_of_iff]

end SharedLemmasB.GradedSplitK0
