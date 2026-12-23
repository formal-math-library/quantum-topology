/-
The constant functor from the decorated cobordisms to the unit of graded vector spaces.
-/
import Canon.CGP.CobordismFunctor
import Canon.Lemmas.Published5.DegreeZero

/-!
# The constant theory

The constant functor from the category of decorated cobordisms to the unit of graded vector spaces,
the field in degree `0`.

## Main results

* `Published5.UnitTheory.isMonoidalCobordismFunctor`: it is a monoidal functor.
* `Published5.UnitTheory.leftUnitor_comp_id`: the exchange of two surfaces acts as the signed
  braiding.
* `Published5.UnitTheory.isFiniteDimensional`: its values are finite dimensional.
* `Published5.UnitTheory.leftUnitor_one`: the product of `1` and `1` is `1`.
* `Published5.UnitTheory.sum_spread`: the sum of the multidegree `(n - 1, -1, …, -1)` is `0`.
-/

open BordismB CGP CategoryTheory GradedObject.Monoidal MonoidalCategory

open scoped TensorProduct

universe u

noncomputable section

namespace Published5.UnitTheory

/-- The constant functor at the unit is monoidal. -/
theorem isMonoidalCobordismFunctor (r : ℕ) [NeZero r] (C : Type*) [Category C]
    [MonoidalCategory C] : IsMonoidalCobordismFunctor (r := r) (fun _ => 𝟙_ C)
      (fun _ => 𝟙 (𝟙_ C)) (fun _ _ => λ_ (𝟙_ C)) (Iso.refl (𝟙_ C)) where
  map_congr _ _ _ := rfl
  map_id _ _ _ := rfl
  map_comp _ _ _ _ := (Category.comp_id _).symm
  μ_natural _ _ _ _ := by simp
  associativity _ _ _ _ _ := by simp [unitors_equal]
  left_unitality _ _ _ := by simp
  right_unitality _ _ _ := by simp [unitors_equal]

variable (K : Type u) [Field K]

/-- The unit of graded vector spaces: the field in degree `0`. -/
abbrev unit : GradedObject ℤ (ModuleCat.{u} K) := 𝟙_ _

/-- The exchange of two surfaces acts as the signed braiding in the constant theory. -/
theorem leftUnitor_comp_id (r : ℕ) :
    (λ_ (unit K)).hom ≫ 𝟙 (unit K) = signedBraiding r (unit K) (unit K) ≫ (λ_ (unit K)).hom := by
  rw [Category.comp_id, signedBraiding_of_subsingleton r subsingleton_tensorUnit,
    braiding_leftUnitor, unitors_equal]

/-- The part of degree `0` of the unit of graded vector spaces is finite dimensional. -/
theorem finite_zero : Module.Finite K (unit K 0) :=
  Module.Finite.equiv (M := K) (tensorUnit₀ (I := ℤ) (C := ModuleCat.{u} K)).toLinearEquiv.symm

/-- The unit of graded vector spaces is finite dimensional. -/
theorem isFiniteDimensional : GradedObject.isFiniteDimensional ℤ K (unit K) :=
  isFiniteDimensional_of_subsingleton subsingleton_tensorUnit (finite_zero K)

/-- The element `1` of the unit of graded vector spaces. -/
def one : unit K 0 :=
  (tensorUnit₀ (I := ℤ) (C := ModuleCat.{u} K)).inv.hom (1 : K)

/-- The element `1` of the unit is not zero. -/
theorem one_ne_zero : one K ≠ 0 := fun h =>
  _root_.one_ne_zero (α := K) ((map_eq_zero_iff _
    (tensorUnit₀ (I := ℤ) (C := ModuleCat.{u} K)).toLinearEquiv.symm.injective).1 h)

/-- The product of `1` and `1` is `1`. -/
theorem leftUnitor_one : ((λ_ (unit K)).hom 0).hom
    ((ιTensorObj (unit K) (unit K) 0 0 0 (add_zero 0)).hom (one K ⊗ₜ[K] one K)) = one K :=
  congrArg (fun f : unit K 0 ⟶ unit K 0 => f.hom (one K)) (congrFun (λ_ (unit K)).inv_hom_id 0)

/-- The family `(n - 1, -1, …, -1)` of `n` integers. -/
def spread (n : ℕ) (i : Fin n) : ℤ :=
  if i.val = 0 then n - 1 else -1

/-- The sum of the family `(n - 1, -1, …, -1)` is `0`. -/
theorem sum_spread (n : ℕ) : ∑ i, spread n i = 0 := by
  cases n with
  | zero => rfl
  | succ n => simp [spread, Fin.sum_univ_succ]

end Published5.UnitTheory
