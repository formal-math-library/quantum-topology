import Canon.DerivedGeometry.QuotientPrestack
import Canon.LanglandsStatement.StackLine

/-!
# The lines of given weight on the classifying prestack of units

The classifying prestack of the functor of units has one point over each algebra, whose
automorphisms over that algebra are the units. The line of weight `n` is the algebra itself, on
which a unit acts by its `n`-th power.

* `SatakeTheory.weightLine k n`: the line of weight `n`.
* `SatakeTheory.powerMap k m`: the `m`-th power of units, as a morphism of prestacks.
* `SatakeTheory.eq_of_iso_weightLine`: over the rational numbers lines of different weights are not
  isomorphic.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsStatement

namespace SatakeTheory

variable (k : Type u) [CommRing k]

/-- The functor of units of algebras. -/
def unitGroups : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := GrpCat.of Rˣ
  map f := GrpCat.ofHom (Units.map f.hom.toRingHom.toMonoidHom)
  map_id R := by ext; rfl
  map_comp f g := by ext; rfl

/-- The classifying prestack of units. -/
abbrev unitPrestack : ClassicalPrestack k :=
  ClassicalPrestack.classifying (unitGroups k)

variable {k}

/-- The unit of a morphism of points. -/
def unitOf {a b : (unitPrestack k).obj} (f : a ⟶ b) : ((unitPrestack k).p.obj b)ˣ :=
  (show ActedFunctor.QuotientPoint.Hom a b from f).elem

theorem unitOf_id (a : (unitPrestack k).obj) : unitOf (𝟙 a) = 1 := rfl

theorem unitOf_comp {a b c : (unitPrestack k).obj} (f : a ⟶ b) (g : b ⟶ c) :
    unitOf (f ≫ g) =
      unitOf g * Units.map ((unitPrestack k).p.map g).hom.toRingHom.toMonoidHom (unitOf f) :=
  rfl

/-- The automorphism of a point given by a unit of its algebra. -/
def scaling {a : (unitPrestack k).obj} (t : ((unitPrestack k).p.obj a)ˣ) : a ⟶ a :=
  (⟨𝟙 _, t, rfl⟩ : ActedFunctor.QuotientPoint.Hom a a)

theorem unitOf_scaling {a : (unitPrestack k).obj} (t : ((unitPrestack k).p.obj a)ˣ) :
    unitOf (scaling t) = t := rfl

theorem map_scaling {a : (unitPrestack k).obj} (t : ((unitPrestack k).p.obj a)ˣ) :
    (unitPrestack k).p.map (scaling t) = 𝟙 _ := rfl

variable (k) in
/-- The line of weight `n`: the algebra of each point, on which a unit acts by its `n`-th power. -/
def weightLine (n : ℤ) : StackLine (unitPrestack k) where
  module a := ModuleCat.of _ ((unitPrestack k).p.obj a)
  invertible a := inferInstanceAs (Module.Invertible _ ((unitPrestack k).p.obj a))
  map {a b} f := (AddMonoidHom.mulLeft ((unitOf f ^ n : ((unitPrestack k).p.obj b)ˣ) :
    (unitPrestack k).p.obj b)).comp ((unitPrestack k).p.map f).hom.toRingHom.toAddMonoidHom
  map_smul {a b} f r x := by
    let x' : (unitPrestack k).p.obj a := x
    change _ * ((unitPrestack k).p.map f).hom (r * x') = ((unitPrestack k).p.map f).hom r *
      (_ * ((unitPrestack k).p.map f).hom x')
    rw [map_mul, mul_left_comm]
  span_range_map {a b} f := by
    refine Submodule.eq_top_iff'.2 fun y => ?_
    let y' : (unitPrestack k).p.obj b := y
    have h : ((unitOf f ^ n : ((unitPrestack k).p.obj b)ˣ) : (unitPrestack k).p.obj b) *
        ((unitPrestack k).p.map f).hom 1 = ((unitOf f ^ n : ((unitPrestack k).p.obj b)ˣ) :
          (unitPrestack k).p.obj b) := by rw [map_one, mul_one]
    have hy : y' = (y' * ((unitOf f ^ n)⁻¹ : ((unitPrestack k).p.obj b)ˣ)) *
        ((unitOf f ^ n : ((unitPrestack k).p.obj b)ˣ) : (unitPrestack k).p.obj b) := by
      rw [Units.inv_mul_cancel_right]
    change y' ∈ _
    rw [hy]
    exact Submodule.smul_mem _ (y' * ((unitOf f ^ n)⁻¹ : ((unitPrestack k).p.obj b)ˣ))
      (Submodule.subset_span ⟨(1 : (unitPrestack k).p.obj a), h⟩)
  map_id a x := by
    let x' : (unitPrestack k).p.obj a := x
    change ((1 ^ n : ((unitPrestack k).p.obj a)ˣ) : (unitPrestack k).p.obj a) *
      ((unitPrestack k).p.map (𝟙 a)).hom x' = x'
    rw [one_zpow, Units.val_one, one_mul, CategoryTheory.Functor.map_id]
    rfl
  map_comp {a b c} f g x := by
    let x' : (unitPrestack k).p.obj a := x
    change ((unitOf (f ≫ g) ^ n : ((unitPrestack k).p.obj c)ˣ) : (unitPrestack k).p.obj c) *
        ((unitPrestack k).p.map (f ≫ g)).hom x' =
      ((unitOf g ^ n : ((unitPrestack k).p.obj c)ˣ) : (unitPrestack k).p.obj c) *
        ((unitPrestack k).p.map g).hom (((unitOf f ^ n : ((unitPrestack k).p.obj b)ˣ) :
          (unitPrestack k).p.obj b) * ((unitPrestack k).p.map f).hom x')
    rw [unitOf_comp, mul_zpow, ← map_zpow, Units.val_mul, map_mul, mul_assoc, Functor.map_comp]
    rfl

/-- A unit acts on the line of weight `n` by its `n`-th power. -/
theorem weightLine_map_scaling (n : ℤ) {a : (unitPrestack k).obj}
    (t : ((unitPrestack k).p.obj a)ˣ) (x : (unitPrestack k).p.obj a) :
    (weightLine k n).map (scaling t) x = ((t ^ n : ((unitPrestack k).p.obj a)ˣ) :
      (unitPrestack k).p.obj a) * x :=
  rfl

/-- An isomorphism between the lines of weights `m` and `n` forces each unit to have equal `m`-th
and `n`-th powers. -/
theorem zpow_eq_of_iso (m n : ℤ) (e : (weightLine k m).Iso (weightLine k n))
    {a : (unitPrestack k).obj} (t : ((unitPrestack k).p.obj a)ˣ) : t ^ m = t ^ n := by
  let A := (unitPrestack k).p.obj a
  let f : A ≃ₗ[A] A := e.app a
  have h : f ((t ^ m : Aˣ) * 1) = (t ^ n : Aˣ) * f 1 := e.naturality (scaling t) (1 : A)
  obtain ⟨y, hy⟩ := f.surjective 1
  have hu : f 1 * y = 1 := by
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one, hy]
  rw [← smul_eq_mul, map_smul, smul_eq_mul] at h
  refine Units.ext ?_
  calc ((t ^ m : Aˣ) : A) = (t ^ m : Aˣ) * f 1 * y := by rw [mul_assoc, hu, mul_one]
    _ = (t ^ n : Aˣ) * f 1 * y := by rw [h]
    _ = ((t ^ n : Aˣ) : A) := by rw [mul_assoc, hu, mul_one]

/-- The point over the rational numbers. -/
def ratUnitPoint : (unitPrestack ℚ).obj :=
  (⟨CommAlgCat.of ℚ ℚ, PUnit.unit⟩ : ActedFunctor.QuotientPoint (ActedFunctor.point (unitGroups ℚ)))

/-- Over the rational numbers lines of different weights are not isomorphic. -/
theorem eq_of_iso_weightLine {m n : ℤ} (e : (weightLine ℚ m).Iso (weightLine ℚ n)) : m = n := by
  let t : ℚˣ := Units.mk0 2 two_ne_zero
  have h : t ^ m = t ^ n := zpow_eq_of_iso m n e (a := ratUnitPoint) t
  have h2 : (2 : ℚ) ^ m = 2 ^ n := (Units.val_zpow_eq_zpow_val t m).symm.trans
    ((congrArg Units.val h).trans (Units.val_zpow_eq_zpow_val t n))
  exact zpow_right_injective₀ two_pos (by norm_num) h2

/-- The `m`-th power of units, as a morphism of prestacks. -/
def powerMap (m : ℤ) : (unitPrestack k).toBasedCategory ⥤ᵇ (unitPrestack k).toBasedCategory where
  obj a := a
  map {a b} f := (⟨(unitPrestack k).p.map f, unitOf f ^ m, rfl⟩ : ActedFunctor.QuotientPoint.Hom a b)
  map_id a := ActedFunctor.QuotientPoint.Hom.ext rfl (one_zpow m)
  map_comp {a b c} f g := ActedFunctor.QuotientPoint.Hom.ext rfl (by
    change unitOf (f ≫ g) ^ m = unitOf g ^ m *
      Units.map ((unitPrestack k).p.map g).hom.toRingHom.toMonoidHom (unitOf f ^ m)
    rw [unitOf_comp, mul_zpow, map_zpow])
  w := rfl

end SatakeTheory
