import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Unimodular families of matrices

A family of square matrices with coefficients is unimodular, if the sum of the determinants with
these coefficients is one. The unimodular families with values in the algebras over a ring are the
points of a smooth affine scheme. The matrices with determinant one act on it, and they act freely.
-/

universe v

open CategoryTheory

noncomputable section

namespace WebsterWilliamson.Resolution

section

variable (n : Type) (A : Type v)

/-- A square matrix and a coefficient. -/
abbrev WeightedMatrix := Matrix n n A × A

end

variable {n : Type} [Fintype n] [DecidableEq n] {M : ℕ} {A B : Type v} [CommRing A] [CommRing B]

namespace WeightedMatrix

/-- The coefficient times the determinant. -/
def value (p : WeightedMatrix n A) : A := p.2 * p.1.det

/-- The image under a map of rings. -/
def map (φ : A →+* B) (p : WeightedMatrix n A) : WeightedMatrix n B := (p.1.map φ, φ p.2)

/-- The same matrix with a multiple of the coefficient. -/
def scale (c : A) (p : WeightedMatrix n A) : WeightedMatrix n A := (p.1, c * p.2)

theorem det_map (φ : A →+* B) (p : WeightedMatrix n A) : (p.map φ).1.det = φ p.1.det :=
  (φ.map_det p.1).symm

theorem value_map (φ : A →+* B) (p : WeightedMatrix n A) : (p.map φ).value = φ p.value := by
  rw [value, det_map, value, map_mul]
  rfl

omit [Fintype n] in
theorem map_one_zero (φ : A →+* B) : map φ ((1, 0) : WeightedMatrix n A) = (1, 0) :=
  Prod.ext (Matrix.map_one _ (map_zero φ) (map_one φ)) (map_zero φ)

theorem value_scale (c : A) (p : WeightedMatrix n A) : (p.scale c).value = c * p.value :=
  mul_assoc _ _ _

/-- The sum of the determinants with the given coefficients. -/
def total (x : Fin M → WeightedMatrix n A) : A := ∑ j, (x j).value

theorem total_map (φ : A →+* B) (x : Fin M → WeightedMatrix n A) :
    total (fun j ↦ (x j).map φ) = φ (total x) := by
  simp only [total, value_map, map_sum]

theorem total_scale (c : A) (x : Fin M → WeightedMatrix n A) :
    total (fun j ↦ (x j).scale c) = c * total x := by
  simp only [total, value_scale, Finset.mul_sum]

theorem total_cons (p : WeightedMatrix n A) (x : Fin M → WeightedMatrix n A) :
    total (Fin.cons p x : Fin (M + 1) → WeightedMatrix n A) = p.value + total x := by
  simp [total, Fin.sum_univ_succ]

end WeightedMatrix

theorem map_inverse_of_isUnit (φ : A →+* B) {a : A} (ha : IsUnit a) :
    φ (Ring.inverse a) = Ring.inverse (φ a) := by
  obtain ⟨u, rfl⟩ := ha
  rw [Ring.inverse_unit]
  exact (Ring.inverse_unit (Units.map (φ : A →* B) u)).symm

open WeightedMatrix

variable (n M A) in
/-- The families of `M` matrices and coefficients such that the sum of the determinants with these
coefficients is one. -/
def Unimodular : Type v := {x : Fin M → WeightedMatrix n A // total x = 1}

namespace Unimodular

/-- The image under a map of rings. -/
def map (φ : A →+* B) (x : Unimodular n M A) : Unimodular n M B :=
  ⟨fun j ↦ (x.1 j).map φ, by rw [total_map, x.2, map_one]⟩

@[ext]
theorem ext_cons {x y : Unimodular n (M + 1) A} (h : x.1 0 = y.1 0)
    (h' : ∀ j : Fin M, x.1 j.succ = y.1 j.succ) : x = y :=
  Subtype.ext (funext (Fin.cases h h'))

theorem value_zero_add (x : Unimodular n (M + 1) A) :
    (x.1 0).value + total (fun j : Fin M ↦ x.1 j.succ) = 1 :=
  (Fin.sum_univ_succ _).symm.trans x.2

/-- The unimodular family with a given first member and with multiples of the coefficients of a
unimodular family. -/
def cons (p : WeightedMatrix n A) (x : Unimodular n M A) : Unimodular n (M + 1) A :=
  ⟨Fin.cons p fun j ↦ (x.1 j).scale (1 - p.value), by rw [total_cons, total_scale, x.2]; ring⟩

/-- The members of a unimodular family except the first one, with multiples of the coefficients. -/
def tail (x : Unimodular n (M + 1) A) (hx : IsUnit (1 - (x.1 0).value)) : Unimodular n M A :=
  ⟨fun j ↦ (x.1 j.succ).scale (Ring.inverse (1 - (x.1 0).value)), by
    rw [total_scale, ← sub_eq_of_eq_add' x.value_zero_add.symm, Ring.inverse_mul_cancel _ hx]⟩

theorem cons_tail (x : Unimodular n (M + 1) A) (hx : IsUnit (1 - (x.1 0).value)) :
    cons (x.1 0) (x.tail hx) = x := by
  refine ext_cons rfl fun j ↦ Prod.ext rfl ?_
  change _ * (_ * (x.1 j.succ).2) = _
  rw [Ring.mul_inverse_cancel_left _ _ hx]

theorem map_cons (φ : A →+* B) (p : WeightedMatrix n A) (x : Unimodular n M A) :
    (cons p x).map φ = cons (p.map φ) (x.map φ) := by
  refine ext_cons rfl fun j ↦ Prod.ext rfl ?_
  change φ (_ * _) = _ * φ _
  rw [map_mul, map_sub, map_one, value_map]

theorem map_tail (φ : A →+* B) (x : Unimodular n (M + 1) A) (hx : IsUnit (1 - (x.1 0).value))
    (h : IsUnit (1 - ((x.map φ).1 0).value)) : (x.tail hx).map φ = (x.map φ).tail h := by
  refine Subtype.ext (funext fun j ↦ Prod.ext rfl ?_)
  change φ (_ * _) = Ring.inverse (1 - ((x.1 0).map φ).value) * φ _
  rw [map_mul, map_inverse_of_isUnit φ hx, map_sub, map_one, value_map]

/-- The unimodular family with the first matrix of a given family and with given other members. -/
def withTail (x : Unimodular n (M + 1) A) (hx : IsUnit (x.1 0).1.det)
    (y : Fin M → WeightedMatrix n A) : Unimodular n (M + 1) A :=
  ⟨Fin.cons ((x.1 0).1, (1 - total y) * Ring.inverse (x.1 0).1.det) y, by
    rw [total_cons, WeightedMatrix.value, mul_assoc, Ring.inverse_mul_cancel _ hx]
    ring⟩

theorem withTail_self (x : Unimodular n (M + 1) A) (hx : IsUnit (x.1 0).1.det) :
    x.withTail hx (fun j ↦ x.1 j.succ) = x := by
  refine ext_cons (Prod.ext rfl ?_) fun _ ↦ rfl
  change (1 - total _) * _ = (x.1 0).2
  rw [sub_eq_of_eq_add x.value_zero_add.symm, WeightedMatrix.value, mul_assoc,
    Ring.mul_inverse_cancel _ hx, mul_one]

theorem map_withTail (φ : A →+* B) (x : Unimodular n (M + 1) A) (hx : IsUnit (x.1 0).1.det)
    (y : Fin M → WeightedMatrix n A) (h : IsUnit ((x.map φ).1 0).1.det) :
    (x.withTail hx y).map φ = (x.map φ).withTail h fun j ↦ (y j).map φ := by
  refine ext_cons (Prod.ext rfl ?_) fun _ ↦ rfl
  change φ (_ * _) = (1 - _) * Ring.inverse ((x.1 0).map φ).1.det
  rw [map_mul, map_inverse_of_isUnit φ hx, map_sub, map_one, total_map, det_map]

theorem value_withTail (x : Unimodular n (M + 1) A) (hx : IsUnit (x.1 0).1.det)
    (y : Unimodular n M A) : ((x.withTail hx y.1).1 0).value = 0 := by
  change (1 - total _) * _ * _ = 0
  rw [y.2, sub_self, zero_mul, zero_mul]

theorem isUnit_withTail (x : Unimodular n (M + 1) A) (hx : IsUnit (x.1 0).1.det)
    (y : Unimodular n M A) : IsUnit (1 - ((x.withTail hx y.1).1 0).value) := by
  rw [value_withTail, sub_zero]
  exact isUnit_one

theorem tail_withTail (x : Unimodular n (M + 1) A) (hx : IsUnit (x.1 0).1.det)
    (y : Unimodular n M A) (h : IsUnit (1 - ((x.withTail hx y.1).1 0).value)) :
    (x.withTail hx y.1).tail h = y := by
  refine Subtype.ext (funext fun j ↦ Prod.ext rfl ?_)
  change Ring.inverse (1 - ((x.withTail hx y.1).1 0).value) * (y.1 j).2 = _
  rw [value_withTail, sub_zero, Ring.inverse_one, one_mul]

theorem withTail_cons (x y : Unimodular n M A) (h : IsUnit ((cons (1, 0) x).1 0).1.det) :
    (cons (1, 0) x).withTail h y.1 = cons (1, 0) y := by
  refine ext_cons (Prod.ext rfl ?_) fun j ↦ Prod.ext rfl ?_
  · change (1 - total _) * _ = (0 : A)
    rw [y.2, sub_self, zero_mul]
  · change _ = (1 - (0 : A) * _) * (y.1 j).2
    rw [zero_mul, sub_zero, one_mul]
    rfl

variable (n M A) in
/-- The unimodular family of the unit matrix with the coefficient one. -/
def one : Unimodular n (M + 1) A :=
  ⟨Fin.cons (1, 1) 0, by rw [total_cons]; simp [total, WeightedMatrix.value]⟩

theorem map_one (φ : A →+* B) : (one n M A).map φ = one n M B := by
  refine ext_cons (Prod.ext ?_ ?_) fun j ↦ Prod.ext ?_ ?_
  all_goals simp [one, map, WeightedMatrix.map]

end Unimodular

variable (n M) in
/-- The functor of the unimodular families. -/
def unimodular : CommRingCat.{v} ⥤ Type v where
  obj A := Unimodular n M A
  map φ := ↾Unimodular.map φ.hom

variable (n M) in
/-- The functor of the families of matrices with coefficients. -/
def weightedMatrices : CommRingCat.{v} ⥤ Type v where
  obj A := Fin M → WeightedMatrix n A
  map φ := ↾fun x j ↦ (x j).map φ.hom

end WebsterWilliamson.Resolution
