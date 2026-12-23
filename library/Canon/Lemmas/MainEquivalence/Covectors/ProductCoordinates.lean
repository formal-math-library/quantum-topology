import Canon.Lemmas.ClassicalLanglands.DeRham.BaseChangeDerivation
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.RelativeCoordinates

/-!
# Coordinates of a product

Coordinates of two algebras are together coordinates of their tensor product.  The coordinate fields
of one factor act on its functions as before and kill those of the other one.

## Main definition

* `DerivedGeometry.CoordinateSystem.prod`
-/

noncomputable section

open TensorProduct

namespace DerivedGeometry.CoordinateSystem

variable {k A C B ι κ : Type*} [CommRing k] [CommRing A] [CommRing C] [CommRing B] [Algebra k A]
  [Algebra k C] [Algebra k B] {i : A →ₐ[k] B} {j : C →ₐ[k] B}

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- An algebra that is a tensor product is a pushout. -/
theorem isPushout_of_bijective [Algebra A B] [Algebra C B] [IsScalarTower k A B]
    [IsScalarTower k C B]
    (h : Function.Bijective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k A B)
      (IsScalarTower.toAlgHom k C B))) : Algebra.IsPushout k A C B := by
  let e : A ⊗[k] C ≃ₐ[A] B := AlgEquiv.ofBijective
    (Algebra.TensorProduct.lift (Algebra.ofId A B) (IsScalarTower.toAlgHom k C B)
      fun _ _ => .all _ _) h
  refine .of_equiv (S' := A ⊗[k] C) e (RingHom.ext fun r => ?_)
  change algebraMap A B 1 * algebraMap C B r = _
  rw [map_one, one_mul]

variable [Algebra.FormallySmooth k C]
  (h : Function.Bijective (Algebra.TensorProduct.productMap i j)) (c : CoordinateSystem k A ι)
  (d : CoordinateSystem k C κ)

/-- **Coordinates of a product**: those of the two factors. -/
def prod : CoordinateSystem k B (ι ⊕ κ) :=
  letI := i.toRingHom.toAlgebra
  letI := j.toRingHom.toAlgebra
  haveI : IsScalarTower k A B := .of_algebraMap_eq fun r => (i.commutes r).symm
  haveI : IsScalarTower k C B := .of_algebraMap_eq fun r => (j.commutes r).symm
  haveI : Algebra.IsPushout k A C B := isPushout_of_bijective h
  haveI : Algebra.FormallySmooth A B := .of_equiv (Algebra.IsPushout.equiv k A C B)
  SatakeTheory.CoarseFunctor.Spencer.compCoordinates c (d.baseChange A B)

@[simp]
theorem prod_coord_inl (l : ι) : (prod h c d).coord (.inl l) = i (c.coord l) :=
  rfl

@[simp]
theorem prod_coord_inr (l : κ) : (prod h c d).coord (.inr l) = j (d.coord l) :=
  rfl

omit [Algebra.FormallySmooth k C] in
/-- A derivation of a larger algebra that extends one on the coordinates extends it. -/
theorem apply_algHom_of_coord {D : Derivation k B B} {e : Derivation k A A}
    (hD : ∀ l, D (i (c.coord l)) = i (e (c.coord l))) (r : A) : D (i r) = i (e r) := by
  let := i.toRingHom.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq fun r => (i.commutes r).symm
  exact c.algebraMap_eq_of_coord hD r

/-- The coordinate fields of the first factor act on its functions. -/
@[simp]
theorem prod_deriv_inl_left (l : ι) (r : A) :
    (prod h c d).deriv (.inl l) (i r) = i (c.deriv l r) := by
  classical
  refine c.apply_algHom_of_coord (fun m => ?_) r
  rw [← prod_coord_inl h c d, deriv_coord, deriv_coord]
  simp [apply_ite i]

/-- The coordinate fields of the first factor kill the functions of the second one. -/
@[simp]
theorem prod_deriv_inl_right (l : ι) (r : C) : (prod h c d).deriv (.inl l) (j r) = 0 := by
  classical
  refine (d.apply_algHom_of_coord (e := 0) (fun m => ?_) r).trans (map_zero j)
  rw [← prod_coord_inr h c d, deriv_coord]
  simp

/-- The coordinate fields of the second factor kill the functions of the first one. -/
@[simp]
theorem prod_deriv_inr_left (l : κ) (r : A) : (prod h c d).deriv (.inr l) (i r) = 0 := by
  classical
  refine (c.apply_algHom_of_coord (e := 0) (fun m => ?_) r).trans (map_zero i)
  rw [← prod_coord_inl h c d, deriv_coord]
  simp

/-- The coordinate fields of the second factor act on its functions. -/
@[simp]
theorem prod_deriv_inr_right (l : κ) (r : C) :
    (prod h c d).deriv (.inr l) (j r) = j (d.deriv l r) := by
  classical
  refine d.apply_algHom_of_coord (fun m => ?_) r
  rw [← prod_coord_inr h c d, deriv_coord, deriv_coord]
  simp [apply_ite j]

end DerivedGeometry.CoordinateSystem
