import Canon.DerivedGeometry.QuotientPrestack
import Canon.RingTheory.HopfAlgebra.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# The functor of points of an affine group scheme

The points of `Spec H` over an algebra `R` are all the algebra maps `H → R`, each of them being
invertible for convolution.  For the group algebra of the integers they are the units of `R`, and
for the functions on `SL_n` the matrices of determinant one, as groups and naturally in `R`.

## Main results

* `SatakeTheory.DerivedFoundations.bijective_ofAlgHom`: the points are the algebra maps.
* `SatakeTheory.DerivedFoundations.exists_multiplicativePoints`: the multiplicative group.
* `SatakeTheory.DerivedFoundations.exists_specialLinearPoints`: the special linear group.

## See more

* J. C. Jantzen, *Representations of algebraic groups*, I.2
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry HopfAlgebra WithConv

namespace SatakeTheory.DerivedFoundations

section Points

variable {k H R : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]

/-- The algebra map of a point. -/
def algHom (p : Points k H R) : H →ₐ[k] R :=
  (p : WithConv (H →ₐ[k] R)).ofConv

/-- The point of an algebra map has this algebra map. -/
theorem algHom_ofAlgHom (f : H →ₐ[k] R) : algHom (Points.ofAlgHom k H f) = f :=
  AlgHom.ext fun _ => rfl

/-- A point is determined by its algebra map. -/
theorem algHom_injective : Function.Injective (algHom : Points k H R → _) :=
  fun _ _ h => Units.ext (WithConv.ofConv_injective h)

/-- The points with values in an algebra are the algebra maps: every one of them is invertible for
convolution, by the antipode. -/
theorem bijective_ofAlgHom : Function.Bijective (Points.ofAlgHom k H : (H →ₐ[k] R) → _) :=
  ⟨fun f g h => (algHom_ofAlgHom f).symm.trans ((congrArg algHom h).trans (algHom_ofAlgHom g)),
    fun p => ⟨algHom p, algHom_injective (algHom_ofAlgHom _)⟩⟩

/-- The algebra map of a product of points is that of the two points after comultiplication. -/
theorem algHom_mul (p q : Points k H R) :
    algHom (p * q) = (Algebra.TensorProduct.productMap (algHom p) (algHom q)).comp
      (Bialgebra.comulAlgHom k H) :=
  AlgHom.ext fun a => AlgHom.convMul_apply _ _ a

/-- The value of a product at an element with comultiplication `x ⊗ y`. -/
theorem algHom_mul_apply_of_comul (p q : Points k H R) {a x y : H}
    (h : Coalgebra.comul (R := k) a = x ⊗ₜ[k] y) : algHom (p * q) a = algHom p x * algHom q y := by
  rw [algHom_mul, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, h,
    Algebra.TensorProduct.productMap_apply_tmul]

end Points

section Multiplicative

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]

/-- The unit of a point of the multiplicative group. -/
def unitOfPoint : Points k (AddMonoidAlgebra k ℤ) R →* Rˣ where
  toFun p :=
    { val := algHom p (AddMonoidAlgebra.single 1 1)
      inv := algHom p (AddMonoidAlgebra.single (-1) 1)
      val_inv := by
        rw [← map_mul, AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul,
          ← AddMonoidAlgebra.one_def, map_one]
      inv_val := by
        rw [← map_mul, AddMonoidAlgebra.single_mul_single, neg_add_cancel, one_mul,
          ← AddMonoidAlgebra.one_def, map_one] }
  map_one' := Units.ext <| by
    change algebraMap k R (Coalgebra.counit (R := k) (AddMonoidAlgebra.single (1 : ℤ) (1 : k))) = 1
    rw [AddMonoidAlgebra.counit_single, CommSemiring.counit_apply, map_one]
  map_mul' p q := Units.ext <| algHom_mul_apply_of_comul p q <| by
    rw [AddMonoidAlgebra.comul_single, CommSemiring.comul_apply, TensorProduct.map_tmul]
    rfl

/-- A point of the multiplicative group is determined by its unit, and every unit occurs. -/
theorem bijective_unitOfPoint :
    Function.Bijective (unitOfPoint : Points k (AddMonoidAlgebra k ℤ) R → Rˣ) := by
  refine ⟨fun p q h => algHom_injective
      (AddMonoidAlgebra.algHom_ext' (MonoidHom.ext_mint ?_) (Subsingleton.elim _ _)),
    fun u => ⟨Points.ofAlgHom k _ (AddMonoidAlgebra.lift k R ℤ
      ((Units.coeHom R).comp (zpowersHom Rˣ u))), Units.ext ?_⟩⟩
  · exact congrArg Units.val h
  · change algHom (Points.ofAlgHom k _ _) (AddMonoidAlgebra.single 1 1) = _
    rw [algHom_ofAlgHom, AddMonoidAlgebra.lift_single]
    simp

variable (k : Type u) [CommRing k]

/-- The points of the multiplicative group `Spec k[t, t⁻¹]` over `R` are the units of `R`: the
group isomorphisms that take a point to its value at `t` are natural in `R`. -/
theorem exists_multiplicativePoints :
    ∃ e : ∀ R : CommAlgCat.{u} k, (affineGroupFunctor k (AddMonoidAlgebra k ℤ)).obj R ≃* Rˣ,
      (∀ (R : CommAlgCat.{u} k) (p : Points k (AddMonoidAlgebra k ℤ) R),
        (e R p : R) = algHom p (AddMonoidAlgebra.single 1 1)) ∧
      ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S)
        (p : (affineGroupFunctor k (AddMonoidAlgebra k ℤ)).obj R),
        e S ((affineGroupFunctor k (AddMonoidAlgebra k ℤ)).map f p) =
          Units.map (f.hom : R →* S) (e R p) :=
  ⟨fun _ => MulEquiv.ofBijective unitOfPoint bijective_unitOfPoint, fun _ _ => rfl,
    fun _ _ => Units.ext rfl⟩

end Multiplicative

section SpecialLinear

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] {n : ℕ}

/-- The matrix of a point of the special linear group. -/
def matrixOfPoint :
    Points k (SpecialLinearFunctions k n) R →* Matrix.SpecialLinearGroup (Fin n) R where
  toFun p := ⟨(algHom p).mapMatrix (SpecialLinearFunctions.generic k n), by
    rw [← AlgHom.map_det, SpecialLinearFunctions.det_generic, map_one]⟩
  map_one' := Subtype.ext <| Matrix.ext fun i j => by
    change algebraMap k R (SpecialLinearFunctions.counitAlg k n
      (SpecialLinearFunctions.entry k n i j)) = _
    rw [SpecialLinearFunctions.counitAlg_entry, Matrix.SpecialLinearGroup.coe_one,
      Matrix.one_apply, Matrix.one_apply, apply_ite (algebraMap k R), map_one, map_zero]
  map_mul' p q := Subtype.ext <| Matrix.ext fun i j => by
    change algHom (p * q) (SpecialLinearFunctions.entry k n i j) = _
    rw [algHom_mul]
    change Algebra.TensorProduct.productMap _ _ (SpecialLinearFunctions.comulAlg k n
      (SpecialLinearFunctions.entry k n i j)) = _
    rw [SpecialLinearFunctions.comulAlg_entry, map_sum]
    rfl

/-- A point of the special linear group is determined by its matrix, and every matrix of
determinant one occurs. -/
theorem bijective_matrixOfPoint : Function.Bijective
    (matrixOfPoint : Points k (SpecialLinearFunctions k n) R →
      Matrix.SpecialLinearGroup (Fin n) R) :=
  ⟨fun _ _ h => algHom_injective (SpecialLinearFunctions.algHom_ext fun i j =>
      congrFun (congrFun (congrArg Subtype.val h) i) j),
    fun N => ⟨Points.ofAlgHom k _ (SpecialLinearFunctions.lift N.1 N.2),
      Subtype.ext (Matrix.ext fun i j => SpecialLinearFunctions.lift_entry N.1 N.2 i j)⟩⟩

variable (k : Type u) [CommRing k] (n : ℕ)

/-- The points of `SL_n` over `R` are the matrices over `R` of determinant one: the group
isomorphisms that take a point to its values at the entries are natural in `R`. -/
theorem exists_specialLinearPoints :
    ∃ e : ∀ R : CommAlgCat.{u} k, (affineGroupFunctor k (SpecialLinearFunctions k n)).obj R ≃*
        Matrix.SpecialLinearGroup (Fin n) R,
      (∀ (R : CommAlgCat.{u} k) (p : Points k (SpecialLinearFunctions k n) R) (i j : Fin n),
        e R p i j = algHom p (SpecialLinearFunctions.entry k n i j)) ∧
      ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S)
        (p : (affineGroupFunctor k (SpecialLinearFunctions k n)).obj R),
        e S ((affineGroupFunctor k (SpecialLinearFunctions k n)).map f p) =
          Matrix.SpecialLinearGroup.map (f.hom : R →+* S) (e R p) :=
  ⟨fun _ => MulEquiv.ofBijective matrixOfPoint bijective_matrixOfPoint, fun _ _ _ _ => rfl,
    fun _ _ => Subtype.ext rfl⟩

end SpecialLinear

end SatakeTheory.DerivedFoundations
