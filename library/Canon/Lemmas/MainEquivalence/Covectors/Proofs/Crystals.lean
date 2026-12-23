import Canon.Lemmas.CategoryTheory.Triangulated.LinearTruncations
import Canon.Lemmas.MainEquivalence.Covectors.Linear
import Canon.Lemmas.MainEquivalence.Covectors.Modules
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.LinearShifts
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.LinearSmoothChart

/-!
# Covectors of crystals on which an algebra acts

A commutative algebra `A` acts on a crystal on a prestack, for example because this is the fibre of
a family over the spectrum of `A`. A covector of the prestack at a point which maps to the spectrum
belongs to the crystal if on a smooth chart it belongs to the characteristic variety of the
cohomology in some degree, a module over the differential operators on which `A` acts.

## Main definitions

* `SatakeTheory.CoarseFunctor.Joint.chartAction`: the action on the module of a crystal at a chart.
* `SatakeTheory.CoarseFunctor.Joint.IsCharacteristic`: the covectors of a crystal.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.IsCharacteristic.map`: specialisation and extension of fields.
* `SatakeTheory.CoarseFunctor.Joint.IsCharacteristic.smul`: multiples of covectors.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack TensorProduct
open DerivedGeometry.Prestack (isStableCategory_qcoh)

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : ClassicalPrestack k} {A : Type u} [CommRing A] [Algebra k A]
  {F : StableHomotopy (isStableCategory_qcoh X.deRham)} (α : A →ₐ[k] End F)

/-- The action on the cohomology of a crystal at a point with a smooth algebra. -/
def chartAction (w : X.obj) [Algebra.Smooth k (X.p.obj w)] (i : ℤ) :
    A →ₐ[k] End ((chartModule w).obj (F⟦i⟧)) :=
  ((shiftFunctor _ i ⋙ chartModule w).mapEndAlgHom F).comp α

/-- **Covectors of a crystal on which an algebra acts**: on a smooth chart they belong to the
characteristic variety of the cohomology in some degree. -/
def IsCharacteristic {x : X.obj} [IsDomain (X.p.obj x)] (χ : A →ₐ[k] X.p.obj x)
    (ξ : Covector x) : Prop :=
  ∃ (w : X.obj) (_ : Algebra.Smooth k (X.p.obj w)) (n : ℕ)
    (c : CoordinateSystem k (X.p.obj w) (Fin n)) (g : w ⟶ x) (i : ℤ),
      X.HasInfinitesimalLifting w ∧ c.IsCharacteristic (chartAction α w i)
        (Algebra.TensorProduct.productMap χ (X.p.map g).hom).toRingHom (ξ.coordinates c g)

variable {α} {x : X.obj} [IsDomain (X.p.obj x)] {χ : A →ₐ[k] X.p.obj x} {ξ : Covector x}

/-- **Images of covectors of a crystal** under maps of points belong to it. -/
theorem IsCharacteristic.map (h : IsCharacteristic α χ ξ) {y : X.obj} [IsDomain (X.p.obj y)]
    {u : x ⟶ y} {ξ' : Covector y} (hu : ξ.IsMap u ξ') :
    IsCharacteristic α ((X.p.map u).hom.comp χ) ξ' := by
  obtain ⟨w, hw, n, c, g, i, hw', h⟩ := h
  refine ⟨w, hw, n, c, g ≫ u, i, hw', ?_⟩
  let q := (Algebra.TensorProduct.productMap χ (X.p.map g).hom).toRingHom
  have hq : (Algebra.TensorProduct.productMap ((X.p.map u).hom.comp χ)
      (X.p.map (g ≫ u)).hom).toRingHom = (X.p.map u).hom.toRingHom.comp q := by
    have h1 : Algebra.TensorProduct.productMap ((X.p.map u).hom.comp χ) (X.p.map (g ≫ u)).hom =
        (X.p.map u).hom.comp (Algebra.TensorProduct.productMap χ (X.p.map g).hom) := by
      ext a
      · simp
      · simp [Functor.map_comp]
    exact congrArg AlgHom.toRingHom h1
  rw [hq, funext (hu.coordinates c g)]
  exact h.comp_ringHom (X.p.map u).hom.toRingHom

/-- **Multiples of covectors of a crystal** belong to it. -/
theorem IsCharacteristic.smul (h : IsCharacteristic α χ ξ) (a : X.p.obj x) :
    IsCharacteristic α χ (a • ξ) := by
  obtain ⟨w, hw, n, c, g, i, hw', h⟩ := h
  exact ⟨w, hw, n, c, g, i, hw', h.smul a⟩

end SatakeTheory.CoarseFunctor.Joint

end
