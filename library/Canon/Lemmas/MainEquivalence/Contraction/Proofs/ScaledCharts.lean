import Canon.Lemmas.MainEquivalence.Contraction.ChartVariables
import Canon.Lemmas.MainEquivalence.Contraction.HomologyElements
import Canon.Lemmas.MainEquivalence.Contraction.PolynomialScaling
import Canon.Lemmas.MainEquivalence.Contraction.ScaledModules
import Canon.Lemmas.MainEquivalence.Scaling.Proofs.ChartEigenvectors

/-!
# Crystals on contracting charts have integral spectrum

A contracting chart of a prestack does not change if its variables are scaled. So the complex of
modules over the operators of any crystal has integral spectrum for the Euler operator.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.integralSpectrum_chartComplex`
* `SatakeTheory.MainEquivalence.integralSpectrum_contractingChart`
-/

noncomputable section

universe u

open CategoryTheory DerivedCategory DerivedGeometry LaurentPolynomial
open DerivedGeometry.Prestack (isStableCategory_qcoh)

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : ClassicalPrestack k} {S : Type u} [CommRing S] [Algebra k S] {m n : ℕ}
  (c : CoordinateSystem k S (Fin m)) {b y : X.obj} [Algebra S (X.p.obj b)]
  [IsScalarTower k S (X.p.obj b)] [Algebra.Smooth k (X.p.obj b)]
  (e : MvPolynomial (Fin n) S ≃ₐ[S] X.p.obj b) {w : Fin n → ℕ} (hw : ∀ j, 0 < w j)

/-- **Crystals on scaled charts have integral spectrum.** -/
theorem integralSpectrum_chartComplex (E : (X.p.obj b)[T;T⁻¹] ≃ₐ[k] X.p.obj y) {f g : b ⟶ y}
    (hf : ∀ r, (X.p.map f).hom r = E (C r))
    (hC : ∀ s : S, (X.p.map g).hom (algebraMap S _ s) = E (C (algebraMap S _ s)))
    (hX : ∀ j, (X.p.map g).hom (e (MvPolynomial.X j)) = E (.single (w j) (e (MvPolynomial.X j))))
    (F : StableHomotopy (isStableCategory_qcoh X.deRham)) :
    integralSpectrum (c.positiveCoordinates e w hw).euler ((chartComplex b).obj F) := by
  have := CoordinateSystem.smooth_laurentPolynomial (X.p.obj b)
  have : Algebra.Smooth k (X.p.obj b)[T;T⁻¹] := .comp k (X.p.obj b) _
  have : Algebra.Smooth k (X.p.obj y) := .of_equiv E
  have hz (i j : Fin (m + n)) : (c.polynomial e).deriv i ((c.polynomial e).coord j) =
      if i = j then 1 else 0 := (c.polynomial e).deriv_coord i j
  refine integralSpectrum_iff.2 fun j => ?_
  obtain ⟨i⟩ := nonempty_chartModule_shift_iso b F j
  have L : (homologyFunctor (ModuleCat.{u} (differentialOperators k (X.p.obj b))) j).obj
      ((chartComplex b).obj F) ≃ₗ[differentialOperators k (X.p.obj b)]
        (chartModule b).obj (F⟦j⟧) := i.symm.toLinearEquiv
  intro x
  obtain ⟨s, hs⟩ := SmoothCrystals.exists_rootProduct_smul_eq_zero E hf
    (c.conj_scaling e E hC hX hw) (ρ := (eval₂ (.id _) 1).comp E.symm.toRingEquiv.toRingHom)
    (CoordinateSystem.eval₂_scaling e E hC hX)
    (isInverseImage_chartModule f
      ((c.polynomial e).smooth_of_scaling hz E (m := 0) fun j => hf _) (F⟦j⟧))
    (isInverseImage_chartModule g
      ((c.polynomial e).smooth_of_scaling hz E (c.scaling_coord e E hC hX)) (F⟦j⟧)) (L x)
  exact ⟨s, L.injective ((L.map_smul _ x).trans (hs.trans L.map_zero.symm))⟩

end SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

open SatakeTheory.CoarseFunctor.Joint DerivedGeometry.ClassicalPrestack

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : ClassicalPrestack k}

attribute [local instance] ContractingChart.commRing ContractingChart.algebra
  ContractingChart.smooth ContractingChart.smooth_point

/-- **Crystals on contracting charts have integral spectrum.** -/
theorem integralSpectrum_contractingChart (c : X.ContractingChart) {d : ℕ}
    (hd : CoordinateSystem k c.base (Fin d))
    (F : StableHomotopy (isStableCategory_qcoh X.deRham)) :
    letI := c.baseAlgebra
    haveI := c.isScalarTower_baseAlgebra
    integralSpectrum (hd.positiveCoordinates c.polynomialEquiv c.weight c.weight_pos).euler
      ((chartComplex c.point).obj F) := by
  let := c.baseAlgebra
  have := c.isScalarTower_baseAlgebra
  obtain ⟨y, e, f, g, h⟩ := c.exists_scaling
  let E : (X.p.obj c.point)[T;T⁻¹] ≃ₐ[k] X.p.obj y :=
    (AddMonoidAlgebra.mapAlgEquiv k ℤ c.coordinates).trans e.symm
  have hE (r : X.p.obj c.point) (i : ℤ) :
      E (.single i r) = e.symm (.single i (c.coordinates r)) :=
    congrArg e.symm (AddMonoidAlgebra.mapAlgHom_single _ _ _)
  refine integralSpectrum_chartComplex hd c.polynomialEquiv c.weight_pos E (f := f) (g := g)
    (fun r => ?_) (fun s => ?_) (fun j => ?_) F
  · exact (e.symm_apply_eq.2 (h r).1.symm).symm.trans (hE r 0).symm
  · refine Eq.trans ?_ (hE _ 0).symm
    refine (e.symm_apply_eq.2 ?_).symm
    refine Eq.trans ?_ (h _).2.symm
    change _ = MvPolynomial.aeval _ (c.coordinates (c.coordinates.symm (MvPolynomial.C s)))
    rw [AlgEquiv.apply_symm_apply, MvPolynomial.aeval_C]
    exact congrArg (AddMonoidAlgebra.single 0) (c.coordinates.apply_symm_apply _)
  · refine Eq.trans ?_ (hE _ _).symm
    refine (e.symm_apply_eq.2 ?_).symm
    refine Eq.trans ?_ (h _).2.symm
    change _ = MvPolynomial.aeval _ (c.coordinates (c.coordinates.symm (MvPolynomial.X j)))
    rw [AlgEquiv.apply_symm_apply, MvPolynomial.aeval_X, ← single_eq_C_mul_T]
    exact congrArg (AddMonoidAlgebra.single _) (c.coordinates.apply_symm_apply _)

end SatakeTheory.MainEquivalence

end
