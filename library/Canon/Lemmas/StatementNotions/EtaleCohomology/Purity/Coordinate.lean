/-
Smooth coordinates.
-/
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.Unramified.LocalStructure

/-!
# Smooth coordinates

A function `c` on a smooth variety whose differential does not vanish at its zeros is a smooth map
to the line near them. Locally the variety is étale over a line over an affine space, with the
coordinate `c`.

## Main definitions

* `EtaleCohomology.IsSmoothCoordinate`: smooth coordinates, up to units.

## Main results

* `EtaleCohomology.exists_etale_polynomial_of_smooth`: the local form of a smooth map to the line.
* `EtaleCohomology.IsSmoothCoordinate.mem_nonZeroDivisors`: smooth coordinates are regular.
-/

universe u

open Polynomial TensorProduct

namespace StatementNotions.EtaleCohomology

/-- A smooth algebra over a line is locally étale over a line over a polynomial ring. -/
theorem exists_etale_polynomial_of_smooth {F G : Type u} [CommRing F] [CommRing G] [Algebra F[X] G]
    [Algebra.Smooth F[X] G] (P : Ideal G) [P.IsPrime] :
    ∃ g ∉ P, ∃ (B : Type u) (_ : CommRing B) (_ : Algebra F B)
      (_ : Algebra B[X] (Localization.Away g)), Algebra.Etale B[X] (Localization.Away g) ∧
      ∀ p : F[X], algebraMap B[X] (Localization.Away g) (p.map (algebraMap F B)) =
        algebraMap F[X] (Localization.Away g) p := by
  obtain ⟨g, hg, n, _, _, _⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := F[X]) (p := P)
  let B := MvPolynomial (Fin n) F
  let e : B[X] ≃ₐ[F] MvPolynomial (Fin n) F[X] := (polyEquivTensor F B).trans
    ((Algebra.TensorProduct.comm F B F[X]).trans
      ((MvPolynomial.algebraTensorAlgEquiv F F[X]).restrictScalars F))
  have he (p : F[X]) : e (p.map (algebraMap F B)) = MvPolynomial.C p := by
    have h : ((e : B[X] →ₐ[F] MvPolynomial (Fin n) F[X]).comp (mapAlgHom (Algebra.ofId F B))) =
        (Algebra.ofId F[X] (MvPolynomial (Fin n) F[X])).restrictScalars F := by
      refine Polynomial.algHom_ext ?_
      change MvPolynomial.algebraTensorAlgEquiv F F[X] (Algebra.TensorProduct.comm F B F[X]
        (polyEquivTensor F B (X.map _))) = _
      rw [map_X, polyEquivTensor_apply, eval₂_X, Algebra.TensorProduct.comm_tmul,
        MvPolynomial.algebraTensorAlgEquiv_tmul, map_one, ← MvPolynomial.C_mul', mul_one]
      rfl
    exact congr($h p)
  let : Algebra B[X] (Localization.Away g) :=
    Algebra.compHom _ (e : B[X] →+* MvPolynomial (Fin n) F[X])
  refine ⟨g, hg, B, inferInstance, inferInstance, inferInstance, ?_, fun p ↦ ?_⟩
  · refine RingHom.etale_algebraMap.1 (RingHom.Etale.stableUnderComposition _ _
      (.of_bijective e.bijective) (RingHom.etale_algebraMap.2 ?_))
    infer_instance
  · refine (congr_arg (algebraMap (MvPolynomial (Fin n) F[X]) _) (he p)).trans ?_
    exact (IsScalarTower.algebraMap_apply F[X] (MvPolynomial (Fin n) F[X]) _ p).symm

variable (F : Type u) [CommRing F] in
/-- The element `c` of `R` is a smooth coordinate, up to a unit, of an algebra with a retraction to
`R`. -/
def IsSmoothCoordinate {R : Type u} [CommRing R] [Algebra F R] (c : R) : Prop :=
  ∃ (G : Type u) (_ : CommRing G) (_ : Algebra R G) (_ : Algebra F[X] G) (π : G →ₐ[R] R),
    Algebra.Smooth F[X] G ∧ (∀ a : F, algebraMap F[X] G (C a) = algebraMap R G (algebraMap F R a)) ∧
      Associated (algebraMap R G c) (algebraMap F[X] G X) ∧ π (algebraMap F[X] G X) = c

/-- A smooth coordinate is not a zero divisor. -/
theorem IsSmoothCoordinate.mem_nonZeroDivisors {F R : Type u} [CommRing F] [CommRing R]
    [Algebra F R] {c : R} (hc : IsSmoothCoordinate F c) : c ∈ nonZeroDivisors R := by
  obtain ⟨G, _, _, _, π, hG, -, ⟨u, hu⟩, -⟩ := hc
  have hX : IsSMulRegular G (X : F[X]) :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors X_mem_nonzeroDivisors
  refine mem_nonZeroDivisors_iff_right.2 fun a ha ↦ ?_
  have h : algebraMap R G a = 0 := hX (by
    change (X : F[X]) • algebraMap R G a = (X : F[X]) • 0
    rw [smul_zero, Algebra.smul_def, ← hu, mul_right_comm, ← map_mul, mul_comm c, ha, map_zero,
      zero_mul])
  exact (π.commutes a).symm.trans ((congr_arg π h).trans (map_zero π))

end StatementNotions.EtaleCohomology
