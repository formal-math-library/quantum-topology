/-
The action of a boundary torus and the inclusion in the sphere under a change of coefficients.
-/
import Canon.Lemmas.Skein.AlgebraCoeffChange
import Canon.Lemmas.Skein.CollarAction
import Canon.Lemmas.Skein.KnotPairing.Pairing
import Canon.Skein.PeripheralAction
import Canon.Skein.TorusThreaded

/-!
# The boundary torus under a change of coefficients

A homomorphism `f` of rings with `f A = A'` keeps framed links and changes their coefficients. So
the change of coefficients commutes with the action along a collar, with the threaded curves of the
torus and with the inclusion of a knot complement in the sphere.

## Main results

* `Skein.coeffChange_collarAction`, `Skein.coeffChange_torusThreaded`,
  `Skein.coeffChange_inclusionToSphere`, `Skein.coeffChange_peripheralAction_threaded`.
-/

open scoped Manifold ContDiff
open Metric Polynomial

noncomputable section

namespace Skein

variable {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') {A : Rˣ} {A' : R'ˣ}
  (hA : f (A : R) = (A' : R'))

section Collar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F] {oF : Manifold.Orientation I F}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I' ∞ M] [T2Space M] {o : Manifold.Orientation I' M} {e : F × ℝ → M}

/-- The change of coefficients commutes with the action along a collar. -/
theorem coeffChange_collarAction (h : IsCollarOfEnd oF o e) (x : SkeinAlgebra oF R A)
    (v : SkeinModule o R A) :
    SkeinModule.coeffChange o f hA (collarAction h R A x v) =
      collarAction h R' A' (SkeinModule.coeffChange (thickenedOrientation oF) f hA x)
        (SkeinModule.coeffChange o f hA v) := by
  induction x using SkeinModule.induction_on with
  | hmk L₁ =>
    induction v using SkeinModule.induction_on with
    | hmk L₂ =>
      obtain ⟨L, hL⟩ := FramedLink.exists_coe_eq_image_union_image
        (Collar.contMDiff_level h.1.contMDiff Collar.contDiff_lift)
        (Collar.injective_level h.2.1 Collar.deriv_lift_pos)
        (Collar.preserves_level h.1.contMDiff h.2.2.1 Collar.contDiff_lift Collar.deriv_lift_pos)
        (Collar.contMDiff_shrink h.1 h.2.1 h.2.2.2) (Collar.injective_shrink h.2.1)
        (Collar.preserves_shrink h.1 h.2.1 h.2.2.1 h.2.2.2)
        (Collar.disjoint_range_outer_shrink h.2.1) L₁ L₂
      rw [h.collarAction_mk_mk R A hL, SkeinModule.coeffChange_mk, SkeinModule.coeffChange_mk,
        SkeinModule.coeffChange_mk, h.collarAction_mk_mk R' A' hL]
    | hadd u v hu hv => simp only [map_add, hu, hv]
    | hsmul r u hu => simp only [map_smul, map_smulₛₗ, hu]
  | hadd x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | hsmul r x hx => simp only [map_smul, LinearMap.smul_apply, map_smulₛₗ, hx]

/-- The change of coefficients commutes with polynomials in an element of a skein algebra. -/
theorem SkeinAlgebra.coeffChange_aeval (x : SkeinAlgebra oF R A) (P : R[X]) :
    SkeinModule.coeffChange (thickenedOrientation oF) f hA (aeval x P) =
      aeval (SkeinModule.coeffChange (thickenedOrientation oF) f hA x) (P.map f) := by
  induction P using Polynomial.induction_on with
  | C r =>
    rw [aeval_C, Polynomial.map_C, aeval_C, Algebra.algebraMap_eq_smul_one, map_smulₛₗ,
      SkeinAlgebra.coeffChange_one, Algebra.algebraMap_eq_smul_one]
  | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.map_add, map_add]
  | monomial n r h =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, SkeinAlgebra.coeffChange_mul, h]
    simp only [Polynomial.map_mul, Polynomial.map_X, map_mul, aeval_X]

end Collar

/-- The change of coefficients keeps the threaded curves of the torus. -/
theorem coeffChange_torusThreaded (v : ℤ × ℤ) :
    SkeinModule.coeffChange (thickenedOrientation Surface.torusOrientation) f hA
        (torusThreaded R A v) = torusThreaded R' A' v := by
  unfold torusThreaded
  rw [SkeinAlgebra.coeffChange_aeval, Chebyshev.map_C]
  unfold curveClass
  rw [SkeinModule.coeffChange_mk]

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The change of coefficients commutes with the inclusion in the sphere. -/
theorem coeffChange_inclusionToSphere (v : KnotSkeinModule K R A) :
    SkeinModule.coeffChange (Manifold.sphereOrientation 3) f hA (inclusionToSphere K R A v) =
      inclusionToSphere K R' A'
        (SkeinModule.coeffChange ((Manifold.sphereOrientation 3).restrictOpens K.complement) f hA
          v) := by
  have hval := (Manifold.sphereOrientation 3).restrictOpens_preserves K.complement
  induction v using SkeinModule.induction_on with
  | hmk L =>
    unfold inclusionToSphere
    rw [SkeinModule.map_mk contMDiff_subtype_val Subtype.val_injective hval,
      SkeinModule.coeffChange_mk, SkeinModule.coeffChange_mk,
      SkeinModule.map_mk contMDiff_subtype_val Subtype.val_injective hval]
  | hadd u v hu hv => simp only [map_add, hu, hv]
  | hsmul r u hu => simp only [map_smul, map_smulₛₗ, hu]

/-- The change of coefficients commutes with the threaded curves acting on a knot complement. -/
theorem coeffChange_peripheralAction_threaded {T : Knot.Tube K}
    (h : IsCollarOfEnd Surface.torusOrientation
      ((Manifold.sphereOrientation 3).restrictOpens K.complement) (tubeCollar T))
    (v : ℤ × ℤ) (u : KnotSkeinModule K R A) :
    SkeinModule.coeffChange ((Manifold.sphereOrientation 3).restrictOpens K.complement) f hA
        (peripheralAction h R A (QuantumTorus.threaded A detForm v) u) =
      peripheralAction h R' A' (QuantumTorus.threaded A' detForm v)
        (SkeinModule.coeffChange ((Manifold.sphereOrientation 3).restrictOpens K.complement) f hA
          u) := by
  rw [peripheralAction_threaded, peripheralAction_threaded]
  exact (coeffChange_collarAction f hA h _ u).trans (by rw [coeffChange_torusThreaded])

end Skein

end
