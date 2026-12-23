/-
Change of coefficients of the skein algebra of a surface.
-/
import Canon.Lemmas.Skein.ModuleBaseChange
import Canon.Lemmas.Skein.ModuleLift
import Canon.Lemmas.Skein.Algebra
import Canon.Skein.CurveClass

/-!
# Change of coefficients of the skein algebra of a surface

For a homomorphism of commutative rings `R → R'` and a unit `A` of `R`, the skein module of a
manifold over `R'` at the image of `A` is the base change of the skein module over `R` at `A`
(`Skein.SkeinModule.baseChangeEquiv`).  For a thickened surface the resulting map of skein
algebras `x ↦ 1 ⊗ x` is a ring homomorphism (`Skein.SkeinAlgebra.coeffHom`): it sends the class
of a framed link to its class, and the product is the stacking of framed links over either
ring.  It is semilinear along `R → R'`, sends the class of a system of curves to its class and
commutes with the evaluation of polynomials.
-/

open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace Skein

namespace SkeinAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ)
  (R' : Type*) [CommRing R'] [Algebra R R']

/-- The change of coefficients of the skein algebra of a surface along a homomorphism of
commutative rings `R → R'`, as an additive map: the class of a framed link over `R` goes to its
class over `R'`. -/
def coeffAddHom :
    SkeinAlgebra o R A →+ SkeinAlgebra o R' (Units.map (algebraMap R R' : R →* R') A) where
  toFun x := SkeinModule.baseChangeEquiv (thickenedOrientation o) R A R' ((1 : R') ⊗ₜ[R] x)
  map_zero' := by rw [TensorProduct.tmul_zero, map_zero]
  map_add' x y := by rw [TensorProduct.tmul_add, map_add]

/-- The change of coefficients sends the class of a framed link to its class. -/
theorem coeffAddHom_mk (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    coeffAddHom o R A R' (SkeinModule.mk (thickenedOrientation o) R A L) =
      SkeinModule.mk (thickenedOrientation o) R' (Units.map (algebraMap R R' : R →* R') A) L :=
  (SkeinModule.baseChangeEquiv_tmul_mk (thickenedOrientation o) R A R' 1 L).trans (one_smul _ _)

/-- The change of coefficients is semilinear along `R → R'`. -/
theorem coeffAddHom_smul (r : R) (x : SkeinAlgebra o R A) :
    coeffAddHom o R A R' (r • x) = algebraMap R R' r • coeffAddHom o R A R' x := by
  show SkeinModule.baseChangeEquiv (thickenedOrientation o) R A R' ((1 : R') ⊗ₜ[R] (r • x)) =
    algebraMap R R' r •
      SkeinModule.baseChangeEquiv (thickenedOrientation o) R A R' ((1 : R') ⊗ₜ[R] x)
  rw [← map_smul, TensorProduct.smul_tmul', ← TensorProduct.smul_tmul, Algebra.smul_def,
    mul_one, smul_eq_mul, mul_one]

/-- The change of coefficients is multiplicative. -/
theorem coeffAddHom_mul [T2Space F] (x y : SkeinAlgebra o R A) :
    coeffAddHom o R A R' (x * y) = coeffAddHom o R A R' x * coeffAddHom o R A R' y := by
  refine SkeinModule.induction_on (thickenedOrientation o) R A
    (p := fun x => coeffAddHom o R A R' (x * y) =
      coeffAddHom o R A R' x * coeffAddHom o R A R' y) x (fun L₁ => ?_)
    (fun u v hu hv => by rw [add_mul, map_add, map_add, hu, hv, add_mul])
    (fun r u hu => by rw [smul_mul_assoc, coeffAddHom_smul, coeffAddHom_smul, hu, smul_mul_assoc])
  refine SkeinModule.induction_on (thickenedOrientation o) R A
    (p := fun y => coeffAddHom o R A R' (SkeinModule.mk (thickenedOrientation o) R A L₁ * y) =
      coeffAddHom o R A R' (SkeinModule.mk (thickenedOrientation o) R A L₁) *
        coeffAddHom o R A R' y) y (fun L₂ => ?_)
    (fun u v hu hv => by rw [mul_add, map_add, map_add, hu, hv, mul_add])
    (fun r u hu => by rw [mul_smul_comm, coeffAddHom_smul, coeffAddHom_smul, hu, mul_smul_comm])
  rw [mk_mul_mk, coeffAddHom_mk, coeffAddHom_mk, coeffAddHom_mk, mk_mul_mk]

/-- The change of coefficients of the skein algebra of a surface along a homomorphism of
commutative rings `R → R'`, as a ring homomorphism. -/
def coeffHom [T2Space F] :
    SkeinAlgebra o R A →+* SkeinAlgebra o R' (Units.map (algebraMap R R' : R →* R') A) :=
  { coeffAddHom o R A R' with
    map_one' := by
      show coeffAddHom o R A R' 1 = 1
      rw [one_def, coeffAddHom_mk, one_def]
    map_mul' := coeffAddHom_mul o R A R' }

/-- **Universal coefficient property of the skein algebra of a surface.**  The skein algebra
over `R'` at the image of `A` is the base change of the skein algebra over `R` at `A`. -/
def baseChangeAlgEquiv [T2Space F] :
    R' ⊗[R] SkeinAlgebra o R A ≃ₐ[R']
      SkeinAlgebra o R' (Units.map (algebraMap R R' : R →* R') A) :=
  AlgEquiv.ofLinearEquiv (SkeinModule.baseChangeEquiv (thickenedOrientation o) R A R')
    (map_one (coeffHom o R A R'))
    fun x y => by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x x' hx hx' => rw [add_mul, map_add, map_add, hx, hx', add_mul]
      | tmul r a =>
        induction y using TensorProduct.induction_on with
        | zero => simp
        | add y y' hy hy' => rw [mul_add, map_add, map_add, hy, hy', mul_add]
        | tmul r' a' =>
          have key : ∀ (s : R') (z : SkeinAlgebra o R A),
              SkeinModule.baseChangeEquiv (thickenedOrientation o) R A R' (s ⊗ₜ[R] z) =
                s • coeffHom o R A R' z := fun s z => by
            show _ = s • SkeinModule.baseChangeEquiv (thickenedOrientation o) R A R'
              ((1 : R') ⊗ₜ[R] z)
            rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          rw [Algebra.TensorProduct.tmul_mul_tmul, key, key, key, map_mul, smul_mul_smul_comm]

/-- The change of coefficients sends the class of a framed link to its class. -/
theorem coeffHom_mk [T2Space F] (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    coeffHom o R A R' (SkeinModule.mk (thickenedOrientation o) R A L) =
      SkeinModule.mk (thickenedOrientation o) R' (Units.map (algebraMap R R' : R →* R') A) L :=
  coeffAddHom_mk o R A R' L

/-- The change of coefficients is semilinear along `R → R'`. -/
theorem coeffHom_smul [T2Space F] (r : R) (x : SkeinAlgebra o R A) :
    coeffHom o R A R' (r • x) = algebraMap R R' r • coeffHom o R A R' x :=
  coeffAddHom_smul o R A R' r x

/-- The change of coefficients commutes with the structure maps of the two skein algebras. -/
theorem coeffHom_comp_algebraMap [T2Space F] :
    (coeffHom o R A R').comp (algebraMap R (SkeinAlgebra o R A)) =
      (algebraMap R' (SkeinAlgebra o R' (Units.map (algebraMap R R' : R →* R') A))).comp
        (algebraMap R R') := by
  ext r
  show coeffHom o R A R' (algebraMap R (SkeinAlgebra o R A) r) =
    algebraMap R' (SkeinAlgebra o R' (Units.map (algebraMap R R' : R →* R') A)) (algebraMap R R' r)
  rw [Algebra.algebraMap_eq_smul_one (A := SkeinAlgebra o R A), coeffHom_smul, map_one,
    ← Algebra.algebraMap_eq_smul_one]

/-- The change of coefficients sends the class of a system of curves to its class. -/
theorem coeffHom_curveClass [T2Space F] (C : Set F) :
    coeffHom o R A R' (curveClass o R A C) =
      curveClass o R' (Units.map (algebraMap R R' : R →* R') A) C :=
  coeffHom_mk o R A R' _

/-- The change of coefficients sends a polynomial in an element of the skein algebra to the
polynomial with the coefficients changed, in the image of the element. -/
theorem coeffHom_aeval [T2Space F] (x : SkeinAlgebra o R A) (p : Polynomial R) :
    coeffHom o R A R' (Polynomial.aeval x p) =
      Polynomial.aeval (coeffHom o R A R' x) (p.map (algebraMap R R')) := by
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, coeffHom_comp_algebraMap, Polynomial.aeval_def,
    Polynomial.eval₂_map]

end SkeinAlgebra

end Skein
