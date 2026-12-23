import Canon.Lemmas.AlgebraicGeometry.ConstantPoint
import Canon.Lemmas.AlgebraicGeometry.PointwiseEquivariance.PointValues
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Torus
import Canon.Lemmas.StatementNotions.EquivariantSheaf.CoverScheme.Action

/-!
# The points of the multiplicative group

The points of the multiplicative group over the complex numbers are the non-zero numbers, and its
functions are the regular functions of these points.

## Main definitions and results

* `FurtherTheory.EquivariantSheaf.numberPoint`: the point of a number.
* `FurtherTheory.EquivariantSheaf.numberPoint_surjective`: every point comes from a number.
* `FurtherTheory.EquivariantSheaf.groupFunctionEquiv`: the functions.
-/

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.SpecAction
open ComplementaryLemmas
open ComplementaryLemmas.CameralPresentation (comorphism comorphism_injective scalars)
open LaurentPolynomial LaurentCoaction TensorProduct
open scoped MonObj

noncomputable section

namespace FurtherTheory.EquivariantSheaf

/-- The value of a Laurent polynomial at a number. -/
def numberValue (t : ℂˣ) : ℂ[T;T⁻¹] →ₐ[ℂ] ℂ :=
  ((RegularFunctions.units ℂ).eval t).comp (RegularFunctions.laurentToUnits ℂ)

/-- The value of a power of the variable. -/
theorem numberValue_T (t : ℂˣ) (n : ℤ) : numberValue t (T n) = (t ^ n : ℂˣ) :=
  (RegularFunctions.eval_laurentToUnits _ t).trans (eval₂_T _ _ n)

/-- Maps from the Laurent polynomials agree if they agree on the powers of the variable. -/
theorem numberValue_eq {f : ℂ[T;T⁻¹] →ₐ[ℂ] ℂ} {t : ℂˣ} (h : ∀ n, f (T n) = (t ^ n : ℂˣ)) :
    numberValue t = f :=
  AddMonoidAlgebra.algHom_ext (fun n => (numberValue_T t n).trans (h n).symm)
    (Subsingleton.elim _ _)

/-- A Laurent polynomial in two variables at two numbers. -/
theorem productMap_numberValue_comul (s t : ℂˣ) :
    ((Algebra.TensorProduct.productMap (numberValue s) (numberValue t)).comp
      (Bialgebra.comulAlgHom ℂ ℂ[T;T⁻¹])) = numberValue (s * t) := by
  refine (numberValue_eq fun n => ?_).symm
  refine (congrArg (Algebra.TensorProduct.productMap (numberValue s) (numberValue t))
    (comul_T n)).trans ?_
  rw [Algebra.TensorProduct.productMap_apply_tmul, numberValue_T, numberValue_T, mul_zpow,
    Units.val_mul]

/-- The value of a Laurent polynomial at one. -/
theorem numberValue_one : numberValue 1 = Bialgebra.counitAlgHom ℂ ℂ[T;T⁻¹] :=
  numberValue_eq fun n => by
    rw [one_zpow, Units.val_one]
    exact counit_T n

variable {S : Over (Spec (.of ℂ))}

variable (S) in
/-- The point of the multiplicative group of a number. -/
def numberPoint : ℂˣ →* (S ⟶ multiplicativeGroup) where
  toFun t := constantPoint S (numberValue t)
  map_one' := (congrArg (constantPoint S) numberValue_one).trans constantPoint_counit
  map_mul' s t := constantPoint_mul fun x => (congr($(productMap_numberValue_comul s t) x)).symm

variable (S) in
/-- The comorphism of the point of a number. -/
theorem comorphism_numberPoint (t : ℂˣ) (x : ℂ[T;T⁻¹]) :
    comorphism (k := ℂ) (R := ℂ[T;T⁻¹]) (numberPoint S t) x = scalars S (numberValue t x) :=
  comorphism_constantPoint _ x

/-- **Every point of the multiplicative group is a number.** -/
theorem numberPoint_surjective :
    Function.Surjective (numberPoint (𝟙_ (Over (Spec (.of ℂ))))) := fun y => by
  obtain ⟨χ, hχ⟩ := constantPoint_surjective (k := ℂ) (A := ℂ[T;T⁻¹]) y
  have h : numberValue (Units.map (χ : ℂ[T;T⁻¹] →* ℂ) (unitT ℂ)) = χ := numberValue_eq fun n => by
    rw [← map_zpow, Units.coe_map, coe_unitT_zpow]
    rfl
  exact ⟨_, (congrArg (constantPoint (𝟙_ (Over (Spec (.of ℂ))))) h).trans hχ⟩

instance : IsAffine multiplicativeGroup.left :=
  inferInstanceAs (IsAffine (Spec _))

/-- The functions on the multiplicative group are the regular functions on its points. -/
def groupFunctionEquiv :
    Γ(multiplicativeGroup.left, ⊤) ≃+* (RegularFunctions.units ℂ).toSubalgebra :=
  (Scheme.ΓSpecIso (.of ℂ[T;T⁻¹])).commRingCatIsoToRingEquiv.trans
    (RingEquiv.ofBijective (RegularFunctions.laurentToUnits ℂ)
      (RegularFunctions.laurentToUnits_bijective ℂ))

/-- The functions on the point are the numbers. -/
theorem hom_scalars (c : ℂ) :
    (Scheme.ΓSpecIso (.of ℂ)).hom (scalars (𝟙_ (Over (Spec (.of ℂ)))) c) = c :=
  congrArg (fun g => g.hom c) (Scheme.ΓSpecIso (.of ℂ)).inv_hom_id

/-- The value of a function at a number. -/
theorem groupFunctionEquiv_apply (h : Γ(multiplicativeGroup.left, ⊤)) (t : ℂˣ) :
    (groupFunctionEquiv h).1 t = Scheme.Modules.pointValue (numberPoint (𝟙_ _) t) h := by
  let e := (Scheme.ΓSpecIso (.of ℂ[T;T⁻¹])).commRingCatIsoToRingEquiv
  obtain ⟨x, rfl⟩ := e.symm.surjective h
  refine Eq.trans ?_ ((hom_scalars (numberValue t x)).symm.trans
    (congrArg (Scheme.ΓSpecIso (.of ℂ)).hom (comorphism_numberPoint (𝟙_ _) t x).symm))
  exact congrArg (numberValue t) (e.apply_symm_apply x)

end FurtherTheory.EquivariantSheaf
