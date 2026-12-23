/-
Formal series of forms paired with curves of tensors.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.Span
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Formal forms on curves

An algebra map `σ` takes the functions of the parameter to an algebra `A`, such as that of formal
series, and `φ` is a linear form on tensors with values in `A`.  They pair with a curve through
its coordinates in a basis.  If the pairing kills a family, it kills the relations of the family.

## Main definitions

* `FarTopology.ConformalBlocks.curvePairing`: the pairing.

## Main results

* `FarTopology.ConformalBlocks.coeff_curvePairing_familyAction`: its coefficients on relations.
* `FarTopology.ConformalBlocks.curvePairing_eq_zero_of_mem`: it kills the relations.
-/

noncomputable section

open scoped TensorProduct
open CFT LieAlgebra LieAlgebra.AffineLaurent Submodule

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FarTopology.ConformalBlocks

attribute [local instance] parameterCommRing

variable {P : Type*} {R : Subalgebra ℂ (P → ℂ)} {V : Type*} [AddCommGroup V] [Module ℂ V]
  {A : Type*} [CommRing A] [Algebra ℂ A]

/-- A coordinate of a curve, as a function of the parameter in `R`. -/
def curveCoord (F : parameterCurves R V) (a : Module.Basis.ofVectorSpaceIndex ℂ V) : R :=
  ⟨_, form_comp_mem ((Module.Basis.ofVectorSpace ℂ V).coord a) F⟩

/-- The coordinates of a sum of curves. -/
theorem curveCoord_add (F G : parameterCurves R V) (a : Module.Basis.ofVectorSpaceIndex ℂ V) :
    curveCoord (F + G) a = curveCoord F a + curveCoord G a :=
  Subtype.ext <| funext fun t => map_add ((Module.Basis.ofVectorSpace ℂ V).coord a) (F.1 t) (G.1 t)

/-- The coordinates of a multiple of a curve. -/
theorem curveCoord_smul (r : R) (F : parameterCurves R V)
    (a : Module.Basis.ofVectorSpaceIndex ℂ V) : curveCoord (r • F) a = r * curveCoord F a :=
  Subtype.ext <| funext fun t =>
    map_smul ((Module.Basis.ofVectorSpace ℂ V).coord a) (r.1 t) (F.1 t)

/-- The coordinates of a constant curve. -/
theorem curveCoord_constCurve (v : V) (a : Module.Basis.ofVectorSpaceIndex ℂ V) :
    curveCoord (constCurve R v) a =
      algebraMap ℂ R ((Module.Basis.ofVectorSpace ℂ V).repr v a) :=
  rfl

/-- A curve has finitely many non-zero coordinates. -/
theorem finite_support_curveCoord (F : parameterCurves R V) :
    (Function.support (curveCoord F)).Finite := by
  induction F using curve_induction with
  | const v =>
    refine ((Module.Basis.ofVectorSpace ℂ V).repr v).support.finite_toSet.subset fun a ha => ?_
    simp only [Function.mem_support, curveCoord_constCurve] at ha
    exact Finsupp.mem_support_iff.2 fun h => ha (by rw [h, map_zero])
  | zero =>
    refine Set.finite_empty.subset fun a ha => ha ?_
    exact Subtype.ext (funext fun t => map_zero ((Module.Basis.ofVectorSpace ℂ V).coord a))
  | add F G hF hG =>
    refine (hF.union hG).subset fun a ha => ?_
    rw [Function.mem_support, curveCoord_add] at ha
    by_contra h
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
    exact ha (by rw [h.1, h.2, add_zero])
  | smul r F hF =>
    refine hF.subset fun a ha => ?_
    rw [Function.mem_support, curveCoord_smul] at ha
    exact fun h => ha (by rw [h, mul_zero])

/-- **The pairing of a form with values in `A` with a curve.** -/
def curvePairing (σ : R →ₐ[ℂ] A) (φ : V →ₗ[ℂ] A) (F : parameterCurves R V) : A :=
  ∑ᶠ a, σ (curveCoord F a) * φ (Module.Basis.ofVectorSpace ℂ V a)

variable (σ : R →ₐ[ℂ] A) (φ : V →ₗ[ℂ] A)

/-- The terms of the pairing are finitely many. -/
theorem finite_support_curvePairing (F : parameterCurves R V) : (Function.support fun a =>
    σ (curveCoord F a) * φ (Module.Basis.ofVectorSpace ℂ V a)).Finite :=
  (finite_support_curveCoord F).subset fun a ha h => ha (by simp [h])

/-- The pairing is additive. -/
theorem curvePairing_add (F G : parameterCurves R V) :
    curvePairing σ φ (F + G) = curvePairing σ φ F + curvePairing σ φ G := by
  simp only [curvePairing]
  rw [← finsum_add_distrib (finite_support_curvePairing σ φ F)
    (finite_support_curvePairing σ φ G)]
  exact finsum_congr fun a => by rw [curveCoord_add, map_add, add_mul]

/-- The pairing is linear over the functions of the parameter. -/
theorem curvePairing_smul (r : R) (F : parameterCurves R V) :
    curvePairing σ φ (r • F) = σ r * curvePairing σ φ F := by
  simp only [curvePairing]
  rw [mul_finsum' _ _ (finite_support_curvePairing σ φ F)]
  exact finsum_congr fun a => by rw [curveCoord_smul, map_mul, mul_assoc]

/-- The pairing with zero. -/
theorem curvePairing_zero : curvePairing σ φ (0 : parameterCurves R V) = 0 := by
  have h := curvePairing_smul σ φ 0 (0 : parameterCurves R V)
  rwa [map_zero, zero_mul, smul_zero] at h

/-- The pairing with a constant curve is the value of the form. -/
theorem curvePairing_constCurve (v : V) : curvePairing σ φ (constCurve R v) = φ v := by
  set b := Module.Basis.ofVectorSpace ℂ V
  rw [curvePairing, finsum_eq_sum_of_support_subset _ (s := (b.repr v).support) fun a ha => ?_]
  · conv_rhs => rw [← b.linearCombination_repr v, Finsupp.linearCombination_apply, Finsupp.sum,
      map_sum]
    exact Finset.sum_congr rfl fun a _ => by
      rw [curveCoord_constCurve, AlgHom.commutes, map_smul, Algebra.smul_def]
  · simp only [Function.mem_support, curveCoord_constCurve] at ha
    exact Finsupp.mem_support_iff.2 fun h => ha (by rw [h, map_zero, map_zero, zero_mul])

/-- The pairing with a finite sum. -/
theorem curvePairing_sum {α : Type*} (s : Finset α) (F : α → parameterCurves R V) :
    curvePairing σ φ (∑ a ∈ s, F a) = ∑ a ∈ s, curvePairing σ φ (F a) :=
  map_sum (AddMonoidHom.mk' (curvePairing σ φ) (curvePairing_add σ φ)) F s

section Relations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {g : Type*} [LieRing g] [LieAlgebra ℂ g]
  {κ : LinearMap.BilinForm ℂ g} {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {ℓ : ℂ}
  {H : ι → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
  {ρ : ∀ i, LevelModule hκ hκs ℓ (H i)} (hsm : ∀ i, IsSmoothModule (ρ i))

/-- A family on a constant curve pairs through finitely many coefficients. -/
theorem exists_curvePairing_familyAction_eq (σ : R →ₐ[ℂ] A) (φ : (⨂[ℂ] i, H i) →ₗ[ℂ] A) (x : g)
    (c : seriesFamilies R ι) {N : ℤ} (hN : ∀ t i, ∀ k < N, (c.1 t i).coeff k = 0)
    (v : ⨂[ℂ] i, H i) : ∃ M : ℤ, ∀ hi, M ≤ hi →
      curvePairing σ φ (familyAction hsm x c (constCurve R v)) = ∑ i, ∑ k ∈ Finset.Icc N hi,
        σ ⟨_, c.2.2 i k⟩ * φ (tupleAction ρ (monomialAt i k) x v) := by
  obtain ⟨M, hM⟩ := exists_tupleAction_eq_sum hsm v
  refine ⟨M, fun hi hhi => ?_⟩
  have h : familyAction hsm x c (constCurve R v) = ∑ i, ∑ k ∈ Finset.Icc N hi,
      (⟨_, c.2.2 i k⟩ : R) • constCurve R (tupleAction ρ (monomialAt i k) x v) :=
    Subtype.ext <| funext fun t => by
      simp only [familyAction_apply, constCurve_apply, hM N hi hhi (c.1 t) x (hN t),
        AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
      rfl
  simp only [h, curvePairing_sum, curvePairing_smul, curvePairing_constCurve]

/-- **The coefficients of the pairing on a relation**: the tuples `e k` whose coefficients are
the coefficients of order `k` of those of the family act on the coefficients of the form. -/
theorem coeff_curvePairing_familyAction (σ : R →ₐ[ℂ] PowerSeries ℂ)
    (φ : (⨂[ℂ] i, H i) →ₗ[ℂ] PowerSeries ℂ) (x : g) (c : seriesFamilies R ι)
    {e : ℕ → ι → LaurentSeries ℂ}
    (he : ∀ k i n, (e k i).coeff n = PowerSeries.coeff k (σ ⟨_, c.2.2 i n⟩))
    (v : ⨂[ℂ] i, H i) (D : ℕ) :
    PowerSeries.coeff D (curvePairing σ φ (familyAction hsm x c (constCurve R v))) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal D,
        PowerSeries.coeff p.2 (φ (tupleAction ρ (e p.1) x v)) := by
  obtain ⟨N, hN⟩ := c.2.1
  obtain ⟨M, hM⟩ := exists_curvePairing_familyAction_eq hsm σ φ x c hN v
  obtain ⟨M', hM'⟩ := exists_tupleAction_eq_sum hsm v
  have heN : ∀ k i, ∀ n < N, (e k i).coeff n = 0 := fun k i n hn => by
    rw [he, show (⟨_, c.2.2 i n⟩ : R) = 0 from Subtype.ext (funext fun t => hN t i n hn), map_zero,
      map_zero]
  rw [hM (max M M') (le_max_left _ _)]
  simp only [map_sum, PowerSeries.coeff_mul, hM' N (max M M') (le_max_right _ _) _ x (heN _),
    map_smul, he, smul_eq_mul]
  rw [Finset.sum_comm (s := Finset.HasAntidiagonal.antidiagonal D)]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

variable {E : Set (seriesFamilies R ι)}

/-- A form killed by the families of `E` at constant curves is killed by all their relations. -/
theorem curvePairing_eq_zero_of_mem (σ : R →ₐ[ℂ] A) {φ : (⨂[ℂ] i, H i) →ₗ[ℂ] A}
    (hφ : ∀ c ∈ E, ∀ x v, curvePairing σ φ (familyAction hsm x c (constCurve R v)) = 0)
    {F : parameterCurves R (⨂[ℂ] i, H i)} (hF : F ∈ relationCurves E hsm) :
    curvePairing σ φ F = 0 := by
  induction hF using span_induction with
  | mem F hF => obtain ⟨c, hc, x, v, rfl⟩ := hF; exact hφ c hc x v
  | zero => exact curvePairing_zero σ φ
  | add F G _ _ hF hG => rw [curvePairing_add, hF, hG, add_zero]
  | smul r F _ hF => rw [curvePairing_smul, hF, mul_zero]

end Relations

end FarTopology.ConformalBlocks
