/-
Finite-dimensional vector spaces over a field `K`, as a category linear over a subfield `k`.
-/
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Vector spaces over an extension field as a linear category over the base field

Let `K` be a field that is an algebra over a field `k`, for example an extension field.
Mathlib makes the category `FGModuleCat K` of finite-dimensional `K`-vector spaces a
`k`-linear category: a scalar of `k` acts on morphisms through its image in `K`.  This file
records how the `k`-linear structure differs from the `K`-linear one:

* the morphism spaces are finite-dimensional over `k` when `K` is, and the endomorphisms of
  `K` are not when `K` is not;
* the tensor product of morphisms is `k`-bilinear;
* the scalars `k` embed in the endomorphisms of the unit object, and fill them exactly when
  `k → K` is bijective.

It closes with the two standard extensions: the real numbers are not finite-dimensional over
the rationals, and the complex numbers are a finite extension of the real numbers and strictly
larger.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe u

section Extension

variable (k K : Type u) [Field k] [Field K] [Algebra k K]

open ModuleCat in
/-- Morphisms of finite-dimensional `K`-vector spaces are the `K`-linear maps, linearly over
a field `k` acting through `K`. -/
noncomputable def fgModuleCatHomLinearEquiv (V W : FGModuleCat.{u} K) :
    (V ⟶ W) ≃ₗ[k] (V.obj →ₗ[K] W.obj) :=
  (InducedCategory.homLinearEquiv (R := k)).trans (ModuleCat.homLinearEquiv (S := k))

open ModuleCat in
/-- A scalar of `k` acts on a morphism of `K`-vector spaces as its image in `K` does. -/
theorem fgModuleCat_smul_hom_eq {V W : FGModuleCat.{u} K} (r : k) (f : V ⟶ W) :
    r • f = algebraMap k K r • f := by
  apply FGModuleCat.hom_ext
  ext x
  change r • f.hom.hom x = algebraMap k K r • f.hom.hom x
  rw [algebraMap_smul]

open ModuleCat in
/-- Over a finite extension `K` of `k`, the morphism spaces of finite-dimensional
`K`-vector spaces are finite-dimensional over `k`. -/
theorem fgModuleCat_finite_hom_of_finite [Module.Finite k K] (V W : FGModuleCat.{u} K) :
    Module.Finite k (V ⟶ W) := by
  have : Module.Finite K (V.obj →ₗ[K] W.obj) := inferInstance
  have : Module.Finite k (V.obj →ₗ[K] W.obj) := Module.Finite.trans K _
  exact Module.Finite.equiv (fgModuleCatHomLinearEquiv k K V W).symm

/-- Over an infinite extension `K` of `k`, the endomorphisms of the one-dimensional
`K`-vector space are not finite-dimensional over `k`. -/
theorem fgModuleCat_not_finite_end (h : ¬ Module.Finite k K) :
    ¬ Module.Finite k (FGModuleCat.of K K ⟶ FGModuleCat.of K K) := by
  intro hfin
  apply h
  let l : (FGModuleCat.of K K ⟶ FGModuleCat.of K K) →ₗ[k] K :=
    { toFun := fun f => f.hom.hom (1 : K)
      map_add' := fun _ _ => rfl
      map_smul' := fun r f => by
        rw [fgModuleCat_smul_hom_eq k K r f]
        change algebraMap k K r • f.hom.hom (1 : K) = r • f.hom.hom (1 : K)
        rw [algebraMap_smul] }
  refine Module.Finite.of_surjective l fun c => ⟨c • 𝟙 _, ?_⟩
  change c • (1 : K) = c
  simp

/-- The tensor product of finite-dimensional `K`-vector spaces is bilinear on morphisms over
any field `k` acting through `K`. -/
theorem fgModuleCat_monoidalLinear_of_algebra : MonoidalLinear k (FGModuleCat.{u} K) where
  whiskerLeft_smul X _ _ r f := by
    rw [fgModuleCat_smul_hom_eq k K r f, fgModuleCat_smul_hom_eq k K r (X ◁ f),
      MonoidalLinear.whiskerLeft_smul]
  smul_whiskerRight r _ _ f X := by
    rw [fgModuleCat_smul_hom_eq k K r f, fgModuleCat_smul_hom_eq k K r (f ▷ X),
      MonoidalLinear.smul_whiskerRight]

/-- The scalar `a` of `k`, seen as an endomorphism of the unit object `K`, sends `1` to the
image of `a` in `K`. -/
theorem fgModuleCat_algebraMap_unit_end_apply (a : k) :
    (algebraMap k (End (𝟙_ (FGModuleCat.{u} K))) a).hom.hom (1 : K) = algebraMap k K a := by
  rw [Algebra.algebraMap_eq_smul_one, fgModuleCat_smul_hom_eq]
  change algebraMap k K a • (1 : K) = algebraMap k K a
  simp

/-- The scalars of `k` embed in the endomorphisms of the unit object of `FGModuleCat K`. -/
theorem fgModuleCat_unit_end_injective :
    Function.Injective (algebraMap k (End (𝟙_ (FGModuleCat.{u} K)))) := by
  intro a b hab
  apply (algebraMap k K).injective
  rw [← fgModuleCat_algebraMap_unit_end_apply, ← fgModuleCat_algebraMap_unit_end_apply, hab]

/-- The scalars of `k` are all the endomorphisms of the unit object of `FGModuleCat K`
exactly when `k → K` is bijective. -/
theorem fgModuleCat_unit_end_bijective_iff :
    Function.Bijective (algebraMap k (End (𝟙_ (FGModuleCat.{u} K)))) ↔
      Function.Bijective (algebraMap k K) := by
  constructor
  · rintro ⟨-, hsurj⟩
    refine ⟨(algebraMap k K).injective, fun c => ?_⟩
    obtain ⟨a, ha⟩ := hsurj (c • 𝟙 (𝟙_ (FGModuleCat.{u} K)))
    refine ⟨a, ?_⟩
    rw [← fgModuleCat_algebraMap_unit_end_apply, ha]
    change c • (1 : K) = c
    simp
  · rintro ⟨-, hsurj⟩
    refine ⟨fgModuleCat_unit_end_injective k K, fun f => ?_⟩
    obtain ⟨a, ha⟩ := hsurj (f.hom.hom (1 : K))
    refine ⟨a, ?_⟩
    apply FGModuleCat.hom_ext
    apply LinearMap.ext_ring
    rw [fgModuleCat_algebraMap_unit_end_apply, ha]

end Extension

/-- The real numbers are not finite-dimensional over the rational numbers. -/
theorem not_finite_rat_real : ¬ Module.Finite ℚ ℝ := by
  intro h
  have e : ℝ ≃ₗ[ℚ] (Fin (Module.finrank ℚ ℝ) → ℚ) := LinearEquiv.ofFinrankEq _ _ (by simp)
  have : Countable ℝ := Function.Injective.countable e.injective
  exact Cardinal.not_countable_real (Set.countable_univ_iff.mpr this)

/-- The complex numbers are finite-dimensional over the real numbers. -/
theorem finite_real_complex : Module.Finite ℝ ℂ :=
  inferInstance

/-- Not every complex number is real. -/
theorem not_surjective_algebraMap_real_complex : ¬ Function.Surjective (algebraMap ℝ ℂ) := by
  intro h
  obtain ⟨x, hx⟩ := h Complex.I
  have := congrArg Complex.im hx
  simp at this

end TensorCat
