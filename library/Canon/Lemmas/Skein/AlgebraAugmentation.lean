/-
The augmentation of a skein algebra at a parameter with `A + A⁻¹ = 1`.
-/
import Canon.Lemmas.Skein.Algebra
import Canon.Lemmas.Skein.ModuleLift
import Canon.Lemmas.Skein.RelatorFunctional
import Canon.Skein.CurveClass
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# The augmentation of a skein algebra at a sixth root of unity

When the skein parameter satisfies `A + A⁻¹ = 1`, the function equal to `1` on all framed links
satisfies both Kauffman bracket skein relations: `1 = A + A⁻¹` and `1 = -(A² + A⁻²)`.  On the
skein algebra of an oriented surface the induced linear form is multiplicative, because the
product of two link classes is a link class: it is a homomorphism of algebras to the ground
ring, and over a field it gives an irreducible representation of dimension one, in which every
link class acts as the identity.

The complex number `1/2 + (√3/2) i` is such a parameter: its cube is `-1` and its square is a
primitive cube root of unity.

## Main definitions

* `Skein.SkeinAlgebra.augmentation`: the algebra map with value `1` on every link class.
* `Skein.SkeinAlgebra.augmentationRep`: the representation of dimension one that it defines.
* `Skein.SixthRoot.unit`: the unit `1/2 + (√3/2) i` of `ℂ`.

## Main statements

* `Representation.isIrreducible_of_finrank_eq_one`: representations of dimension one are
  irreducible.
* `Skein.SkeinAlgebra.isIrreducible_augmentationRep`, `augmentationRep_curveClass`.
* `Skein.SixthRoot.unit_add_inv`, `unit_pow_three`, `orderOf_sq`, `eval_C_three_one`.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace Representation

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]

/-- A representation on a vector space of dimension one is irreducible. -/
theorem isIrreducible_of_finrank_eq_one (ρ : Representation k G V) (h : finrank k V = 1) :
    ρ.IsIrreducible := by
  have hs : IsSimpleOrder (Submodule k V) := is_simple_module_of_finrank_eq_one h
  have hinj : Function.Injective (Subrepresentation.toSubmodule (ρ := ρ)) :=
    Subrepresentation.toSubmodule_injective
  refine { exists_pair_ne := ⟨⊥, ⊤, fun hbt => ?_⟩, eq_bot_or_eq_top := fun W => ?_ }
  · exact (bot_ne_top (α := Submodule k V)) (congrArg Subrepresentation.toSubmodule hbt)
  · rcases eq_bot_or_eq_top W.toSubmodule with hW | hW
    · exact Or.inl (hinj hW)
    · exact Or.inr (hinj hW)

end Representation

namespace Skein.SkeinAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (A : Rˣ)

/-- The linear form on the skein algebra with value `1` on the class of every framed link, for
a parameter with `A + A⁻¹ = 1`: the constant function `1` satisfies both skein relations. -/
def augmentationLinear (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) : SkeinAlgebra o R A →ₗ[R] R :=
  SkeinModule.lift (thickenedOrientation o) R A (fun _ => (1 : R)) (fun _ _ _ => rfl)
    (fun _ _ _ _ => by simp only [smul_eq_mul, mul_one]; exact hA.symm)
    (fun _ _ _ => by
      have h := RelatorFunctional.loop_value_eq_one A.mul_inv hA
      simp only [smul_eq_mul, mul_one]
      linear_combination -h)

/-- The linear form takes the value `1` on the class of every framed link. -/
theorem augmentationLinear_mk (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1)
    (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) :
    augmentationLinear o R A hA (SkeinModule.mk (thickenedOrientation o) R A L) = 1 :=
  SkeinModule.lift_mk (thickenedOrientation o) R A _ _ _ _ L

/-- The linear form is multiplicative: the product of two link classes is a link class. -/
theorem augmentationLinear_mul [T2Space S] (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1)
    (x y : SkeinAlgebra o R A) :
    augmentationLinear o R A hA (x * y) =
      augmentationLinear o R A hA x * augmentationLinear o R A hA y := by
  refine SkeinModule.induction_on (thickenedOrientation o) R A
    (p := fun x : SkeinAlgebra o R A => augmentationLinear o R A hA (x * y) =
      augmentationLinear o R A hA x * augmentationLinear o R A hA y)
    x (fun L => ?_) (fun a b ha hb => ?_) (fun r a ha => ?_)
  · refine SkeinModule.induction_on (thickenedOrientation o) R A
      (p := fun y : SkeinAlgebra o R A =>
        augmentationLinear o R A hA (SkeinModule.mk (thickenedOrientation o) R A L * y) =
          augmentationLinear o R A hA (SkeinModule.mk (thickenedOrientation o) R A L) *
            augmentationLinear o R A hA y)
      y (fun L' => ?_) (fun a b ha hb => ?_) (fun r a ha => ?_)
    · rw [mk_mul_mk, augmentationLinear_mk, augmentationLinear_mk, augmentationLinear_mk,
        mul_one]
    · rw [mul_add, map_add, map_add, ha, hb, mul_add]
    · rw [mul_smul_comm, map_smul, map_smul, ha, smul_eq_mul, smul_eq_mul, mul_left_comm]
  · rw [add_mul, map_add, map_add, ha, hb, add_mul]
  · rw [smul_mul_assoc, map_smul, map_smul, ha, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- The augmentation of the skein algebra of an oriented surface at a parameter with
`A + A⁻¹ = 1`: the algebra homomorphism to the ground ring with value `1` on the class of every
framed link. -/
def augmentation [T2Space S] (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) : SkeinAlgebra o R A →ₐ[R] R :=
  AlgHom.ofLinearMap (augmentationLinear o R A hA)
    (by rw [one_def]; exact augmentationLinear_mk o R A hA ∅)
    (augmentationLinear_mul o R A hA)

/-- The augmentation of a skein algebra takes the value `1` on the class of every framed
link. -/
@[simp]
theorem augmentation_mk [T2Space S] (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1)
    (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) :
    augmentation o R A hA (SkeinModule.mk (thickenedOrientation o) R A L) = 1 :=
  augmentationLinear_mk o R A hA L

/-- The one-dimensional representation of the skein algebra given by the augmentation: an
element acts on the ground ring by multiplication by its augmentation. -/
def augmentationRep [T2Space S] (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) :
    SkeinAlgebra o R A →ₐ[R] Module.End R R :=
  (Algebra.ofId R (Module.End R R)).comp (augmentation o R A hA)

/-- In the augmentation representation an element acts by multiplication by its augmentation. -/
theorem augmentationRep_apply [T2Space S] (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1)
    (x : SkeinAlgebra o R A)
    (v : R) : augmentationRep o R A hA x v = augmentation o R A hA x * v := by
  simp [augmentationRep, Algebra.ofId_apply, Module.algebraMap_end_apply]

/-- The class of every framed link acts as the identity in the augmentation representation. -/
theorem augmentationRep_mk [T2Space S] (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1)
    (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) :
    augmentationRep o R A hA (SkeinModule.mk (thickenedOrientation o) R A L) = 1 := by
  ext
  simp [augmentationRep_apply]

/-- Over a field the augmentation representation is irreducible: it has dimension one. -/
theorem isIrreducible_augmentationRep [T2Space S] {k : Type*} [Field k] (A : kˣ)
    (hA : (A : k) + ((A⁻¹ : kˣ) : k) = 1) :
    Representation.IsIrreducible
      (augmentationRep o k A hA : SkeinAlgebra o k A →* Module.End k k) :=
  Representation.isIrreducible_of_finrank_eq_one _ (finrank_self k)


/-- The class of every curve acts as the identity in the augmentation representation. -/
theorem augmentationRep_curveClass [T2Space S] (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (C : Set S) :
    augmentationRep o R A hA (curveClass o R A C) = 1 :=
  augmentationRep_mk o R A hA _

end Skein.SkeinAlgebra

namespace Skein

namespace SixthRoot

/-- The complex number `1/2 + (√3/2) i`. -/
def value : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩

/-- The number `1/2 + (√3/2) i` is a root of `X² - X + 1`. -/
theorem value_sq : value ^ 2 = value - 1 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp only [value, pow_two, Complex.mul_re, Complex.sub_re, Complex.one_re]
    nlinarith [h3]
  · simp only [value, pow_two, Complex.mul_im, Complex.sub_im, Complex.one_im]
    ring

/-- The unit of `ℂ` with value `1/2 + (√3/2) i`, a primitive sixth root of unity. -/
def unit : ℂˣ :=
  ⟨value, 1 - value, by linear_combination -value_sq, by linear_combination -value_sq⟩

/-- The value of the unit. -/
@[simp] theorem coe_unit : (unit : ℂ) = value := rfl

/-- The inverse of the unit is `1/2 - (√3/2) i`. -/
theorem coe_inv_unit : ((unit⁻¹ : ℂˣ) : ℂ) = 1 - value := rfl

/-- `A + A⁻¹ = 1`. -/
theorem unit_add_inv : (unit : ℂ) + ((unit⁻¹ : ℂˣ) : ℂ) = 1 := by
  rw [coe_unit, coe_inv_unit]; ring

/-- `A ^ 3 = -1`. -/
theorem unit_pow_three : (unit : ℂ) ^ 3 = -1 := by
  rw [coe_unit]
  linear_combination (value + 1) * value_sq

/-- The real part of `1/2 + (√3/2) i`. -/
theorem value_re : value.re = 1 / 2 := rfl

/-- Neither `A` nor `A ^ 2` is `-1`: the third power is the first positive power of `A` equal
to `-1`. -/
theorem unit_pow_ne_neg_one {n : ℕ} (h0 : 0 < n) (h3 : n < 3) : (unit : ℂ) ^ n ≠ -1 := by
  have h1 : (unit : ℂ) ^ 1 ≠ -1 := by
    intro h
    have := congrArg Complex.re h
    simp [value_re] at this
    norm_num at this
  have h2 : (unit : ℂ) ^ 2 ≠ -1 := by
    intro h
    rw [coe_unit, value_sq] at h
    have := congrArg Complex.re h
    simp [value_re] at this
  interval_cases n
  · exact h1
  · exact h2

/-- The square of `A` is a primitive cube root of unity. -/
theorem isPrimitiveRoot_sq : IsPrimitiveRoot ((unit : ℂ) ^ 2) 3 := by
  have h3 := unit_pow_three
  have h6 : (unit : ℂ) ^ 6 = 1 := by
    calc (unit : ℂ) ^ 6 = ((unit : ℂ) ^ 3) ^ 2 := by ring
      _ = 1 := by rw [h3]; norm_num
  refine IsPrimitiveRoot.mk_of_lt _ (by norm_num) (by rw [← pow_mul]; exact h6) ?_
  intro l hl hl3 h
  rw [← pow_mul] at h
  interval_cases l
  · rw [coe_unit, value_sq] at h
    have := congrArg Complex.re h
    simp [value_re] at this
    norm_num at this
  · have h4 : (unit : ℂ) ^ 4 = -(unit : ℂ) := by
      calc (unit : ℂ) ^ 4 = (unit : ℂ) ^ 3 * unit := by ring
        _ = -(unit : ℂ) := by rw [h3]; ring
    rw [show 2 * 2 = 4 from rfl, h4] at h
    have := congrArg Complex.re h
    simp [value_re] at this
    norm_num at this

/-- The square of `A` has order three. -/
theorem orderOf_sq : orderOf ((unit : ℂ) ^ 2) = 3 :=
  (isPrimitiveRoot_sq.eq_orderOf).symm

open Polynomial in
/-- The third Chebyshev polynomial `X³ - 3 X` (normalised by `T₀ = 2`) takes the value `-2`
at `1`. -/
theorem eval_C_three_one : (Chebyshev.C ℂ 3).eval 1 = -2 := by
  have h3 : Chebyshev.C ℂ 3 = X * Chebyshev.C ℂ 2 - Chebyshev.C ℂ 1 := by
    simpa using Chebyshev.C_add_two ℂ 1
  rw [h3, Chebyshev.C_two, Chebyshev.C_one]
  simp

end SixthRoot

end Skein
