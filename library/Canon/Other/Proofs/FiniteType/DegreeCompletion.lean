import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.FreeAlgebra
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The degree completion of a graded algebra and its components

For a family `𝒜` of submodules of an algebra, compatible with the product, the completion consists
of the series whose coefficient of index `n` lies in `𝒜 n`. We give the homogeneous components,
the series that start in a given degree, and the completion of a free algebra.
-/


namespace Canon

noncomputable section

open Finset

variable {R : Type*} [CommSemiring R] {A : Type*} [Semiring A] [Algebra R A]

section Defs

variable (𝒜 : ℕ → Submodule R A) [SetLike.GradedMonoid 𝒜]

/-- The degree completion of a graded algebra: the series `(a₀, a₁, …)` with `aₙ` in degree `n`,
written as power series over the algebra whose coefficient of index `n` lies in `𝒜 n`.


-/
def gradedCompletion : Subalgebra R (PowerSeries A) where
  carrier := {f | ∀ n, PowerSeries.coeff n f ∈ 𝒜 n}
  mul_mem' {f g} hf hg n := by
    rw [PowerSeries.coeff_mul]
    refine Submodule.sum_mem _ fun p hp => ?_
    rw [← mem_antidiagonal.mp hp]
    exact SetLike.mul_mem_graded (hf _) (hg _)
  one_mem' n := by
    rw [PowerSeries.coeff_one]
    rcases eq_or_ne n 0 with rfl | hn
    · simpa using SetLike.one_mem_graded 𝒜
    · simp [hn]
  add_mem' {f g} hf hg n := by simpa using Submodule.add_mem _ (hf n) (hg n)
  zero_mem' n := by simp
  algebraMap_mem' r n := by
    rw [PowerSeries.algebraMap_apply, PowerSeries.coeff_C]
    rcases eq_or_ne n 0 with rfl | hn
    · simpa using SetLike.algebraMap_mem_graded 𝒜 r
    · simp [hn]

end Defs

namespace GradedCompletion

variable {𝒜 : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜]

/-- The homogeneous component of degree `n` of an element of the completion, as an element of
the algebra.

-/
def component (n : ℕ) : gradedCompletion 𝒜 →ₗ[R] A where
  toFun x := PowerSeries.coeff n (x : PowerSeries A)
  map_add' x y := by simp
  map_smul' r x := by simp

theorem component_mem (n : ℕ) (x : gradedCompletion 𝒜) : component n x ∈ 𝒜 n :=
  x.2 n

theorem ext {x y : gradedCompletion 𝒜} (h : ∀ n, component n x = component n y) : x = y :=
  Subtype.ext (PowerSeries.ext h)

/-- The element of the completion with prescribed homogeneous components. -/
def mk (a : ℕ → A) (ha : ∀ n, a n ∈ 𝒜 n) : gradedCompletion 𝒜 :=
  ⟨PowerSeries.mk a, fun n => by simpa using ha n⟩

@[simp]
theorem component_mk (a : ℕ → A) (ha : ∀ n, a n ∈ 𝒜 n) (n : ℕ) :
    component n (mk a ha) = a n :=
  PowerSeries.coeff_mk n a

theorem component_mul (n : ℕ) (x y : gradedCompletion 𝒜) :
    component n (x * y) = ∑ p ∈ antidiagonal n, component p.1 x * component p.2 y :=
  PowerSeries.coeff_mul n _ _

theorem component_one (n : ℕ) :
    component n (1 : gradedCompletion 𝒜) = if n = 0 then 1 else 0 :=
  PowerSeries.coeff_one n

theorem component_algebraMap (r : R) (n : ℕ) :
    component n (algebraMap R (gradedCompletion 𝒜) r) = if n = 0 then algebraMap R A r else 0 := by
  rw [component, LinearMap.coe_mk, AddHom.coe_mk, Subalgebra.coe_algebraMap,
    PowerSeries.algebraMap_apply, PowerSeries.coeff_C]

/-- A homogeneous element of degree `n`, seen in the completion. -/
def of (n : ℕ) : 𝒜 n →ₗ[R] gradedCompletion 𝒜 where
  toFun a := mk (Pi.single n (a : A)) fun k => by
    rcases eq_or_ne k n with rfl | hk
    · simp
    · simp [Pi.single_eq_of_ne hk]
  map_add' a b := ext fun k => by simp [Pi.single_add]
  map_smul' r a := ext fun k => by simp [Pi.single_smul]

@[simp]
theorem component_of (n k : ℕ) (a : 𝒜 n) :
    component k (of n a : gradedCompletion 𝒜) = if k = n then (a : A) else 0 := by
  simp [of, Pi.single_apply]

/-- The elements whose components of degree below `n` vanish: the series starting in degree `n`
or higher.

-/
def degreeGE (n : ℕ) : Submodule R (gradedCompletion 𝒜) where
  carrier := {x | ∀ k < n, component k x = 0}
  add_mem' {x y} hx hy k hk := by simp [hx k hk, hy k hk]
  zero_mem' k _ := by simp
  smul_mem' r x hx k hk := by simp [hx k hk]

theorem mem_degreeGE {n : ℕ} {x : gradedCompletion 𝒜} :
    x ∈ degreeGE n ↔ ∀ k < n, component k x = 0 :=
  Iff.rfl

end GradedCompletion

section Free

variable (R) (X : Type*)

/-- The word-length grading of the free algebra: degree `n` is spanned by the words of length
`n`.

-/
def freeGrading (n : ℕ) : Submodule R (FreeAlgebra R X) :=
  Submodule.span R (Set.range (FreeAlgebra.ι R : X → FreeAlgebra R X)) ^ n

instance : SetLike.GradedMonoid (freeGrading R X) :=
  Submodule.nat_power_gradedMonoid _

/-- Non-commutative formal power series in the variables `X`: the degree completion of the free
algebra.

-/
abbrev FreeSeries : Type _ :=
  gradedCompletion (freeGrading R X)

end Free

end

end Canon
