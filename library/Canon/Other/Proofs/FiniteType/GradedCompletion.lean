import Canon.Other.Proofs.FiniteType.DegreeCompletion
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Series in the degree completion of a graded algebra

For a family `𝒜` of submodules of an algebra, compatible with the product, the degree completion
consists of the formal series whose coefficient of index `n` lies in `𝒜 n`, multiplied by the
Cauchy rule. The product need not commute. We give the evaluation of ordinary power series at a
series without constant term, hence exponential and logarithm, the continuous extension of an
algebra map, and the completion of a free algebra with its substitution maps.
-/

namespace Canon

noncomputable section

open Finset

variable {R : Type*} [CommSemiring R] {A : Type*} [Semiring A] [Algebra R A]

namespace GradedCompletion

variable {𝒜 : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜]

theorem mem_degreeGE_one {x : gradedCompletion 𝒜} : x ∈ degreeGE 1 ↔ component 0 x = 0 := by
  simp [mem_degreeGE]

theorem mul_mem_degreeGE {i j : ℕ} {x y : gradedCompletion 𝒜} (hx : x ∈ degreeGE i)
    (hy : y ∈ degreeGE j) : x * y ∈ degreeGE (i + j) := by
  intro k hk
  rw [component_mul]
  refine sum_eq_zero fun p hp => ?_
  rw [mem_antidiagonal] at hp
  rcases lt_or_ge p.1 i with h | h
  · rw [hx _ h, zero_mul]
  · rw [hy _ (by omega), mul_zero]

theorem pow_mem_degreeGE {x : gradedCompletion 𝒜} (hx : component 0 x = 0) (k : ℕ) :
    x ^ k ∈ degreeGE k := by
  induction k with
  | zero => exact fun k hk => absurd hk k.not_lt_zero
  | succ k ih => rw [pow_succ]; exact mul_mem_degreeGE ih (mem_degreeGE_one.mpr hx)

/-- The sum of a sequence whose `k`-th term starts in degree `k` or higher: its component of
degree `n` is the finite sum of the components of degree `n` of the terms of index at most `n`.
-/
def seriesSum (y : ℕ → gradedCompletion 𝒜) : gradedCompletion 𝒜 :=
  mk (fun n => ∑ k ∈ range (n + 1), component n (y k))
    fun n => Submodule.sum_mem _ fun k _ => component_mem n (y k)

theorem component_seriesSum {y : ℕ → gradedCompletion 𝒜} (hy : ∀ k, y k ∈ degreeGE k)
    {n N : ℕ} (hN : n < N) :
    component n (seriesSum y) = ∑ k ∈ range N, component n (y k) := by
  rw [seriesSum, component_mk]
  refine sum_subset (range_subset_range.mpr hN) fun k _ hk => hy k n ?_
  simp only [mem_range] at hk
  omega

theorem seriesSum_mul {y z : ℕ → gradedCompletion 𝒜} (hy : ∀ k, y k ∈ degreeGE k)
    (hz : ∀ k, z k ∈ degreeGE k) :
    seriesSum y * seriesSum z = seriesSum fun k => ∑ p ∈ antidiagonal k, y p.1 * z p.2 := by
  refine ext fun n => ?_
  have key : ∀ q ∈ antidiagonal n, component q.1 (seriesSum y) * component q.2 (seriesSum z) =
      ∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1), component q.1 (y a) * component q.2 (z b) := by
    intro q hq
    rw [mem_antidiagonal] at hq
    rw [component_seriesSum hy (N := n + 1) (by omega),
      component_seriesSum hz (N := n + 1) (by omega), sum_mul_sum]
  rw [component_mul, sum_congr rfl key, seriesSum, component_mk, sum_comm,
    sum_congr rfl fun a _ => sum_comm]
  simp only [← component_mul]
  rw [sum_congr rfl fun k _ => map_sum (component n) (fun p => y p.1 * z p.2) (antidiagonal k),
    ← sum_product', sum_sigma']
  refine (sum_bij_ne_zero (fun p _ _ => ⟨p.1 + p.2, p⟩) ?_ ?_ ?_ ?_)
  · intro p hp hne
    simp only [mem_sigma, mem_range, mem_antidiagonal, and_true]
    by_contra hlt
    exact hne (mul_mem_degreeGE (hy p.1) (hz p.2) n (by omega))
  · intro p _ _ q _ _ h
    simpa using congrArg Sigma.snd h
  · rintro ⟨k, p⟩ hp hne
    simp only [mem_sigma, mem_range, mem_antidiagonal] at hp
    exact ⟨p, by simp only [mem_product, mem_range]; omega, hne, by rw [hp.2]⟩
  · intro p _ _; rfl

/-- Evaluation of power series in one variable at an element `x` without constant term, as a
homomorphism of algebras: `∑ cₖ Xᵏ` goes to `∑ cₖ xᵏ`. -/
def evalSeries (x : gradedCompletion 𝒜) (hx : component 0 x = 0) :
    PowerSeries R →ₐ[R] gradedCompletion 𝒜 :=
  AlgHom.ofLinearMap
    { toFun := fun f => seriesSum fun k => PowerSeries.coeff k f • x ^ k
      map_add' := fun f g => ext fun n => by simp [seriesSum, add_smul, sum_add_distrib]
      map_smul' := fun r f => ext fun n => by simp [seriesSum, mul_smul, smul_sum] }
    (by
      refine ext fun n => ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, seriesSum, component_mk, PowerSeries.coeff_one]
      rw [sum_eq_single 0 (fun k _ hk => by simp [hk]) (by simp)]
      simp)
    (by
      intro f g
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [seriesSum_mul (fun k => Submodule.smul_mem _ _ (pow_mem_degreeGE hx k))
        (fun k => Submodule.smul_mem _ _ (pow_mem_degreeGE hx k))]
      refine congrArg seriesSum (funext fun k => ?_)
      rw [PowerSeries.coeff_mul, sum_smul]
      refine sum_congr rfl fun p hp => ?_
      rw [mem_antidiagonal] at hp
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← pow_add, hp])

theorem component_evalSeries (x : gradedCompletion 𝒜) (hx : component 0 x = 0)
    (f : PowerSeries R) (n : ℕ) : component n (evalSeries x hx f) =
      ∑ k ∈ range (n + 1), PowerSeries.coeff k f • component n (x ^ k) := by
  simp [evalSeries, seriesSum]

section Extend

variable {B : Type*} [Semiring B] [Algebra R B] {ℬ : ℕ → Submodule R B} [SetLike.GradedMonoid ℬ]

/-- An algebra map `φ` into a completion that sends degree `k` to degree at least `k` extends to
the completion of its source, degree by degree. -/
def extend (φ : A →ₐ[R] gradedCompletion ℬ) (hφ : ∀ k, ∀ a ∈ 𝒜 k, φ a ∈ degreeGE k) :
    gradedCompletion 𝒜 →ₐ[R] gradedCompletion ℬ :=
  AlgHom.ofLinearMap
    { toFun := fun f => seriesSum fun k => φ (component k f)
      map_add' := fun f g => ext fun n => by simp [seriesSum, sum_add_distrib]
      map_smul' := fun r f => ext fun n => by simp [seriesSum, smul_sum] }
    (by
      refine ext fun n => ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, seriesSum, component_mk]
      rw [sum_eq_single 0 (fun k _ hk => by simp [component_one, hk]) (by simp)]
      simp [component_one])
    (by
      intro f g
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [seriesSum_mul (fun k => hφ k _ (component_mem k f))
        (fun k => hφ k _ (component_mem k g))]
      refine congrArg seriesSum (funext fun k => ?_)
      rw [component_mul, map_sum]
      exact sum_congr rfl fun p _ => map_mul φ _ _)

theorem component_extend (φ : A →ₐ[R] gradedCompletion ℬ)
    (hφ : ∀ k, ∀ a ∈ 𝒜 k, φ a ∈ degreeGE k) (f : gradedCompletion 𝒜) (n : ℕ) :
    component n (extend φ hφ f) = ∑ k ∈ range (n + 1), component n (φ (component k f)) := by
  simp [extend, seriesSum]

/-- The map of completions induced by a homomorphism of graded algebras. -/
def map (φ : A →ₐ[R] B) (hφ : ∀ k, ∀ a ∈ 𝒜 k, φ a ∈ ℬ k) :
    gradedCompletion 𝒜 →ₐ[R] gradedCompletion ℬ where
  toFun f := mk (fun n => φ (component n f)) fun n => hφ n _ (component_mem n f)
  map_one' := ext fun n => by rcases eq_or_ne n 0 with rfl | hn <;> simp [component_one, *]
  map_mul' f g := ext fun n => by simp [component_mul, map_sum]
  map_zero' := ext fun n => by simp
  map_add' f g := ext fun n => by simp
  commutes' r := ext fun n => by
    rcases eq_or_ne n 0 with rfl | hn <;> simp [component_algebraMap, *]

@[simp]
theorem component_map (φ : A →ₐ[R] B) (hφ : ∀ k, ∀ a ∈ 𝒜 k, φ a ∈ ℬ k) (f : gradedCompletion 𝒜)
    (n : ℕ) : component n (map φ hφ f) = φ (component n f) :=
  component_mk (fun k => φ (component k f)) (fun k => hφ k _ (component_mem k f)) n

end Extend

section Ring

variable {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A] {𝒜 : ℕ → Submodule R A}
  [SetLike.GradedMonoid 𝒜]

/-- A series with constant term one is invertible, with inverse `∑ (1 - x)ᵏ`. -/
theorem isUnit_of_component_zero_eq_one {x : gradedCompletion 𝒜} (hx : component 0 x = 1) :
    IsUnit x := by
  have h0 : component 0 (1 - x) = 0 := by simp [map_sub, component_one, hx]
  let g : PowerSeries R := PowerSeries.mk 1
  have hg : g * (1 - PowerSeries.X) = 1 := PowerSeries.mk_one_mul_one_sub_eq_one R
  have hg' : (1 - PowerSeries.X) * g = 1 := by rw [mul_comm, hg]
  have hX : evalSeries (1 - x) h0 (1 - PowerSeries.X) = x := by
    refine ext fun n => ?_
    rw [component_evalSeries]
    rcases n with _ | n
    · simp [component_one, hx]
    · rw [sum_range_succ', sum_eq_single 0]
      · simp [PowerSeries.coeff_X, component_one]
      · intro k _ hk; simp [PowerSeries.coeff_X, hk]
      · simp
  rw [← hX]
  exact (⟨1 - PowerSeries.X, g, hg', hg⟩ : (PowerSeries R)ˣ).isUnit.map _

variable [Algebra ℚ R]

/-- The exponential series at an element `x` of the completion without constant term.

-/
def exp (x : gradedCompletion 𝒜) (hx : component 0 x = 0) : gradedCompletion 𝒜 :=
  evalSeries x hx (PowerSeries.exp R)

/-- The logarithm `∑_{k ≥ 1} (-1)^(k+1) (x - 1)^k / k` of an element with constant term one.

-/
def log (x : gradedCompletion 𝒜) (hx : component 0 x = 1) : gradedCompletion 𝒜 :=
  evalSeries (x - 1) (by simp [map_sub, component_one, hx])
    (PowerSeries.mk fun k => if k = 0 then 0 else algebraMap ℚ R ((-1 : ℚ) ^ (k + 1) / k))

/-- The coefficients of `log` are those of `PowerSeries.log`. -/
theorem log_eq_evalSeries (x : gradedCompletion 𝒜) (hx : component 0 x = 1) :
    log x hx =
      evalSeries (x - 1) (by simp [map_sub, component_one, hx]) (PowerSeries.log R) :=
  rfl

end Ring

end GradedCompletion

section Free

variable (R) (X : Type*)

variable {R X}

/-- The variable `i` as a non-commutative power series. -/
def FreeSeries.var (i : X) : FreeSeries R X :=
  GradedCompletion.of 1 ⟨FreeAlgebra.ι R i, by
    rw [freeGrading, pow_one]; exact Submodule.subset_span ⟨i, rfl⟩⟩

variable {B : Type*} [Semiring B] [Algebra R B] {ℬ : ℕ → Submodule R B} [SetLike.GradedMonoid ℬ]

/-- Substitution of elements without constant term for the variables of a non-commutative power
series. -/
def FreeSeries.subst (v : X → gradedCompletion ℬ)
    (hv : ∀ i, GradedCompletion.component 0 (v i) = 0) :
    FreeSeries R X →ₐ[R] gradedCompletion ℬ :=
  GradedCompletion.extend (FreeAlgebra.lift R v) fun k a ha => by
    induction ha using Submodule.pow_induction_on_left' with
    | algebraMap r => exact fun k hk => absurd hk k.not_lt_zero
    | add x y i hx hy ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
    | mem_mul m hm i x hx ih =>
      rw [map_mul, Nat.succ_eq_one_add]
      refine GradedCompletion.mul_mem_degreeGE ?_ ih
      induction hm using Submodule.span_induction with
      | mem a ha => obtain ⟨j, rfl⟩ := ha; simpa [GradedCompletion.mem_degreeGE_one] using hv j
      | zero => simp
      | add a b _ _ iha ihb => rw [map_add]; exact Submodule.add_mem _ iha ihb
      | smul r a _ iha => rw [map_smul]; exact Submodule.smul_mem _ _ iha

end Free

end

end Canon
