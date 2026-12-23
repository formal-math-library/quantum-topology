/-
Homomorphisms from the rings of degree zero of periodic singular cohomology.
-/
import Canon.AlgebraicTopology.ComplexOriented.QuillenFormalGroup
import Canon.Lemmas.ComplementaryLemmas.PeriodicCohomology.Evaluation
import Canon.Lemmas.ComplementaryLemmas.ProjectiveSpace.IntegralClasses
import Canon.Models.FurtherNotions.PeriodicCohomology.LineClass

/-!
# Homomorphisms from the rings of degree zero

Let `A` be weakly periodic singular cohomology with coefficients in a ring split by weights.  We
construct continuous homomorphisms from the ring `A⁰` of the square of infinite complex projective
space to algebras `B` over `A⁰(pt)`.  Such a homomorphism is given by two linear maps from `A⁻²(pt)`
to `B` with nilpotent values.

## Main definitions and results

* `ComplementaryLemmas.PeriodicCohomology.RingWeights.filtration`: the ideals of elements without classes
  of small degree.
* `ComplementaryLemmas.PeriodicCohomology.RingWeights.exists_algHom`: homomorphisms from `A⁰(X)`.
* `ComplementaryLemmas.PeriodicCohomology.RingWeights.exists_pair`: the points of the square.
-/

open CategoryTheory Opposite TopPair AlgebraicTopology SingularCohomology SingularCup OpenCochains
  TensorProduct

noncomputable section

namespace ComplementaryLemmas.PeriodicCohomology.RingWeights

variable {R : Type} [CommRing R] (p : RingWeights R) {X : TopCat.{0}}

/-- The homomorphism from `A⁰(pt)` to the ring of coefficients. -/
def coefficientHom : p.theory.coeff 0 →+* R where
  __ := p.coefficient 0
  map_one' := p.coefficient_one
  map_mul' a b := p.coefficient_mul (add_zero 0) a b

/-! ### The filtration by degree -/

/-- The elements whose classes of degree less than `m` vanish. -/
def filtration (X : TopCat.{0}) (m : ℕ) : Ideal (p.theory.DegreeZero X) where
  carrier := {a | ∀ n < m, p.cls a n = 0}
  zero_mem' n _ := map_zero (theoryComparison X n)
  add_mem' ha hb n hn := by rw [cls_add, ha n hn, hb n hn, add_zero]
  smul_mem' a b hb n hn := by
    apply DirectSum.of_injective (β := fun n => singularCohomologyB R X R n) n
    rw [smul_eq_mul, of_cls_mul, map_zero]
    refine Finset.sum_eq_zero fun q hq => ?_
    have := Finset.mem_antidiagonal.1 hq
    rw [hb q.2 (by omega), map_zero, mul_zero]

/-- The products of `m` elements without class of degree zero have no classes of degree less than
`m`. -/
theorem pow_filtration_le (m : ℕ) : p.filtration X 1 ^ m ≤ p.filtration X m := by
  induction m with
  | zero => exact fun _ _ _ hn => absurd hn (Nat.not_lt_zero _)
  | succ m h =>
    rw [pow_succ]
    refine (Ideal.mul_mono_left h).trans (Ideal.mul_le.2 fun a ha b hb n hn => ?_)
    apply DirectSum.of_injective (β := fun n => singularCohomologyB R X R n) n
    rw [of_cls_mul, map_zero]
    refine Finset.sum_eq_zero fun q hq => ?_
    have hq' := Finset.mem_antidiagonal.1 hq
    by_cases h₁ : q.1 < m
    · rw [ha q.1 h₁, map_zero, zero_mul]
    · rw [hb q.2 (by omega), map_zero, mul_zero]

/-- On a path connected space the elements that vanish at a point have no class of degree zero. -/
theorem ker_le_filtration (hX : PathConnectedSpace X) (x : TopCat.of PUnit.{1} ⟶ X) :
    RingHom.ker (p.theory.degreeZeroMap x) ≤ p.filtration X 1 := by
  intro a ha n hn
  obtain rfl : n = 0 := by omega
  obtain ⟨r, hr⟩ := (bijective_smul_one (R := R) (Y := X)).2 (p.cls a 0)
  have h := p.cls_map x a 0
  rw [RingHom.mem_ker.1 ha, ← hr, map_smul] at h
  have h₀ : r • (GradedMonoid.GOne.one : singularCohomologyB R PUnit.{1} R 0) = 0 :=
    h.symm.trans (map_zero (theoryComparison (TopCat.of PUnit.{1}) 0))
  have h₁ : r = 0 := (bijective_smul_one (R := R) (Y := PUnit.{1})).1
    (h₀.trans (zero_smul R _).symm)
  rw [← hr, h₁]
  exact zero_smul R _

/-! ### Homomorphisms from the ring `A⁰(X)` -/

/-- The ring of coefficients as an algebra over `A⁰(pt)`. -/
abbrev coefficientAlgebra : Algebra (p.theory.coeff 0) R :=
  p.coefficientHom.toAlgebra

attribute [local instance] coefficientAlgebra

/-- The elements of `A⁰(pt)` have weight zero. -/
theorem part_algebraMap (k : p.theory.coeff 0) : p.part 0 (algebraMap _ R k) = algebraMap _ R k :=
  p.part_coefficient (n := 0) (k := 0) (by norm_num) k

/-- Elements of `A⁰(pt)` with the same element of the ring are equal. -/
theorem injective_algebraMap : Function.Injective (algebraMap (p.theory.coeff 0) R) :=
  p.coefficient_injective 0

/-- The elements of weight zero come from `A⁰(pt)`. -/
theorem exists_algebraMap (r : R) (hr : p.part 0 r = r) :
    ∃ k, algebraMap (p.theory.coeff 0) R k = r :=
  p.exists_coefficient (n := 0) (k := 0) (by norm_num) r hr

variable {B : Type} [CommRing B] [Algebra (p.theory.coeff 0) B]

/-- **Homomorphisms from `A⁰(X)`.**  A homomorphism from the cohomology ring to `B ⊗ R` that
vanishes in high degrees and respects weights gives a homomorphism from `A⁰(X)` to `B`. -/
theorem exists_algHom
    {E : (DirectSum ℕ fun n => singularCohomologyB R X R n) →+* B ⊗[p.theory.coeff 0] R} {N : ℕ}
    (h₁ : ∀ (r : R) x, E (r • x) = (1 : B) ⊗ₜ[p.theory.coeff 0] r * E x)
    (hN : ∀ n ≥ N, ∀ a, E (DirectSum.of (fun n => singularCohomologyB R X R n) n a) = 0)
    (h₂ : ∀ (k : ℕ) a, (p.tensor p.part_algebraMap B).part 0
        (E (DirectSum.of (fun n => singularCohomologyB R X R n) (2 * k) a)) =
      E (DirectSum.of (fun n => singularCohomologyB R X R n) (2 * k)
        (additiveClassMap (p.part k) (2 * k) a))) :
    ∃ χ : p.theory.DegreeZero X →ₐ[p.theory.coeff 0] B, p.filtration X N ≤ RingHom.ker χ ∧
      ∀ c l b, (1 : B) ⊗ₜ[p.theory.coeff 0] p.lineValue l *
          E (DirectSum.of (fun n => singularCohomologyB R X R n) 2
            (coefficientClassMap (Int.castRingHom R) 2 c)) = b ⊗ₜ[p.theory.coeff 0] (1 : R) →
        χ (p.lineClass c l) = b := by
  let f : p.theory.DegreeZero X →ₐ[p.theory.coeff 0] B ⊗[p.theory.coeff 0] R :=
    { p.evaluate E hN with
      commutes' := fun k => by
        refine (evaluate_algebraMap hN k).trans ((h₁ _ _).trans ?_)
        rw [map_one, mul_one]
        exact (Algebra.TensorProduct.algebraMap_apply' k).symm }
  have hf (a : p.theory.DegreeZero X) : (p.tensor p.part_algebraMap B).part 0 (f a) = f a := by
    change (p.tensor _ B).part 0 (∑ n ∈ Finset.range N, E (DirectSum.of _ n (p.cls a n))) =
      ∑ n ∈ Finset.range N, E (DirectSum.of _ n (p.cls a n))
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · exact (h₂ k _).trans (congrArg (fun c => E (DirectSum.of _ (2 * k) c))
        (p.additiveClassMap_cls a k))
    · rw [p.cls_odd a ⟨k, rfl⟩, map_zero, map_zero, map_zero]
  obtain ⟨χ, hχ⟩ :=
    p.exists_algHom_tmul_one p.part_algebraMap p.injective_algebraMap p.exists_algebraMap f hf
  have hB {b b' : B} (hb : b ⊗ₜ[p.theory.coeff 0] (1 : R) = b' ⊗ₜ[p.theory.coeff 0] (1 : R)) :
      b = b' := (p.existsUnique_tmul_one p.part_algebraMap p.injective_algebraMap
    p.exists_algebraMap (c := b' ⊗ₜ[p.theory.coeff 0] (1 : R))
    ((p.tensor_part_tmul _ B 0 b' 1).trans (congrArg _ p.part_one))).unique hb rfl
  refine ⟨χ, fun a ha => hB ?_, fun c l b hb => hB ?_⟩
  · rw [zero_tmul]
    refine (hχ a).trans ?_
    change ∑ n ∈ Finset.range N, E (DirectSum.of _ n (p.cls a n)) = 0
    refine Finset.sum_eq_zero fun n hn => ?_
    rw [ha n (Finset.mem_range.1 hn), map_zero, map_zero]
  · exact (hχ _).trans ((evaluate_lineClass hN c l).trans ((h₁ _ _).trans hb))

/-! ### Homomorphisms from the ring of the square -/

open ProjectiveSpace

variable (hp : (1 : R) ∈
  AddSubgroup.closure {a | ∃ r s, p.part (-1) r = r ∧ p.part 1 s = s ∧ r * s = a})

include hp in
/-- The element of `B ⊗ R` of a linear map from `A⁻²(pt)` to `B` with nilpotent values. -/
theorem exists_lineTwist {g : p.theory.self.coeff (-2) →ₗ[p.theory.coeff 0] B}
    (hg : ∀ l, IsNilpotent (g l)) : ∃ θ : B ⊗[p.theory.coeff 0] R,
      (p.tensor p.part_algebraMap B).part (-1) θ = θ ∧ IsNilpotent θ ∧
        ∀ l, (1 : B) ⊗ₜ[p.theory.coeff 0] p.lineValue l * θ = g l ⊗ₜ[p.theory.coeff 0] (1 : R) := by
  let c : p.theory.self.coeff (-2) →ₗ[p.theory.coeff 0] R :=
    { p.lineValue with
      map_smul' := fun k l => p.lineValue_smul k l }
  refine p.exists_twist p.part_algebraMap p.exists_algebraMap (c := c)
    (p.coefficient_injective (-2)) p.part_lineValue (AddSubgroup.closure_mono ?_ hp) g hg
  rintro a ⟨r, s, hr, hs, rfl⟩
  obtain ⟨l, hl⟩ := p.exists_lineValue hs
  exact ⟨r, l, hr, congrArg (r * ·) hl⟩

include hp in
/-- **The points of the square.**  For linear maps `g` and `h` from `A⁻²(pt)` to an algebra over
`A⁰(pt)` with nilpotent values there is a continuous homomorphism from the ring `A⁰` of the square
with the values of `g` and `h` at the products with the two classes `x`. -/
theorem exists_pair {g h : p.theory.self.coeff (-2) →ₗ[p.theory.coeff 0] B}
    (hg : ∀ l, IsNilpotent (g l)) (hh : ∀ l, IsNilpotent (h l)) :
    ∃ χ : p.theory.DegreeZero (TopCat.of (Point × Point)) →ₐ[p.theory.coeff 0] B,
      (∃ N, p.filtration (TopCat.of (Point × Point)) N ≤ RingHom.ker χ) ∧
      (∀ l, χ (p.lineClass (X := TopCat.of (Point × Point))
        (singularCohomologyB.map ℤ ℤ 2 ContinuousMap.fst (x ℤ)) l) = g l) ∧
      ∀ l, χ (p.lineClass (X := TopCat.of (Point × Point))
        (singularCohomologyB.map ℤ ℤ 2 ContinuousMap.snd (x ℤ)) l) = h l := by
  obtain ⟨θ, hθ, hθn, hθg⟩ := p.exists_lineTwist hp hg
  obtain ⟨η, hη, hηn, hηh⟩ := p.exists_lineTwist hp hh
  obtain ⟨E, hE₁, hE₂, ⟨N, hN⟩, hE₃⟩ := exists_evaluation (even_pair even_two even_two)
    squareClasses p (p.tensor p.part_algebraMap B)
    (ι := (Algebra.TensorProduct.includeRight : R →ₐ[p.theory.coeff 0] _).toRingHom)
    (fun j r => p.tensor_part_tmul _ B j 1 r)
    (θ := ![θ, η]) (fun i => by fin_cases i <;> assumption) (fun i => by fin_cases i <;> rfl)
    (bijective_evenEval_squareClasses R) (fun i => by fin_cases i <;> assumption)
  obtain ⟨χ, hχ₁, hχ₂⟩ := p.exists_algHom (X := TopCat.of (Point × Point)) hE₁ hN hE₃
  exact ⟨χ, ⟨N, hχ₁⟩, fun l => hχ₂ _ l _ ((congrArg (_ * ·) (hE₂ 0)).trans (hθg l)),
    fun l => hχ₂ _ l _ ((congrArg (_ * ·) (hE₂ 1)).trans (hηh l))⟩

end ComplementaryLemmas.PeriodicCohomology.RingWeights
