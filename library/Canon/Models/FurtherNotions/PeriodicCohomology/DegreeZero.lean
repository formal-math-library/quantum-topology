/-
The ring of degree zero of periodic singular cohomology.
-/
import Canon.AlgebraicTopology.ComplexOriented.QuillenFormalGroup
import Canon.Models.FurtherNotions.PeriodicCohomology.Comparison

/-!
# The ring of degree zero of periodic singular cohomology

An element of the ring `A⁰(X)` of periodic singular cohomology is a family of singular cohomology
classes, one for every degree.  A homomorphism from the cohomology ring that vanishes in high
degrees gives a homomorphism from `A⁰(X)`.

## Main definitions and results

* `ComplementaryLemmas.PeriodicCohomology.RingWeights.cls`: the classes of an element.
* `ComplementaryLemmas.PeriodicCohomology.RingWeights.ofClasses`: the element with given classes.
* `ComplementaryLemmas.PeriodicCohomology.RingWeights.evaluate`: the homomorphism from `A⁰(X)`.
-/

open CategoryTheory Opposite TopPair AlgebraicTopology SingularCohomology SingularCup DirectSum

noncomputable section

namespace ComplementaryLemmas.PeriodicCohomology

/-- The product of two finite sums, by total degree. -/
theorem sum_antidiagonal_mul {C : Type} [CommRing C] {u v : ℕ → C} {N : ℕ}
    (h : ∀ i j, N ≤ i + j → u i * v j = 0) :
    ∑ n ∈ Finset.range N, ∑ q ∈ Finset.antidiagonal n, u q.1 * v q.2 =
      (∑ i ∈ Finset.range N, u i) * ∑ j ∈ Finset.range N, v j := by
  have h₀ : ∑ q ∈ Finset.range N ×ˢ Finset.range N with ¬q.1 + q.2 < N, u q.1 * v q.2 = 0 :=
    Finset.sum_eq_zero fun q hq => h _ _ (not_lt.1 (Finset.mem_filter.1 hq).2)
  rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.sum_sigma',
    ← Finset.sum_filter_add_sum_filter_not (Finset.range N ×ˢ Finset.range N)
      (fun q => q.1 + q.2 < N), h₀, add_zero]
  refine Finset.sum_nbij' (fun q => q.2) (fun q => ⟨q.1 + q.2, q⟩) ?_ ?_ ?_ ?_ fun _ _ => rfl
  · rintro ⟨n, i, j⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  · rintro ⟨i, j⟩ hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal, and_true]
    exact hq.2
  · rintro ⟨n, i, j⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hq
    obtain ⟨-, rfl⟩ := hq
    rfl
  · exact fun _ _ => rfl

namespace RingWeights

variable {R : Type} [CommRing R] (p : RingWeights R) {X Y : TopCat.{0}}

/-- The comparison, for the groups of the theory. -/
def theoryComparison (X : TopCat.{0}) (n : ℕ) :
    ((ordinaryWithCup R).toMultiplicativeCohomologyTheory.A n).obj (op (incl.obj X)) ≃+
      singularCohomologyB R X R n :=
  comparison X n

/-- The comparison respects the products of the theory. -/
theorem theoryComparison_mul (k l : ℕ) (h : (k : ℤ) + l = (k + l : ℕ))
    (a : ((ordinaryWithCup R).toMultiplicativeCohomologyTheory.A k).obj (op (incl.obj X)))
    (b : ((ordinaryWithCup R).toMultiplicativeCohomologyTheory.A l).obj (op (incl.obj X))) :
    theoryComparison X (k + l) ((ordinaryWithCup R).toMultiplicativeCohomologyTheory.mul X h a b) =
      cupProductB (LinearMap.mul R R) (theoryComparison X k a) (theoryComparison X l b) :=
  comparison_mul k l h a b

/-- The class of degree `n` of an element of `A⁰(X)`. -/
def cls (a : p.theory.DegreeZero X) (n : ℕ) : singularCohomologyB R X R n :=
  theoryComparison X n (p.toWeights.coord (n := 0) a n)

/-- Elements with the same classes are equal. -/
theorem cls_ext {a b : p.theory.DegreeZero X} (h : ∀ n, p.cls a n = p.cls b n) : a = b :=
  p.toWeights.functor_ext fun n => (theoryComparison X n).injective (h n)

/-- The classes of a sum. -/
theorem cls_add (a b : p.theory.DegreeZero X) (n : ℕ) : p.cls (a + b) n = p.cls a n + p.cls b n :=
  map_add (theoryComparison X n) _ _

/-- The elements of a product. -/
theorem coord_mul_zero (a b : p.theory.DegreeZero X) (n : ℕ) :
    p.toWeights.coord (n := 0) (a * b) n = ∑ q ∈ Finset.antidiagonal n,
      Weights.mulAt (ordinaryWithCup R).toMultiplicativeCohomologyTheory X q.1 q.2 n
        (p.toWeights.coord (n := 0) a q.1) (p.toWeights.coord (n := 0) b q.2) :=
  p.toWeights.coord_mul (add_zero 0) a b n

/-- The classes of a product. -/
theorem of_cls_mul (a b : p.theory.DegreeZero X) (n : ℕ) :
    DirectSum.of (fun n => singularCohomologyB R X R n) n (p.cls (a * b) n) =
      ∑ q ∈ Finset.antidiagonal n, DirectSum.of (fun n => singularCohomologyB R X R n) q.1
        (p.cls a q.1) * DirectSum.of (fun n => singularCohomologyB R X R n) q.2 (p.cls b q.2) := by
  rw [cls, coord_mul_zero, map_sum, map_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  obtain ⟨i, j⟩ := q
  obtain rfl := Finset.mem_antidiagonal.1 hq
  have h : (i : ℤ) + j = (i + j : ℕ) := by push_cast; ring
  rw [DirectSum.of_mul_of, Weights.mulAt_eq h, theoryComparison_mul]
  rfl

/-- The class of degree zero of the unit. -/
theorem cls_one : p.cls (1 : p.theory.DegreeZero X) 0 =
    (GradedMonoid.GOne.one : singularCohomologyB R X R 0) :=
  comparison_one

/-- The other classes of the unit. -/
theorem cls_one_succ (n : ℕ) : p.cls (1 : p.theory.DegreeZero X) (n + 1) = 0 :=
  map_zero (theoryComparison X (n + 1))

/-- The classes of a pull-back. -/
theorem cls_map (f : X ⟶ Y) (a : p.theory.DegreeZero Y) (n : ℕ) :
    p.cls (p.theory.degreeZeroMap f a) n = singularCohomologyB.map R R n f.hom (p.cls a n) :=
  comparison_map f n _

/-- The part that enters `A⁰` in the degree `2k` is that of weight `k`. -/
theorem half_two_mul (k : ℕ) (P : TopPair.{0}) :
    p.toWeights.half (((2 * k : ℕ) : ℤ) - 0) (2 * k) P = coefficientMap (p.part k) (2 * k) P := by
  rw [Weights.half, if_pos ⟨k, by push_cast; ring⟩,
    show (((2 * k : ℕ) : ℤ) - 0) / 2 = k by push_cast; omega]
  rfl

/-- The class of degree `2k` has weight `k`. -/
theorem additiveClassMap_cls (a : p.theory.DegreeZero X) (k : ℕ) :
    additiveClassMap (p.part k) (2 * k) (p.cls a (2 * k)) = p.cls a (2 * k) := by
  have h := p.toWeights.half_coord (n := 0) a (2 * k)
  rw [p.half_two_mul] at h
  exact (comparison_coefficientMap (p.part k) (2 * k) _).symm.trans (congrArg _ h)

/-- The classes of odd degree are zero. -/
theorem cls_odd (a : p.theory.DegreeZero X) {n : ℕ} (hn : Odd n) : p.cls a n = 0 := by
  have h := p.toWeights.coord_eq_zero (n := 0) a n (by
    rw [sub_zero, Int.even_coe_nat, Nat.not_even_iff_odd]
    exact hn)
  rw [cls, h, map_zero]

/-- The element with given classes. -/
def ofClasses (x : ∀ n, singularCohomologyB R X R n)
    (h : ∀ k : ℕ, additiveClassMap (p.part k) (2 * k) (x (2 * k)) = x (2 * k))
    (h' : ∀ n, Odd n → x n = 0) : p.theory.DegreeZero X :=
  p.toWeights.family 0 (incl.obj X) (fun n => (theoryComparison X n).symm (x n)) fun n => by
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [p.half_two_mul]
      apply (theoryComparison X (2 * k)).injective
      refine (comparison_coefficientMap (p.part k) (2 * k) _).trans ?_
      have e : comparison X (2 * k) ((theoryComparison X (2 * k)).symm (x (2 * k))) = x (2 * k) :=
        (theoryComparison X (2 * k)).apply_symm_apply _
      rw [e, h, AddEquiv.apply_symm_apply]
    · rw [h' _ ⟨k, rfl⟩, map_zero, map_zero]

/-- The classes of the element with given classes. -/
theorem cls_ofClasses (x : ∀ n, singularCohomologyB R X R n)
    (h : ∀ k : ℕ, additiveClassMap (p.part k) (2 * k) (x (2 * k)) = x (2 * k))
    (h' : ∀ n, Odd n → x n = 0) (n : ℕ) : p.cls (p.ofClasses x h h') n = x n :=
  (theoryComparison X n).apply_symm_apply _

/-- The homomorphism from `A⁰(X)` given by a homomorphism from the cohomology ring that vanishes in
high degrees. -/
def evaluate {C : Type} [CommRing C] (E : (⨁ n, singularCohomologyB R X R n) →+* C) {N : ℕ}
    (hN : ∀ n ≥ N, ∀ a, E (DirectSum.of (fun n => singularCohomologyB R X R n) n a) = 0) :
    p.theory.DegreeZero X →+* C where
  toFun a := ∑ n ∈ Finset.range N, E (DirectSum.of (fun n => singularCohomologyB R X R n) n
    (p.cls a n))
  map_zero' := Finset.sum_eq_zero fun n _ => by
    rw [cls]
    erw [map_zero (theoryComparison X n)]
    rw [map_zero, map_zero]
  map_add' a b := by simp only [cls_add, map_add, Finset.sum_add_distrib]
  map_one' := by
    match N with
    | 0 =>
      have h : E 1 = 0 := hN 0 le_rfl _
      rw [Finset.range_zero, Finset.sum_empty, ← h, map_one]
    | N + 1 =>
      rw [Finset.sum_range_succ', Finset.sum_eq_zero fun n _ => by
        rw [cls_one_succ, map_zero, map_zero], zero_add, cls_one]
      exact map_one E
  map_mul' a b := by
    rw [← sum_antidiagonal_mul fun i j h => ?_]
    · simp only [of_cls_mul, map_sum, map_mul]
    · rw [← map_mul, DirectSum.of_mul_of]
      exact hN _ h _

end RingWeights

end ComplementaryLemmas.PeriodicCohomology
