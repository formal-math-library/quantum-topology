/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.CoefficientTransfer.Transfer
import Canon.Lemmas.MarkedSurface.SnakeGraph.MatchingDegree
import Canon.MarkedSurface.BandGraph.GoodMatching

/-!
# The numerators of snake and band graphs as homogeneous polynomials

In a triangulation without self-folded triangles the sum over the matchings of a snake or band
graph, divided by the crossed variables, is the evaluation of one Laurent polynomial in cluster
and coefficient variables, homogeneous for the signed adjacency matrix.

## Main definitions

* `MarkedSurface.CrossingPath.snakeNumerator`, `loopNumerator`: the two polynomials.

## Main results

* `MarkedSurface.CrossingPath.fullExponent_eq`: the exponents of a matching, boundary
  segments included, are homogeneous for the matrix with all rows.
* `MarkedSurface.CrossingPath.isHomogeneousFor_snakeNumerator`,
  `isHomogeneousFor_loopNumerator`: they are homogeneous.
* `MarkedSurface.CrossingPath.laurentEval_snakeNumerator`, `laurentEval_loopNumerator`: their
  values are the two sums.
-/

open Cluster
open scoped Manifold Classical

noncomputable section

namespace MarkedSurface.CrossingPath

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) 1 S] {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*}
  [Fintype ι] [DecidableEq ι] {T : ι → Arc (𝓡∂ 2) M} {R : Realisation o T} {d : ℕ}
  (c : CrossingPath R.triangulation.side d)

/-- One at a label, zero at the other arcs. -/
def labelExponent (l : ι ⊕ Fin R.segmentCount) (a : ι) : ℤ :=
  if l = Sum.inl a then 1 else 0

/-- The exponents of the weight of a set of edges. -/
def matchingExponent (Q : Finset c.SnakeEdge) (a : ι) : ℤ :=
  ∑ e ∈ Q, labelExponent (c.edgeLabel e) a

/-- The exponents of the weight of a set of edges, boundary segments included. -/
def fullExponent (Q : Finset c.SnakeEdge) (l : ι ⊕ Fin R.segmentCount) : ℤ :=
  ∑ e ∈ Q, if c.edgeLabel e = l then 1 else 0

/-- The exponents of the product of the crossed variables. -/
def crossedExponent (a : ι) : ℤ :=
  ∑ j, labelExponent (R := R) (Sum.inl (c.label j)) a

/-- The exponents of the tile coefficients of a set of tiles. -/
def tileExponent (J : Finset (Fin d)) (a : ι) : ℤ :=
  ∑ j ∈ J, labelExponent (R := R) (Sum.inl (c.label j)) a

/-- The polynomial of some matchings, with the exponents `s` taken away. -/
def numerator (Ps : Finset (Finset c.SnakeEdge)) (J : Finset c.SnakeEdge → Finset (Fin d))
    (s : ι → ℤ) : AddMonoidAlgebra ℤ ((ι → ℤ) × (ι → ℤ)) :=
  ∑ Q ∈ Ps, AddMonoidAlgebra.single (c.matchingExponent Q - s, c.tileExponent (J Q)) 1

/-- The polynomial of a snake graph. -/
def snakeNumerator (J : Finset c.SnakeEdge → Finset (Fin d)) :
    AddMonoidAlgebra ℤ ((ι → ℤ) × (ι → ℤ)) :=
  c.numerator c.perfectMatchings J c.crossedExponent

/-- The polynomial of a band graph. -/
def loopNumerator (hd : 0 < d) (J : Finset c.SnakeEdge → Finset (Fin d)) :
    AddMonoidAlgebra ℤ ((ι → ℤ) × (ι → ℤ)) :=
  c.numerator c.goodMatchings J (c.crossedExponent + labelExponent (c.cutLabel hd))

/-- **The exponents of a perfect matching, boundary segments included**, from those of the
minimal one and its height set. -/
theorem fullExponent_eq (hd : 0 < d) {Pmin P : Finset c.SnakeEdge}
    (hmin : c.IsMinimalMatching Pmin) (hP : c.IsPerfectMatching P) {J : Finset (Fin d)}
    (hJ : c.IsHeightSet Pmin P J) :
    c.fullExponent P = c.fullExponent Pmin + R.labelMatrix.mulVec (c.tileExponent J) := by
  funext l
  have hw : ∀ Q : Finset c.SnakeEdge,
      ∏ e ∈ Q, Multiplicative.ofAdd (if c.edgeLabel e = l then (1 : ℤ) else 0) =
        Multiplicative.ofAdd (c.fullExponent Q l) := fun Q => (ofAdd_sum _ _).symm
  have h := c.prod_edgeLabel_eq_min_mul
    (fun i => Multiplicative.ofAdd (if i = l then (1 : ℤ) else 0))
    hd (fun i => Multiplicative.ofAdd (R.labelMatrix l i)) (fun j => c.column_eq j l) hmin hP hJ
  rw [hw, hw, ← ofAdd_sum, ← ofAdd_add, Multiplicative.ofAdd.injective.eq_iff] at h
  rw [h, Pi.add_apply]
  congr 1
  simp only [Matrix.mulVec, dotProduct, tileExponent, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [labelExponent]

/-- The exponents of a perfect matching, from those of the minimal one and its height set. -/
theorem matchingExponent_eq (hfold : ∀ i, ¬ R.IsFolded i) (hd : 0 < d)
    {Pmin P : Finset c.SnakeEdge} (hmin : c.IsMinimalMatching Pmin)
    (hP : c.IsPerfectMatching P) {J : Finset (Fin d)} (hJ : c.IsHeightSet Pmin P J) :
    c.matchingExponent P = c.matchingExponent Pmin + R.matrix.mulVec (c.tileExponent J) := by
  funext a
  refine (congrFun (c.fullExponent_eq hd hmin hP hJ) (Sum.inl a)).trans ?_
  simp [Matrix.mulVec, dotProduct, R.labelMatrix_inl hfold, fullExponent, matchingExponent,
    labelExponent]

/-- The polynomial of some perfect matchings is homogeneous. -/
theorem isHomogeneousFor_numerator (hfold : ∀ i, ¬ R.IsFolded i) (hd : 0 < d)
    {Ps : Finset (Finset c.SnakeEdge)} {J : Finset c.SnakeEdge → Finset (Fin d)}
    {Pmin : Finset c.SnakeEdge} (hmin : c.IsMinimalMatching Pmin)
    (hPs : ∀ Q ∈ Ps, c.IsPerfectMatching Q ∧ c.IsHeightSet Pmin Q (J Q)) (s : ι → ℤ) :
    IsHomogeneousFor R.matrix (c.matchingExponent Pmin - s) (c.numerator Ps J s) := by
  refine IsHomogeneousFor.sum _ fun Q hQ => ?_
  have h := IsHomogeneousFor.single (B := R.matrix)
    (c.matchingExponent Q - s, c.tileExponent (J Q)) 1
  rwa [c.matchingExponent_eq hfold hd hmin (hPs Q hQ).1 (hPs Q hQ).2,
    show c.matchingExponent Pmin + R.matrix.mulVec (c.tileExponent (J Q)) - s -
      R.matrix.mulVec (c.tileExponent (J Q)) = c.matchingExponent Pmin - s by abel,
    ← c.matchingExponent_eq hfold hd hmin (hPs Q hQ).1 (hPs Q hQ).2] at h

/-- **The polynomial of a snake graph is homogeneous.** -/
theorem isHomogeneousFor_snakeNumerator (hfold : ∀ i, ¬ R.IsFolded i) (hd : 0 < d)
    {J : Finset c.SnakeEdge → Finset (Fin d)} {Pmin : Finset c.SnakeEdge}
    (hmin : c.IsMinimalMatching Pmin)
    (hJ : ∀ Q, c.IsPerfectMatching Q → c.IsHeightSet Pmin Q (J Q)) :
    IsHomogeneousFor R.matrix (c.matchingExponent Pmin - c.crossedExponent)
      (c.snakeNumerator J) := by
  refine c.isHomogeneousFor_numerator hfold hd hmin (fun Q hQ => ?_) _
  have hQ' : c.IsPerfectMatching Q := by simpa [perfectMatchings] using hQ
  exact ⟨hQ', hJ Q hQ'⟩

/-- **The polynomial of a band graph is homogeneous.** -/
theorem isHomogeneousFor_loopNumerator (hfold : ∀ i, ¬ R.IsFolded i) (hd : 0 < d)
    {J : Finset c.SnakeEdge → Finset (Fin d)} {Pmin : Finset c.SnakeEdge}
    (hmin : c.IsMinimalMatching Pmin) (hJ : ∀ Q ∈ c.goodMatchings, c.IsHeightSet Pmin Q (J Q)) :
    IsHomogeneousFor R.matrix
      (c.matchingExponent Pmin - (c.crossedExponent + labelExponent (c.cutLabel hd)))
      (c.loopNumerator hd J) :=
  c.isHomogeneousFor_numerator hfold hd hmin
    (fun Q hQ => ⟨by simpa [perfectMatchings] using (Finset.mem_filter.1 hQ).1, hJ Q hQ⟩) _

variable {P : Type*} [ClusterAlgebra.CoefficientSemifield P] {F : Type*} [Field F]
  [Algebra (MonoidAlgebra ℤ P) F] (S₀ : SemifieldSeed P F ι)

omit [DecidableEq ι] in
/-- A power with a sum of exponents. -/
theorem zpow_finsetSum {G : Type*} [DivisionCommMonoid G] {x : G}
    (hx : ∀ a b : ℤ, x ^ (a + b) = x ^ a * x ^ b) {τ : Type*}
    (s : Finset τ) (f : τ → ℤ) : x ^ (∑ t ∈ s, f t) = ∏ t ∈ s, x ^ f t := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert t s ht ih => rw [Finset.sum_insert ht, Finset.prod_insert ht, hx, ih]

/-- The monomial of a sum of label exponents. -/
theorem prod_zpow_labelExponent {G : Type*} [DivisionCommMonoid G] (x : ι → G)
    (hx : ∀ i, ∀ a b : ℤ, x i ^ (a + b) = x i ^ a * x i ^ b) {τ : Type*}
    (s : Finset τ) (l : τ → ι ⊕ Fin R.segmentCount) :
    ∏ a, x a ^ (∑ t ∈ s, labelExponent (l t) a) =
      ∏ t ∈ s, Sum.elim x (fun _ => 1) (l t) := by
  simp only [zpow_finsetSum (hx _)]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun t _ => ?_
  cases l t <;> simp [labelExponent, Finset.prod_ite_eq]

/-- The value of the polynomial of some matchings. -/
theorem laurentEval_numerator (Ps : Finset (Finset c.SnakeEdge))
    (J : Finset c.SnakeEdge → Finset (Fin d)) (s : ι → ℤ) :
    S₀.laurentEval (c.numerator Ps J s) * ∏ a, S₀.x a ^ s a =
      ∑ Q ∈ Ps, SemifieldSeed.coeff (∏ j ∈ J Q, S₀.y (c.label j)) *
        c.matchingWeight S₀.x Q := by
  have hx : ∀ i, ∀ a b : ℤ, S₀.x i ^ (a + b) = S₀.x i ^ a * S₀.x i ^ b := fun i =>
    zpow_add₀ (S₀.algebraicIndependent.ne_zero i)
  rw [numerator, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun Q _ => ?_
  have hy : ∏ a, S₀.y a ^ c.tileExponent (J Q) a = ∏ j ∈ J Q, S₀.y (c.label j) := by
    simp only [tileExponent]
    rw [prod_zpow_labelExponent (R := R) S₀.y (fun i => zpow_add (S₀.y i))]
    rfl
  rw [SemifieldSeed.laurentEval_single, one_smul, SemifieldSeed.monomial, hy, mul_assoc,
    ← Finset.prod_mul_distrib]
  congr 1
  rw [matchingWeight, ← prod_zpow_labelExponent (R := R) S₀.x hx Q c.edgeLabel]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← hx a]
  simp [matchingExponent]

/-- The monomial of the crossed exponents. -/
theorem prod_zpow_crossedExponent :
    ∏ a, S₀.x a ^ c.crossedExponent a = ∏ j, S₀.x (c.label j) := by
  simp only [crossedExponent]
  rw [prod_zpow_labelExponent (R := R) S₀.x fun i =>
    zpow_add₀ (S₀.algebraicIndependent.ne_zero i)]
  rfl

/-- **The value of the polynomial of a snake graph.** -/
theorem laurentEval_snakeNumerator (J : Finset c.SnakeEdge → Finset (Fin d)) :
    S₀.laurentEval (c.snakeNumerator J) * ∏ j, S₀.x (c.label j) =
      ∑ Q ∈ c.perfectMatchings, SemifieldSeed.coeff (∏ j ∈ J Q, S₀.y (c.label j)) *
        c.matchingWeight S₀.x Q := by
  rw [← c.prod_zpow_crossedExponent S₀]
  exact c.laurentEval_numerator S₀ _ J _

/-- **The value of the polynomial of a band graph.** -/
theorem laurentEval_loopNumerator (hc : c.IsClosed) (J : Finset c.SnakeEdge → Finset (Fin d)) :
    S₀.laurentEval (c.loopNumerator hc.1 J) * ∏ j, S₀.x (c.label j) =
      ∑ Q ∈ c.goodMatchings, SemifieldSeed.coeff (∏ j ∈ J Q, S₀.y (c.label j)) *
        c.goodWeight hc S₀.x Q := by
  have hx : ∀ i, ∀ a b : ℤ, S₀.x i ^ (a + b) = S₀.x i ^ a * S₀.x i ^ b := fun i =>
    zpow_add₀ (S₀.algebraicIndependent.ne_zero i)
  have hcut : ∏ a, S₀.x a ^ labelExponent (c.cutLabel hc.1) a = Sum.elim S₀.x (fun _ => 1) (c.cutLabel hc.1) := by
    cases (c.cutLabel hc.1) <;> simp [labelExponent, Finset.prod_ite_eq]
  have hne : Sum.elim S₀.x (fun _ => (1 : F)) (c.cutLabel hc.1) ≠ 0 := by
    cases (c.cutLabel hc.1) <;> simp [S₀.algebraicIndependent.ne_zero]
  have h := c.laurentEval_numerator S₀ c.goodMatchings J
    (c.crossedExponent + labelExponent (c.cutLabel hc.1))
  simp only [Pi.add_apply, hx, Finset.prod_mul_distrib,
    c.prod_zpow_crossedExponent S₀, hcut, ← mul_assoc] at h
  rw [Finset.sum_congr rfl fun Q hQ => congrArg (_ * ·) (c.goodWeight_eq_div hc S₀.x hQ hne)]
  simp only [← mul_div_assoc]
  rw [← Finset.sum_div, eq_div_iff hne]
  exact h

end MarkedSurface.CrossingPath
