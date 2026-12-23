/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MarkedSurface.BandGraph.BandValue
import Canon.Lemmas.MarkedSurface.SnakeGraph.Numerator

/-!
# Boundary variables as coefficients

Let a seed have coefficients the monomials of the columns of the boundary rows of the matrix with
all rows, in elements `g` standing for the boundary segments. Then the weights of all labels, the
cluster on the arcs and `g` on the boundary segments, give the values of the numerators of the
snake and band graphs at the seed, up to a monomial in the `g`.

## Main results

* `MarkedSurface.CrossingPath.exists_sum_perfectMatchings_div_eq`: for snake graphs.
* `MarkedSurface.CrossingPath.exists_bandValue_eq`: for band graphs.
-/

open Cluster
open scoped Manifold Classical

noncomputable section

namespace MarkedSurface.CrossingPath

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) 1 S] {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*}
  [Fintype ι] [DecidableEq ι] {T : ι → Arc (𝓡∂ 2) M} {R : Realisation o T} {d : ℕ}
  (c : CrossingPath R.triangulation.side d)
  {P : Type*} [ClusterAlgebra.CoefficientSemifield P] {F : Type*} [Field F]
  [Algebra (MonoidAlgebra ℤ P) F] (S₀ : SemifieldSeed P F ι) (g : Fin R.segmentCount → P)

omit [Fintype ι] in
/-- The weights of all labels over a set of edges: the monomial in the boundary elements times
the weight of the edges. -/
theorem prod_sumElim_coeff (Q : Finset c.SnakeEdge) :
    ∏ e ∈ Q, Sum.elim S₀.x (fun s => SemifieldSeed.coeff (g s)) (c.edgeLabel e) =
      SemifieldSeed.coeff (∏ s, g s ^ c.fullExponent Q (Sum.inr s)) * c.matchingWeight S₀.x Q := by
  have hg : ∏ s, g s ^ c.fullExponent Q (Sum.inr s) =
      ∏ e ∈ Q, Sum.elim (fun _ => 1) g (c.edgeLabel e) := by
    have hs : ∀ (p : P) (f : c.SnakeEdge → ℤ), p ^ (∑ e ∈ Q, f e) = ∏ e ∈ Q, p ^ f e :=
      fun p f => zpow_finsetSum (fun a b => zpow_add p a b) Q f
    simp only [fullExponent, hs]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun e _ => ?_
    cases c.edgeLabel e <;> simp [Finset.prod_ite_eq]
  rw [hg, map_prod, matchingWeight, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  cases c.edgeLabel e <;> simp

/-- With these coefficients the monomial in the boundary elements of a perfect matching is that
of the minimal one times the coefficients of its tiles. -/
theorem prod_zpow_fullExponent (hy : ∀ j, S₀.y j = ∏ s, g s ^ R.labelMatrix (Sum.inr s) j)
    (hd : 0 < d) {Pmin Q : Finset c.SnakeEdge} (hmin : c.IsMinimalMatching Pmin)
    (hQ : c.IsPerfectMatching Q) {J : Finset (Fin d)} (hJ : c.IsHeightSet Pmin Q J) :
    ∏ s, g s ^ c.fullExponent Q (Sum.inr s) =
      (∏ s, g s ^ c.fullExponent Pmin (Sum.inr s)) * ∏ j ∈ J, S₀.y (c.label j) := by
  simp only [c.fullExponent_eq hd hmin hQ hJ, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]
  congr 1
  calc ∏ s, g s ^ R.labelMatrix.mulVec (c.tileExponent J) (Sum.inr s)
      = ∏ s, ∏ a, g s ^ (R.labelMatrix (Sum.inr s) a * c.tileExponent J a) := by
        refine Finset.prod_congr rfl fun s _ => ?_
        exact zpow_finsetSum (fun a b => zpow_add (g s) a b) _ _
    _ = ∏ a, S₀.y a ^ c.tileExponent J a := by
        rw [Finset.prod_comm]
        simp only [hy, zpow_mul, Finset.prod_zpow]
    _ = ∏ j ∈ J, S₀.y (c.label j) := by
        simp only [tileExponent]
        rw [prod_zpow_labelExponent (R := R) S₀.y (fun i => zpow_add (S₀.y i))]
        rfl

/-- **The value of a snake graph with boundary variables as coefficients.** -/
theorem exists_sum_perfectMatchings_div_eq
    (hy : ∀ j, S₀.y j = ∏ s, g s ^ R.labelMatrix (Sum.inr s) j) (hd : 0 < d)
    {J : Finset c.SnakeEdge → Finset (Fin d)} {Pmin : Finset c.SnakeEdge}
    (hmin : c.IsMinimalMatching Pmin)
    (hJ : ∀ Q, c.IsPerfectMatching Q → c.IsHeightSet Pmin Q (J Q)) :
    ∃ p : P, (∑ Q ∈ c.perfectMatchings,
        ∏ e ∈ Q, Sum.elim S₀.x (fun s => SemifieldSeed.coeff (g s)) (c.edgeLabel e)) /
        ∏ j, S₀.x (c.label j) =
      SemifieldSeed.coeff p * S₀.laurentEval (c.snakeNumerator J) := by
  refine ⟨∏ s, g s ^ c.fullExponent Pmin (Sum.inr s), ?_⟩
  rw [div_eq_iff (Finset.prod_ne_zero_iff.2 fun j _ => S₀.algebraicIndependent.ne_zero _),
    mul_assoc, c.laurentEval_snakeNumerator S₀ J, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Q hQ => ?_
  have hQ' : c.IsPerfectMatching Q := by simpa [perfectMatchings] using hQ
  rw [c.prod_sumElim_coeff, c.prod_zpow_fullExponent S₀ g hy hd hmin hQ' (hJ Q hQ'), map_mul,
    mul_assoc]

/-- **The value of a band graph with boundary variables as coefficients.** -/
theorem exists_bandValue_eq
    (hy : ∀ j, S₀.y j = ∏ s, g s ^ R.labelMatrix (Sum.inr s) j) (hc : c.IsClosed)
    {J : Finset c.SnakeEdge → Finset (Fin d)} {Pmin : Finset c.SnakeEdge}
    (hmin : c.IsMinimalMatching Pmin) (hJ : ∀ Q ∈ c.goodMatchings, c.IsHeightSet Pmin Q (J Q)) :
    ∃ p : P, c.bandValue (Sum.elim S₀.x fun s => SemifieldSeed.coeff (g s)) =
      SemifieldSeed.coeff p * S₀.laurentEval (c.loopNumerator hc.1 J) := by
  refine ⟨(∏ s, g s ^ c.fullExponent Pmin (Sum.inr s)) / Sum.elim (fun _ => 1) g (c.cutLabel hc.1), ?_⟩
  have hne : ∀ p : P, SemifieldSeed.coeff (F := F) p ≠ 0 := fun p =>
    ((Group.isUnit p).map _).ne_zero
  have hx : ∀ i, S₀.x i ≠ 0 := S₀.algebraicIndependent.ne_zero
  have hcut : Sum.elim S₀.x (fun s => SemifieldSeed.coeff (g s)) (c.cutLabel hc.1) =
      Sum.elim S₀.x (fun _ => 1) (c.cutLabel hc.1) *
        SemifieldSeed.coeff (Sum.elim (fun _ => 1) g (c.cutLabel hc.1)) := by
    cases (c.cutLabel hc.1) <;> simp
  have hx' : Sum.elim S₀.x (fun _ => (1 : F)) (c.cutLabel hc.1) ≠ 0 := by
    cases (c.cutLabel hc.1) <;> simp [hx]
  have hsum : ∑ Q ∈ c.goodMatchings,
      ∏ e ∈ Q, Sum.elim S₀.x (fun s => SemifieldSeed.coeff (g s)) (c.edgeLabel e) =
        SemifieldSeed.coeff (∏ s, g s ^ c.fullExponent Pmin (Sum.inr s)) *
          (S₀.laurentEval (c.loopNumerator hc.1 J) * ∏ j, S₀.x (c.label j)) *
          Sum.elim S₀.x (fun _ => 1) (c.cutLabel hc.1) := by
    rw [c.laurentEval_loopNumerator S₀ hc J, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    have hQ' : c.IsPerfectMatching Q := by
      simpa [perfectMatchings] using (Finset.mem_filter.1 hQ).1
    rw [c.prod_sumElim_coeff, c.prod_zpow_fullExponent S₀ g hy hc.1 hmin hQ' (hJ Q hQ), map_mul,
      c.goodWeight_eq_div hc S₀.x hQ hx', mul_assoc, mul_assoc, div_mul_cancel₀ _ hx']
  have hprod : ∏ j, S₀.x (c.label j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hx _
  rw [bandValue, dif_pos hc.1, hsum, hcut, map_div, div_mul_eq_mul_div]
  simp only [Sum.elim_inl]
  field_simp [hne]

end MarkedSurface.CrossingPath
