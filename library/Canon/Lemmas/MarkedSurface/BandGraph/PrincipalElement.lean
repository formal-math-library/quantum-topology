/-
The elements of curves for principal coefficients.
-/
import Canon.Lemmas.FurtherTheory.MarkedSurface.MatchingSums
import Canon.MarkedSurface.BandGraph.CurveElement

/-!
# The elements of curves for principal coefficients

For principal coefficients the element of a curve has no divisor from the semifield: it is the sum
of `x(P) y(P)` over the matchings `P` of its snake or band graph, over the product of the variables
of the crossed arcs, with the sign `-1` for each contractible kink.

## Main results

* `MarkedSurface.isCurveElement_path_iff_sum`: the generalized arcs.
* `MarkedSurface.isCurveElement_loop_iff_sum`: the closed loops.
-/

open ClusterAlgebra Cluster FurtherTheory
open scoped Classical ContDiff Manifold

noncomputable section

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {n : ℕ} {T : Fin n → Arc (𝓡∂ 2) M}
  {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F] [Algebra (MonoidAlgebra ℤ P) F]
  {S₀ : SemifieldSeed P F (Fin n)}
  (hS : IsBordered o M) (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hT : Function.Injective T)
  (hTri : IsIdealTriangulation (Set.range T)) {R : Realisation o T} (hB : S₀.B = R.matrix)
  (hy : IsTropicalSemifield S₀.y) {d : ℕ} {q : CrossingPath R.triangulation.side d}
  {Pmin : Finset q.SnakeEdge} (hmin : q.IsMinimalMatching Pmin)
  {J : Finset q.SnakeEdge → Finset (Fin d)} (k : ℕ) (z : F)

include hS hbd hT hTri hB hy hmin

/-- **Generalized arcs.** For principal coefficients the element of a path `γ` between marked points
with `k` contractible kinks is `(-1) ^ k * ∑ x(Q) y(Q) / cross`, summed over the perfect matchings
`Q` of its snake graph. -/
theorem isCurveElement_path_iff_sum {a b : M} {γ : Path (a : S) b} (hd : 0 < d)
    (hq : q.FollowsPath γ)
    (hle : ∀ (d' : ℕ) (q' : CrossingPath R.triangulation.side d'), q'.FollowsPath γ → d ≤ d')
    (hJ : ∀ Q, q.IsPerfectMatching Q → q.IsHeightSet Pmin Q (J Q)) :
    IsCurveElement R S₀ (.inl (.inr (.inl ⟨a, b, γ⟩, k))) z ↔
      z = (-1) ^ k * ((∑ Q ∈ q.perfectMatchings, q.matchingWeight S₀.x Q *
        SemifieldSeed.coeff (∏ j ∈ J Q, S₀.y (q.label j))) / ∏ j, S₀.x (q.label j)) := by
  have hx : ∏ j, S₀.x (q.label j) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => S₀.algebraicIndependent.ne_zero _
  have h1 := sum_coe_eq_one hy q.label (A := q.perfectMatchings)
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, hmin.1⟩) (heightSet_minimal q hmin (hJ _ hmin.1))
  have h : IsCurveElement R S₀ (.inl (.inr (.inl ⟨a, b, γ⟩, k)))
      ((-1) ^ k * ((∑ Q ∈ q.perfectMatchings, q.matchingWeight S₀.x Q *
        SemifieldSeed.coeff (∏ j ∈ J Q, S₀.y (q.label j))) / ∏ j, S₀.x (q.label j))) :=
    ⟨hbd, _, rfl, .inr (.inr ⟨d, q, Pmin, J, 1, hd, hq, hle, hmin, hJ, h1.symm, by
      rw [map_one, one_mul, mul_div_cancel₀ _ hx]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _⟩)⟩
  exact ⟨fun hz => (existsUnique_isCurveElement hS hbd hT hTri R hB _).unique hz h, fun e => e ▸ h⟩

/-- **Closed loops.** For principal coefficients the element of a closed loop `ζ` with `k`
contractible kinks that does not contract is `(-1) ^ k * ∑ x(Q) y(Q) / cross`, summed over the good
matchings `Q` of its band graph. -/
theorem isCurveElement_loop_iff_sum {ζ : C(Circle, {x : S // x ∉ (↑M : Set S)})}
    (hq : q.IsLoopCrossingSequence ζ) (hJ : ∀ Q ∈ q.goodMatchings, q.IsHeightSet Pmin Q (J Q)) :
    IsCurveElement R S₀ (.inl (.inr (.inr ζ, k))) z ↔
      z = (-1) ^ k * ((∑ Q ∈ q.goodMatchings, q.goodWeight hq.isClosed S₀.x Q *
        SemifieldSeed.coeff (∏ j ∈ J Q, S₀.y (q.label j))) / ∏ j, S₀.x (q.label j)) := by
  have hx : ∏ j, S₀.x (q.label j) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => S₀.algebraicIndependent.ne_zero _
  have hm := minimal_mem_goodMatchings q hq.isClosed hmin
  have h1 := sum_coe_eq_one hy q.label hm (heightSet_minimal q hmin (hJ _ hm))
  have h : IsCurveElement R S₀ (.inl (.inr (.inr ζ, k)))
      ((-1) ^ k * ((∑ Q ∈ q.goodMatchings, q.goodWeight hq.isClosed S₀.x Q *
        SemifieldSeed.coeff (∏ j ∈ J Q, S₀.y (q.label j))) / ∏ j, S₀.x (q.label j))) :=
    ⟨hbd, hbd, .inr ⟨d, q, Pmin, J, 1, hq, hmin, hJ, h1.symm, by
      rw [map_one, one_mul, mul_left_comm, mul_div_cancel₀ _ hx]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ => mul_comm _ _)⟩⟩
  exact ⟨fun hz => (existsUnique_isCurveElement hS hbd hT hTri R hB _).unique hz h, fun e => e ▸ h⟩

end MarkedSurface

end
