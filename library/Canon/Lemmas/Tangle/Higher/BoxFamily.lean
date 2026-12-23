import Canon.Lemmas.Tangle.Higher.ProductFraming
import Canon.Bordism.Higher.PBordSimplex

/-!
# Families in a framed manifold times a box

A framing `τ` of an `r`-manifold `V` and the coordinates of `ℝ^d` frame `V × ℝ^d`.  A family
`M ⊆ V × ℝ^d × |Δ^l|_e` has members in `V × ℝ^d`, and the chart of `V` at a point turns the part
of the family over it into a subset of `ℝ^r × ℝ^d × ℝ^(l+1)`, where the predicates of the embedded
bordisms apply.

## Main definitions

* `HigherTangle.boxFraming τ d`: the framing of `V × ℝ^d`.
* `HigherTangle.familyInChart v M`: a family near `v`, in the chart at `v`.
* `HigherTangle.member M s`: the member over a parameter.
-/

open scoped Manifold ContDiff

open HigherBord

namespace HigherTangle

universe u

variable {r : ℕ}

/-- The pair of a vector of `ℝ^r` and a vector of `ℝ^d` as a vector of the Euclidean space
`ℝ^r × ℝ^d`. -/
noncomputable def euclideanPair (r d : ℕ) :
    (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin d)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin r ⊕ Fin d) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm).trans
    (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin r ⊕ Fin d => ℝ)).symm.toContinuousLinearEquiv

variable {V : Type u} [TopologicalSpace V] [ChartedSpace (EuclideanSpace ℝ (Fin r)) V]
  [IsManifold (𝓡 r) ∞ V]

/-- The framing of `V × ℝ^d` that a framing `τ` of `V` and the standard coordinates of `ℝ^d`
give: a tangent vector `(u, w)` at a point `(v, t)` goes to `(τ_v u, w)`. -/
noncomputable def boxFraming
    (τ : StableFraming (𝓡 r) V (Fin 0 → ℝ) (EuclideanSpace ℝ (Fin r))) (d : ℕ) :
    StableFraming ((𝓡 r).prod (𝓡 d)) (V × EuclideanSpace ℝ (Fin d))
      ((Fin 0 → ℝ) × (Fin 0 → ℝ)) (EuclideanSpace ℝ (Fin r ⊕ Fin d)) :=
  (τ.prod (StableFraming.self (EuclideanSpace ℝ (Fin d)))).mapEquiv (euclideanPair r d)

variable {d l : ℕ}

/-- The coordinates, in the chart of `V` at `v`, of a point of `V × ℝ^d × |Δ^l|_e`. -/
noncomputable def coordinatesAt (v : V) (x : V × (Fin d → ℝ) × ExtSimplex l) : Ambient r d l :=
  (fun i => extChartAt (𝓡 r) v x.1 i, x.2.1, x.2.2.1)

/-- The part of a family `M ⊆ V × ℝ^d × |Δ^l|_e` over the chart of `V` at `v`, read in this chart
as a subset of `ℝ^r × ℝ^d × ℝ^(l+1)`. -/
def familyInChart (v : V) (M : Set (V × (Fin d → ℝ) × ExtSimplex l)) : Set (Ambient r d l) :=
  coordinatesAt v '' (M ∩ Prod.fst ⁻¹' (extChartAt (𝓡 r) v).source)

/-- The member over the parameter `s` of a family `M ⊆ V × ℝ^d × |Δ^l|_e`, as a subset of
`V × ℝ^d`. -/
def member (M : Set (V × (Fin d → ℝ) × ExtSimplex l)) (s : ExtSimplex l) :
    Set (V × EuclideanSpace ℝ (Fin d)) :=
  {q | (q.1, fun j => q.2 j, s) ∈ M}

/-- The first part of the vector that a pair gives. -/
@[simp]
theorem euclideanPair_inl (p : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin d)) (i : Fin r) :
    euclideanPair r d p (Sum.inl i) = p.1 i :=
  rfl

/-- The second part of the vector that a pair gives. -/
@[simp]
theorem euclideanPair_inr (p : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    euclideanPair r d p (Sum.inr j) = p.2 j :=
  rfl

omit [ChartedSpace (EuclideanSpace ℝ (Fin r)) V] [IsManifold (𝓡 r) ∞ V] in
/-- The points of `V × ℝ^d` over the box at a parameter form an open set. -/
theorem isOpen_member_box {k : Fin d → ℕ} (I : ∀ i : Fin d, IntSimplex (k i) l)
    (s : ExtSimplex l) :
    IsOpen {q : V × EuclideanSpace ℝ (Fin d) | ((fun j => q.2 j), s) ∈ boxFamily I} := by
  have h : {q : V × EuclideanSpace ℝ (Fin d) | ((fun j => q.2 j), s) ∈ boxFamily I} =
      ⋂ i, {q | (I i).a 0 s < q.2 i} ∩ {q | q.2 i < (I i).b (Fin.last (k i)) s} := by
    ext q
    simp [boxFamily]
  rw [h]
  have hc : ∀ i, Continuous fun q : V × EuclideanSpace ℝ (Fin d) => q.2 i := fun i =>
    (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).comp continuous_snd
  exact isOpen_iInter_of_finite fun i =>
    (isOpen_lt continuous_const (hc i)).inter (isOpen_lt (hc i) continuous_const)

end HigherTangle
