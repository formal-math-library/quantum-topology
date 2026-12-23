/-
The complement of the antidiagonal of the product of two spheres.
-/
import Canon.Lemmas.Manifold.SphereFundamentalCycleUnique
import Canon.Lemmas.Bordism.Lagrangian

/-!
# The complement of the antidiagonal in `S² × S²`

The pairs `(x, y)` of points of the unit sphere of `ℝ³` with `y ≠ -x` form an open subset of
`S² × S²` that retracts by deformation onto the diagonal: the point `(1 - t) x + t y` is never
zero, so it can be normalised, and moves from `x` to `y` along the short great arc. Hence

* the two projections are homotopic there, and the images of a singular cycle carried by the
  complement of the antidiagonal under the two projections differ by a boundary
  (`Manifold.exists_boundary_eq_push_snd_sub_push_fst`);
* a singular `3`-cycle carried by the complement of the antidiagonal is the boundary of a chain
  carried by it (`Manifold.exists_mem_singularChainsIn_antidiagonalCompl_boundary_eq`), as the
  third homology group of the sphere vanishes.
-/

open CategoryTheory Simplicial Opposite Module AlgebraicTopology
open scoped Manifold ContDiff

universe u

noncomputable section

namespace AlgebraicTopology

/-- A cycle carried by a subset is the image of a cycle of the subspace. -/
theorem exists_singularChainPush_restrict_eq {X : Type u} [TopologicalSpace X] {S : Set X}
    {n : ℕ} {c : singularChain X n} (hc : c ∈ singularChainsIn X S n)
    (hc0 : singularChainBoundary X n c = 0) :
    ∃ v : singularChain S n, singularChainBoundary S n v = 0 ∧
      singularChainPush n ((ContinuousMap.id X).restrict S) v = c := by
  obtain ⟨v, rfl⟩ := hc
  refine ⟨v, ?_, rfl⟩
  change singularChainBoundary X n (singularChainPush n ((ContinuousMap.id X).restrict S) v) = 0
    at hc0
  have hinj : Function.Injective ((ContinuousMap.id X).restrict S) := fun y y' h =>
    Subtype.ext h
  rw [singularChainBoundary_singularChainPush] at hc0
  exact Finsupp.mapDomain_injective (singularSimplexMap_injective (n - 1) hinj)
    (hc0.trans Finsupp.mapDomain_zero.symm)

end AlgebraicTopology

namespace Manifold

/-- The complement of the antidiagonal in `S² × S²`: the pairs `(x, y)` with `y ≠ -x`. -/
def antidiagonalCompl : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  {p | (p.2 : EuclideanSpace ℝ (Fin 3)) ≠ -(p.1 : EuclideanSpace ℝ (Fin 3))}

namespace SphereProduct

/-- Two unit vectors that are not opposite admit no vanishing combination with nonnegative
coefficients other than the trivial one. -/
theorem eq_zero_of_smul_add_smul_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : y ≠ -x) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a • x + b • y = 0) : a = 0 := by
  have h1 : a • x = -(b • y) := eq_neg_of_add_eq_zero_left h
  have h2 : a = b := by
    have := congrArg norm h1
    rwa [norm_neg, norm_smul, norm_smul, hx, hy, mul_one, mul_one, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb] at this
  by_contra ha0
  apply hxy
  rw [← h2, ← smul_neg] at h1
  rw [smul_right_injective E ha0 h1, neg_neg]

/-- For a pair `(x, y)` off the antidiagonal and `t` in the unit interval, the combination
`(1 - t) x + t y` is not zero. -/
theorem combination_ne_zero (t : unitInterval) (p : antidiagonalCompl) :
    (1 - (t : ℝ)) • (p.1.1 : EuclideanSpace ℝ (Fin 3)) +
      (t : ℝ) • (p.1.2 : EuclideanSpace ℝ (Fin 3)) ≠ 0 := fun h => by
  have h1 := eq_zero_of_smul_add_smul_eq_zero (norm_eq_of_mem_sphere p.1.1)
    (norm_eq_of_mem_sphere p.1.2) p.2 (sub_nonneg.2 t.2.2) t.2.1 h
  have h2 : (t : ℝ) = 1 := by linarith
  rw [h1, h2, zero_smul, zero_add, one_smul] at h
  have h3 := norm_eq_of_mem_sphere p.1.2
  rw [h, norm_zero] at h3
  exact zero_ne_one h3

/-- The point at parameter `t` of the short great arc from `x` to `y`, for a pair `(x, y)` off
the antidiagonal of `S² × S²`: the combination `(1 - t) x + t y`, normalised. -/
def arcPoint (t : unitInterval) (p : antidiagonalCompl) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨‖(1 - (t : ℝ)) • (p.1.1 : EuclideanSpace ℝ (Fin 3)) +
      (t : ℝ) • (p.1.2 : EuclideanSpace ℝ (Fin 3))‖⁻¹ •
    ((1 - (t : ℝ)) • (p.1.1 : EuclideanSpace ℝ (Fin 3)) +
      (t : ℝ) • (p.1.2 : EuclideanSpace ℝ (Fin 3))), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (combination_ne_zero t p))]⟩

/-- The arc from `x` to `y` starts at `x`. -/
theorem arcPoint_zero (p : antidiagonalCompl) : arcPoint 0 p = p.1.1 := by
  apply Subtype.ext
  simp [arcPoint, norm_eq_of_mem_sphere]

/-- The arc from `x` to `y` ends at `y`. -/
theorem arcPoint_one (p : antidiagonalCompl) : arcPoint 1 p = p.1.2 := by
  apply Subtype.ext
  simp [arcPoint, norm_eq_of_mem_sphere]

/-- The points of the arc from `x` to `y` depend continuously on the parameter and the pair. -/
theorem continuous_arcPoint :
    Continuous fun q : unitInterval × antidiagonalCompl => arcPoint q.1 q.2 := by
  have hv : Continuous fun q : unitInterval × antidiagonalCompl =>
      (1 - (q.1 : ℝ)) • (q.2.1.1 : EuclideanSpace ℝ (Fin 3)) +
        (q.1 : ℝ) • (q.2.1.2 : EuclideanSpace ℝ (Fin 3)) := by fun_prop
  exact Continuous.subtype_mk ((hv.norm.inv₀ fun q =>
    norm_ne_zero_iff.2 (combination_ne_zero q.1 q.2)).smul hv) _

/-- No point of the arc from `x` to `y` is opposite to `x`. -/
theorem arcPoint_ne_neg (t : unitInterval) (p : antidiagonalCompl) :
    (arcPoint t p : EuclideanSpace ℝ (Fin 3)) ≠ -(p.1.1 : EuclideanSpace ℝ (Fin 3)) := fun h => by
  have hv := combination_ne_zero t p
  have h2 := congrArg (fun w => ‖(1 - (t : ℝ)) • (p.1.1 : EuclideanSpace ℝ (Fin 3)) +
    (t : ℝ) • (p.1.2 : EuclideanSpace ℝ (Fin 3))‖ • w) h
  simp only [arcPoint, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv), one_smul] at h2
  generalize hvdef : (1 - (t : ℝ)) • (p.1.1 : EuclideanSpace ℝ (Fin 3)) +
    (t : ℝ) • (p.1.2 : EuclideanSpace ℝ (Fin 3)) = v at hv h2
  have h3 : v + ‖v‖ • (p.1.1 : EuclideanSpace ℝ (Fin 3)) = 0 := by
    nth_rewrite 1 [h2]
    rw [smul_neg, neg_add_cancel]
  have h1 : (1 - (t : ℝ) + ‖v‖) • (p.1.1 : EuclideanSpace ℝ (Fin 3)) +
      (t : ℝ) • (p.1.2 : EuclideanSpace ℝ (Fin 3)) = 0 := by
    refine Eq.trans ?_ h3
    rw [← hvdef]
    module
  have h4 := eq_zero_of_smul_add_smul_eq_zero (norm_eq_of_mem_sphere p.1.1)
    (norm_eq_of_mem_sphere p.1.2) p.2 (by linarith [t.2.2, norm_nonneg v]) t.2.1 h1
  linarith [t.2.2, norm_pos_iff.2 hv]

/-- The homotopy, on the complement of the antidiagonal of `S² × S²`, from the first projection
to the second one, along the short great arcs. -/
def arcHomotopy :
    ((ContinuousMap.fst : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, _)).comp
      ((ContinuousMap.id _).restrict antidiagonalCompl)).Homotopy
    ((ContinuousMap.snd : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, _)).comp
      ((ContinuousMap.id _).restrict antidiagonalCompl)) where
  toFun q := arcPoint q.1 q.2
  continuous_toFun := continuous_arcPoint
  map_zero_left p := arcPoint_zero p
  map_one_left p := arcPoint_one p

/-- The diagonal of `S² × S²`, as a map of the sphere into the complement of the
antidiagonal. -/
def diagonalMap : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, antidiagonalCompl) where
  toFun x := ⟨(x, x), fun h => by
    have h2 : (2 : ℝ) • (x : EuclideanSpace ℝ (Fin 3)) = 0 := by
      rw [two_smul]
      nth_rewrite 2 [h]
      exact add_neg_cancel _
    have hx := norm_eq_of_mem_sphere x
    rw [(smul_eq_zero.1 h2).resolve_left two_ne_zero, norm_zero] at hx
    exact zero_ne_one hx⟩
  continuous_toFun := Continuous.subtype_mk (continuous_id.prodMk continuous_id) _

/-- The deformation of the complement of the antidiagonal of `S² × S²` into the diagonal: the
pair `(x, y)` moves to `(x, x)`, its second point running back along the short great arc. -/
def diagonalHomotopy :
    (diagonalMap.comp ((ContinuousMap.fst :
        C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, _)).comp
      ((ContinuousMap.id _).restrict antidiagonalCompl))).Homotopy
    (ContinuousMap.id antidiagonalCompl) where
  toFun q := ⟨(q.2.1.1, arcPoint q.1 q.2), arcPoint_ne_neg q.1 q.2⟩
  continuous_toFun := Continuous.subtype_mk
    ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
      continuous_arcPoint) _
  map_zero_left p := Subtype.ext (Prod.ext rfl (arcPoint_zero p))
  map_one_left p := Subtype.ext (Prod.ext rfl (arcPoint_one p))

end SphereProduct

open SphereProduct

/-- Off the antidiagonal the two projections of `S² × S²` are homotopic: the images of a cycle
carried by the complement of the antidiagonal differ by a boundary. -/
theorem exists_boundary_eq_push_snd_sub_push_fst
    {c : singularChain (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 2}
    (hc : c ∈ singularChainsIn _ antidiagonalCompl 2)
    (hc0 : singularChainBoundary _ 2 c = 0) :
    ∃ w : singularChain (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 3,
      singularChainBoundary (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 3 w =
        singularChainPush 2 (ContinuousMap.snd : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, _)) c -
        singularChainPush 2 (ContinuousMap.fst : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, _)) c := by
  obtain ⟨v, hv, rfl⟩ := exists_singularChainPush_restrict_eq hc hc0
  obtain ⟨w, hw⟩ := exists_boundary_eq_mapDomain_sub_of_homotopy arcHomotopy v hv
  refine ⟨w, hw.trans ?_⟩
  rw [← singularChainPush_comp, ← singularChainPush_comp]
  rfl

/-- The complement of the antidiagonal retracts by deformation onto the diagonal, a sphere: its
singular `3`-cycles are boundaries of chains carried by it. -/
theorem exists_mem_singularChainsIn_antidiagonalCompl_boundary_eq
    {c : singularChain (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 3}
    (hc : c ∈ singularChainsIn _ antidiagonalCompl 3)
    (hc0 : singularChainBoundary _ 3 c = 0) :
    ∃ ξ ∈ singularChainsIn (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) antidiagonalCompl 4,
      singularChainBoundary _ 4 ξ = c := by
  obtain ⟨v, hv, rfl⟩ := exists_singularChainPush_restrict_eq hc hc0
  obtain ⟨w, hw⟩ := exists_boundary_eq_mapDomain_sub_of_homotopy diagonalHomotopy v hv
  have hr : singularChainBoundary (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 3
      (singularChainPush 3 ((ContinuousMap.fst :
        C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, _)).comp
        ((ContinuousMap.id _).restrict antidiagonalCompl)) v) = 0 := by
    rw [singularChainBoundary_singularChainPush, hv, map_zero]
  obtain ⟨b, hb⟩ := exists_boundary_eq_of_isCycle_three_sphere hr
  refine ⟨singularChainPush 4 ((ContinuousMap.id _).restrict antidiagonalCompl)
    (w + singularChainPush 4 diagonalMap b), ⟨_, rfl⟩, ?_⟩
  rw [singularChainBoundary_singularChainPush, map_add, hw,
    singularChainBoundary_singularChainPush, hb]
  congr 1
  change singularChainPush 3 (ContinuousMap.id antidiagonalCompl) v -
      singularChainPush 3 (diagonalMap.comp _) v + _ = v
  rw [singularChainPush_comp, sub_add_cancel]
  exact Finsupp.mapDomain_id

end Manifold
