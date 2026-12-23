import Canon.Manifold.Double
import Canon.Lemmas.Manifold.CircleVelocity
import Canon.Lemmas.Manifold.DoubleModels
import Canon.Lemmas.Manifold.DoubleReflection
import Canon.Lemmas.Manifold.Orientation.Circle
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Manifold.Models.ClosedBallDouble
import Canon.Manifold.Orientation.Interval.Sanity
import Canon.Manifold.Orientation.Sanity
import Canon.Manifold.Orientation.Sphere
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tests for the double of a manifold with boundary

The first part tests the gluing, `Manifold.IsGluedDouble`.  Examples: the circle is two copies of
the interval, `K × S¹` is two copies of `K × [0,1]` for a boundaryless `K` (so `S² × S¹` is two
copies of `S² × [0,1]` and the torus is two copies of the annulus), the 2-sphere is two copies of
the closed disc and the 3-sphere two copies of the closed 3-ball, `S¹ × S²` is two copies of the
solid torus, Euclidean space is two copies of the closed half-space, and a boundaryless manifold
gives two disjoint copies.  Properties: symmetry, uniqueness up to a compatible homeomorphism (so
every double of the interval is a circle, every double of a closed ball a sphere, every double of
the annulus a torus), the swap involution, the gluing locus, connectedness of the double of a
connected manifold with a boundary point.  Non-examples: one copy of an interval, two disjoint
copies of an interval, an interval glued to its mirror image at one end only, two copies of an
interval that overlap, and two half circles inside the plane, which they do not fill.

The second part tests the double of an oriented manifold, `Manifold.IsDouble`.  Examples: the
circle, oriented counterclockwise, is the double of the interval oriented from `0` to `1`;
`K × S¹` is the double of `K × [0,1]` for a boundaryless oriented `K`, so `S² × S¹` is the double
of the compact oriented 3-manifold with boundary `S² × [0,1]` and the torus is the double of the
annulus; Euclidean space is the double of the closed half-space; the double of a boundaryless
`M` is the disjoint union of `M` and `-M`.
Properties: the double is unique up to a homeomorphism matching the inclusions and has an
involution exchanging the two copies and fixing the common boundary; the orientation of the
double is determined by that of `M`, and conversely; exchanging the copies, or reversing the
orientation of `M`, reverses the orientation of the double.  Non-examples: two copies of `M` with the same orientation, the two copies in the wrong
order, the circle oriented clockwise, and pairs of maps with the right orientation behaviour
which are not a gluing (the identity and the inversion of the circle, two disjoint copies of the
interval).
-/

namespace Manifold.IsDoubleSanity

open Set Topology Module
open scoped Manifold

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] {j₀ j₁ : M → N}

/-- The two copies play symmetric roles. -/
theorem isGluedDouble_symm (h : IsGluedDouble I j₀ j₁) : IsGluedDouble I j₁ j₀ := by
  obtain ⟨h₀, h₁, hc, hg⟩ := h
  refine ⟨h₁, h₀, by rw [union_comm]; exact hc, fun x y => ?_⟩
  rw [eq_comm, hg y x]
  constructor
  · rintro ⟨rfl, hy⟩
    exact ⟨rfl, hy⟩
  · rintro ⟨rfl, hx⟩
    exact ⟨rfl, hx⟩

/-- The two embeddings agree on the boundary. -/
theorem isGluedDouble_eq_on_boundary (h : IsGluedDouble I j₀ j₁) {x : M} (hx : x ∈ I.boundary M) :
    j₀ x = j₁ x :=
  (h.2.2.2 x x).2 ⟨rfl, hx⟩

/-- The two copies meet exactly in the image of the boundary. -/
theorem isGluedDouble_range_inter_range (h : IsGluedDouble I j₀ j₁) :
    range j₀ ∩ range j₁ = j₀ '' I.boundary M := by
  ext n
  constructor
  · rintro ⟨⟨x, rfl⟩, y, hy⟩
    exact ⟨x, ((h.2.2.2 x y).1 hy.symm).2, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨mem_range_self x, x, (isGluedDouble_eq_on_boundary h hx).symm⟩

/-- The images of the interiors of the two copies are disjoint. -/
theorem isGluedDouble_disjoint_interior (h : IsGluedDouble I j₀ j₁) :
    Disjoint (j₀ '' I.interior M) (j₁ '' I.interior M) := by
  rw [Set.disjoint_left]
  rintro n ⟨x, hx, rfl⟩ ⟨y, -, hy⟩
  have := ((h.2.2.2 x y).1 hy.symm).2
  exact (I.disjoint_interior_boundary (M := M)).le_bot ⟨hx, this⟩

/-- A double of a compact manifold is compact. -/
theorem isGluedDouble_compactSpace [CompactSpace M] (h : IsGluedDouble I j₀ j₁) : CompactSpace N := by
  refine ⟨?_⟩
  rw [← h.2.2.1]
  exact (isCompact_range h.1.continuous).union (isCompact_range h.2.1.continuous)

/-- The double is unique: two doubles of `M` are homeomorphic by a homeomorphism that matches
the two pairs of embeddings. -/
theorem isGluedDouble_unique {N' : Type*} [TopologicalSpace N'] {k₀ k₁ : M → N'}
    (h : IsGluedDouble I j₀ j₁) (h' : IsGluedDouble I k₀ k₁) :
    ∃ e : N ≃ₜ N', e ∘ j₀ = k₀ ∧ e ∘ j₁ = k₁ :=
  GluedCopies.exists_homeomorph h.1 h.2.1 h.2.2.1 h.2.2.2 h'.1 h'.2.1 h'.2.2.1 h'.2.2.2

/-- Every double has a homeomorphism exchanging the two copies; it fixes the image of the
boundary pointwise. -/
theorem isGluedDouble_swap (h : IsGluedDouble I j₀ j₁) :
    ∃ σ : N ≃ₜ N, σ ∘ j₀ = j₁ ∧ σ ∘ j₁ = j₀ ∧ ∀ x ∈ I.boundary M, σ (j₀ x) = j₀ x := by
  obtain ⟨σ, h₀, h₁⟩ := isGluedDouble_unique h (isGluedDouble_symm h)
  refine ⟨σ, h₀, h₁, fun x hx => ?_⟩
  rw [show σ (j₀ x) = j₁ x from congrFun h₀ x, isGluedDouble_eq_on_boundary h hx]

/-- The double of a boundaryless manifold is the disjoint union of two copies. -/
theorem isGluedDouble_sum_of_boundaryless [BoundarylessManifold I M] :
    IsGluedDouble I (Sum.inl : M → M ⊕ M) Sum.inr := by
  refine ⟨IsClosedEmbedding.inl, IsClosedEmbedding.inr, ?_, fun x y => ?_⟩
  · ext p
    cases p <;> simp
  · simp [ModelWithCorners.Boundaryless.boundary_eq_empty]

/-- If `M` is boundaryless and nonempty, then a double of `M` is disconnected: it is two
disjoint copies. -/
theorem isGluedDouble_not_connected_of_boundaryless [BoundarylessManifold I M] [Nonempty M]
    (h : IsGluedDouble I j₀ j₁) : ¬ ConnectedSpace N := by
  intro hN
  obtain ⟨e, he, -⟩ := isGluedDouble_unique h (isGluedDouble_sum_of_boundaryless (I := I) (M := M))
  have : ConnectedSpace (M ⊕ M) := e.surjective.connectedSpace e.continuous
  obtain ⟨x⟩ := ‹Nonempty M›
  have hpre : IsPreconnected (univ : Set (M ⊕ M)) := isPreconnected_univ
  have := hpre (range Sum.inl) (range Sum.inr) isOpen_range_inl isOpen_range_inr
    (by intro p _; cases p <;> simp) ⟨Sum.inl x, by simp⟩ ⟨Sum.inr x, by simp⟩
  obtain ⟨p, -, ⟨a, rfl⟩, b, hb⟩ := this
  exact Sum.inr_ne_inl hb

/-- Two disjoint copies of a manifold that has a boundary point are not its double: every
boundary point has to be glued to its twin. -/
theorem not_isGluedDouble_sum_of_mem_boundary {x : M} (hx : x ∈ I.boundary M) :
    ¬ IsGluedDouble I (Sum.inl : M → M ⊕ M) Sum.inr := fun h =>
  Sum.inl_ne_inr (isGluedDouble_eq_on_boundary h hx)

/-- A double of a connected manifold that has a boundary point is connected: the two copies
are joined along the boundary.  Without boundary it is disconnected, see
`isGluedDouble_not_connected_of_boundaryless`. -/
theorem isGluedDouble_connectedSpace [ConnectedSpace M] (h : IsGluedDouble I j₀ j₁) {x : M}
    (hx : x ∈ I.boundary M) : ConnectedSpace N := by
  have hu : IsConnected (range j₀ ∪ range j₁) :=
    IsConnected.union
      ⟨j₀ x, mem_range_self x, isGluedDouble_eq_on_boundary h hx ▸ mem_range_self x⟩
      (isConnected_range h.1.continuous) (isConnected_range h.2.1.continuous)
  rw [h.2.2.1] at hu
  exact connectedSpace_iff_univ.2 hu

end General

section Product

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {K : Type*} [TopologicalSpace K] [ChartedSpace H K]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  {N : Type*} [TopologicalSpace N] {j₀ j₁ : M → N}

/-- The product of a boundaryless manifold `K` with a double of `M` is a double of `K × M`. -/
theorem isGluedDouble_prod_of_boundaryless [BoundarylessManifold I K] (h : IsGluedDouble J j₀ j₁) :
    IsGluedDouble (I.prod J) (Prod.map (id : K → K) j₀) (Prod.map (id : K → K) j₁) := by
  obtain ⟨h₀, h₁, hc, hg⟩ := h
  refine ⟨IsClosedEmbedding.id.prodMap h₀, IsClosedEmbedding.id.prodMap h₁, ?_, ?_⟩
  · rw [range_prodMap, range_prodMap, range_id, ← prod_union, hc, univ_prod_univ]
  · rintro ⟨a, x⟩ ⟨b, y⟩
    rw [ModelWithCorners.boundary_of_boundaryless_left]
    simp only [Prod.map_apply, id_eq, Prod.mk.injEq, hg x y]
    constructor
    · rintro ⟨rfl, rfl, hx⟩
      exact ⟨⟨rfl, rfl⟩, mem_univ _, hx⟩
    · rintro ⟨⟨rfl, rfl⟩, -, hx⟩
      exact ⟨rfl, rfl, hx⟩

end Product

section Examples

/-- The circle is the double of the unit interval: the upper half circle `t ↦ exp (i π t)` and
the lower half circle `t ↦ exp (-i π t)` are two copies of `[0,1]` meeting in their end
points. -/
theorem isGluedDouble_Icc_circle :
    IsGluedDouble (𝓡∂ 1) (fun t : Icc (0 : ℝ) 1 => Circle.exp (Real.pi * t))
      (fun t : Icc (0 : ℝ) 1 => Circle.exp (-(Real.pi * t))) := by
  refine ⟨?_, ?_, DoubleModels.range_exp_pi_mul_union_range_exp_neg_pi_mul, fun x y => ?_⟩
  · exact Continuous.isClosedEmbedding (by fun_prop) DoubleModels.injective_exp_pi_mul
  · exact Continuous.isClosedEmbedding (by fun_prop) DoubleModels.injective_exp_neg_pi_mul
  · rw [DoubleModels.exp_pi_mul_eq_exp_neg_pi_mul_iff, boundary_Icc]
    simp

/-- The gluing locus of the circle as the double of the interval consists of the two points
`1 = exp 0` and `-1 = exp (i π)`. -/
theorem range_inter_range_Icc_circle :
    (range fun t : Icc (0 : ℝ) 1 => Circle.exp (Real.pi * t)) ∩
      (range fun t : Icc (0 : ℝ) 1 => Circle.exp (-(Real.pi * t))) = {1, Circle.exp Real.pi} := by
  rw [isGluedDouble_range_inter_range isGluedDouble_Icc_circle, boundary_Icc, image_pair]
  simp

/-- `S² × S¹` is the double of the compact 3-manifold with boundary `S² × [0,1]`. -/
theorem isGluedDouble_sphere_prod_Icc :
    IsGluedDouble ((𝓡 2).prod (𝓡∂ 1))
      (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Icc (0 : ℝ) 1 =>
        (p.1, Circle.exp (Real.pi * p.2)))
      (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Icc (0 : ℝ) 1 =>
        (p.1, Circle.exp (-(Real.pi * p.2)))) :=
  isGluedDouble_prod_of_boundaryless isGluedDouble_Icc_circle

/-- The unit sphere of `ℝ^(n+1)` is the double of the closed unit ball of `ℝ^n`: the two closed
hemispheres are copies of the ball, they cover the sphere, and they meet exactly along the
boundary sphere of the ball. -/
theorem isGluedDouble_hemisphere (n : ℕ) [NeZero n] :
    IsGluedDouble (𝓡∂ n) (ClosedBall.hemisphere (n := n) 1) (ClosedBall.hemisphere (n := n) (-1)) := by
  refine ⟨ClosedBall.isClosedEmbedding_hemisphere 1, ClosedBall.isClosedEmbedding_hemisphere (-1),
    ClosedBall.range_hemisphere_union, fun x y => ?_⟩
  rw [ClosedBall.hemisphere_eq_iff, ClosedBall.boundary_eq]
  constructor
  · rintro ⟨rfl, h | h⟩
    · exact absurd h (by decide)
    · exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, Or.inr h⟩

/-- The 3-sphere is the double of the closed 3-ball: the two closed hemispheres
`x ↦ (± √(1 - ‖x‖²), x)` are copies of the ball which meet along its boundary sphere. -/
theorem isGluedDouble_ball_sphere :
    IsGluedDouble (𝓡∂ 3) (ClosedBall.hemisphere (n := 3) 1) (ClosedBall.hemisphere (n := 3) (-1)) :=
  isGluedDouble_hemisphere 3

/-- `S¹ × S²` is the double of the solid torus `S¹ × D²`. -/
theorem isGluedDouble_solidTorus :
    IsGluedDouble ((𝓡 1).prod (𝓡∂ 2))
      (Prod.map (id : Circle → Circle) (ClosedBall.hemisphere (n := 2) 1))
      (Prod.map (id : Circle → Circle) (ClosedBall.hemisphere (n := 2) (-1))) :=
  isGluedDouble_prod_of_boundaryless (isGluedDouble_hemisphere 2)

/-- The 2-sphere is the double of the closed disc, the surface of genus `0` with one boundary
circle. -/
theorem isGluedDouble_disc_sphere :
    IsGluedDouble (𝓡∂ 2) (ClosedBall.hemisphere (n := 2) 1) (ClosedBall.hemisphere (n := 2) (-1)) :=
  isGluedDouble_hemisphere 2

/-- The torus `S¹ × S¹` is the double of the annulus `S¹ × [0,1]`, the surface of genus `0` with
two boundary circles. -/
theorem isGluedDouble_annulus_torus :
    IsGluedDouble ((𝓡 1).prod (𝓡∂ 1))
      (Prod.map (id : Circle → Circle) (fun t : Icc (0 : ℝ) 1 => Circle.exp (Real.pi * t)))
      (Prod.map (id : Circle → Circle) (fun t : Icc (0 : ℝ) 1 => Circle.exp (-(Real.pi * t)))) :=
  isGluedDouble_prod_of_boundaryless isGluedDouble_Icc_circle

/-- Every double of the interval is a circle: a closed curve, no end point is left over. -/
theorem homeomorph_circle_of_isGluedDouble_Icc {N : Type*} [TopologicalSpace N]
    {j₀ j₁ : Icc (0 : ℝ) 1 → N} (h : IsGluedDouble (𝓡∂ 1) j₀ j₁) : Nonempty (N ≃ₜ Circle) :=
  let ⟨e, _, _⟩ := isGluedDouble_unique h isGluedDouble_Icc_circle
  ⟨e⟩

/-- Every double of the closed unit ball of `ℝ^n` is the sphere of dimension `n`, a closed
manifold: the 2-sphere for the disc, the 3-sphere for the 3-ball. -/
theorem homeomorph_sphere_of_isGluedDouble_closedBall (n : ℕ) [NeZero n] {N : Type*}
    [TopologicalSpace N] {j₀ j₁ : ClosedBall n → N} (h : IsGluedDouble (𝓡∂ n) j₀ j₁) :
    Nonempty (N ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  let ⟨e, _, _⟩ := isGluedDouble_unique h (isGluedDouble_hemisphere n)
  ⟨e⟩

/-- Every double of the annulus `S¹ × [0,1]` is a torus. -/
theorem homeomorph_torus_of_isGluedDouble_annulus {N : Type*} [TopologicalSpace N]
    {j₀ j₁ : Circle × Icc (0 : ℝ) 1 → N} (h : IsGluedDouble ((𝓡 1).prod (𝓡∂ 1)) j₀ j₁) :
    Nonempty (N ≃ₜ Circle × Circle) :=
  let ⟨e, _, _⟩ := isGluedDouble_unique h isGluedDouble_annulus_torus
  ⟨e⟩

/-- Euclidean space is the double of the closed half-space `x₀ ≥ 0`: the two copies are the
half-space and its mirror image `x₀ ≤ 0`, which meet in the hyperplane `x₀ = 0`. -/
theorem isGluedDouble_halfSpace (n : ℕ) [NeZero n] :
    IsGluedDouble (𝓡∂ n) (fun x : EuclideanHalfSpace n => (x.val : EuclideanSpace ℝ (Fin n)))
      (fun x : EuclideanHalfSpace n =>
        (WithLp.toLp 2 (Function.update x.val.ofLp 0 (-(x.val 0))) : EuclideanSpace ℝ (Fin n))) := by
  refine ⟨DoubleModels.isClosedEmbedding_halfSpace_val n,
    DoubleModels.isClosedEmbedding_halfSpace_reflect n,
    DoubleModels.range_halfSpace_val_union_range_reflect n, fun x y => ?_⟩
  rw [DoubleModels.boundary_euclideanHalfSpace, mem_ofPred_eq]
  exact DoubleModels.halfSpace_val_eq_reflect_iff n x y

/-- One copy of the interval is not its double. -/
theorem not_isGluedDouble_id_Icc :
    ¬ IsGluedDouble (𝓡∂ 1) (id : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) id := by
  intro h
  have hx : (⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1) ∈
      (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) := ((h.2.2.2 _ _).1 rfl).2
  rw [boundary_Icc] at hx
  rcases hx with hx | hx
  · have := congrArg Subtype.val hx
    norm_num at this
  · have := congrArg Subtype.val hx
    norm_num at this

/-- Two disjoint copies of the interval are not its double: the end points are not glued. -/
theorem not_isGluedDouble_sum_Icc :
    ¬ IsGluedDouble (𝓡∂ 1) (Sum.inl : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1) Sum.inr := by
  have h1 : (⊤ : Icc (0 : ℝ) 1) ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) := by
    rw [boundary_Icc]; simp
  exact not_isGluedDouble_sum_of_mem_boundary h1

/-- The interval `[-1,1]` is the union of `[0,1]` and its mirror image `[-1,0]`, but the two
are glued at one end only, so it is not the double of `[0,1]`. -/
theorem not_isGluedDouble_Icc_neg :
    ¬ IsGluedDouble (𝓡∂ 1)
      (fun t : Icc (0 : ℝ) 1 => (⟨t, by have := t.2.1; linarith, t.2.2⟩ : Icc (-1 : ℝ) 1))
      (fun t : Icc (0 : ℝ) 1 => (⟨-t, by have := t.2.2; linarith, by have := t.2.1; linarith⟩ :
        Icc (-1 : ℝ) 1)) := by
  intro h
  have h1 : (⊤ : Icc (0 : ℝ) 1) ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) := by
    rw [boundary_Icc]; simp
  have := isGluedDouble_eq_on_boundary h h1
  have := congrArg Subtype.val this
  norm_num at this

/-- Two copies of the interval inside the interval, `t ↦ t` and `t ↦ t²`, agree exactly at the
two end points, yet they overlap everywhere, so the interval is not its own double. -/
theorem not_isGluedDouble_id_sq :
    ¬ IsGluedDouble (𝓡∂ 1) (id : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1)
      (fun t : Icc (0 : ℝ) 1 => (⟨(t : ℝ) ^ 2, by positivity, pow_le_one₀ t.2.1 t.2.2⟩ :
        Icc (0 : ℝ) 1)) := by
  intro h
  have := (h.2.2.2 ⟨1 / 4, by norm_num, by norm_num⟩ ⟨1 / 2, by norm_num, by norm_num⟩).1
    (Subtype.ext (by norm_num))
  have := congrArg Subtype.val this.1
  norm_num at this

/-- The two half circles do not fill the plane: the plane is not the double of the interval
along them. -/
theorem not_isGluedDouble_arcs_in_plane :
    ¬ IsGluedDouble (𝓡∂ 1) (fun t : Icc (0 : ℝ) 1 => ((Circle.exp (Real.pi * t) : Circle) : ℂ))
      (fun t : Icc (0 : ℝ) 1 => ((Circle.exp (-(Real.pi * t)) : Circle) : ℂ)) := by
  intro h
  have h0 : (0 : ℂ) ∈ (range fun t : Icc (0 : ℝ) 1 => ((Circle.exp (Real.pi * t) : Circle) : ℂ)) ∪
      (range fun t : Icc (0 : ℝ) 1 => ((Circle.exp (-(Real.pi * t)) : Circle) : ℂ)) := by
    rw [h.2.2.1]; exact mem_univ _
  rcases h0 with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact Circle.coe_ne_zero _ ht
  · exact Circle.coe_ne_zero _ ht

/-- A double of the compact interval is compact: no pair of maps makes the real line a double
of `[0,1]`. -/
theorem not_isGluedDouble_Icc_real (j₀ j₁ : Icc (0 : ℝ) 1 → ℝ) : ¬ IsGluedDouble (𝓡∂ 1) j₀ j₁ := by
  intro h
  have := isGluedDouble_compactSpace h
  exact noncompact_univ ℝ isCompact_univ

end Examples

section OrientedGeneral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' 1 N]
  {oM : Orientation I M} {oN : Orientation I' N} {j₀ j₁ : M → N}

/-- The double is two copies glued along the boundary: forgetting the orientations gives back
`IsGluedDouble`. -/
theorem isGluedDouble_of_isDouble (h : IsDouble oM oN j₀ j₁) : IsGluedDouble I j₀ j₁ :=
  h.1

/-- The double is unique: two doubles of the oriented manifold `M` are homeomorphic by a
homeomorphism that matches the two pairs of inclusions. -/
theorem isDouble_unique {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
    {N' : Type*} [TopologicalSpace N'] [ChartedSpace H'' N'] [IsManifold I'' 1 N']
    {oN' : Orientation I'' N'} {k₀ k₁ : M → N'}
    (h : IsDouble oM oN j₀ j₁) (h' : IsDouble oM oN' k₀ k₁) :
    ∃ e : N ≃ₜ N', e ∘ j₀ = k₀ ∧ e ∘ j₁ = k₁ :=
  isGluedDouble_unique h.1 h'.1

/-- The double has an involution exchanging the two copies of `M`; it fixes the common boundary
pointwise. -/
theorem isDouble_exchange (h : IsDouble oM oN j₀ j₁) :
    ∃ σ : N ≃ₜ N, σ ∘ j₀ = j₁ ∧ σ ∘ j₁ = j₀ ∧ (∀ p, σ (σ p) = p) ∧
      ∀ x ∈ I.boundary M, σ (j₀ x) = j₀ x := by
  obtain ⟨σ, h₀, h₁, hb⟩ := isGluedDouble_swap h.1
  refine ⟨σ, h₀, h₁, fun p => ?_, hb⟩
  have hp : p ∈ range j₀ ∪ range j₁ := by rw [h.1.2.2.1]; exact mem_univ p
  rcases hp with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · rw [show σ (j₀ x) = j₁ x from congrFun h₀ x, show σ (j₁ x) = j₀ x from congrFun h₁ x]
  · rw [show σ (j₁ x) = j₀ x from congrFun h₁ x, show σ (j₀ x) = j₁ x from congrFun h₀ x]

/-- Exchanging the two copies gives the double with the reversed orientation. -/
theorem isDouble_swap_neg (h : IsDouble oM oN j₀ j₁) :
    IsDouble oM (-oN) j₁ j₀ :=
  ⟨isGluedDouble_symm h.1, h.2.2, Orientation.reverses_neg_iff.2 h.2.1⟩

/-- The two copies are not interchangeable: the first carries the orientation of `M`, the second
the reversed one. -/
theorem not_isDouble_swap [Nonempty M] (h : IsDouble oM oN j₀ j₁) :
    ¬ IsDouble oM oN j₁ j₀ :=
  fun h' => Orientation.not_preserves_and_reverses oM oN j₀ ⟨h.2.1, h'.2.2⟩

/-- Reversing the orientation of `M` reverses the orientation of its double. -/
theorem isDouble_neg (h : IsDouble oM oN j₀ j₁) :
    IsDouble (-oM) (-oN) j₀ j₁ :=
  ⟨h.1, Orientation.neg_reverses_iff.2 h.2.1,
    Orientation.neg_preserves_iff.2 (Orientation.reverses_neg_iff.2 h.2.2)⟩

/-- The orientation of the double is determined by the orientation of `M` and the two
inclusions. -/
theorem isDouble_orientation_unique {oN' : Orientation I' N}
    (h : IsDouble oM oN j₀ j₁) (h' : IsDouble oM oN' j₀ j₁) : oN = oN' := by
  refine Orientation.ext fun y => ?_
  have hy : y ∈ range j₀ ∪ range j₁ := by rw [h.1.2.2.1]; exact mem_univ y
  rcases hy with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · obtain ⟨A, hA, hAo⟩ := h.2.1 x
    obtain ⟨B, hB, hBo⟩ := h'.2.1 x
    have hAB : A = B := LinearEquiv.ext fun v => (hA v).trans (hB v).symm
    subst hAB
    exact hAo.symm.trans hBo
  · obtain ⟨A, hA, hAo⟩ := h.2.2 x
    obtain ⟨B, hB, hBo⟩ := h'.2.2 x
    have hAB : A = B := LinearEquiv.ext fun v => (hA v).trans (hB v).symm
    subst hAB
    exact neg_injective (hAo.symm.trans hBo)

/-- The orientation of `M` is determined by the orientation of its double and the first
inclusion. -/
theorem isDouble_orientation_unique_left {oM' : Orientation I M}
    (h : IsDouble oM oN j₀ j₁) (h' : IsDouble oM' oN j₀ j₁) : oM = oM' := by
  refine Orientation.ext fun x => ?_
  obtain ⟨A, hA, hAo⟩ := h.2.1 x
  obtain ⟨B, hB, hBo⟩ := h'.2.1 x
  have hAB : A = B := LinearEquiv.ext fun v => (hA v).trans (hB v).symm
  subst hAB
  have h2 := hAo.trans hBo.symm
  exact (_root_.Orientation.map (Fin (finrank ℝ E)) A).injective
    ((_root_.Orientation.reindex ℝ _ (finCongr A.finrank_eq)).injective h2)

end OrientedGeneral

section OrientedClosed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The double of a boundaryless oriented manifold `M` is the disjoint union of `M` and `-M`. -/
theorem isDouble_sum_of_boundaryless [BoundarylessManifold I M] (oM : Orientation I M) :
    IsDouble oM (oM.sum (-oM)) (Sum.inl : M → M ⊕ M) Sum.inr :=
  ⟨isGluedDouble_sum_of_boundaryless, Orientation.preserves_inl oM (-oM),
    Orientation.neg_preserves_iff.1 (Orientation.preserves_inr oM (-oM))⟩

/-- Two disjoint copies of `M` with the same orientation are not the double of `M`: the second
copy has to be reversed. -/
theorem not_isDouble_sum_self [Nonempty M] (oM : Orientation I M) :
    ¬ IsDouble oM (oM.sum oM) (Sum.inl : M → M ⊕ M) Sum.inr := fun h =>
  Orientation.not_preserves_and_reverses oM (oM.sum oM) Sum.inr
    ⟨Orientation.preserves_inr oM oM, h.2.2⟩

/-- Two disjoint copies of `-M` are not the double of `M`: the first copy carries the orientation
of `M`. -/
theorem not_isDouble_sum_neg_neg [Nonempty M] (oM : Orientation I M) :
    ¬ IsDouble oM ((-oM).sum (-oM)) (Sum.inl : M → M ⊕ M) Sum.inr := fun h =>
  Orientation.not_preserves_and_reverses oM ((-oM).sum (-oM)) Sum.inl
    ⟨h.2.1, Orientation.neg_preserves_iff.1 (Orientation.preserves_inl (-oM) (-oM))⟩

/-- The disjoint union of `-M` and `M`, in this order, is not the double of `M` along the two
inclusions: it is the first copy that keeps the orientation. -/
theorem not_isDouble_sum_neg_self [Nonempty M] (oM : Orientation I M) :
    ¬ IsDouble oM ((-oM).sum oM) (Sum.inl : M → M ⊕ M) Sum.inr := fun h =>
  Orientation.not_preserves_and_reverses oM ((-oM).sum oM) Sum.inl
    ⟨h.2.1, Orientation.neg_preserves_iff.1 (Orientation.preserves_inl (-oM) oM)⟩

end OrientedClosed

section OrientedHalfSpace

variable (n : ℕ) [NeZero n]
  (w : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))))

/-- The inclusion of the closed half-space into Euclidean space preserves the constant
orientations. -/
theorem preserves_halfSpace_val :
    (Orientation.ofModel (𝓡∂ n) w).Preserves (Orientation.ofModel (𝓡 n) w)
      (fun x : EuclideanHalfSpace n => (x.val : EuclideanSpace ℝ (Fin n))) := by
  intro x
  refine ⟨LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)), fun v => ?_,
    Orientation.reindex_finCongr_map_refl (E := EuclideanSpace ℝ (Fin n)) _ _⟩
  have h : HasMFDerivAt (𝓡∂ n) (𝓡 n)
      (fun x : EuclideanHalfSpace n => (x.val : EuclideanSpace ℝ (Fin n))) x
      (ContinuousLinearMap.id ℝ _) := (𝓡∂ n).hasMFDerivAt
  rw [h.mfderiv]
  rfl

/-- The reflection `x₀ ↦ -x₀` of Euclidean space reverses the constant orientations. -/
theorem reverses_reflect :
    (Orientation.ofModel (𝓡 n) w).Reverses (Orientation.ofModel (𝓡 n) w)
      (DoubleModels.reflect n) := by
  have h := (Orientation.reverses_linear_iff
    ((Submodule.span ℝ {EuclideanSpace.single (0 : Fin n) (1 : ℝ)})ᗮ.reflection.toContinuousLinearEquiv)
    w).2 (DoubleModels.det_reflection_single_neg n)
  have he : (⇑((Submodule.span ℝ {EuclideanSpace.single (0 : Fin n) (1 : ℝ)})ᗮ.reflection.toContinuousLinearEquiv) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = DoubleModels.reflect n :=
    funext (DoubleModels.reflection_single_eq_reflect n)
  rwa [he] at h

/-- Euclidean space with a constant orientation is the double of the closed half-space `x₀ ≥ 0`
with the same orientation: the inclusion preserves orientation, and the second copy is embedded
by the reflection `x₀ ↦ -x₀`, which reverses it. -/
theorem isDouble_halfSpace :
    IsDouble (Orientation.ofModel (𝓡∂ n) w) (Orientation.ofModel (𝓡 n) w)
      (fun x : EuclideanHalfSpace n => (x.val : EuclideanSpace ℝ (Fin n)))
      (fun x : EuclideanHalfSpace n => DoubleModels.reflect n x.val) :=
  ⟨isGluedDouble_halfSpace n, preserves_halfSpace_val n w,
    Orientation.preserves_comp (f := fun x : EuclideanHalfSpace n => x.val)
      (g := DoubleModels.reflect n) (reverses_reflect n w) (preserves_halfSpace_val n w)⟩

/-- The orientation clauses alone do not make a double: on Euclidean space the identity preserves
and the reflection reverses the orientation, but the two copies overlap everywhere, while the
boundary is empty. -/
theorem not_isDouble_id_reflect :
    ¬ IsDouble (Orientation.ofModel (𝓡 n) w) (Orientation.ofModel (𝓡 n) w)
      (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (DoubleModels.reflect n) := by
  intro h
  have := ((h.1.2.2.2 0 0).1 (by
    ext i
    by_cases hi : i = 0
    · subst hi; rw [DoubleModels.reflect_apply_zero]; simp
    · rw [DoubleModels.reflect_apply_of_ne n _ hi]; rfl)).2
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at this
  exact this

end OrientedHalfSpace

section OrientedProduct

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {K : Type*} [TopologicalSpace K] [ChartedSpace H K] [IsManifold I 1 K]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace G M] [IsManifold J 1 M]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {G' : Type*} [TopologicalSpace G'] {J' : ModelWithCorners ℝ F' G'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G' N] [IsManifold J' 1 N]
  {oM : Orientation J M} {oN : Orientation J' N} {j₀ j₁ : M → N}

/-- The product of a boundaryless oriented manifold `K` with the double of `M` is the double of
`K × M`, for the product orientations. -/
theorem isDouble_prod_of_boundaryless [BoundarylessManifold I K] (oK : Orientation I K)
    (h : IsDouble oM oN j₀ j₁) (h₀ : MDifferentiable J J' j₀)
    (h₁ : MDifferentiable J J' j₁) :
    IsDouble (oK.prod oM) (oK.prod oN) (Prod.map (id : K → K) j₀)
      (Prod.map (id : K → K) j₁) := by
  refine ⟨isGluedDouble_prod_of_boundaryless h.1,
    Orientation.Preserves.prodMap (Orientation.preserves_id_self oK) h.2.1 mdifferentiable_id h₀,
    ?_⟩
  have h2 := Orientation.Preserves.prodMap (Orientation.preserves_id_self oK) h.2.2
    mdifferentiable_id h₁
  rw [Orientation.prod_neg] at h2
  exact h2

end OrientedProduct

section OrientedCircle

/-- The orientation of the real line for which `1` is positive. -/
private noncomputable abbrev lineOrientation : Orientation 𝓘(ℝ, ℝ) ℝ :=
  Orientation.ofModel 𝓘(ℝ, ℝ)
    ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation

/-- The upper half circle `t ↦ exp (i π t)` preserves orientation from the interval, oriented
from `0` to `1`, to the circle with its counterclockwise orientation. -/
theorem preserves_exp_pi_mul :
    (Orientation.icc 0 1).Preserves Surface.circleOrientation
      (fun t : Icc (0 : ℝ) 1 => Circle.exp (Real.pi * t)) := by
  have h2 : lineOrientation.Preserves lineOrientation (fun s : ℝ => Real.pi * s) := fun s =>
    Orientation.preservesAt_real_of_deriv_pos rfl rfl (by
      rw [deriv_const_mul_field, deriv_id'', mul_one]; exact Real.pi_pos)
  exact Orientation.preserves_comp (f := (Subtype.val : Icc (0 : ℝ) 1 → ℝ))
    (g := fun s : ℝ => Circle.exp (Real.pi * s))
    (Orientation.preserves_comp (g := Circle.exp) Surface.preserves_circleExp h2)
    (Orientation.icc_preserves_subtypeVal 0 1)

/-- The lower half circle `t ↦ exp (-i π t)` reverses orientation from the interval to the
circle: it runs clockwise. -/
theorem reverses_exp_neg_pi_mul :
    (Orientation.icc 0 1).Reverses Surface.circleOrientation
      (fun t : Icc (0 : ℝ) 1 => Circle.exp (-(Real.pi * t))) := by
  have h2 : lineOrientation.Preserves (-lineOrientation) (fun s : ℝ => -(Real.pi * s)) := fun s =>
    Orientation.preservesAt_neg_real_of_deriv_neg rfl rfl (by
      rw [deriv.fun_neg, deriv_const_mul_field, deriv_id'', mul_one]
      exact neg_lt_zero.2 Real.pi_pos)
  have h3 : (-lineOrientation).Preserves (-Surface.circleOrientation) Circle.exp :=
    Orientation.neg_reverses_iff.2 Surface.preserves_circleExp
  exact Orientation.preserves_comp (f := (Subtype.val : Icc (0 : ℝ) 1 → ℝ))
    (g := fun s : ℝ => Circle.exp (-(Real.pi * s)))
    (Orientation.preserves_comp (g := Circle.exp) h3 h2)
    (Orientation.icc_preserves_subtypeVal 0 1)

/-- The circle with its counterclockwise orientation is the double of the unit interval oriented
from `0` to `1`: the upper half circle `t ↦ exp (i π t)` is the copy that keeps the orientation,
the lower half circle `t ↦ exp (-i π t)` the reversed copy. -/
theorem isDouble_Icc_circle :
    IsDouble (Orientation.icc 0 1) Surface.circleOrientation
      (fun t : Icc (0 : ℝ) 1 => Circle.exp (Real.pi * t))
      (fun t : Icc (0 : ℝ) 1 => Circle.exp (-(Real.pi * t))) :=
  ⟨isGluedDouble_Icc_circle, preserves_exp_pi_mul, reverses_exp_neg_pi_mul⟩

/-- With the clockwise orientation on the circle the same two half circles are not the oriented
double of the interval: the orientation of the double is the one that the first copy carries. -/
theorem not_isDouble_Icc_circle_neg :
    ¬ IsDouble (Orientation.icc 0 1) (-Surface.circleOrientation)
      (fun t : Icc (0 : ℝ) 1 => Circle.exp (Real.pi * t))
      (fun t : Icc (0 : ℝ) 1 => Circle.exp (-(Real.pi * t))) := fun h =>
  Orientation.not_preserves_and_reverses _ _ _ ⟨preserves_exp_pi_mul, h.2.1⟩

/-- Two disjoint copies of the interval, the second with the reversed orientation, are not the
double of the interval, although both inclusions behave as they should on orientations: the end
points have to be glued. -/
theorem not_isDouble_sum_Icc :
    ¬ IsDouble (Orientation.icc 0 1) ((Orientation.icc 0 1).sum (-Orientation.icc 0 1))
      (Sum.inl : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1) Sum.inr := fun h =>
  not_isGluedDouble_sum_Icc h.1

/-- Two circles, both oriented counterclockwise, are not the double of the circle: the
second copy has to run clockwise. -/
theorem not_isDouble_circle_sum_self :
    ¬ IsDouble Surface.circleOrientation
      (Surface.circleOrientation.sum Surface.circleOrientation)
      (Sum.inl : Circle → Circle ⊕ Circle) Sum.inr :=
  not_isDouble_sum_self Surface.circleOrientation

/-- A clockwise circle followed by a counterclockwise one is not the double of the
counterclockwise circle along the two inclusions: the first copy keeps the orientation. -/
theorem not_isDouble_circle_sum_neg_self :
    ¬ IsDouble Surface.circleOrientation
      ((-Surface.circleOrientation).sum Surface.circleOrientation)
      (Sum.inl : Circle → Circle ⊕ Circle) Sum.inr :=
  not_isDouble_sum_neg_self Surface.circleOrientation

/-- The orientation clauses alone do not make a double: on the circle the identity preserves and
the inversion `z ↦ z⁻¹` reverses the orientation, but the two copies overlap everywhere, while the
circle has no boundary. -/
theorem not_isDouble_circle_id_inv :
    ¬ IsDouble Surface.circleOrientation Surface.circleOrientation
      (id : Circle → Circle) (fun z : Circle => z⁻¹) := by
  intro h
  have h1 := ((h.1.2.2.2 1 1).1 (by simp)).2
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at h1
  exact h1

/-- The half circles `t ↦ exp (i c t)` are differentiable maps from the interval to the
circle. -/
theorem mdifferentiable_exp_mul (c : ℝ) :
    MDifferentiable (𝓡∂ 1) (𝓡 1) (fun t : Icc (0 : ℝ) 1 => Circle.exp (c * t)) := by
  intro t
  have h1 : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) t := by
    by_cases ht : (t : ℝ) < 1
    · exact (hasMFDerivAt_subtypeVal_Icc_of_lt 0 1 ht).mdifferentiableAt
    · exact (hasMFDerivAt_subtypeVal_Icc_of_le 0 1 (not_lt.1 ht)).mdifferentiableAt
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => c * s) (t : ℝ) :=
    (differentiableAt_id.const_mul c).mdifferentiableAt
  exact ((mdifferentiableAt_circleExp (c * t)).comp (t : ℝ) h2).comp t h1

/-- `S² × S¹`, with the product of the standard orientations of the sphere and the circle, is
the double of the compact oriented 3-manifold with boundary `S² × [0,1]`. -/
theorem isDouble_sphere_prod_Icc :
    IsDouble ((sphereOrientation 2).prod (Orientation.icc 0 1))
      ((sphereOrientation 2).prod Surface.circleOrientation)
      (Prod.map (id : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → _)
        (fun t : Icc (0 : ℝ) 1 => Circle.exp (Real.pi * t)))
      (Prod.map (id : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → _)
        (fun t : Icc (0 : ℝ) 1 => Circle.exp (-(Real.pi * t)))) :=
  isDouble_prod_of_boundaryless (sphereOrientation 2) isDouble_Icc_circle
    (mdifferentiable_exp_mul Real.pi)
    (by simpa only [neg_mul] using mdifferentiable_exp_mul (-Real.pi))

/-- The torus `S¹ × S¹`, with the product of the counterclockwise orientations, is the double of
the oriented annulus `S¹ × [0,1]`: the doubled surface of the surface of genus `0` with two
boundary circles is the closed surface of genus `1`. -/
theorem isDouble_annulus_torus :
    IsDouble (Surface.circleOrientation.prod (Orientation.icc 0 1))
      (Surface.circleOrientation.prod Surface.circleOrientation)
      (Prod.map (id : Circle → Circle) (fun t : Icc (0 : ℝ) 1 => Circle.exp (Real.pi * t)))
      (Prod.map (id : Circle → Circle) (fun t : Icc (0 : ℝ) 1 => Circle.exp (-(Real.pi * t)))) :=
  isDouble_prod_of_boundaryless Surface.circleOrientation isDouble_Icc_circle
    (mdifferentiable_exp_mul Real.pi)
    (by simpa only [neg_mul] using mdifferentiable_exp_mul (-Real.pi))

end OrientedCircle

end Manifold.IsDoubleSanity
