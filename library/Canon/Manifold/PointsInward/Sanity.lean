/-
Tests for the tangent bundle of a manifold with boundary and its structure along the boundary.
-/
import Canon.Manifold.PointsInward
import Canon.Lemmas.Manifold.PointsInto
import Canon.Lemmas.Manifold.SpinHalfPlane
import Canon.Manifold.Models.ClosedBallOutward
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Tests for the tangent bundle of a manifold with boundary

The bundle, over any model:

* the projection sends `(x, v)` to `x`, it is onto and smooth, and the fibre over a point `x`
  is the tangent space at `x`; over a manifold of dimension `m` with boundary the fibres have
  dimension `m`;
* every piece lies over the boundary: over an interior point all pieces are empty, and on a
  manifold without boundary they are empty altogether;
* the zero vector at a boundary point lies in the piece of sign `0` and in no other;
* `(x, v)` lies in the piece of sign `s` exactly when `(x, -v)` lies in the piece of sign `-s`.

On a smooth manifold modelled on the closed half-space `{y | 0 ≤ y 0}` of `ℝᵐ`, in the
coordinates of the preferred chart at a boundary point `x`:

* `(x, v)` lies in the piece of sign `s` exactly when `s` is the sign of the coordinate `v 0`:
  the vectors tangent to the boundary are those with `v 0 = 0`, the vectors pointing in those
  with `0 < v 0`, the vectors pointing out those with `v 0 < 0`;
* the three pieces are pairwise disjoint and cover the tangent bundle over the boundary, and
  each of them projects onto the boundary;
* the vectors tangent to the boundary form a subspace of dimension `m - 1`, and the vectors
  pointing in, and those pointing out, form an open subset of the tangent space;
* each piece is closed under sums and positive multiples in each fibre;
* `(x, v)` lies in the piece of sign `-1` exactly when `v` is outward pointing in the sense of
  `Manifold.IsOutwardPointing`, the notion used for oriented and spin boundaries.

Examples: at the origin of the closed half-plane `(1, 0)` points in, `(-1, 0)` points out and
`(0, 1)` is tangent to the boundary; over the interior point `(1, 0)` there is nothing.  At a
point `p` of the boundary sphere of the closed unit ball the sign of a vector is the opposite of
the sign of its inner product with `p`: the position vector points out, its opposite in.
-/

namespace Manifold

open scoped Manifold ContDiff RealInnerProductSpace
open Module Set Bundle

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Value. The projection of the tangent bundle sends the pair `(x, v)` to the point `x`. -/
theorem tangentBundleWithBoundary_fst_mk (x : M) (v : TangentSpace I x) :
    (tangentBundleWithBoundary I M).1 (⟨x, v⟩ : TangentBundle I M) = x :=
  rfl

/-- Property. The fibre of the tangent bundle over a point `x` is the tangent space at `x`:
the points of the bundle that project to `x` are the pairs `(x, v)`, one for each vector `v`
of the tangent space at `x`. -/
theorem preimage_tangentBundleWithBoundary_fst_singleton (x : M) :
    (tangentBundleWithBoundary I M).1 ⁻¹' {x} =
        range (fun v : TangentSpace I x => (⟨x, v⟩ : TangentBundle I M)) ∧
      Function.Injective (fun v : TangentSpace I x => (⟨x, v⟩ : TangentBundle I M)) := by
  refine ⟨Subset.antisymm ?_ ?_, fun v w h => ?_⟩
  · rintro ⟨y, v⟩ hy
    obtain rfl : y = x := hy
    exact ⟨v, rfl⟩
  · rintro _ ⟨v, rfl⟩
    rfl
  · exact TotalSpace.mk_inj.1 h

/-- Property. The projection of the tangent bundle is onto: over every point there is the zero
vector. -/
theorem surjective_tangentBundleWithBoundary_fst :
    Function.Surjective (tangentBundleWithBoundary I M).1 := fun x =>
  ⟨(⟨x, 0⟩ : TangentBundle I M), rfl⟩

/-- Property. The tangent bundle is a smooth bundle: its projection is a smooth map from the
total space to the manifold. -/
theorem contMDiff_tangentBundleWithBoundary_fst :
    ContMDiff I.tangent I ∞ (tangentBundleWithBoundary I M).1 :=
  Bundle.contMDiff_proj (TangentSpace I : M → Type _)

/-- Property. Each of the three pieces lies over the boundary of the manifold. -/
theorem tangentBundleWithBoundary_snd_subset (s : SignType) :
    (tangentBundleWithBoundary I M).2 s ⊆
      (tangentBundleWithBoundary I M).1 ⁻¹' I.boundary M := by
  intro p hp
  cases s
  · exact hp.1
  · exact hp.1
  · exact hp.1

/-- Non-example. Over an interior point of the manifold all three pieces are empty. -/
theorem mk_notMem_tangentBundleWithBoundary_snd_of_isInteriorPoint {x : M}
    (hx : I.IsInteriorPoint x) (v : TangentSpace I x) (s : SignType) :
    (⟨x, v⟩ : TangentBundle I M) ∉ (tangentBundleWithBoundary I M).2 s := fun h =>
  (I.isBoundaryPoint_iff_not_isInteriorPoint x).1 (tangentBundleWithBoundary_snd_subset s h) hx

/-- Non-example. On a manifold without boundary all three pieces are empty. -/
theorem tangentBundleWithBoundary_snd_eq_empty_of_boundaryless [BoundarylessManifold I M]
    (s : SignType) : (tangentBundleWithBoundary I M).2 s = ∅ :=
  eq_empty_of_forall_notMem fun p =>
    mk_notMem_tangentBundleWithBoundary_snd_of_isInteriorPoint
      (BoundarylessManifold.isInteriorPoint' p.1) p.2 s

omit [IsManifold I ∞ M] in
/-- Property. At an interior point of the manifold the tangent space of the boundary is zero: no
path in the boundary passes through the point. -/
theorem boundaryTangentSpace_eq_bot_of_isInteriorPoint {x : M} (hx : I.IsInteriorPoint x) :
    boundaryTangentSpace I x = ⊥ := by
  rw [boundaryTangentSpace, Submodule.span_eq_bot]
  rintro v ⟨ε, hε, p, -, hb, hp0, -⟩
  have h := hb 0 ⟨by linarith, hε⟩
  rw [hp0] at h
  exact absurd hx ((I.isBoundaryPoint_iff_not_isInteriorPoint x).1 h)

/-- Value. The zero vector at `x` lies in the piece of sign `s` exactly when `x` is a boundary
point and `s = 0`: the zero vector is tangent to the boundary, and points neither in nor out. -/
theorem mk_zero_mem_tangentBundleWithBoundary_snd_iff (x : M) (s : SignType) :
    (⟨x, 0⟩ : TangentBundle I M) ∈ (tangentBundleWithBoundary I M).2 s ↔
      x ∈ I.boundary M ∧ s = 0 := by
  cases s
  · exact ⟨fun h => ⟨h.1, rfl⟩, fun h => ⟨h.1, zero_mem _⟩⟩
  · exact ⟨fun h => absurd (zero_mem _) h.2.1, fun h => absurd h.2 (by decide)⟩
  · exact ⟨fun h => absurd (zero_mem _) h.2.1, fun h => absurd h.2 (by decide)⟩

/-- Property. Reversing a vector reverses its sign: `(x, -v)` lies in the piece of sign `-s`
exactly when `(x, v)` lies in the piece of sign `s`. -/
theorem mk_neg_mem_tangentBundleWithBoundary_snd_iff (x : M) (v : TangentSpace I x) (s : SignType) :
    (⟨x, -v⟩ : TangentBundle I M) ∈ (tangentBundleWithBoundary I M).2 (-s) ↔
      (⟨x, v⟩ : TangentBundle I M) ∈ (tangentBundleWithBoundary I M).2 s := by
  cases s
  · exact and_congr_right fun _ => neg_mem_iff
  · change PointsInto I x (-v) ↔ PointsOutOf I x v
    exact pointsOutOf_iff_pointsInto_neg.symm
  · change PointsOutOf I x (-v) ↔ PointsInto I x v
    rw [pointsOutOf_iff_pointsInto_neg, neg_neg]

end General

section HalfSpace

variable {m : ℕ} [NeZero m] {W : Type*} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace m) W] [IsManifold (𝓡∂ m) ∞ W]

/-- Value. On a smooth manifold modelled on the closed half-space `{y | 0 ≤ y 0}`, the pair
`(x, v)` lies in the piece of sign `s` exactly when `x` is a boundary point and `s` is the sign
of the coordinate `v 0` of the vector in the preferred chart at `x`. -/
theorem mk_mem_tangentBundleWithBoundary_snd_iff (x : W) (v : EuclideanSpace ℝ (Fin m))
    (s : SignType) :
    (⟨x, v⟩ : TangentBundle (𝓡∂ m) W) ∈ (tangentBundleWithBoundary (𝓡∂ m) W).2 s ↔
      (𝓡∂ m).IsBoundaryPoint x ∧ SignType.sign (v 0) = s := by
  cases s
  · change ((𝓡∂ m).IsBoundaryPoint x ∧ v ∈ boundaryTangentSpace (𝓡∂ m) x) ↔ _
    refine and_congr_right fun hx => ?_
    rw [mem_boundaryTangentSpace_iff hx]
    exact sign_eq_zero_iff.symm
  · change PointsOutOf (𝓡∂ m) x v ↔ _
    rw [pointsOutOf_halfSpace_iff]
    exact and_congr_right fun _ => sign_eq_neg_one_iff.symm
  · change PointsInto (𝓡∂ m) x v ↔ _
    rw [pointsInto_halfSpace_iff]
    exact and_congr_right fun _ => sign_eq_one_iff.symm

/-- Property. The tangent bundle of a smooth manifold of dimension `m` with boundary is a
bundle of `m`-planes: the fibre over a point `x`, at a boundary point as at an interior point,
is the tangent space at `x`, a real vector space of dimension `m`. -/
theorem finrank_fibre_tangentBundleWithBoundary (x : W) :
    (tangentBundleWithBoundary (𝓡∂ m) W).1 ⁻¹' {x} =
        range (fun v : TangentSpace (𝓡∂ m) x => (⟨x, v⟩ : TangentBundle (𝓡∂ m) W)) ∧
      finrank ℝ (TangentSpace (𝓡∂ m) x) = m :=
  ⟨(preimage_tangentBundleWithBoundary_fst_singleton x).1, finrank_euclideanSpace_fin⟩

/-- Property. Each of the three pieces projects onto the boundary: over every boundary point
there are vectors tangent to the boundary, vectors pointing inwards and vectors pointing
outwards. -/
theorem image_proj_tangentBundleWithBoundary_snd (s : SignType) :
    (tangentBundleWithBoundary (𝓡∂ m) W).1 '' (tangentBundleWithBoundary (𝓡∂ m) W).2 s =
      (𝓡∂ m).boundary W := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact tangentBundleWithBoundary_snd_subset s hp
  · refine ⟨⟨x, (s : ℝ) • EuclideanSpace.single (0 : Fin m) (1 : ℝ)⟩,
      (mk_mem_tangentBundleWithBoundary_snd_iff x _ s).2 ⟨hx, ?_⟩, rfl⟩
    cases s <;> simp

/-- Property. The three pieces cover the tangent bundle over the boundary. -/
theorem iUnion_tangentBundleWithBoundary_snd :
    ⋃ s, (tangentBundleWithBoundary (𝓡∂ m) W).2 s =
      (tangentBundleWithBoundary (𝓡∂ m) W).1 ⁻¹' (𝓡∂ m).boundary W := by
  refine Subset.antisymm (iUnion_subset tangentBundleWithBoundary_snd_subset) ?_
  rintro ⟨x, v⟩ hx
  exact mem_iUnion.2 ⟨SignType.sign (@id (EuclideanSpace ℝ (Fin m)) v 0),
    (mk_mem_tangentBundleWithBoundary_snd_iff x v _).2 ⟨hx, rfl⟩⟩

/-- Property. The three pieces are pairwise disjoint: no vector is at once tangent to the
boundary, pointing in, or pointing out. -/
theorem pairwise_disjoint_tangentBundleWithBoundary_snd :
    Pairwise (Function.onFun Disjoint ((tangentBundleWithBoundary (𝓡∂ m) W).2)) := by
  intro s t hst
  rw [Function.onFun, Set.disjoint_left]
  rintro ⟨x, v⟩ hs ht
  exact hst (((mk_mem_tangentBundleWithBoundary_snd_iff x v s).1 hs).2.symm.trans
    ((mk_mem_tangentBundleWithBoundary_snd_iff x v t).1 ht).2)

/-- Property. At a boundary point of a smooth manifold of dimension `m` with boundary, the
vectors tangent to the boundary are the vectors of `Manifold.boundaryTangentSpace`, a subspace
of dimension `m - 1` of the tangent space. -/
theorem finrank_boundaryTangentSpace_add_one {x : W} (hx : (𝓡∂ m).IsBoundaryPoint x) :
    finrank ℝ (boundaryTangentSpace (𝓡∂ m) x) + 1 = m ∧
      ∀ v : TangentSpace (𝓡∂ m) x, (⟨x, v⟩ : TangentBundle (𝓡∂ m) W) ∈
        (tangentBundleWithBoundary (𝓡∂ m) W).2 0 ↔ v ∈ boundaryTangentSpace (𝓡∂ m) x := by
  refine ⟨?_, fun v => ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩⟩
  let ℓ : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin m) : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).toLinearMap
  have hker : boundaryTangentSpace (𝓡∂ m) x = LinearMap.ker ℓ := by
    ext v
    exact mem_boundaryTangentSpace_iff hx v
  have hsurj : LinearMap.range ℓ = ⊤ :=
    LinearMap.range_eq_top.2 fun c => ⟨EuclideanSpace.single 0 c, by simp [ℓ]⟩
  have h := ℓ.finrank_range_add_finrank_ker
  rw [hsurj, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin, add_comm] at h
  rw [hker]
  exact h

/-- Property. In each tangent space the vectors that point into the manifold form an open
subset, and so do the vectors that point out of it. -/
theorem isOpen_setOf_mk_mem_tangentBundleWithBoundary_snd (x : W) {s : SignType} (hs : s ≠ 0) :
    IsOpen {v : EuclideanSpace ℝ (Fin m) |
      (⟨x, v⟩ : TangentBundle (𝓡∂ m) W) ∈ (tangentBundleWithBoundary (𝓡∂ m) W).2 s} := by
  have hc : Continuous fun v : EuclideanSpace ℝ (Fin m) => v 0 :=
    (EuclideanSpace.proj (0 : Fin m) : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).continuous
  simp only [mk_mem_tangentBundleWithBoundary_snd_iff]
  by_cases hx : (𝓡∂ m).IsBoundaryPoint x
  · simp only [hx, true_and]
    cases s
    · exact absurd rfl hs
    · simp only [SignType.neg_eq_neg_one, sign_eq_neg_one_iff]
      exact isOpen_lt hc continuous_const
    · simp only [SignType.pos_eq_one, sign_eq_one_iff]
      exact isOpen_lt continuous_const hc
  · simp only [hx, false_and]
    exact isOpen_const

/-- Property. In each tangent space every piece is closed under sums and positive multiples:
the vectors that point in form a convex cone, and so do the vectors that point out. -/
theorem mk_add_smul_mem_tangentBundleWithBoundary_snd {x : W} {v w : EuclideanSpace ℝ (Fin m)}
    {s : SignType}
    (hv : (⟨x, v⟩ : TangentBundle (𝓡∂ m) W) ∈ (tangentBundleWithBoundary (𝓡∂ m) W).2 s)
    (hw : (⟨x, w⟩ : TangentBundle (𝓡∂ m) W) ∈ (tangentBundleWithBoundary (𝓡∂ m) W).2 s)
    {c : ℝ} (hc : 0 < c) :
    (⟨x, v + c • w⟩ : TangentBundle (𝓡∂ m) W) ∈ (tangentBundleWithBoundary (𝓡∂ m) W).2 s := by
  rw [mk_mem_tangentBundleWithBoundary_snd_iff] at hv hw ⊢
  refine ⟨hv.1, ?_⟩
  rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  obtain ⟨-, hv⟩ := hv
  obtain ⟨-, hw⟩ := hw
  cases s
  · rw [SignType.zero_eq_zero, sign_eq_zero_iff] at hv hw ⊢
    rw [hv, hw, mul_zero, add_zero]
  · rw [SignType.neg_eq_neg_one, sign_eq_neg_one_iff] at hv hw ⊢
    nlinarith [mul_pos hc (neg_pos.2 hw)]
  · rw [SignType.pos_eq_one, sign_eq_one_iff] at hv hw ⊢
    nlinarith [mul_pos hc hw]

/-- Link. On a smooth manifold modelled on the closed half-space, the vectors of the piece of
sign `-1` are the outward pointing vectors in the sense used for oriented and spin
boundaries. -/
theorem mk_mem_tangentBundleWithBoundary_snd_neg_one_iff (x : W) (v : EuclideanSpace ℝ (Fin m)) :
    (⟨x, v⟩ : TangentBundle (𝓡∂ m) W) ∈ (tangentBundleWithBoundary (𝓡∂ m) W).2 (-1) ↔
      IsOutwardPointing (𝓡∂ m) x v := by
  rw [mk_mem_tangentBundleWithBoundary_snd_iff, isOutwardPointing_iff_apply_zero_neg,
    sign_eq_neg_one_iff]

end HalfSpace

section Examples

/-- Example. At the origin of the closed half-plane the vector `(1, 0)` points into the
half-plane, the vector `(-1, 0)` points out of it, and the vector `(0, 1)` along the edge is
tangent to the boundary. -/
theorem mk_mem_tangentBundleWithBoundary_snd_halfPlane_origin :
    (⟨0, (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))⟩ : TangentBundle (𝓡∂ 2) (EuclideanHalfSpace 2)) ∈
        (tangentBundleWithBoundary (𝓡∂ 2) (EuclideanHalfSpace 2)).2 1 ∧
      (⟨0, (!₂[-1, 0] : EuclideanSpace ℝ (Fin 2))⟩ :
          TangentBundle (𝓡∂ 2) (EuclideanHalfSpace 2)) ∈
        (tangentBundleWithBoundary (𝓡∂ 2) (EuclideanHalfSpace 2)).2 (-1) ∧
      (⟨0, (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))⟩ :
          TangentBundle (𝓡∂ 2) (EuclideanHalfSpace 2)) ∈
        (tangentBundleWithBoundary (𝓡∂ 2) (EuclideanHalfSpace 2)).2 0 := by
  have h0 : (𝓡∂ 2).IsBoundaryPoint (0 : EuclideanHalfSpace 2) :=
    (EuclideanHalfSpace.isBoundaryPoint_iff _).2 rfl
  simp only [mk_mem_tangentBundleWithBoundary_snd_iff, h0, true_and]
  refine ⟨?_, ?_, ?_⟩
  · rw [sign_eq_one_iff]
    simp
  · rw [sign_eq_neg_one_iff]
    simp
  · rw [sign_eq_zero_iff]
    simp

/-- Non-example. At the origin of the closed half-plane the vector `(0, 1)` along the edge
points neither in nor out. -/
theorem mk_notMem_tangentBundleWithBoundary_snd_halfPlane_edge :
    (⟨0, (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))⟩ : TangentBundle (𝓡∂ 2) (EuclideanHalfSpace 2)) ∉
        (tangentBundleWithBoundary (𝓡∂ 2) (EuclideanHalfSpace 2)).2 1 ∧
      (⟨0, (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))⟩ :
          TangentBundle (𝓡∂ 2) (EuclideanHalfSpace 2)) ∉
        (tangentBundleWithBoundary (𝓡∂ 2) (EuclideanHalfSpace 2)).2 (-1) := by
  simp only [mk_mem_tangentBundleWithBoundary_snd_iff, not_and]
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · rw [sign_eq_one_iff]
    simp
  · rw [sign_eq_neg_one_iff]
    simp

/-- Non-example. At the origin of the closed half-plane the vector `(1, 0)` is not tangent to
the boundary and does not point out, and the vector `(-1, 0)` does not point in. -/
theorem mk_notMem_tangentBundleWithBoundary_snd_halfPlane_normal :
    (⟨0, (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))⟩ : TangentBundle (𝓡∂ 2) (EuclideanHalfSpace 2)) ∉
        (tangentBundleWithBoundary (𝓡∂ 2) (EuclideanHalfSpace 2)).2 0 ∧
      (⟨0, (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))⟩ :
          TangentBundle (𝓡∂ 2) (EuclideanHalfSpace 2)) ∉
        (tangentBundleWithBoundary (𝓡∂ 2) (EuclideanHalfSpace 2)).2 (-1) ∧
      (⟨0, (!₂[-1, 0] : EuclideanSpace ℝ (Fin 2))⟩ :
          TangentBundle (𝓡∂ 2) (EuclideanHalfSpace 2)) ∉
        (tangentBundleWithBoundary (𝓡∂ 2) (EuclideanHalfSpace 2)).2 1 := by
  simp only [mk_mem_tangentBundleWithBoundary_snd_iff, not_and]
  refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
  · rw [sign_eq_zero_iff]
    simp
  · rw [sign_eq_neg_one_iff]
    simp
  · rw [sign_eq_one_iff]
    simp

/-- Non-example. The point `(1, 0)` of the closed half-plane is an interior point: no tangent
vector at it lies in one of the three pieces. -/
theorem mk_notMem_tangentBundleWithBoundary_snd_halfPlane_interior
    (x : EuclideanHalfSpace 2) (hx : x.1 = (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2)) (s : SignType) :
    (⟨x, v⟩ : TangentBundle (𝓡∂ 2) (EuclideanHalfSpace 2)) ∉
      (tangentBundleWithBoundary (𝓡∂ 2) (EuclideanHalfSpace 2)).2 s := by
  refine mk_notMem_tangentBundleWithBoundary_snd_of_isInteriorPoint ?_ v s
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,
    EuclideanHalfSpace.isBoundaryPoint_iff, hx]
  simp

variable {n : ℕ} [NeZero n]

/-- Value. At a point `p` of the boundary sphere of the closed unit ball of `ℝⁿ`, the sign of a
tangent vector is the opposite of the sign of the inner product of its image in `ℝⁿ` with the
position vector of `p`: the vector points out of the ball when that inner product is positive,
into the ball when it is negative, and is tangent to the sphere when it vanishes. -/
theorem mk_mem_tangentBundleWithBoundary_snd_closedBall_iff {p : ClosedBall n} (hp : ‖p.val‖ = 1)
    (v : TangentSpace (𝓡∂ n) p) (s : SignType) :
    (⟨p, v⟩ : TangentBundle (𝓡∂ n) (ClosedBall n)) ∈
        (tangentBundleWithBoundary (𝓡∂ n) (ClosedBall n)).2 s ↔
      SignType.sign
        ⟪mvfderiv (𝓡∂ n) (ClosedBall.val : ClosedBall n → EuclideanSpace ℝ (Fin n)) p v,
          p.val⟫ = -s := by
  have hb : (𝓡∂ n).IsBoundaryPoint p := (ClosedBall.isBoundaryPoint_iff p).2 hp
  obtain ⟨c, hc, hcv⟩ := ClosedBall.exists_pos_mul_apply_zero_eq hp
  have h : c * (@id (EuclideanSpace ℝ (Fin n)) v) 0 = _ := hcv v
  refine (mk_mem_tangentBundleWithBoundary_snd_iff p v s).trans ?_
  rw [and_iff_right hb]
  change SignType.sign ((@id (EuclideanSpace ℝ (Fin n)) v) 0) = s ↔ _
  cases s
  · rw [SignType.zero_eq_zero, neg_zero, sign_eq_zero_iff, sign_eq_zero_iff]
    constructor
    · intro h0
      rw [h0, mul_zero] at h
      linarith
    · intro h0
      rw [h0, mul_zero] at h
      exact (mul_eq_zero.1 h).resolve_left hc.ne'
  · rw [SignType.neg_eq_neg_one, neg_neg, sign_eq_neg_one_iff, sign_eq_one_iff]
    constructor <;> intro h' <;> nlinarith
  · rw [SignType.pos_eq_one, sign_eq_neg_one_iff, sign_eq_one_iff]
    constructor <;> intro h' <;> nlinarith

/-- Example. At a point of the boundary sphere of the closed unit ball the radial vector, whose
image in `ℝⁿ` is the position vector, points out of the ball, and its opposite points into the
ball. -/
theorem mk_outward_mem_tangentBundleWithBoundary_snd {p : ClosedBall n} (hp : ‖p.val‖ = 1) :
    (⟨p, ClosedBall.outward p⟩ : TangentBundle (𝓡∂ n) (ClosedBall n)) ∈
        (tangentBundleWithBoundary (𝓡∂ n) (ClosedBall n)).2 (-1) ∧
      (⟨p, -ClosedBall.outward p⟩ : TangentBundle (𝓡∂ n) (ClosedBall n)) ∈
        (tangentBundleWithBoundary (𝓡∂ n) (ClosedBall n)).2 1 := by
  have h : (⟨p, ClosedBall.outward p⟩ : TangentBundle (𝓡∂ n) (ClosedBall n)) ∈
      (tangentBundleWithBoundary (𝓡∂ n) (ClosedBall n)).2 (-1) := by
    rw [mk_mem_tangentBundleWithBoundary_snd_closedBall_iff hp, ClosedBall.mvfderiv_val_outward,
      real_inner_self_eq_norm_sq, hp, neg_neg, sign_eq_one_iff]
    norm_num
  exact ⟨h, (mk_neg_mem_tangentBundleWithBoundary_snd_iff p (ClosedBall.outward p) (-1)).2 h⟩

end Examples

end Manifold
