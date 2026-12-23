/-
Tests for oriented cobordisms.
-/
import Canon.Manifold.OrientedCobordism
import Canon.Manifold.Orientation.Sanity
import Canon.Manifold.OrientedBoundary.Sanity
import Canon.Bordism.Cylinder
import Canon.Lemmas.Bordism.EndsBoundary
import Canon.Lemmas.Manifold.OrientedBoundarySum
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.OrientedBoundaryPreserves
import Canon.Lemmas.Manifold.RoughTorusShear

/-!
# Tests for `Manifold.IsOrientedCobordism`

General properties.  The map `j` of an oriented cobordism is a bijection of the disjoint union
of the two ends onto the boundary; the ends are compact and Hausdorff; reversing the three
orientations gives an oriented cobordism again, and so does reversing the orientation of `X` and
exchanging the ends.  A cobordism from the empty manifold to `M'` is a compact oriented
manifold whose oriented boundary is `M'`, and a cobordism from `M` to the empty manifold is one
whose oriented boundary is `M` with the reversed orientation.

Examples.  The unit interval, with its standard orientation, is an oriented cobordism from the
point at `0` to the point at `1`, both with the positive sign; with the reversed orientation it
is one from the negative point to the negative point, and one from the positive point at `1` to
the positive point at `0`.  The closed unit disc, with its standard orientation, is an oriented
cobordism from the empty manifold to the circle, and from the circle with the reversed
orientation to the empty manifold; with the reversed orientation it is an oriented cobordism
from the circle to the empty manifold.  The closed unit ball of `ℝ⁴` is an oriented cobordism
from the empty manifold to the 3-sphere.  In positive dimension the two ends of a collared bordism
make it an oriented cobordism; so the cylinder over a closed oriented manifold is one from this
manifold to itself.

Non-examples.  The unit interval with its standard orientation is not an oriented cobordism, by
the same map, between two points of different signs, nor between two negative points.  The
closed unit disc with its standard orientation is not an oriented cobordism from the circle to
the empty manifold, nor from the empty manifold to the circle with the reversed orientation, nor
between two empty manifolds.  The cylinder over the flat torus is none from the torus to itself when
one end is placed by a map of class `C¹` that is not smooth.
-/

namespace Manifold

open scoped Manifold ContDiff
open Set

section General

variable {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M']
  [IsManifold (𝓡 n) ∞ M']
  {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (n + 1)) X]
  [IsManifold (𝓡∂ (n + 1)) ∞ X] [T2Space X] [CompactSpace X]
  {oM : Orientation (𝓡 n) M} {oM' : Orientation (𝓡 n) M'} {oX : Orientation (𝓡∂ (n + 1)) X}
  {j : M ⊕ M' → X}

/-- Property. The map `j` of an oriented cobordism is injective: each boundary point of `X`
belongs to one end only, and once. -/
theorem IsOrientedCobordism.injective (h : IsOrientedCobordism oM oM' oX j) :
    Function.Injective j :=
  h.2.2.1.injective

/-- Property. The image of the map `j` of an oriented cobordism is the boundary of `X`. -/
theorem IsOrientedCobordism.range_eq (h : IsOrientedCobordism oM oM' oX j) :
    range j = (𝓡∂ (n + 1)).boundary X :=
  h.2.2.2.1

/-- Property. The two ends of an oriented cobordism do not meet in `X`. -/
theorem IsOrientedCobordism.inl_ne_inr (h : IsOrientedCobordism oM oM' oX j) (x : M) (y : M') :
    j (Sum.inl x) ≠ j (Sum.inr y) := fun hxy =>
  Sum.inl_ne_inr (h.injective hxy)

/-- Property. The disjoint union of the ends of an oriented cobordism is compact: it is
homeomorphic to the boundary of the compact manifold `X`. -/
theorem IsOrientedCobordism.compactSpace_sum (h : IsOrientedCobordism oM oM' oX j) :
    CompactSpace (M ⊕ M') := by
  have hclosed : IsClosed (range j) := by
    rw [h.range_eq]
    exact ModelWithCorners.isClosed_boundary (n := ∞) (by simp)
  exact (Topology.IsClosedEmbedding.mk h.2.2.1 hclosed).compactSpace

/-- Property. The incoming end of an oriented cobordism is compact. -/
theorem IsOrientedCobordism.compactSpace_left (h : IsOrientedCobordism oM oM' oX j) :
    CompactSpace M :=
  have := h.compactSpace_sum
  (Topology.IsClosedEmbedding.inl (X := M) (Y := M')).compactSpace

/-- Property. The outgoing end of an oriented cobordism is compact. -/
theorem IsOrientedCobordism.compactSpace_right (h : IsOrientedCobordism oM oM' oX j) :
    CompactSpace M' :=
  have := h.compactSpace_sum
  (Topology.IsClosedEmbedding.inr (X := M) (Y := M')).compactSpace

/-- Property. Reversing the orientations of `X` and of the two ends gives an oriented cobordism
again. -/
theorem IsOrientedCobordism.neg (h : IsOrientedCobordism oM oM' oX j) :
    IsOrientedCobordism (-oM) (-oM') (-oX) j := by
  refine ⟨h.1, ?_⟩
  rw [← Orientation.neg_sum]
  exact Orientation.isBoundary_neg_iff.2 h.2

/-- Property. Read backwards, an oriented cobordism from `M` to `M'` is an oriented cobordism
from `M'` to `M`: the orientation of `X` is reversed and the two ends are exchanged. -/
theorem IsOrientedCobordism.swap (h : IsOrientedCobordism oM oM' oX j) :
    IsOrientedCobordism oM' oM (-oX) (j ∘ Sum.swap) := by
  refine ⟨h.1.comp ContMDiff.swap, ?_⟩
  have h1 := Orientation.isBoundary_neg_iff.2 h.2.comp_sumSwap
  rwa [Orientation.neg_sum, Orientation.neg_neg] at h1

/-- Property. The ends of an oriented cobordism are Hausdorff, as `X` is. -/
theorem IsOrientedCobordism.t2Space_sum (h : IsOrientedCobordism oM oM' oX j) :
    T2Space (M ⊕ M') :=
  h.2.2.1.t2Space

/-- Property. An oriented cobordism from an empty manifold to `M'` is a compact oriented
manifold with a smooth map from `M'` by which `M'` is its oriented boundary. -/
theorem isOrientedCobordism_iff_of_isEmpty_left [IsEmpty M] (f : M → X) (j' : M' → X) :
    IsOrientedCobordism oM oM' oX (Sum.elim f j') ↔
      ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ j' ∧ oM'.IsBoundary j' oX := by
  unfold IsOrientedCobordism
  rw [Orientation.isBoundary_sumElim_iff_of_isEmpty_left]
  refine and_congr_left fun _ =>
    ⟨fun h => ?_, fun h => ContMDiff.sumElim (fun x => isEmptyElim x) h⟩
  have h' := h.comp (ContMDiff.inr (M := M) (M' := M'))
  rwa [Sum.elim_comp_inr] at h'

/-- Property. An oriented cobordism from `M` to an empty manifold is a compact oriented manifold
with a smooth map from `M` by which `M` with the reversed orientation is its oriented
boundary. -/
theorem isOrientedCobordism_iff_of_isEmpty_right [IsEmpty M'] (j' : M → X) (f : M' → X) :
    IsOrientedCobordism oM oM' oX (Sum.elim j' f) ↔
      ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ j' ∧ (-oM).IsBoundary j' oX := by
  unfold IsOrientedCobordism
  rw [Orientation.isBoundary_sumElim_iff_of_isEmpty_right]
  refine and_congr_left fun _ =>
    ⟨fun h => ?_, fun h => ContMDiff.sumElim h (fun x => isEmptyElim x)⟩
  have h' := h.comp (ContMDiff.inl (M := M) (M' := M'))
  rwa [Sum.elim_comp_inl] at h'

end General

section Segment

/-- The unit interval, a manifold with boundary of dimension `1`, as one of dimension `0 + 1`:
instance search does not identify the two numerals. -/
noncomputable local instance : ChartedSpace (EuclideanHalfSpace (0 + 1)) unitInterval :=
  instIccChartedSpace 0 1

local instance : IsManifold (𝓡∂ (0 + 1)) ∞ unitInterval :=
  instIsManifoldIcc 0 1

/-- Example. The unit interval with its standard orientation is an oriented cobordism from the
point to the point, both with the positive sign: the incoming end is the end point `0` and the
outgoing end is the end point `1`. -/
theorem isOrientedCobordism_unitInterval :
    IsOrientedCobordism (Orientation.euclidean 0) (Orientation.euclidean 0) (Orientation.icc 0 1)
      (Sum.elim (fun _ => (0 : unitInterval)) (fun _ => (1 : unitInterval))) :=
  ⟨ContMDiff.sumElim contMDiff_const contMDiff_const,
    Orientation.isBoundary_endpoints_icc 0 1 rfl rfl⟩

/-- Example. The unit interval with the reversed orientation is an oriented cobordism from the
point to the point, both with the negative sign. -/
theorem isOrientedCobordism_neg_unitInterval :
    IsOrientedCobordism (-Orientation.euclidean 0) (-Orientation.euclidean 0)
      (-Orientation.icc 0 1)
      (Sum.elim (fun _ => (0 : unitInterval)) (fun _ => (1 : unitInterval))) :=
  isOrientedCobordism_unitInterval.neg

/-- Example. Read backwards, the unit interval with the reversed orientation is an oriented
cobordism from the positive point at `1` to the positive point at `0`. -/
theorem isOrientedCobordism_neg_unitInterval_swap :
    IsOrientedCobordism (Orientation.euclidean 0) (Orientation.euclidean 0)
      (-Orientation.icc 0 1)
      (Sum.elim (fun _ => (1 : unitInterval)) (fun _ => (0 : unitInterval))) := by
  have h := isOrientedCobordism_unitInterval.swap
  have e : Sum.elim (fun _ : EuclideanSpace ℝ (Fin 0) => (0 : unitInterval))
      (fun _ : EuclideanSpace ℝ (Fin 0) => (1 : unitInterval)) ∘ Sum.swap =
        Sum.elim (fun _ => (1 : unitInterval)) (fun _ => (0 : unitInterval)) := by
    funext p
    rcases p with u | u <;> rfl
  rwa [e] at h

/-- Property. If the unit interval with its standard orientation is an oriented cobordism from
the point with the sign `o` to the point with the sign `o'`, the incoming end being the end
point `0` and the outgoing end the end point `1`, then both signs are positive. -/
theorem eq_euclidean_of_isOrientedCobordism_unitInterval
    {o o' : Orientation (𝓡 0) (EuclideanSpace ℝ (Fin 0))}
    (h : IsOrientedCobordism o o' (Orientation.icc 0 1)
      (Sum.elim (fun _ => (0 : unitInterval)) (fun _ => (1 : unitInterval)))) :
    o = Orientation.euclidean 0 ∧ o' = Orientation.euclidean 0 := by
  have key := h.2.toFun_eq (Orientation.isBoundary_endpoints_icc 0 1 rfl rfl)
  refine ⟨Orientation.ext fun u => ?_, Orientation.ext fun u => key (Sum.inr u)⟩
  have h1 : -o.toFun u = -(Orientation.euclidean 0).toFun u := key (Sum.inl u)
  exact neg_injective h1

/-- Non-example. The unit interval with its standard orientation is not an oriented cobordism
from the negative point at `0` to the positive point at `1`: the incoming end must carry the
reverse of the boundary orientation, which is negative at `0`. -/
theorem not_isOrientedCobordism_unitInterval_neg_left :
    ¬ IsOrientedCobordism (-Orientation.euclidean 0) (Orientation.euclidean 0)
      (Orientation.icc 0 1)
      (Sum.elim (fun _ => (0 : unitInterval)) (fun _ => (1 : unitInterval))) := fun h =>
  (Orientation.euclidean 0).neg_ne_self (eq_euclidean_of_isOrientedCobordism_unitInterval h).1

/-- Non-example. The unit interval with its standard orientation is not an oriented cobordism
from the positive point at `0` to the negative point at `1`. -/
theorem not_isOrientedCobordism_unitInterval_neg_right :
    ¬ IsOrientedCobordism (Orientation.euclidean 0) (-Orientation.euclidean 0)
      (Orientation.icc 0 1)
      (Sum.elim (fun _ => (0 : unitInterval)) (fun _ => (1 : unitInterval))) := fun h =>
  (Orientation.euclidean 0).neg_ne_self (eq_euclidean_of_isOrientedCobordism_unitInterval h).2

/-- Non-example. The unit interval with its standard orientation is not an oriented cobordism
from the negative point at `0` to the negative point at `1`. -/
theorem not_isOrientedCobordism_unitInterval_neg_neg :
    ¬ IsOrientedCobordism (-Orientation.euclidean 0) (-Orientation.euclidean 0)
      (Orientation.icc 0 1)
      (Sum.elim (fun _ => (0 : unitInterval)) (fun _ => (1 : unitInterval))) := fun h =>
  (Orientation.euclidean 0).neg_ne_self (eq_euclidean_of_isOrientedCobordism_unitInterval h).1

end Segment

section Disc

variable {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M₀]
  [IsManifold (𝓡 1) ∞ M₀] [IsEmpty M₀]

/-- Example. The closed unit disc with its standard orientation is an oriented cobordism from
an empty manifold to the circle with its standard orientation, by the inclusion of the
circle. -/
theorem isOrientedCobordism_disc (o₀ : Orientation (𝓡 1) M₀) (f : M₀ → ClosedBall 2) :
    IsOrientedCobordism o₀ (sphereOrientation 1) (ClosedBall.orientation 2)
      (Sum.elim f (ClosedBall.sphereInclusion 1)) :=
  (isOrientedCobordism_iff_of_isEmpty_left f _).2
    ⟨ClosedBall.contMDiff_sphereInclusion 1, Orientation.isBoundary_circle_disc⟩

/-- Example. The closed unit disc with its standard orientation is an oriented cobordism from
the circle with the reversed orientation to an empty manifold: the incoming end appears in the
boundary with its orientation reversed. -/
theorem isOrientedCobordism_disc_neg_circle (o₀ : Orientation (𝓡 1) M₀) (f : M₀ → ClosedBall 2) :
    IsOrientedCobordism (-sphereOrientation 1) o₀ (ClosedBall.orientation 2)
      (Sum.elim (ClosedBall.sphereInclusion 1) f) :=
  (isOrientedCobordism_iff_of_isEmpty_right _ f).2
    ⟨ClosedBall.contMDiff_sphereInclusion 1, by
      rw [Orientation.neg_neg]
      exact Orientation.isBoundary_circle_disc⟩

/-- Example. The closed unit disc with the reversed orientation is an oriented cobordism from
the circle with its standard orientation to an empty manifold. -/
theorem isOrientedCobordism_neg_disc (o₀ : Orientation (𝓡 1) M₀) (f : M₀ → ClosedBall 2) :
    IsOrientedCobordism (sphereOrientation 1) o₀ (-ClosedBall.orientation 2)
      (Sum.elim (ClosedBall.sphereInclusion 1) f) :=
  (isOrientedCobordism_iff_of_isEmpty_right _ f).2
    ⟨ClosedBall.contMDiff_sphereInclusion 1,
      Orientation.isBoundary_neg_iff.2 Orientation.isBoundary_circle_disc⟩

/-- Non-example. The closed unit disc with its standard orientation is not an oriented
cobordism from the circle with its standard orientation to an empty manifold: the incoming end
must carry the reverse of the boundary orientation. -/
theorem not_isOrientedCobordism_disc_circle (o₀ : Orientation (𝓡 1) M₀)
    (f : M₀ → ClosedBall 2) :
    ¬ IsOrientedCobordism (sphereOrientation 1) o₀ (ClosedBall.orientation 2)
      (Sum.elim (ClosedBall.sphereInclusion 1) f) := fun h =>
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  Orientation.isBoundary_circle_disc.not_neg ((isOrientedCobordism_iff_of_isEmpty_right _ f).1 h).2

/-- Non-example. The closed unit disc with its standard orientation is not an oriented
cobordism from an empty manifold to the circle with the reversed orientation: the outgoing end
must carry the boundary orientation. -/
theorem not_isOrientedCobordism_disc_neg_circle (o₀ : Orientation (𝓡 1) M₀)
    (f : M₀ → ClosedBall 2) :
    ¬ IsOrientedCobordism o₀ (-sphereOrientation 1) (ClosedBall.orientation 2)
      (Sum.elim f (ClosedBall.sphereInclusion 1)) := fun h =>
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  Orientation.isBoundary_circle_disc.not_neg ((isOrientedCobordism_iff_of_isEmpty_left f _).1 h).2

/-- Non-example. The closed unit disc is not an oriented cobordism between two empty manifolds,
whatever its orientation: its boundary is not empty. -/
theorem not_isOrientedCobordism_disc_of_isEmpty {M₁ : Type*} [TopologicalSpace M₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M₁] [IsManifold (𝓡 1) ∞ M₁] [IsEmpty M₁]
    (o₀ : Orientation (𝓡 1) M₀) (o₁ : Orientation (𝓡 1) M₁)
    (oX : Orientation (𝓡∂ 2) (ClosedBall 2)) (j : M₀ ⊕ M₁ → ClosedBall 2) :
    ¬ IsOrientedCobordism o₀ o₁ oX j := fun h => by
  have hmem : ClosedBall.sphereInclusion 1 ⟨EuclideanSpace.single 0 1, by simp⟩ ∈ range j := by
    rw [h.range_eq, ← ClosedBall.range_sphereInclusion]
    exact mem_range_self _
  obtain ⟨p, -⟩ := hmem
  exact isEmptyElim p

end Disc

section Ball

variable {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₀]
  [IsManifold (𝓡 3) ∞ M₀] [IsEmpty M₀]

/-- Example. The closed unit ball of `ℝ⁴` with its standard orientation is an oriented cobordism
from an empty manifold to the 3-sphere with its standard orientation, by the inclusion of the
sphere. -/
theorem isOrientedCobordism_ball_four (o₀ : Orientation (𝓡 3) M₀) (f : M₀ → ClosedBall 4) :
    IsOrientedCobordism o₀ (sphereOrientation 3) (ClosedBall.orientation 4)
      (Sum.elim f (ClosedBall.sphereInclusion 3)) :=
  (isOrientedCobordism_iff_of_isEmpty_left f _).2
    ⟨ClosedBall.contMDiff_sphereInclusion 3, Orientation.isBoundary_sphere_closedBall_four⟩

end Ball

section Bordism

variable {n : ℕ} [NeZero n] {M N : BordismB.ClosedOrientedManifold n}

/-- Link with collared bordisms. A bordism with collars from `M` to `N`, of positive dimension, is
an oriented cobordism from `M` to `N` by the maps of its two ends. -/
theorem isOrientedCobordism_bordism (W : BordismB M N) :
    IsOrientedCobordism M.orientation N.orientation W.orientation
      (Sum.elim W.inEnd W.outEnd) :=
  ⟨W.contMDiff_sumElim_ends, W.isBoundary_sumElim_ends⟩

/-- Example. The cylinder `[0, 1] × M` is an oriented cobordism from `M` to `M`, for every closed
oriented manifold `M` of positive dimension. -/
theorem isOrientedCobordism_cylinder (M : BordismB.ClosedOrientedManifold n) :
    IsOrientedCobordism M.orientation M.orientation (BordismB.cylinder M).orientation
      (Sum.elim (BordismB.cylinder M).inEnd (BordismB.cylinder M).outEnd) :=
  isOrientedCobordism_bordism _

/-- Non-example. The ends are identified with the boundary by a smooth map.  When the outgoing end
of the cylinder over the flat torus is placed by a shear of class `C¹` that is not smooth, the two
tori still make up the oriented boundary of the cylinder, and it is no oriented cobordism. -/
theorem not_isOrientedCobordism_roughShear :
    let T : BordismB.ClosedOrientedManifold 2 :=
      { carrier := FlatTorus 2, orientation := FlatTorus.orientation 2 }
    let j := Sum.elim (BordismB.cylinder T).inEnd
      ((BordismB.cylinder T).outEnd ∘ FlatTorus.roughShear 1)
    ((-T.orientation).sum T.orientation).IsBoundary j (BordismB.cylinder T).orientation ∧
      ¬ IsOrientedCobordism T.orientation T.orientation (BordismB.cylinder T).orientation j := by
  intro T j
  have hj : j = Sum.elim (BordismB.cylinder T).inEnd (BordismB.cylinder T).outEnd ∘
      Sum.map id (FlatTorus.roughShear 1) := by
    rw [Sum.elim_comp_map, Function.comp_id]
  let e : T.carrier ⊕ T.carrier ≃ₜ T.carrier ⊕ T.carrier :=
    (Homeomorph.refl _).sumCongr (FlatTorus.roughShear 1).toHomeomorph
  refine ⟨?_, fun h => FlatTorus.not_contMDiff_roughShear (contMDiff_snd.comp
    ((BordismB.cylinderDiffeomorph T).contMDiff.comp (h.1.comp ContMDiff.inr)))⟩
  rw [hj]
  exact (BordismB.cylinder T).isBoundary_sumElim_ends.comp_of_preserves
    (contMDiff_id.sumMap (FlatTorus.roughShear 1).contMDiff) e.isEmbedding e.surjective
    (Orientation.Preserves.sumMap (fun x => (-T.orientation).preservesAt_id x)
      (FlatTorus.preserves_roughShear 1))

end Bordism

end Manifold
