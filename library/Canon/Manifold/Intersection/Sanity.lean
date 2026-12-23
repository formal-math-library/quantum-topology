/-
Tests for transversality and oriented intersection numbers.
-/
import Canon.Manifold.Intersection
import Canon.Geometry.Manifold.Transversality
import Canon.Lemmas.Manifold.Intersection
import Canon.Lemmas.Manifold.TorusIntersectionForm
import Canon.Lemmas.Manifold.TubeIntersection.Homotopy
import Canon.Lemmas.FurtherNotions.TorusCurves
import Canon.Lemmas.Published5.Coincidence.Isotopy
import Canon.Lemmas.Surface.CircleIntersection
import Canon.Lemmas.FurtherTheory.IntersectionNumber.Examples
import Canon.Lemmas.Walker.Perturbation.GeneralPosition
import Canon.Manifold.Orientation.Interval
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Tests for `Manifold.Transverse` and `Manifold.intersectionNumber`

The examples live in the plane `ℝ × ℝ`, oriented so that the basis `(1, 0)`, `(0, 1)` is
positive, with curves parametrised by the real line, oriented by the vector `1`.

* The two coordinate axes are transverse and meet once; the intersection number of the first
  axis with the second is `1`, and in the other order it is `-1`.
* Running the first axis backwards gives `-1`.
* The parabola `t ↦ (t, t ^ 2 - 1)` is transverse to the first axis and crosses it twice, once
  in each direction; the intersection number is `0`.
* The parabola `t ↦ (t, t ^ 2)` is tangent to the first axis: the two curves are not
  transverse.
* General properties: reversing one of the three orientations changes the sign of the
  intersection number, exchanging the two maps multiplies it by `(-1) ^ (dim A * dim B)`, and
  maps with disjoint images are transverse and have intersection number `0`.
* The source's case: transverse maps of class `C¹` from compact manifolds without boundary of
  complementary dimensions into a Hausdorff manifold meet in finitely many pairs of points, and
  their intersection number is the sum of the signs `1` or `-1` of these pairs.
* A compact oriented manifold: on the torus `Circle × Circle` a horizontal circle meets a
  vertical one once, with intersection number `1`, and `-1` in the other order, whichever
  horizontal and vertical circles are chosen; two different horizontal circles are transverse
  with intersection number `0`, and a horizontal circle is not transverse to itself.
* Definition 10.31 itself: for two injectively mapped compact manifolds, the first properly (its
  boundary to the boundary), the second without boundary into the interior, the common points of
  the images are finitely many, each gets the sign of the determinant of the change of basis
  from the two positive bases, first manifold first, and the number is the sum of these signs; it
  has the parity of the number of common points.  Transversality is spanning of the tangent
  subspaces, equivalently meeting in zero; for differentiable maps it is `Manifold.IsTransverse`.
* The case with boundary: in the annulus `[0, 1] × Circle` a segment across meets a core circle
  once, with intersection number `1`; so do the two slices of any product.
* A circle covered twice counts twice: its number with a vertical circle is `2`.
* Moving to transverse position: every curve homotopic to a vertical circle has number `1` with a
  horizontal one it is transverse to, every curve homotopic to that horizontal circle number `0`.
  In any dimension, all transverse positions of a moving closed manifold have one intersection
  number with a closed manifold whose normal bundle is trivial.
* Linear subspaces: the number of two complementary subspaces is the sign of the determinant of
  the change of basis from their positive bases to one of the space.
* Linear maps: two linear maps are transverse exactly when their ranges span the target;
  for two linear maps into a product of oriented vector spaces the intersection number is the
  sign of the determinant of the sum of the two maps, and the inclusions of the two factors
  have intersection number `1`.
* Submanifolds that are not transverse: an isotopy moves one to a transverse position, and the
  number does not depend on the isotopy.
* Theorem 10.32 on the torus: the number of two straight curves is the cup product of the dual
  classes, evaluated on the fundamental class.
-/

namespace Manifold
namespace IntersectionSanity

open scoped Manifold
open Module

/-- The orientation of the real line for which the vector `1` is a positive basis. -/
noncomputable def lineOrientation : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ)) :=
  ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (Module.finrank_self ℝ).symm)).orientation

/-- The real line as an oriented manifold. -/
noncomputable def oLine : Orientation 𝓘(ℝ, ℝ) ℝ := Orientation.ofModel 𝓘(ℝ, ℝ) lineOrientation

/-- The plane `ℝ × ℝ` as an oriented manifold, with the product orientation: the basis `(1, 0)`,
`(0, 1)` is positive. -/
noncomputable def oPlane : Orientation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) :=
  Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) (_root_.Orientation.prod lineOrientation lineOrientation)

/-- The determinant of the endomorphism of the plane `ℝ × ℝ` sending `(u, v)` to
`p u + q v`, in terms of the vectors `p 1` and `q 1`. -/
theorem det_coprod_plane (p q : ℝ →ₗ[ℝ] ℝ × ℝ) :
    LinearMap.det (LinearMap.coprod p q) = (p 1).1 * (q 1).2 - (q 1).1 * (p 1).2 := by
  rw [← LinearMap.det_toMatrix (Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Basis.finTwoProd]

/-- The sign of a pair of parameters for two differentiable curves in the oriented plane: it is
the sign of the determinant of the two velocity vectors, first curve first. -/
theorem intersectionSign_plane {f g : ℝ → ℝ × ℝ} {a b : ℝ} {f' g' : ℝ →L[ℝ] ℝ × ℝ}
    (hf : HasFDerivAt f f' a) (hg : HasFDerivAt g g' b) (h : f a = g b) :
    intersectionSign oLine oLine oPlane f g a b =
      SignType.sign ((f' 1).1 * (g' 1).2 - (g' 1).1 * (f' 1).2) := by
  unfold oLine oPlane
  rw [intersectionSign_model_prod _ _ f g a b h, sumDeriv_model hf hg, det_coprod_plane]
  rfl

/-- The first coordinate axis. -/
def xAxis (t : ℝ) : ℝ × ℝ := (t, 0)

/-- The second coordinate axis. -/
def yAxis (s : ℝ) : ℝ × ℝ := (0, s)

/-- The first coordinate axis, run backwards. -/
def xAxisRev (t : ℝ) : ℝ × ℝ := (-t, 0)

/-- The parabola `y = x ^ 2 - 1`, which crosses the first axis at `x = -1` and `x = 1`. -/
def parabola (t : ℝ) : ℝ × ℝ := (t, t ^ 2 - 1)

/-- The parabola `y = x ^ 2`, tangent to the first axis at the origin. -/
def tangentParabola (t : ℝ) : ℝ × ℝ := (t, t ^ 2)

theorem hasFDerivAt_xAxis (t : ℝ) :
    HasFDerivAt xAxis (ContinuousLinearMap.inl ℝ ℝ ℝ) t :=
  hasFDerivAt_prodMk_left t 0

theorem hasFDerivAt_yAxis (s : ℝ) :
    HasFDerivAt yAxis (ContinuousLinearMap.inr ℝ ℝ ℝ) s :=
  hasFDerivAt_prodMk_right 0 s

theorem hasFDerivAt_xAxisRev (t : ℝ) :
    HasFDerivAt xAxisRev ((-(ContinuousLinearMap.id ℝ ℝ)).prod (0 : ℝ →L[ℝ] ℝ)) t :=
  ((hasFDerivAt_id t).neg).prodMk (hasFDerivAt_const 0 t)

theorem hasDerivAt_sq (t : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := by
  simpa using hasDerivAt_pow 2 t

theorem hasFDerivAt_parabola (t : ℝ) :
    HasFDerivAt parabola ((ContinuousLinearMap.id ℝ ℝ).prod
      (ContinuousLinearMap.toSpanSingleton ℝ (2 * t))) t := by
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2 - 1) (2 * t) t :=
    (hasDerivAt_sub_const_iff (1 : ℝ)).2 (hasDerivAt_sq t)
  exact (hasFDerivAt_id t).prodMk h2.hasFDerivAt

theorem hasFDerivAt_tangentParabola (t : ℝ) :
    HasFDerivAt tangentParabola ((ContinuousLinearMap.id ℝ ℝ).prod
      (ContinuousLinearMap.toSpanSingleton ℝ (2 * t))) t := by
  exact (hasFDerivAt_id t).prodMk (hasDerivAt_sq t).hasFDerivAt

/-- Example: the two coordinate axes of the plane are transverse. -/
theorem transverse_axes : Transverse 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) xAxis yAxis := by
  intro a b _
  rw [sumDeriv_model (hasFDerivAt_xAxis a) (hasFDerivAt_yAxis b)]
  intro p
  exact ⟨p, by simp⟩

/-- Value: the sign of the origin for the first axis followed by the second is `1`. -/
theorem intersectionSign_axes : intersectionSign oLine oLine oPlane xAxis yAxis 0 0 = 1 := by
  rw [intersectionSign_plane (hasFDerivAt_xAxis 0) (hasFDerivAt_yAxis 0) rfl]
  simp

/-- Value: the intersection number of the first coordinate axis with the second is `1`. -/
theorem intersectionNumber_axes : intersectionNumber oLine oLine oPlane xAxis yAxis = 1 := by
  rw [intersectionNumber_eq_single oLine oLine oPlane 0 0, intersectionSign_axes]
  intro a b h
  simp only [xAxis, yAxis, Prod.mk.injEq] at h
  exact ⟨h.1, h.2.symm⟩

/-- Value: in the other order the intersection number of the two axes is `-1`: the two curves
have dimension one, and exchanging them changes the sign. -/
theorem intersectionNumber_axes_swap :
    intersectionNumber oLine oLine oPlane yAxis xAxis = -1 := by
  rw [intersectionNumber_eq_single oLine oLine oPlane 0 0,
    intersectionSign_plane (hasFDerivAt_yAxis 0) (hasFDerivAt_xAxis 0) rfl]
  · simp
  · intro a b h
    simp only [xAxis, yAxis, Prod.mk.injEq] at h
    exact ⟨h.2, h.1.symm⟩

/-- Value: running the first axis backwards changes the intersection number with the second
axis to `-1`. -/
theorem intersectionNumber_xAxisRev :
    intersectionNumber oLine oLine oPlane xAxisRev yAxis = -1 := by
  rw [intersectionNumber_eq_single oLine oLine oPlane 0 0,
    intersectionSign_plane (hasFDerivAt_xAxisRev 0) (hasFDerivAt_yAxis 0)
      (by simp [xAxisRev, yAxis])]
  · simp
  · intro a b h
    simp only [xAxisRev, yAxis, Prod.mk.injEq] at h
    exact ⟨by linarith [h.1], h.2.symm⟩

/-- Example: the parabola `y = x ^ 2 - 1` is transverse to the first axis. -/
theorem transverse_parabola : Transverse 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) parabola xAxis := by
  intro a b h
  simp only [parabola, xAxis, Prod.mk.injEq] at h
  have ha : a ≠ 0 := by
    rintro rfl
    norm_num at h
  rw [sumDeriv_model (hasFDerivAt_parabola a) (hasFDerivAt_xAxis b)]
  intro p
  refine ⟨(p.2 / (2 * a), p.1 - p.2 / (2 * a)), ?_⟩
  ext
  · simp
  · simp
    field_simp

/-- Value: the parabola crosses the first axis downwards at `x = -1`, with sign `1`. -/
theorem intersectionSign_parabola_neg_one :
    intersectionSign oLine oLine oPlane parabola xAxis (-1) (-1) = 1 := by
  rw [intersectionSign_plane (hasFDerivAt_parabola (-1)) (hasFDerivAt_xAxis (-1))
    (by simp [parabola, xAxis])]
  simp

/-- Value: the parabola crosses the first axis upwards at `x = 1`, with sign `-1`. -/
theorem intersectionSign_parabola_one :
    intersectionSign oLine oLine oPlane parabola xAxis 1 1 = -1 := by
  rw [intersectionSign_plane (hasFDerivAt_parabola 1) (hasFDerivAt_xAxis 1)
    (by simp [parabola, xAxis])]
  simp

/-- Value: the parabola `y = x ^ 2 - 1` meets the first axis in two points of opposite signs, so
the intersection number is `0`. -/
theorem intersectionNumber_parabola :
    intersectionNumber oLine oLine oPlane parabola xAxis = 0 := by
  classical
  rw [intersectionNumber_eq_sum oLine oLine oPlane parabola xAxis {((-1 : ℝ), (-1 : ℝ)), (1, 1)}]
  · rw [Finset.sum_pair (by norm_num), intersectionSign_parabola_neg_one,
      intersectionSign_parabola_one]
    rfl
  · intro p hp
    apply intersectionSign_of_ne
    intro h
    simp only [parabola, xAxis, Prod.mk.injEq] at h
    apply hp
    have h2 : (p.1 - 1) * (p.1 + 1) = 0 := by linarith [h.2]
    rcases mul_eq_zero.1 h2 with h3 | h3
    · have : p.1 = 1 := by linarith
      simp [Prod.ext_iff, ← h.1, this]
    · have : p.1 = -1 := by linarith
      simp [Prod.ext_iff, ← h.1, this]

/-- Non-example: the parabola `y = x ^ 2` is tangent to the first axis at the origin, so the two
curves are not transverse. -/
theorem not_transverse_tangentParabola :
    ¬ Transverse 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) tangentParabola xAxis := by
  intro h
  have h0 := h 0 0 (by simp [tangentParabola, xAxis])
  rw [sumDeriv_model (hasFDerivAt_tangentParabola 0) (hasFDerivAt_xAxis 0)] at h0
  obtain ⟨p, hp⟩ := h0 (0, 1)
  have := congrArg Prod.snd hp
  simp at this

/-- Value: the tangency of the parabola `y = x ^ 2` with the first axis has sign `0`, and so the
intersection number of these two curves, which do not meet elsewhere, is `0`. -/
theorem intersectionNumber_tangentParabola :
    intersectionNumber oLine oLine oPlane tangentParabola xAxis = 0 := by
  rw [intersectionNumber_eq_single oLine oLine oPlane 0 0,
    intersectionSign_plane (hasFDerivAt_tangentParabola 0) (hasFDerivAt_xAxis 0)
      (by simp [tangentParabola, xAxis])]
  · simp
  · intro a b h
    simp only [tangentParabola, xAxis, Prod.mk.injEq] at h
    have ha : a = 0 := by simpa using h.2
    exact ⟨ha, by rw [← h.1, ha]⟩

/-- Non-example: a curve is not transverse to itself in the plane. -/
theorem not_transverse_self : ¬ Transverse 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) xAxis xAxis := by
  intro h
  have h0 := h 0 0 rfl
  rw [sumDeriv_model (hasFDerivAt_xAxis 0) (hasFDerivAt_xAxis 0)] at h0
  obtain ⟨p, hp⟩ := h0 (0, 1)
  have := congrArg Prod.snd hp
  simp at this

/-- Property: reversing the orientation of the first manifold changes the sign of the
intersection number. -/
theorem intersectionNumber_neg_first (f g : ℝ → ℝ × ℝ) :
    intersectionNumber (-oLine) oLine oPlane f g = -intersectionNumber oLine oLine oPlane f g :=
  intersectionNumber_neg_left _ _ _ _ _

/-- Property: reversing the orientation of the second manifold changes the sign of the
intersection number. -/
theorem intersectionNumber_neg_second (f g : ℝ → ℝ × ℝ) :
    intersectionNumber oLine (-oLine) oPlane f g = -intersectionNumber oLine oLine oPlane f g :=
  intersectionNumber_neg_right _ _ _ _ _

/-- Property: reversing the orientation of the ambient manifold changes the sign of the
intersection number. -/
theorem intersectionNumber_neg_ambient (f g : ℝ → ℝ × ℝ) :
    intersectionNumber oLine oLine (-oPlane) f g = -intersectionNumber oLine oLine oPlane f g :=
  intersectionNumber_neg_target _ _ _ _ _

/-- Value: with the plane oriented the other way, the two axes have intersection number
`-1`. -/
theorem intersectionNumber_axes_neg :
    intersectionNumber oLine oLine (-oPlane) xAxis yAxis = -1 := by
  rw [intersectionNumber_neg_target, intersectionNumber_axes]

/-- Property: two maps with disjoint images have intersection number `0`; here the first axis
and the horizontal line at height `1`. -/
theorem intersectionNumber_disjoint :
    intersectionNumber oLine oLine oPlane xAxis (fun s : ℝ => ((s, 1) : ℝ × ℝ)) = 0 := by
  apply intersectionNumber_eq_zero_of_forall_ne
  intro a b h
  simp [xAxis] at h

/-- Property: two maps with disjoint images are transverse, whatever their differentials are:
transversality only asks something at the pairs of points with a common image. -/
theorem transverse_of_forall_ne {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA]
    {HA : Type*} [TopologicalSpace HA] (IA : ModelWithCorners ℝ EA HA)
    {A : Type*} [TopologicalSpace A] [ChartedSpace HA A]
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    {HB : Type*} [TopologicalSpace HB] (IB : ModelWithCorners ℝ EB HB)
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
    {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    {HN : Type*} [TopologicalSpace HN] (IN : ModelWithCorners ℝ EN HN)
    {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
    (f : A → N) (g : B → N) (h : ∀ a b, f a ≠ g b) : Transverse IA IB IN f g :=
  fun a b hab => (h a b hab).elim

/-- Property: exchanging the two maps multiplies the intersection number by
`(-1) ^ (dim A * dim B)`. -/
theorem intersectionNumber_comm
    {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
    {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
    {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA 1 A]
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B]
    {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
    {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
    {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN 1 N]
    (oA : Orientation IA A) (oB : Orientation IB B) (oN : Orientation IN N)
    (f : A → N) (g : B → N) :
    intersectionNumber oB oA oN g f =
      (-1) ^ (finrank ℝ EA * finrank ℝ EB) * intersectionNumber oA oB oN f g :=
  intersectionNumber_swap oA oB oN f g

section Compact

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA} [IA.Boundaryless]
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA 1 A] [CompactSpace A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B] [CompactSpace B]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN 1 N] [T2Space N]

omit [IsManifold IA 1 A] [IsManifold IB 1 B] [IsManifold IN 1 N] in
/-- Property, the source's case: two transverse maps of class `C¹` from compact manifolds
without boundary of complementary dimensions into a Hausdorff manifold meet in finitely many
pairs of points. -/
theorem finite_setOf_eq_of_transverse {f : A → N} {g : B → N} (hf : ContMDiff IA IN 1 f)
    (hg : ContMDiff IB IN 1 g) (h : Transverse IA IB IN f g)
    (hdim : finrank ℝ EA + finrank ℝ EB = finrank ℝ EN) :
    {p : A × B | f p.1 = g p.2}.Finite :=
  h.finite_setOf_eq hf hg hdim

/-- The source's notion: for two transverse maps of class `C¹` from compact manifolds without
boundary of complementary dimensions into a Hausdorff manifold, the intersection number is the
sum, over the finitely many pairs of points with one image, of their signs, and each of these
signs is `1` or `-1`. -/
theorem intersectionNumber_eq_sum_of_transverse (oA : Orientation IA A) (oB : Orientation IB B)
    (oN : Orientation IN N) {f : A → N} {g : B → N} (hf : ContMDiff IA IN 1 f)
    (hg : ContMDiff IB IN 1 g) (h : Transverse IA IB IN f g)
    (hdim : finrank ℝ EA + finrank ℝ EB = finrank ℝ EN) :
    ∃ s : Finset (A × B), (∀ p, p ∈ s ↔ f p.1 = g p.2) ∧
      (∀ p ∈ s, intersectionSign oA oB oN f g p.1 p.2 = 1 ∨
        intersectionSign oA oB oN f g p.1 p.2 = -1) ∧
      intersectionNumber oA oB oN f g = ∑ p ∈ s, intersectionSign oA oB oN f g p.1 p.2 := by
  have hfin := h.finite_setOf_eq hf hg hdim
  refine ⟨hfin.toFinset, fun p => hfin.mem_toFinset, fun p hp =>
    h.intersectionSign_eq_one_or oA oB oN hdim (hfin.mem_toFinset.1 hp), ?_⟩
  refine intersectionNumber_eq_sum oA oB oN f g _ fun p hp => intersectionSign_of_ne fun hfg => ?_
  exact hp (hfin.mem_toFinset.2 hfg)

end Compact

section Linear

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]

omit [FiniteDimensional ℝ EA] [FiniteDimensional ℝ EB] in
/-- The notion for linear subspaces: two continuous linear maps, viewed as maps between vector
spaces, are transverse exactly when their ranges span the target space. -/
theorem transverse_linear_iff (f : EA →L[ℝ] EN) (g : EB →L[ℝ] EN) :
    Transverse 𝓘(ℝ, EA) 𝓘(ℝ, EB) 𝓘(ℝ, EN) f g ↔
      LinearMap.range (f : EA →ₗ[ℝ] EN) ⊔ LinearMap.range (g : EB →ₗ[ℝ] EN) = ⊤ :=
  Manifold.transverse_linear_iff f g

/-- Value for linear subspaces: the intersection number of two continuous linear maps into a
product of two vector spaces, with constant orientations and the product orientation on the
target, is the sign of the determinant of the sum of the two maps. -/
theorem intersectionNumber_linear_prod (o₁ : _root_.Orientation ℝ EA (Fin (finrank ℝ EA)))
    (o₂ : _root_.Orientation ℝ EB (Fin (finrank ℝ EB))) (f : EA →L[ℝ] EA × EB)
    (g : EB →L[ℝ] EA × EB) :
    intersectionNumber (Orientation.ofModel 𝓘(ℝ, EA) o₁) (Orientation.ofModel 𝓘(ℝ, EB) o₂)
        (Orientation.ofModel 𝓘(ℝ, EA × EB) (_root_.Orientation.prod o₁ o₂)) f g =
      SignType.sign (LinearMap.det
        (LinearMap.coprod (f : EA →ₗ[ℝ] EA × EB) (g : EB →ₗ[ℝ] EA × EB))) :=
  Manifold.intersectionNumber_linear_prod o₁ o₂ f g

/-- Value: the inclusions of the two factors of a product of oriented vector spaces, the first
factor first, have intersection number `1` for the product orientation. -/
theorem intersectionNumber_inl_inr (o₁ : _root_.Orientation ℝ EA (Fin (finrank ℝ EA)))
    (o₂ : _root_.Orientation ℝ EB (Fin (finrank ℝ EB))) :
    intersectionNumber (Orientation.ofModel 𝓘(ℝ, EA) o₁) (Orientation.ofModel 𝓘(ℝ, EB) o₂)
        (Orientation.ofModel 𝓘(ℝ, EA × EB) (_root_.Orientation.prod o₁ o₂))
        (ContinuousLinearMap.inl ℝ EA EB) (ContinuousLinearMap.inr ℝ EA EB) = 1 := by
  rw [Manifold.intersectionNumber_linear_prod]
  have h : LinearMap.coprod ((ContinuousLinearMap.inl ℝ EA EB : EA →L[ℝ] EA × EB) :
      EA →ₗ[ℝ] EA × EB) ((ContinuousLinearMap.inr ℝ EA EB : EB →L[ℝ] EA × EB) :
      EB →ₗ[ℝ] EA × EB) = LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨u, v⟩
    simp
  rw [h, LinearMap.det_id, sign_one]
  rfl

end Linear

section Torus

/-! ### A compact example: circles on the torus -/

/-- On the compact torus, with its standard orientation, every horizontal circle `z ↦ (z, c)` is
transverse to every vertical circle `w ↦ (d, w)`, and their intersection number is `1`: it does
not change when either circle is moved by an isotopy through such circles. -/
theorem transverse_and_intersectionNumber_horizontal_vertical (c d : Circle) :
    Transverse (𝓡 1) (𝓡 1) ((𝓡 1).prod (𝓡 1)) (fun z : Circle => (z, c))
        (fun w : Circle => (d, w)) ∧
      intersectionNumber Surface.circleOrientation Surface.circleOrientation
        Surface.torusOrientation (fun z : Circle => (z, c)) (fun w : Circle => (d, w)) = 1 :=
  ⟨Surface.transverse_horizontal_vertical c d, Surface.intersectionNumber_horizontal_vertical c d⟩

/-- On the torus a vertical circle followed by a horizontal one has intersection number `-1`, as
the sign rule for exchanging two curves in a surface asks. -/
theorem intersectionNumber_vertical_horizontal (c d : Circle) :
    intersectionNumber Surface.circleOrientation Surface.circleOrientation
      Surface.torusOrientation (fun w : Circle => (d, w)) (fun z : Circle => (z, c)) = -1 :=
  Surface.intersectionNumber_vertical_horizontal c d

/-- Running the horizontal circle backwards gives the intersection number `-1`. -/
theorem intersectionNumber_horizontal_inv_vertical (c d : Circle) :
    intersectionNumber Surface.circleOrientation Surface.circleOrientation
      Surface.torusOrientation (fun z : Circle => (z⁻¹, c)) (fun w : Circle => (d, w)) = -1 :=
  (Surface.intersectionNumber_circle_inv_left Surface.torusOrientation
    (fun z : Circle => (z, c)) (fun w : Circle => (d, w))).trans
    (by rw [Surface.intersectionNumber_horizontal_vertical])

/-- A horizontal circle of the torus can be isotoped off itself: two different horizontal circles
are transverse and have intersection number `0`, while one circle is not transverse to itself. -/
theorem intersectionNumber_horizontal_horizontal {c c' : Circle} (h : c ≠ c') :
    Transverse (𝓡 1) (𝓡 1) ((𝓡 1).prod (𝓡 1)) (fun z : Circle => (z, c))
        (fun z : Circle => (z, c')) ∧
      intersectionNumber Surface.circleOrientation Surface.circleOrientation
        Surface.torusOrientation (fun z : Circle => (z, c)) (fun z : Circle => (z, c')) = 0 ∧
      ¬ Transverse (𝓡 1) (𝓡 1) ((𝓡 1).prod (𝓡 1)) (fun z : Circle => (z, c))
        (fun z : Circle => (z, c)) :=
  ⟨transverse_of_forall_ne _ _ _ _ _ (Surface.horizontal_ne_horizontal h),
    finsum_eq_zero_of_forall_eq_zero fun p =>
      intersectionSign_of_ne (Surface.horizontal_ne_horizontal h p.1 p.2),
    Surface.not_transverse_horizontal_self c⟩

end Torus

section Submanifolds

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA 1 A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN 1 N]

omit [IsManifold IA 1 A] [IsManifold IB 1 B] [IsManifold IN 1 N] in
/-- The source's transversality: for two immersions of complementary dimensions it says that at
every common point the tangent subspaces span, or equally that they meet in zero only. -/
theorem transverse_iff_tangent_subspaces
    (hdim : finrank ℝ EA + finrank ℝ EB = finrank ℝ EN) {f : A → N} {g : B → N}
    (hf : ∀ a, Function.Injective (mfderiv IA IN f a))
    (hg : ∀ b, Function.Injective (mfderiv IB IN g b)) :
    (Transverse IA IB IN f g ↔ ∀ a b, f a = g b →
      LinearMap.range (show EA →L[ℝ] EN from mfderiv IA IN f a).toLinearMap ⊔
        LinearMap.range (show EB →L[ℝ] EN from mfderiv IB IN g b).toLinearMap = ⊤) ∧
    (Transverse IA IB IN f g ↔ ∀ a b, f a = g b →
      LinearMap.range (show EA →L[ℝ] EN from mfderiv IA IN f a).toLinearMap ⊓
        LinearMap.range (show EB →L[ℝ] EN from mfderiv IB IN g b).toLinearMap = ⊥) :=
  ⟨FurtherTheory.transverse_iff_range_sup_eq_top f g,
    FurtherTheory.transverse_iff_range_inf_eq_bot hdim hf hg⟩

omit [IsManifold IA 1 A] [IsManifold IB 1 B] [IsManifold IN 1 N] [FiniteDimensional ℝ EA]
  [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EN] in
/-- Between differentiable maps this is the transversality of `Manifold.IsTransverse`, which also
asks for a differential of both maps at their common points. -/
theorem transverse_iff_isTransverse {f : A → N} {g : B → N} (hf : MDifferentiable IA IN f)
    (hg : MDifferentiable IB IN g) : Transverse IA IB IN f g ↔ IsTransverse IA IN IB f g := by
  rw [FurtherTheory.transverse_iff_range_sup_eq_top]
  exact ⟨fun h a _ b hab => ⟨hf a, hg b, h a b hab⟩, fun h a b hab => (h a trivial b hab).2.2⟩

/-- The source's notion: `A` and `B` compact, embedded in `N` by `f` and `g` transversally and in
complementary dimensions, the boundary of `A` going to the boundary of `N`, `B` without boundary
and inside the interior.  Then `range f ∩ range g` is finite; at each of its points there is a
number `1` or `-1`, the sign of the determinant of the change of basis from a positive basis of
the tangent space of `A` followed by one of that of `B` to a positive basis of that of `N`; the
intersection number is the sum of these numbers, and has the parity of the number of points. -/
theorem intersectionNumber_submanifolds [CompactSpace A] [CompactSpace B] [T2Space N]
    [BoundarylessManifold IB B] (oA : Orientation IA A) (oB : Orientation IB B)
    (oN : Orientation IN N) {f : A → N} {g : B → N} (hf : ContMDiff IA IN 1 f)
    (hg : ContMDiff IB IN 1 g) (hfi : Function.Injective f) (hgi : Function.Injective g)
    (hfbd : ∀ a, IA.IsBoundaryPoint a → IN.IsBoundaryPoint (f a))
    (hgint : ∀ b, IN.IsInteriorPoint (g b))
    (hdim : finrank ℝ EA + finrank ℝ EB = finrank ℝ EN) (h : Transverse IA IB IN f g) :
    ∃ (s : Finset N) (ε : N → ℤ), (s : Set N) = Set.range f ∩ Set.range g ∧
      (∀ p ∈ s, ε p = 1 ∨ ε p = -1) ∧
      (∀ a b, f a = g b → ∀ (bA : Basis (Fin (finrank ℝ EA)) ℝ EA)
        (bB : Basis (Fin (finrank ℝ EB)) ℝ EB) (bN : Basis (Fin (finrank ℝ EN)) ℝ EN),
        bA.orientation = oA.toFun a → bB.orientation = oB.toFun b →
        bN.orientation = oN.toFun (f a) →
        ε (f a) = SignType.sign (bN.toMatrix fun k =>
          Fin.append (fun i => (show EN from mfderiv IA IN f a (bA i)))
            (fun j => (show EN from mfderiv IB IN g b (bB j))) (k.cast hdim.symm)).det) ∧
      intersectionNumber oA oB oN f g = ∑ p ∈ s, ε p ∧
      intersectionNumber oA oB oN f g ≡ (s.card : ℤ) [ZMOD 2] :=
  FurtherTheory.exists_points_intersectionNumber oA oB oN hf hg hfi hgi hdim h
    (FurtherTheory.interior_of_proper hfbd hgint)

/-- The sign convention of the source for linear subspaces: two complementary subspaces of an
oriented space have as intersection number the sign, never zero, of the determinant of the change
of basis from a positive basis of the first followed by one of the second to one of the space. -/
theorem intersectionNumber_oriented_subspaces {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] (V W : Submodule ℝ Z)
    (hdim : finrank ℝ V + finrank ℝ W = finrank ℝ Z) (hVW : V ⊓ W = ⊥)
    (bV : Basis (Fin (finrank ℝ V)) ℝ V) (bW : Basis (Fin (finrank ℝ W)) ℝ W)
    (bZ : Basis (Fin (finrank ℝ Z)) ℝ Z) :
    intersectionNumber (Orientation.ofModel 𝓘(ℝ, V) bV.orientation)
        (Orientation.ofModel 𝓘(ℝ, W) bW.orientation)
        (Orientation.ofModel 𝓘(ℝ, Z) bZ.orientation) V.subtypeL W.subtypeL =
      SignType.sign (bZ.toMatrix fun k =>
        Fin.append (fun i => (bV i : Z)) (fun j => (bW j : Z)) (k.cast hdim.symm)).det ∧
    (bZ.toMatrix fun k =>
        Fin.append (fun i => (bV i : Z)) (fun j => (bW j : Z)) (k.cast hdim.symm)).det ≠ 0 :=
  FurtherTheory.intersectionNumber_subspaces V W hdim hVW bV bW bZ

/-- The two slices through a point of a product are transverse and have intersection number `1`
for the product orientation, first factor first. -/
theorem transverse_and_intersectionNumber_slices (oA : Orientation IA A) (oB : Orientation IB B)
    (a₀ : A) (b₀ : B) :
    Transverse IA IB (IA.prod IB) (fun x : A => (x, b₀)) (fun y : B => (a₀, y)) ∧
      intersectionNumber oA oB (oA.prod oB) (fun x : A => (x, b₀)) (fun y : B => (a₀, y)) = 1 :=
  FurtherTheory.intersectionNumber_slices oA oB a₀ b₀

end Submanifolds

section Annulus

/-! ### A properly embedded arc and a closed curve in a surface with boundary -/

/-- In the annulus `[0, 1] × Circle` the segment at `c` is properly embedded, its boundary lying
in the boundary of the annulus; the core circle at `1 / 2` lies in the interior; they are
transverse and the segment followed by the circle has intersection number `1`, the circle
followed by the segment `-1`. -/
theorem intersectionNumber_segment_core (c : Circle) :
    haveI : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    let s₀ : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
    let f := fun t : Set.Icc (0 : ℝ) 1 => (t, c)
    let g := fun w : Circle => (s₀, w)
    (∀ t, (𝓡∂ 1).IsBoundaryPoint t → ((𝓡∂ 1).prod (𝓡 1)).IsBoundaryPoint (f t)) ∧
      (∀ w, ((𝓡∂ 1).prod (𝓡 1)).IsInteriorPoint (g w)) ∧
      Transverse (𝓡∂ 1) (𝓡 1) ((𝓡∂ 1).prod (𝓡 1)) f g ∧
      intersectionNumber (Orientation.icc 0 1) Surface.circleOrientation
        ((Orientation.icc 0 1).prod Surface.circleOrientation) f g = 1 ∧
      intersectionNumber Surface.circleOrientation (Orientation.icc 0 1)
        ((Orientation.icc 0 1).prod Surface.circleOrientation) g f = -1 := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  intro s₀ f g
  have hbd : ∀ (t : Set.Icc (0 : ℝ) 1) (w : Circle),
      ((𝓡∂ 1).prod (𝓡 1)).IsBoundaryPoint (t, w) ↔ (𝓡∂ 1).IsBoundaryPoint t := fun t w => by
    show (t, w) ∈ ((𝓡∂ 1).prod (𝓡 1)).boundary (Set.Icc (0 : ℝ) 1 × Circle) ↔ _
    rw [ModelWithCorners.boundary_of_boundaryless_right]
    exact and_iff_left trivial
  obtain ⟨htr, hnum⟩ := FurtherTheory.intersectionNumber_slices (Orientation.icc (0 : ℝ) 1)
    Surface.circleOrientation s₀ c
  refine ⟨fun t ht => (hbd t c).2 ht, fun w => ?_, htr, hnum, ?_⟩
  · rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, hbd,
      ← ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    exact Icc_isInteriorPoint_interior ⟨by norm_num [s₀], by norm_num [s₀]⟩
  · rw [intersectionNumber_comm, hnum]
    simp

end Annulus

section TorusCurves

/-! ### Multiplicities and moving to transverse position -/

/-- The curve `z ↦ (z ^ 2, c)` runs twice round a horizontal circle; its intersection number
with the vertical circle is `2`, although the two images share a single point: the pairs of
parameters are counted. -/
theorem intersectionNumber_twice_covered (c : Circle) :
    Transverse (𝓡 1) (𝓡 1) ((𝓡 1).prod (𝓡 1)) (fun z : Circle => (z ^ (2 : ℤ), c))
        (fun w : Circle => ((1 : Circle), w)) ∧
      intersectionNumber Surface.circleOrientation Surface.circleOrientation
        Surface.torusOrientation (fun z : Circle => (z ^ (2 : ℤ), c))
        (fun w : Circle => ((1 : Circle), w)) = 2 :=
  FurtherTheory.intersectionNumber_horizontal_sq_vertical c

/-- Independence of the isotopy: whatever smooth homotopy moves a vertical circle to a curve
transverse to a horizontal circle, the intersection number of the result is `1`. -/
theorem intersectionNumber_moved_vertical (c d : Circle) {H : ℝ × Circle → Circle × Circle}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) (↑(⊤ : ℕ∞)) H)
    (h₀ : ∀ w, H (0, w) = (d, w))
    (htr : Transverse (𝓡 1) (𝓡 1) ((𝓡 1).prod (𝓡 1)) (fun z : Circle => (z, c))
      fun w => H (1, w)) :
    intersectionNumber Surface.circleOrientation Surface.circleOrientation
      Surface.torusOrientation (fun z : Circle => (z, c)) (fun w => H (1, w)) = 1 :=
  FurtherTheory.intersectionNumber_of_homotopic_vertical c d hH h₀ htr

/-- A horizontal circle, which is not transverse to itself, moved in any way to a curve
transverse to it has intersection number `0` with it. -/
theorem intersectionNumber_moved_horizontal (c : Circle) {H : ℝ × Circle → Circle × Circle}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) (↑(⊤ : ℕ∞)) H)
    (h₀ : ∀ z, H (0, z) = (z, c))
    (htr : Transverse (𝓡 1) (𝓡 1) ((𝓡 1).prod (𝓡 1)) (fun z : Circle => (z, c))
      fun z => H (1, z)) :
    intersectionNumber Surface.circleOrientation Surface.circleOrientation
      Surface.torusOrientation (fun z : Circle => (z, c)) (fun z => H (1, z)) = 0 :=
  FurtherTheory.intersectionNumber_of_homotopic_horizontal c hH h₀ htr

end TorusCurves

section Moved

open scoped ContDiff

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  [Nontrivial EA] {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  [IA.Boundaryless] {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA ∞ A]
  [CompactSpace A] [T2Space A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [CompactSpace B]
  [T2Space B]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N] [T2Space N]

/-- Independence of the isotopy, in any dimension: let `g` be a closed manifold in `N` with trivial
normal bundle, the core `b ↦ G (b, 0)` of the tube `G`. However a closed manifold is moved in `N`,
by an isotopy or only by a smooth homotopy `H`, its transverse positions have the same intersection
number with `g`. -/
theorem intersectionNumber_moved (oA : Orientation IA A) (oB : Orientation IB B)
    (oN : Orientation IN N) {G : B × EA → N} (hG : IsLocalDiffeomorph (IB.prod 𝓘(ℝ, EA)) IN ∞ G)
    {H : ℝ × A → N} (hH : ContMDiff (𝓘(ℝ, ℝ).prod IA) IN ∞ H)
    (h₀ : Transverse IA IB IN (fun a => H (0, a)) fun b => G (b, 0))
    (h₁ : Transverse IA IB IN (fun a => H (1, a)) fun b => G (b, 0)) :
    intersectionNumber oA oB oN (fun a => H (0, a)) (fun b => G (b, 0)) =
      intersectionNumber oA oB oN (fun a => H (1, a)) fun b => G (b, 0) :=
  intersectionNumber_pushoff_eq_of_homotopy hG hH isCompact_univ
    (fun _ a ha => absurd (Set.mem_univ a) ha) isCompact_univ isCompact_univ
    (Filter.Eventually.of_forall fun _ _ _ a b _ => by simp) h₀ h₁

end Moved

end IntersectionSanity
end Manifold

namespace Supplements.ManifoldIntersection

open scoped Manifold ContDiff
open Manifold Module

section Submanifolds

/-! ### Definition 10.31 in short -/

/-- A compact oriented manifold of dimension `n`, possibly with a boundary. -/
structure CompactOriented (n : ℕ) where
  {H : Type}
  [topH : TopologicalSpace H]
  I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H
  X : Type
  [topX : TopologicalSpace X]
  [charts : ChartedSpace H X]
  [smooth : IsManifold I 1 X]
  [compact : CompactSpace X]
  [hausdorff : T2Space X]
  o : Orientation I X

attribute [local instance] CompactOriented.topH CompactOriented.topX CompactOriented.charts
  CompactOriented.smooth CompactOriented.compact CompactOriented.hausdorff

/-- The basis `u` of the tangent space at `x` is positive. -/
def IsPositive {n : ℕ} (A : CompactOriented n) (x : A.X)
    (u : Basis (Fin n) ℝ (TangentSpace A.I x)) : Prop :=
  (u.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = A.o.toFun x

variable {a b : ℕ} {A : CompactOriented a} {B : CompactOriented b} {M : CompactOriented (a + b)}

/-- The submanifolds of Definition 10.31: `A` is properly embedded in `M` by `f`, and `B`, which has
no boundary, is embedded in the interior by `g`; at every common point their tangent spaces span
that of `M`. -/
structure AreSubmanifolds (f : A.X → M.X) (g : B.X → M.X) : Prop where
  smooth_left : ContMDiff A.I M.I 1 f
  smooth_right : ContMDiff B.I M.I 1 g
  injective_left : Function.Injective f
  injective_right : Function.Injective g
  boundary_left : ∀ x, A.I.IsBoundaryPoint x → M.I.IsBoundaryPoint (f x)
  boundaryless_right : BoundarylessManifold B.I B.X
  interior_right : ∀ y, M.I.IsInteriorPoint (g y)
  transverse : Transverse A.I B.I M.I f g

/-- The number `ε` of the common point `f x = g y`: the sign of the determinant of the change of
basis from a positive basis of the tangent space of `A` followed by one of that of `B` to a positive
basis of that of `M`. -/
def IsPointNumber (f : A.X → M.X) (g : B.X → M.X) (x : A.X) (y : B.X) (ε : ℤ) : Prop :=
  (ε = 1 ∨ ε = -1) ∧ ∀ u v w, IsPositive A x u → IsPositive B y v → IsPositive M (f x) w →
    ε = SignType.sign (w.det (Fin.append (fun i => mfderiv A.I M.I f x (u i))
      fun j => mfderiv B.I M.I g y (v j)))

/-- Concatenation commutes with a change of the lengths. -/
theorem append_cast {E : Type*} {a a' b b' : ℕ} (ha : a' = a) (hb : b' = b) (u : Fin a → E)
    (v : Fin b → E) (k : Fin (a' + b')) :
    Fin.append (fun i => u (i.cast ha)) (fun j => v (j.cast hb)) k =
      Fin.append u v (k.cast (by rw [ha, hb])) := by
  subst ha hb
  rfl

/-- The determinant of a family in a basis does not see a change of the length. -/
theorem det_toMatrix_cast {E : Type*} [AddCommGroup E] [Module ℝ E] {m m' : ℕ} (hm : m' = m)
    (w : Basis (Fin m) ℝ E) (F : Fin m → E) :
    ((w.reindex (finCongr hm.symm)).toMatrix fun k => F (k.cast hm)).det = w.det F := by
  subst hm
  rfl

/-- **Definition 10.31.**  The submanifolds `A` and `B` have finitely many common points.  Each gets
a number `1` or `-1`, and the intersection number is the sum of these numbers.  So it is even or odd
with the number of common points. -/
theorem intersectionNumber_eq_sum {f : A.X → M.X} {g : B.X → M.X} (h : AreSubmanifolds f g) :
    ∃ (s : Finset M.X) (ε : M.X → ℤ), (s : Set M.X) = Set.range f ∩ Set.range g ∧
      (∀ x y, f x = g y → IsPointNumber f g x y (ε (f x))) ∧
      intersectionNumber A.o B.o M.o f g = ∑ p ∈ s, ε p ∧
      intersectionNumber A.o B.o M.o f g ≡ s.card [ZMOD 2] := by
  have := h.boundaryless_right
  have ha := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := a)
  have hb := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := b)
  have hm := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := a + b)
  obtain ⟨s, ε, hs, h1, hdet, hsum⟩ := FurtherTheory.exists_points_intersectionNumber A.o B.o M.o
    h.smooth_left h.smooth_right h.injective_left h.injective_right (by rw [ha, hb, hm])
    h.transverse (FurtherTheory.interior_of_proper h.boundary_left h.interior_right)
  refine ⟨s, ε, hs, fun x y hxy => ⟨h1 _ ?_, fun u v w hu hv hw => ?_⟩, hsum⟩
  · rw [← Finset.mem_coe, hs]
    exact ⟨⟨x, rfl⟩, y, hxy.symm⟩
  · rw [hdet x y hxy _ _ _ hu hv hw]
    have hu' : ⇑(u.reindex (finCongr ha.symm)) = fun i => u (i.cast ha) :=
      funext fun i => u.reindex_apply _ i
    have hv' : ⇑(v.reindex (finCongr hb.symm)) = fun j => v (j.cast hb) :=
      funext fun j => v.reindex_apply _ j
    have hF : FurtherTheory.imageFamily A.I B.I M.I (by rw [ha, hb, hm]) f g x y
        (u.reindex (finCongr ha.symm)) (v.reindex (finCongr hb.symm)) = fun k => Fin.append
          (fun i => mfderiv A.I M.I f x (u i)) (fun j => mfderiv B.I M.I g y (v j)) (k.cast hm) :=
      (congrArg₂ (FurtherTheory.imageFamily A.I B.I M.I (by rw [ha, hb, hm]) f g x y) hu' hv').trans
        (funext fun k => append_cast ha hb (fun i => mfderiv A.I M.I f x (u i))
          (fun j => mfderiv B.I M.I g y (v j)) (k.cast (by rw [ha, hb, hm])))
    exact congrArg (fun t : ℝ => (SignType.sign t : ℤ))
      ((congrArg (fun F => (Basis.toMatrix _ F).det) hF).trans (det_toMatrix_cast hm w _))

end Submanifolds

section Moved

/-- **Submanifolds that are not transverse.**  Let `A` and `B` be closed manifolds of complementary
dimensions in `M`.  An isotopy of `M` moves `A` to a position transverse to `B`, and all such
isotopies give the same intersection number. -/
theorem existsUnique_intersectionNumber_isotopy {a b : ℕ}
    {A : Type*} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin a)) A]
    [IsManifold (𝓡 a) ∞ A] [CompactSpace A] [T2Space A]
    {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin b)) B]
    [IsManifold (𝓡 b) ∞ B] [CompactSpace B] [T2Space B]
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (a + b))) M]
    [IsManifold (𝓡 (a + b)) ∞ M] [T2Space M]
    (oA : Orientation (𝓡 a) A) (oB : Orientation (𝓡 b) B) (oM : Orientation (𝓡 (a + b)) M)
    {f : A → M} {g : B → M} (hf : ContMDiff (𝓡 a) (𝓡 (a + b)) ∞ f)
    (hg : ContMDiff (𝓡 b) (𝓡 (a + b)) ∞ g) :
    ∃! n : ℤ, ∃ ψ, IsCompactlySupportedIsotopy (𝓡 (a + b)) ψ ∧
      Transverse (𝓡 a) (𝓡 b) (𝓡 (a + b)) (ψ 1 ∘ f) g ∧
      intersectionNumber oA oB oM (ψ 1 ∘ f) g = n := by
  have hfp : IsProperMap f := hf.continuous.isProperMap
  have hgp : IsProperMap g := hg.continuous.isProperMap
  have hc {φ : M → M} (hφ : Continuous φ) : IsCompact {p : A × B | φ (f p.1) = g p.2} :=
    (isClosed_eq (hφ.comp (hf.continuous.comp continuous_fst))
      (hg.continuous.comp continuous_snd)).isCompact
  obtain ⟨ψ, hψ, ht⟩ := ComparisonTheorems.Walker.exists_isotopy_forall_transverse (κ := Unit)
    (J := fun _ => 𝓡 b) (B := fun _ => B) (g := fun _ => g) hf (fun _ => hg) hfp (fun _ => hgp)
    fun _ => hc continuous_id
  refine ⟨_, ⟨ψ, hψ, ht (), rfl⟩, ?_⟩
  rintro _ ⟨ψ', hψ', ht', rfl⟩
  exact Published5.intersectionNumber_eq_of_isotopies (by simp) hψ' hψ hf hg hfp hgp
    (hc (ψ' 1).continuous) ht' (ht ())

end Moved

section Torus

open AlgebraicTopology CategoryTheory FlatTorus

/-- The image of a class of the first homology of the torus under the map with the matrix `M`. -/
noncomputable def image (M : Matrix (Fin 2) (Fin 2) ℤ) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (FlatTorus 2)) →ₗ[ℤ]
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (FlatTorus 2)) :=
  (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
    (TopCat.ofHom (matrixContinuousMap M))).hom

/-- **Theorem 10.32 on the torus.**  The form `homologyForm` takes the value `⟨α ∪ β, [T]⟩` at the
classes dual to `α` and `β`.  The images of the two circles under an integral matrix with a
determinant other than zero are transverse, and their intersection number is the value of the form
at their classes. -/
theorem intersectionNumber_eq_cupProduct {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : M.det ≠ 0) :
    IsHomologyIntersectionForm (orientation 2) (k := 1) homologyForm ∧
      Transverse (𝓡 1) (𝓡 1) (𝓡 2) (fun s : FlatTorus 1 => matrixMap M ![s 0, 0])
        (fun t : FlatTorus 1 => matrixMap M ![0, t 0]) ∧
      intersectionNumber (orientation 1) (orientation 1) (orientation 2)
          (fun s : FlatTorus 1 => matrixMap M ![s 0, 0])
          (fun t : FlatTorus 1 => matrixMap M ![0, t 0]) =
        homologyForm (image M circleOne) (image M circleTwo) :=
  ⟨isHomologyIntersectionForm_homologyForm,
    FurtherNotions.TorusCurves.transverse_and_intersectionNumber hM⟩

end Torus

end Supplements.ManifoldIntersection
