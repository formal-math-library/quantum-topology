import Canon.Lemmas.Tangle.Higher.Juxtapose
import Mathlib.Topology.Homotopy.Basic

/-!
# Wall slices of framed submanifolds

A framed submanifold `M` of a Euclidean space that crosses a wall `⟨u, x⟩ = a` transversely is
cut by the wall in a submanifold of one dimension less.  The cylinder over this slice, the set of
the points whose orthogonal projection to the wall lies in `M`, is a submanifold of the
codimension of `M`, and it inherits a framing with the same base plane: in the first half of the
time the normal plane of the cylinder is turned into the normal plane of `M` at the projected
point, and the second half is the framing of `M` there.  In this way the framing of a submanifold
with boundary restricts to its boundary.

## Main definitions

* `HigherTangle.slideProj P u t`: the operator `P + p_v - p_w` with `v = u - P u` and
  `w = u - t P u`, for an orthogonal projection `P` and a vector `u` outside its plane the
  orthogonal projection onto a plane of the same dimension, which is the plane of `P` at `t = 1`.
* `HigherTangle.Framing.wallTurn`: the first half of the framing of a wall cylinder.
* `HigherTangle.Framing.wallCylinder`: the framing of the cylinder over the part of a framed
  submanifold in a wall that it crosses transversely.

## Main statements

* `HigherTangle.isStarProjection_slideProj`, `HigherTangle.finrank_range_slideProj`,
  `HigherTangle.continuous_slideProj`: the operators `slideProj P u t` form a continuous family
  of orthogonal projections of the rank of `P`.
* `HigherTangle.slideProj_zero_apply`: at time zero the plane is orthogonal to `u` and to the
  vectors orthogonal to `u` that `P` kills.
* `HigherTangle.exists_isLocalEquation_wallCylinder`: a local equation and the tangent spaces of
  a wall cylinder.
* `HigherTangle.Framing.wallCylinder_toFun`: the second half of the framing of a wall cylinder is
  the given framing.
-/

open Module ContinuousLinearMap

namespace HigherTangle

open HigherBord

section Slide

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The value of the projection onto a line. -/
theorem spanProj_apply (u w : E) : spanProj u w = (‖u‖ ^ 2)⁻¹ • inner ℝ u w • u := by
  simp [spanProj]

omit [FiniteDimensional ℝ E] in
/-- The projection onto the line of a non-zero vector fixes the vector. -/
theorem spanProj_self {u : E} (hu : u ≠ 0) : spanProj u u = u := by
  rw [spanProj_apply, real_inner_self_eq_norm_sq, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hu)), one_smul]

/-- The operator `P + p_v - p_w`, where `v = u - P u`, `w = u - t P u` and `p_z` is the
orthogonal projection onto the line of `z`.  When `P` is the orthogonal projection onto a plane
that does not contain `u`, this is the orthogonal projection onto a plane of the same dimension,
which is the given plane for `t = 1`. -/
noncomputable def slideProj (P : E →L[ℝ] E) (u : E) (t : ℝ) : E →L[ℝ] E :=
  P + spanProj (u - P u) - spanProj (u - t • P u)

omit [FiniteDimensional ℝ E] in
/-- At time one the operator `slideProj P u t` is `P`. -/
theorem slideProj_one (P : E →L[ℝ] E) (u : E) : slideProj P u 1 = P := by
  simp [slideProj]

/-- A star projection is idempotent on vectors. -/
theorem starProjection_apply_apply {P : E →L[ℝ] E} (hP : IsStarProjection P) (x : E) :
    P (P x) = P x :=
  congrArg (fun f : E →L[ℝ] E => f x) hP.isIdempotentElem.eq

/-- For a star projection `P` and `v = u - P u`: `P v = 0`. -/
theorem starProjection_apply_sub {P : E →L[ℝ] E} (hP : IsStarProjection P) (u : E) :
    P (u - P u) = 0 := by
  rw [map_sub, starProjection_apply_apply hP, sub_self]

/-- A star projection is symmetric. -/
theorem starProjection_inner_left {P : E →L[ℝ] E} (hP : IsStarProjection P) (x y : E) :
    inner ℝ (P x) y = inner ℝ x (P y) :=
  (isSelfAdjoint_iff_isSymmetric.1 hP.isSelfAdjoint) x y

/-- For a star projection `P`, the vector `v = u - P u` is orthogonal to the range of `P`. -/
theorem inner_sub_apply_apply {P : E →L[ℝ] E} (hP : IsStarProjection P) (u y : E) :
    inner ℝ (u - P u) (P y) = 0 := by
  rw [← starProjection_inner_left hP, starProjection_apply_sub hP, inner_zero_left]

/-- For a star projection `P`, `v = u - P u` and `w = u - t P u`: `⟨v, w⟩ = ‖v‖²`. -/
theorem inner_sub_apply_sub_smul {P : E →L[ℝ] E} (hP : IsStarProjection P) (u : E)
    (t : ℝ) : inner ℝ (u - P u) (u - t • P u) = ‖u - P u‖ ^ 2 := by
  have h2 : inner ℝ (u - P u) (u - t • P u) = inner ℝ (u - P u) (u - P u) := by
    rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_sub_apply_apply hP, mul_zero]
  rw [h2, real_inner_self_eq_norm_sq]

/-- For a star projection `P` that does not fix `u`, the vector `u - t P u` is not zero. -/
theorem sub_smul_apply_ne_zero {P : E →L[ℝ] E} (hP : IsStarProjection P) {u : E}
    (hu : P u ≠ u) (t : ℝ) : u - t • P u ≠ 0 := by
  intro h0
  have h := inner_sub_apply_sub_smul hP u t
  rw [h0, inner_zero_right] at h
  have hv : u - P u ≠ 0 := fun hv => hu (sub_eq_zero.1 hv).symm
  exact pow_ne_zero 2 (norm_ne_zero_iff.2 hv) h.symm

/-- The operator `P + p_v`, with `v = u - P u`, fixes `w = u - t P u`. -/
theorem add_spanProj_apply {P : E →L[ℝ] E} (hP : IsStarProjection P) {u : E}
    (hu : P u ≠ u) (t : ℝ) :
    (P + spanProj (u - P u)) (u - t • P u) = u - t • P u := by
  have hv : u - P u ≠ 0 := fun hv => hu (sub_eq_zero.1 hv).symm
  rw [add_apply, spanProj_apply, inner_sub_apply_sub_smul hP, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hv)), one_smul, map_sub, map_smul,
    starProjection_apply_apply hP]
  abel

/-- The operator `P + p_v`, with `v = u - P u`, is a star projection. -/
theorem isStarProjection_add_spanProj {P : E →L[ℝ] E} (hP : IsStarProjection P) (u : E) :
    IsStarProjection (P + spanProj (u - P u)) := by
  refine hP.add (spanProj_eq (u - P u) ▸ isStarProjection_starProjection) ?_
  ext y
  change P (spanProj (u - P u) y) = 0
  rw [spanProj_apply, map_smul, map_smul, starProjection_apply_sub hP, smul_zero, smul_zero]

/-- The operator `slideProj P u t` is a star projection, for a star projection `P` that does not
fix `u`. -/
theorem isStarProjection_slideProj {P : E →L[ℝ] E} (hP : IsStarProjection P) {u : E}
    (hu : P u ≠ u) (t : ℝ) : IsStarProjection (slideProj P u t) := by
  refine IsStarProjection.sub_of_mul_eq_right
    (spanProj_eq (u - t • P u) ▸ isStarProjection_starProjection)
    (isStarProjection_add_spanProj hP u) ?_
  ext y
  change (P + spanProj (u - P u)) (spanProj (u - t • P u) y) = spanProj (u - t • P u) y
  rw [spanProj_apply, map_smul, map_smul, add_spanProj_apply hP hu]

/-- The operator `slideProj P u t` has the rank of `P`. -/
theorem finrank_range_slideProj {P : E →L[ℝ] E} (hP : IsStarProjection P) {u : E}
    (hu : P u ≠ u) (t : ℝ) : finrank ℝ (slideProj P u t).range = finrank ℝ P.range := by
  have hv : u - P u ≠ 0 := fun hv => hu (sub_eq_zero.1 hv).symm
  have hw := sub_smul_apply_ne_zero hP hu t
  have h1 := StarProjection.trace_eq_finrank_range hP
  have h2 := StarProjection.trace_eq_finrank_range
    (spanProj_eq (u - P u) ▸ isStarProjection_starProjection :
      IsStarProjection (spanProj (u - P u)))
  have h3 := StarProjection.trace_eq_finrank_range
    (spanProj_eq (u - t • P u) ▸ isStarProjection_starProjection :
      IsStarProjection (spanProj (u - t • P u)))
  have h4 := StarProjection.trace_eq_finrank_range (isStarProjection_slideProj hP hu t)
  have h5 : LinearMap.trace ℝ E ((slideProj P u t : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      LinearMap.trace ℝ E (P : E →ₗ[ℝ] E) +
        LinearMap.trace ℝ E (spanProj (u - P u) : E →ₗ[ℝ] E) -
          LinearMap.trace ℝ E (spanProj (u - t • P u) : E →ₗ[ℝ] E) := by
    rw [← map_add, ← map_sub]
    rfl
  have hr2 : finrank ℝ (spanProj (u - P u)).range = 1 := by
    rw [spanProj_eq, Submodule.range_starProjection, finrank_span_singleton hv]
  have hr3 : finrank ℝ (spanProj (u - t • P u)).range = 1 := by
    rw [spanProj_eq, Submodule.range_starProjection, finrank_span_singleton hw]
  rw [h1, h2, h3, hr2, hr3, h4] at h5
  have h6 : (finrank ℝ (slideProj P u t).range : ℝ) = finrank ℝ P.range := by
    rw [h5]; simp
  exact_mod_cast h6

/-- The operator `slideProj (P x) u (t x)` depends continuously on `x`, for continuous families
of star projections `P x` that do not fix `u` and of times `t x`. -/
theorem continuous_slideProj {X : Type*} [TopologicalSpace X] {P : X → E →L[ℝ] E}
    (hc : Continuous P) (hP : ∀ x, IsStarProjection (P x)) {u : E} (hu : ∀ x, P x u ≠ u)
    {t : X → ℝ} (ht : Continuous t) : Continuous fun x => slideProj (P x) u (t x) := by
  have h1 : Continuous fun x => P x u := hc.clm_apply continuous_const
  exact (hc.add (continuous_spanProj (continuous_const.sub h1)
    fun x hv => hu x (sub_eq_zero.1 hv).symm)).sub
    (continuous_spanProj (continuous_const.sub (ht.smul h1))
      fun x => sub_smul_apply_ne_zero (hP x) (hu x) (t x))

/-- At time zero the operator `slideProj P u t`, for a unit vector `u`, kills every vector whose
component orthogonal to `u` is killed by `P`. -/
theorem slideProj_zero_apply {P : E →L[ℝ] E} (hP : IsStarProjection P) {u : E} (hn : ‖u‖ = 1)
    (hu : P u ≠ u) {s : E} (hs : P (normalProj u s) = 0) : slideProj P u 0 s = 0 := by
  have hv : u - P u ≠ 0 := fun hv => hu (sub_eq_zero.1 hv).symm
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hn
  have hnp : normalProj u s = s - inner ℝ u s • u := by
    simp [normalProj, spanProj_apply, hn]
  -- the operator kills `u`
  have hAu : slideProj P u 0 u = 0 := by
    have h1 : inner ℝ (u - P u) u = ‖u - P u‖ ^ 2 := by
      simpa using inner_sub_apply_sub_smul hP u 0
    simp only [slideProj, zero_smul, sub_zero, sub_apply, add_apply]
    rw [spanProj_self hu0, spanProj_apply, h1, smul_smul,
      inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hv)), one_smul]
    abel
  -- and the vectors orthogonal to `u` that `P` kills
  have hAs : slideProj P u 0 (normalProj u s) = 0 := by
    have h1 : inner ℝ u (normalProj u s) = 0 := by
      rw [hnp, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hn]
      ring
    have h2 : inner ℝ (u - P u) (normalProj u s) = 0 := by
      rw [inner_sub_left, h1, starProjection_inner_left hP, hs, inner_zero_right, sub_zero]
    simp only [slideProj, zero_smul, sub_zero, sub_apply, add_apply]
    rw [hs, spanProj_apply, h2, spanProj_apply, h1]
    simp
  have hs' : s = normalProj u s + inner ℝ u s • u := by
    rw [hnp]; abel
  rw [hs', map_add, map_smul, hAu, hAs, smul_zero, add_zero]

end Slide

section WallCylinder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {c : ℕ} {M : Set E} {P₀ : Submodule ℝ E}

omit [FiniteDimensional ℝ E] in
/-- For a unit vector `u`, the orthogonal projection onto the hyperplane orthogonal to `u`. -/
theorem normalProj_apply_of_norm_eq_one {u : E} (hn : ‖u‖ = 1) (s : E) :
    normalProj u s = s - inner ℝ u s • u := by
  simp [normalProj, spanProj_apply, hn]

omit [FiniteDimensional ℝ E] in
/-- The projection to the wall `⟨u, x⟩ = a` orthogonal to a unit vector `u`, in terms of the
projection to the parallel hyperplane through the origin. -/
theorem sub_smul_eq_normalProj_add {u : E} (hn : ‖u‖ = 1) (a : ℝ) (y : E) :
    y - (inner ℝ u y - a) • u = normalProj u y + a • u := by
  rw [normalProj_apply_of_norm_eq_one hn, sub_smul]
  abel

omit [FiniteDimensional ℝ E] in
/-- The projection to the wall `⟨u, x⟩ = a` orthogonal to a unit vector `u` lies in the wall. -/
theorem inner_sub_smul_of_norm_eq_one {u : E} (hn : ‖u‖ = 1) (a : ℝ) (y : E) :
    inner ℝ u (y - (inner ℝ u y - a) • u) = a := by
  rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hn]
  ring

/-- A vector is orthogonal to the range of a star projection exactly when the projection kills
it. -/
theorem mem_orthogonal_range_iff {P : E →L[ℝ] E} (hP : IsStarProjection P) {z : E} :
    z ∈ P.rangeᗮ ↔ P z = 0 := by
  constructor
  · intro hz
    have h : inner ℝ (P z) (P z) = 0 := by
      rw [starProjection_inner_left hP, starProjection_apply_apply hP]
      exact Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_range_self (P : E →ₗ[ℝ] E) z) hz
    exact inner_self_eq_zero.1 h
  · intro hz
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨y, rfl⟩
    change inner ℝ (P y) z = 0
    rw [starProjection_inner_left hP, hz, inner_zero_right]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Transversality to a wall.  If some tangent vector `w` of `N` at `x` is not orthogonal to the
unit vector `u`, then the derivative at `x` of a local equation of `N` is onto already on the
hyperplane orthogonal to `u`. -/
theorem exists_fderiv_normalProj_eq [InnerProductSpace ℝ E] {N : Set E} {u : E} (hn : ‖u‖ = 1)
    {x : E} {G : E → Fin c → ℝ} (hG : IsLocalEquation N x G) {w : E}
    (hw : w ∈ tangentSpace N x) (huw : inner ℝ u w ≠ 0) (z : Fin c → ℝ) :
    ∃ e' : E, fderiv ℝ G x (normalProj u e') = z := by
  obtain ⟨e₀, he₀⟩ := hG.2.1 z
  have hk : fderiv ℝ G x w = 0 := LinearMap.mem_ker.1 (tangentSpace_le_ker hG hw)
  refine ⟨e₀ - (inner ℝ u e₀ / inner ℝ u w) • w, ?_⟩
  have h1 : inner ℝ u (e₀ - (inner ℝ u e₀ / inner ℝ u w) • w) = 0 := by
    rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ huw, sub_self]
  rw [normalProj_apply_of_norm_eq_one hn, h1, zero_smul, sub_zero, map_sub, map_smul, hk,
    smul_zero, sub_zero, he₀]

omit [FiniteDimensional ℝ E] in
/-- The cylinder over the part of `M` in the wall `⟨u, x⟩ = a`, the set of the points whose
orthogonal projection to the wall lies in `M`, is the preimage under the projection onto the
hyperplane orthogonal to `u` of a translate of `M`. -/
theorem setOf_sub_smul_mem_eq {u : E} (hn : ‖u‖ = 1) (a : ℝ) (M : Set E) :
    {y : E | y - (inner ℝ u y - a) • u ∈ M} =
      normalProj u ⁻¹' ((fun z => z + a • u) ⁻¹' M) := by
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, sub_smul_eq_normalProj_add hn]

/-- A local equation and the tangent space of the cylinder over the part of `M` in a wall that
`M` crosses transversely: the tangent space at `y` consists of the vectors whose component
orthogonal to `u` is tangent to `M` at the projection of `y` to the wall. -/
theorem exists_isLocalEquation_wallCylinder {u : E} (hn : ‖u‖ = 1) (a : ℝ) {y : E}
    (hy : y - (inner ℝ u y - a) • u ∈ M) {G : E → Fin c → ℝ}
    (hG : IsLocalEquation M (y - (inner ℝ u y - a) • u) G) {w : E}
    (hw : w ∈ tangentSpace M (y - (inner ℝ u y - a) • u)) (huw : inner ℝ u w ≠ 0) :
    (∃ G' : E → Fin c → ℝ, IsLocalEquation {y : E | y - (inner ℝ u y - a) • u ∈ M} y G') ∧
      tangentSpace {y : E | y - (inner ℝ u y - a) • u ∈ M} y =
        (tangentSpace M (y - (inner ℝ u y - a) • u)).comap (normalProj u : E →ₗ[ℝ] E) := by
  rw [setOf_sub_smul_mem_eq hn]
  rw [sub_smul_eq_normalProj_add hn] at hG hw hy ⊢
  have hG' := isLocalEquation_preimage_add_const (a • u) hG
  have hw' : w ∈ tangentSpace ((fun z => z + a • u) ⁻¹' M) (normalProj u y) := by
    rw [tangentSpace_preimage_add_const (a • u) hG hy]
    exact hw
  have hs := exists_fderiv_normalProj_eq hn hG' hw' huw
  refine ⟨⟨_, hG'.comp_linear (normalProj u) hs⟩, ?_⟩
  rw [tangentSpace_preimage_linear (normalProj u) hy hG' hs,
    tangentSpace_preimage_add_const (a • u) hG hy]

/-- The plane of a framing of `M` at time zero at the projection of `y` to the wall does not
contain `u`, when `M` crosses the wall transversely. -/
theorem Framing.toFun_zero_apply_ne (F : Framing (StableFraming.self _) c M P₀) (x : M) {u w : E}
    (hw : w ∈ tangentSpace M (x : E)) (huw : inner ℝ u w ≠ 0) : (F.toFun x 0).1 u ≠ u := by
  intro h
  have hu : u ∈ (F.toFun x 0).toSubmodule := ⟨u, h⟩
  rw [F.map_zero_eq x] at hu
  exact huw (Submodule.inner_left_of_mem_orthogonal hw hu)

/-- The first half of the framing of a wall cylinder: the plane at time `t` at the point `y` of
the cylinder over the part of `M` in the wall `⟨u, x⟩ = a`.  It turns the normal plane of the
cylinder at `y`, at time `0`, into the normal plane of `M` at the projection of `y` to the wall,
at time `1`. -/
noncomputable def Framing.wallTurn (F : Framing (StableFraming.self _) c M P₀) {u : E}
    (hn : ‖u‖ = 1) (a : ℝ)
    (h : ∀ x ∈ M, inner ℝ u x = a → ∃ w ∈ tangentSpace M x, inner ℝ u w ≠ 0)
    (y : ↥{y : E | y - (inner ℝ u y - a) • u ∈ M}) (t : ℝ) : RealGrassmannian c E :=
  ⟨slideProj (F.toFun ⟨_, y.2⟩ 0).1 u t,
    isStarProjection_slideProj (F.toFun ⟨_, y.2⟩ 0).2.1
      (by
        obtain ⟨w, hw, huw⟩ := h _ y.2 (inner_sub_smul_of_norm_eq_one hn a y)
        exact F.toFun_zero_apply_ne ⟨_, y.2⟩ hw huw) t,
    (finrank_range_slideProj (F.toFun ⟨_, y.2⟩ 0).2.1
      (by
        obtain ⟨w, hw, huw⟩ := h _ y.2 (inner_sub_smul_of_norm_eq_one hn a y)
        exact F.toFun_zero_apply_ne ⟨_, y.2⟩ hw huw) t).trans (F.toFun ⟨_, y.2⟩ 0).2.2⟩

/-- The first half of the framing of a wall cylinder is continuous in the point and the time. -/
theorem Framing.continuous_wallTurn (F : Framing (StableFraming.self _) c M P₀) {u : E}
    (hn : ‖u‖ = 1) (a : ℝ)
    (h : ∀ x ∈ M, inner ℝ u x = a → ∃ w ∈ tangentSpace M x, inner ℝ u w ≠ 0) :
    Continuous fun p : unitInterval × ↥{y : E | y - (inner ℝ u y - a) • u ∈ M} =>
      F.wallTurn hn a h p.2 (p.1 : ℝ) := by
  have h1 : Continuous fun p : unitInterval × ↥{y : E | y - (inner ℝ u y - a) • u ∈ M} =>
      ((⟨(p.2 : E) - (inner ℝ u (p.2 : E) - a) • u, p.2.2⟩ : M), (0 : unitInterval)) :=
    (Continuous.subtype_mk (by fun_prop) _).prodMk continuous_const
  have h2 : Continuous fun p : unitInterval × ↥{y : E | y - (inner ℝ u y - a) • u ∈ M} =>
      (F.toFun ⟨_, p.2.2⟩ 0).1 := continuous_subtype_val.comp (F.continuous_toFun.comp h1)
  exact Continuous.subtype_mk (continuous_slideProj h2 (fun p => (F.toFun ⟨_, p.2.2⟩ 0).2.1)
    (fun p => by
      obtain ⟨w, hw, huw⟩ := h _ p.2.2 (inner_sub_smul_of_norm_eq_one hn a p.2)
      exact F.toFun_zero_apply_ne ⟨_, p.2.2⟩ hw huw)
    (continuous_subtype_val.comp continuous_fst)) _

/-- A wall that a framed submanifold crosses transversely cuts it in a framed submanifold.  Let
`u` be a unit vector and `a` a real number such that at every point of `M` in the wall
`⟨u, x⟩ = a` some tangent vector of `M` is not orthogonal to `u`.  A framing of `M` gives a
framing, with the same codimension and base plane, of the cylinder over the part of `M` in the
wall, the set of the points whose orthogonal projection to the wall lies in `M`.  In the first
half of the time the normal plane of the cylinder at `y`, which lies in the direction of the
wall, is turned into the normal plane of `M` at the projection `x` of `y`; the second half is
the given framing at `x`. -/
noncomputable def Framing.wallCylinder (F : Framing (StableFraming.self _) c M P₀) {u : E}
    (hn : ‖u‖ = 1) (a : ℝ)
    (h : ∀ x ∈ M, inner ℝ u x = a → ∃ w ∈ tangentSpace M x, inner ℝ u w ≠ 0) :
    Framing (StableFraming.self _) c {y : E | y - (inner ℝ u y - a) • u ∈ M} P₀ :=
  Framing.ofEuclidean
    (isSubmanifold := fun y hy => by
      obtain ⟨G, hG⟩ := F.exists_isLocalEquation _ hy
      obtain ⟨w, hw, huw⟩ := h _ hy (inner_sub_smul_of_norm_eq_one hn a y)
      exact (exists_isLocalEquation_wallCylinder (M := M) hn a hy hG hw huw).1)
    (toFun := fun y t =>
      if ht : (t : ℝ) ≤ 1 / 2 then F.wallTurn hn a h y (2 * t)
      else F.toFun ⟨_, y.2⟩
        ⟨2 * t - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 ht).le, t.2.2⟩⟩)
    (continuous_toFun := by
      have h1 : Continuous fun p : unitInterval × ↥{y : E | y - (inner ℝ u y - a) • u ∈ M} =>
          F.toFun ⟨(p.2 : E) - (inner ℝ u (p.2 : E) - a) • u, p.2.2⟩ p.1 :=
        F.continuous_toFun.comp ((Continuous.subtype_mk (by fun_prop) _).prodMk continuous_fst)
      let H₁ : ContinuousMap.Homotopy
          (⟨fun y => F.wallTurn hn a h y ((0 : unitInterval) : ℝ),
            (F.continuous_wallTurn hn a h).comp (continuous_const.prodMk continuous_id)⟩ :
            C(↥{y : E | y - (inner ℝ u y - a) • u ∈ M}, RealGrassmannian c E))
          ⟨fun y => F.toFun ⟨_, y.2⟩ 0, h1.comp (continuous_const.prodMk continuous_id)⟩ :=
        { toFun := fun p => F.wallTurn hn a h p.2 (p.1 : ℝ)
          continuous_toFun := F.continuous_wallTurn hn a h
          map_zero_left := fun y => rfl
          map_one_left := fun y => Subtype.ext (slideProj_one _ _) }
      let H₂ : ContinuousMap.Homotopy
          (⟨fun y => F.toFun ⟨_, y.2⟩ 0, h1.comp (continuous_const.prodMk continuous_id)⟩ :
            C(↥{y : E | y - (inner ℝ u y - a) • u ∈ M}, RealGrassmannian c E))
          ⟨fun y => F.toFun ⟨_, y.2⟩ 1, h1.comp (continuous_const.prodMk continuous_id)⟩ :=
        { toFun := fun p => F.toFun ⟨_, p.2.2⟩ p.1
          continuous_toFun := h1
          map_zero_left := fun y => rfl
          map_one_left := fun y => rfl }
      refine ((H₁.trans H₂).continuous.comp (continuous_snd.prodMk continuous_fst)).congr
        fun p => ?_
      rw [Function.comp_apply, ContinuousMap.Homotopy.trans_apply]
      rfl)
    (map_zero := fun y => by
      obtain ⟨G, hG⟩ := F.exists_isLocalEquation _ y.2
      obtain ⟨w, hw, huw⟩ := h _ y.2 (inner_sub_smul_of_norm_eq_one hn a y)
      obtain ⟨⟨G', hG'⟩, ht⟩ := exists_isLocalEquation_wallCylinder (M := M) hn a y.2 hG hw huw
      have hne := F.toFun_zero_apply_ne ⟨_, y.2⟩ hw huw
      have hP := (F.toFun ⟨_, y.2⟩ 0).2.1
      rw [dif_pos (by simp : (((0 : unitInterval) : ℝ)) ≤ 1 / 2)]
      change (slideProj (F.toFun ⟨_, y.2⟩ 0).1 u (2 * ((0 : unitInterval) : ℝ))).range = _
      have h0 : (2 : ℝ) * ((0 : unitInterval) : ℝ) = 0 := by simp
      rw [h0]
      have hA := isStarProjection_slideProj hP hne 0
      have hker : ∀ s ∈ tangentSpace {y : E | y - (inner ℝ u y - a) • u ∈ M} (y : E),
          slideProj (F.toFun ⟨_, y.2⟩ 0).1 u 0 s = 0 := by
        intro s hs
        rw [ht] at hs
        refine slideProj_zero_apply hP hn hne ?_
        rw [← mem_orthogonal_range_iff hP]
        have hmz := F.map_zero_eq ⟨_, y.2⟩
        change (F.toFun ⟨_, y.2⟩ 0).1.range = _ at hmz
        rw [hmz, Submodule.orthogonal_orthogonal]
        exact hs
      have hle : (slideProj (F.toFun ⟨_, y.2⟩ 0).1 u 0).range ≤
          (tangentSpace {y : E | y - (inner ℝ u y - a) • u ∈ M} (y : E))ᗮ := by
        rintro _ ⟨z, rfl⟩
        rw [Submodule.mem_orthogonal]
        intro s hs
        change inner ℝ s (slideProj (F.toFun ⟨_, y.2⟩ 0).1 u 0 z) = 0
        rw [← starProjection_inner_left hA, hker s hs, inner_zero_left]
      refine Submodule.eq_of_le_of_finrank_eq hle ?_
      have hf1 := hG'.finrank_ker_add
      rw [← tangentSpace_eq_ker hG' y.2] at hf1
      have hf2 := Submodule.finrank_add_finrank_orthogonal
        (tangentSpace {y : E | y - (inner ℝ u y - a) • u ∈ M} (y : E))
      have hf3 := (finrank_range_slideProj hP hne 0).trans (F.toFun ⟨_, y.2⟩ 0).2.2
      omega)
    (map_one := fun y => by
      rw [dif_neg (by norm_num : ¬ (((1 : unitInterval) : ℝ)) ≤ 1 / 2)]
      have h1 : (⟨2 * ((1 : unitInterval) : ℝ) - 1, unitInterval.two_mul_sub_one_mem_iff.2
          ⟨(not_le.1 (by norm_num : ¬ (((1 : unitInterval) : ℝ)) ≤ 1 / 2)).le,
            (1 : unitInterval).2.2⟩⟩ : unitInterval) = 1 := Subtype.ext (by norm_num)
      rw [h1]
      exact F.map_one ⟨_, y.2⟩)

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [NormedAddCommGroup E] in
/-- The time `(1 + t) / 2` of the second half of the unit interval. -/
theorem half_add_mem (t : unitInterval) : (1 + (t : ℝ)) / 2 ∈ unitInterval :=
  ⟨by have := t.2.1; positivity, by have := t.2.2; linarith⟩

/-- The second half of the framing of a wall cylinder is the given framing at the projection to
the wall. -/
theorem Framing.wallCylinder_toFun (F : Framing (StableFraming.self _) c M P₀) {u : E}
    (hn : ‖u‖ = 1) (a : ℝ)
    (h : ∀ x ∈ M, inner ℝ u x = a → ∃ w ∈ tangentSpace M x, inner ℝ u w ≠ 0)
    (y : ↥{y : E | y - (inner ℝ u y - a) • u ∈ M}) (t : unitInterval) :
    (F.wallCylinder hn a h).toFun y ⟨(1 + t) / 2, half_add_mem t⟩ =
      F.toFun ⟨(y : E) - (inner ℝ u (y : E) - a) • u, y.2⟩ t := by
  by_cases ht : (1 + (t : ℝ)) / 2 ≤ 1 / 2
  · have h0 : t = 0 := Subtype.ext (le_antisymm (by change (t : ℝ) ≤ 0; linarith) t.2.1)
    subst h0
    refine (dif_pos ht).trans (Subtype.ext ?_)
    change slideProj _ u (2 * ((1 + ((0 : unitInterval) : ℝ)) / 2)) = _
    rw [show (2 : ℝ) * ((1 + ((0 : unitInterval) : ℝ)) / 2) = 1 by simp, slideProj_one]
  · refine (dif_neg ht).trans ?_
    congr 1
    exact Subtype.ext (by change 2 * ((1 + (t : ℝ)) / 2) - 1 = t; ring)

end WallCylinder

end HigherTangle
