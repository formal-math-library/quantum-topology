/-
Neighbourhoods homeomorphic to open subsets of a model space, and charts.
-/
import Canon.Lemmas.TopManifold.UpperHalfSpace
import Canon.Lemmas.TopManifold.BoundaryLastCoordinate

/-!
# Neighbourhoods homeomorphic to open subsets of a model space

A point `x` of a space `X` may be given a local model `H` in two ways: by a homeomorphism from a
neighbourhood of `x`, not necessarily open, onto an open subset of `H`, or by a chart, an open
partial homeomorphism from `X` to `H` whose domain contains `x`.  The two are equivalent.  For
the closed upper half-space `Hⁿ` of `ℝⁿ`, cut out by the last coordinate, the charts are compared
with those of `TopManifold.IsTopologicalManifold`, which use Mathlib's half-space.

## Main results

* `TopManifold.exists_chart_of_nhds_homeomorph`, `TopManifold.exists_nhds_homeomorph_iff`: a
  neighbourhood of a point is homeomorphic to an open subset of `H` exactly when the point lies
  in the domain of an open partial homeomorphism to `H`.
* `TopManifold.exists_upperHalfSpace_chart_of_chart`: a point with a chart into `ℝⁿ` has a chart
  into the closed upper half-space with all values in the open half-space.
* `TopManifold.exists_closedUpperHalfSpace_chart_iff`: a point has a chart with values in the
  closed upper half-space of `ℝⁿ⁺¹` exactly when it has a chart with values in `ℝⁿ⁺¹` or is a
  boundary point in the sense of `TopManifold.boundary`.
* `TopManifold.exists_ne_mem_of_isOpen_closedUpperHalfSpace`: open subsets of the closed upper
  half-space of `ℝⁿ⁺¹` have no isolated points.
* `TopManifold.closedUpperHalfSpaceHalfBall`: the closed upper half-space of `ℝⁿ⁺¹` is
  homeomorphic to its open half-balls centred on the bounding hyperplane.
* `TopManifold.exists_isOpen_homeomorph_euclideanSpace_iff`: a point has an open neighbourhood
  homeomorphic to the whole of `ℝⁿ` exactly when it lies in the domain of a chart to `ℝⁿ`.
* `TopManifold.exists_isOpen_homeomorph_euclideanSpace_or_closedUpperHalfSpace`: a point in the
  domain of a chart with values in the closed upper half-space of `ℝⁿ⁺¹` has an open
  neighbourhood homeomorphic to the whole of `ℝⁿ⁺¹` or to the whole half-space.
-/

open Set Topology Metric

namespace TopManifold

variable {X H : Type*} [TopologicalSpace X] [TopologicalSpace H]

/-- A homeomorphism `e` from a neighbourhood `U` of the point `x` onto an open subset `V` of `H`
restricts, on the interior of `U`, to an open partial homeomorphism from `X` to `H` whose domain
contains `x`. -/
theorem exists_chart_of_nhds_homeomorph {x : X} {U : Set X} (hU : U ∈ 𝓝 x) {V : Set H}
    (hV : IsOpen V) (e : U ≃ₜ V) :
    ∃ Φ : OpenPartialHomeomorph X H, x ∈ Φ.source ∧ Φ.source ⊆ U ∧
      ∀ y (hy : y ∈ U), y ∈ Φ.source → Φ y = e ⟨y, hy⟩ := by
  let s : TopologicalSpace.Opens X := ⟨interior U, isOpen_interior⟩
  have hxs : x ∈ s := mem_interior_iff_mem_nhds.2 hU
  have hs : Nonempty s := ⟨⟨x, hxs⟩⟩
  let f : s → H := fun y => (e (inclusion interior_subset y) : H)
  have hincl : IsOpenEmbedding (inclusion (interior_subset : interior U ⊆ U)) :=
    .of_continuous_injective_isOpenMap (continuous_inclusion _) (inclusion_injective _)
      (isOpen_interior.isOpenMap_inclusion _)
  have hf : IsOpenEmbedding f := (hV.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding).comp hincl
  have hsymm : ∀ y (hy : y ∈ s), (s.openPartialHomeomorphSubtypeCoe hs).symm y = ⟨y, hy⟩ := by
    intro y hy
    apply Subtype.ext
    have h := (s.openPartialHomeomorphSubtypeCoe hs).right_inv
      (x := y) (by rw [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]; exact hy)
    exact h
  have hsrc : ((s.openPartialHomeomorphSubtypeCoe hs).symm.trans
      (hf.toOpenPartialHomeomorph f)).source = s := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target,
      IsOpenEmbedding.toOpenPartialHomeomorph_source, preimage_univ, inter_univ]
  refine ⟨(s.openPartialHomeomorphSubtypeCoe hs).symm.trans (hf.toOpenPartialHomeomorph f),
    ?_, ?_, ?_⟩
  · rw [hsrc]
    exact hxs
  · rw [hsrc]
    exact interior_subset
  · intro y hy hys
    rw [hsrc] at hys
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, hsymm y hys]
    rfl

/-- A neighbourhood of the point `x` is homeomorphic to an open subset of `H` exactly when `x`
lies in the domain of an open partial homeomorphism from `X` to `H`. -/
theorem exists_nhds_homeomorph_iff {x : X} :
    (∃ U ∈ 𝓝 x, ∃ V : Set H, IsOpen V ∧ Nonempty (U ≃ₜ V)) ↔
      ∃ Φ : OpenPartialHomeomorph X H, x ∈ Φ.source := by
  constructor
  · rintro ⟨U, hU, V, hV, ⟨e⟩⟩
    obtain ⟨Φ, hx, -⟩ := exists_chart_of_nhds_homeomorph hU hV e
    exact ⟨Φ, hx⟩
  · rintro ⟨Φ, hx⟩
    exact ⟨Φ.source, Φ.open_source.mem_nhds hx, Φ.target, Φ.open_target,
      ⟨Φ.toHomeomorphSourceTarget⟩⟩

/-- A point in the domain of an open partial homeomorphism to `ℝⁿ` has a chart with values in
the closed upper half-space all of whose values lie in the open half-space: `ℝⁿ` is shrunk into a
ball of the open half-space. -/
theorem exists_upperHalfSpace_chart_of_chart {n : ℕ} {x : X}
    (Ψ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n))) (hx : x ∈ Ψ.source) :
    ∃ Φ : OpenPartialHomeomorph X (ClosedUpperHalfSpace n), x ∈ Φ.source ∧
      ∀ v ∈ Φ.target, ∀ i : Fin n, (i : ℕ) + 1 = n → 0 < v.1 i := by
  let c : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ => (1 : ℝ)
  have hc : c ∈ {z : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, (i : ℕ) + 1 = n → 0 < z i} :=
    fun _ _ => one_pos
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_openUpperHalfSpace n) c hc
  have hmem : ∀ z : EuclideanSpace ℝ (Fin n), OpenPartialHomeomorph.univBall c ε z ∈
      {z : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, (i : ℕ) + 1 = n → 0 < z i} := fun z =>
    hball ((OpenPartialHomeomorph.univBall_target c hε) ▸
      (OpenPartialHomeomorph.univBall c ε).map_source
        ((OpenPartialHomeomorph.univBall_source c ε).symm ▸ mem_univ z))
  refine ⟨(Ψ.trans (OpenPartialHomeomorph.univBall c ε)).trans
    (upperHalfSpaceInteriorChart n).symm, ?_, fun v hv => ?_⟩
  · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source]
    refine ⟨⟨hx, ?_⟩, ?_⟩
    · rw [mem_preimage, OpenPartialHomeomorph.univBall_source]
      exact mem_univ _
    · exact hmem (Ψ x)
  · rw [OpenPartialHomeomorph.trans_target] at hv
    exact hv.1

/-- The closed upper half-space of `ℝⁿ⁺¹`, cut out by the last coordinate, written with the
index `Fin.last n` of that coordinate. -/
noncomputable def closedUpperHalfSpaceLastHomeomorph (n : ℕ) :
    ClosedUpperHalfSpace (n + 1) ≃ₜ {y : EuclideanSpace ℝ (Fin (n + 1)) // 0 ≤ y (Fin.last n)} :=
  (Homeomorph.refl (EuclideanSpace ℝ (Fin (n + 1)))).subtype fun y =>
    ⟨fun h => h (Fin.last n) rfl, fun h i hi => by
      rwa [show i = Fin.last n from Fin.ext (by rw [Fin.val_last]; omega)]⟩

/-- A point has a chart with values in the closed upper half-space of `ℝⁿ⁺¹` exactly when it has
a chart with values in `ℝⁿ⁺¹`, or it is a boundary point in the sense of `TopManifold.boundary`:
it has a chart with values in Mathlib's half-space that sends it to the bounding hyperplane. -/
theorem exists_closedUpperHalfSpace_chart_iff {n : ℕ} {x : X} :
    (∃ Φ : OpenPartialHomeomorph X (ClosedUpperHalfSpace (n + 1)), x ∈ Φ.source) ↔
      (∃ Ψ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin (n + 1))), x ∈ Ψ.source) ∨
        x ∈ boundary (n + 1) X := by
  constructor
  · rintro ⟨Φ, hx⟩
    by_cases h0 : 0 < (Φ x).1 (Fin.last n)
    · refine Or.inl (exists_upperHalfSpace_chart_iff.1 ⟨Φ, hx, fun i hi => ?_⟩)
      rwa [show i = Fin.last n from Fin.ext (by rw [Fin.val_last]; omega)]
    · refine Or.inr (mem_boundary_iff_exists_chart_last.2
        ⟨Φ.transHomeomorph (closedUpperHalfSpaceLastHomeomorph n), hx, ?_⟩)
      exact le_antisymm (not_lt.1 h0) ((Φ x).2 (Fin.last n) rfl)
  · rintro (h | h)
    · obtain ⟨Φ, hx, -⟩ := exists_upperHalfSpace_chart_iff.2 h
      exact ⟨Φ, hx⟩
    · obtain ⟨Φ, hx, -⟩ := mem_boundary_iff_exists_chart_last.1 h
      exact ⟨Φ.transHomeomorph (closedUpperHalfSpaceLastHomeomorph n).symm, hx⟩

/-- An open subset of the closed upper half-space of `ℝⁿ⁺¹` has no isolated point: next to each
of its points it contains another one. -/
theorem exists_ne_mem_of_isOpen_closedUpperHalfSpace {n : ℕ}
    {V : Set (ClosedUpperHalfSpace (n + 1))} (hV : IsOpen V) {v : ClosedUpperHalfSpace (n + 1)}
    (hv : v ∈ V) : ∃ w ∈ V, w ≠ v := by
  let g : ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun t =>
    v.1 + |t| • EuclideanSpace.single (Fin.last n) (1 : ℝ)
  have hlast : ∀ t, g t (Fin.last n) = v.1 (Fin.last n) + |t| := fun t => by
    simp [g]
  have hg : ∀ t, ∀ i : Fin (n + 1), (i : ℕ) + 1 = n + 1 → 0 ≤ g t i := by
    intro t i hi
    rw [show i = Fin.last n from Fin.ext (by rw [Fin.val_last]; omega), hlast]
    exact add_nonneg (v.2 (Fin.last n) rfl) (abs_nonneg t)
  let γ : ℝ → ClosedUpperHalfSpace (n + 1) := fun t => ⟨g t, hg t⟩
  have hγc : Continuous γ :=
    Continuous.subtype_mk (continuous_const.add (continuous_abs.smul continuous_const)) _
  have hγ0 : γ 0 = v := Subtype.ext (by simp [γ, g])
  have hmem : γ ⁻¹' V ∈ 𝓝 (0 : ℝ) :=
    (hV.preimage hγc).mem_nhds (by rw [mem_preimage, hγ0]; exact hv)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hmem
  have ht : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  refine ⟨γ (ε / 2), hball ht, fun h => ?_⟩
  have h1 := congrArg (fun w : ClosedUpperHalfSpace (n + 1) => w.1 (Fin.last n)) h
  simp only [γ] at h1
  rw [hlast, abs_of_pos (half_pos hε)] at h1
  linarith [half_pos hε]

/-- The formula of Mathlib's homeomorphism from `ℝⁿ` onto the ball with centre `c` and radius
`r > 0`. -/
theorem univBall_apply_eq {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r)
    (z : EuclideanSpace ℝ (Fin n)) :
    OpenPartialHomeomorph.univBall c r z = r • ((√(1 + ‖z‖ ^ 2))⁻¹ • z) + c := by
  rw [OpenPartialHomeomorph.univBall, dif_pos hr]
  rfl

/-- Mathlib's homeomorphism from `ℝⁿ` onto the ball with centre `c` preserves the sign of a
coordinate that vanishes at `c`. -/
theorem univBall_apply_nonneg_iff {n : ℕ} {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    {i : Fin n} (hc : c i = 0) (z : EuclideanSpace ℝ (Fin n)) :
    0 ≤ OpenPartialHomeomorph.univBall c r z i ↔ 0 ≤ z i := by
  rw [univBall_apply_eq c hr z]
  have ha : 0 < r * (√(1 + ‖z‖ ^ 2))⁻¹ := mul_pos hr (inv_pos.2 (Real.sqrt_pos.2 (by positivity)))
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hc, add_zero, ← mul_assoc]
  exact ⟨fun h => nonneg_of_mul_nonneg_right h ha, fun h => mul_nonneg ha.le h⟩

/-- The inverse of Mathlib's homeomorphism from `ℝⁿ⁺¹` onto the ball with centre `c` sends the
points of the ball that lie in the closed upper half-space into the closed upper half-space, when
the last coordinate of `c` vanishes. -/
theorem univBall_symm_apply_nonneg {n : ℕ} {c : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ}
    (hr : 0 < r) (hc : c (Fin.last n) = 0) (w : ClosedUpperHalfSpace (n + 1))
    (hw : w.1 ∈ ball c r) (i : Fin (n + 1)) (hi : (i : ℕ) + 1 = n + 1) :
    0 ≤ (OpenPartialHomeomorph.univBall c r).symm w.1 i := by
  have hi' : i = Fin.last n := Fin.ext (by rw [Fin.val_last]; omega)
  subst hi'
  refine (univBall_apply_nonneg_iff hr hc _).1 ?_
  rw [(OpenPartialHomeomorph.univBall c r).right_inv
    (by rw [OpenPartialHomeomorph.univBall_target c hr]; exact hw)]
  exact w.2 _ hi

/-- The closed upper half-space `Hⁿ⁺¹` is homeomorphic to each of its open half-balls centred on
the bounding hyperplane: Mathlib's homeomorphism from `ℝⁿ⁺¹` onto the ball with centre `c` and
radius `r`, restricted to the half-space, is an open partial homeomorphism of `Hⁿ⁺¹` that is
defined everywhere and whose image is the set of the points of `Hⁿ⁺¹` at distance less than `r`
from `c`. -/
noncomputable def closedUpperHalfSpaceHalfBall {n : ℕ} (c : ClosedUpperHalfSpace (n + 1))
    {r : ℝ} (hr : 0 < r) (hc : c.1 (Fin.last n) = 0) :
    OpenPartialHomeomorph (ClosedUpperHalfSpace (n + 1)) (ClosedUpperHalfSpace (n + 1)) where
  toFun z := ⟨OpenPartialHomeomorph.univBall c.1 r z.1, fun i hi => by
    have hi' : i = Fin.last n := Fin.ext (by rw [Fin.val_last]; omega)
    subst hi'
    exact (univBall_apply_nonneg_iff hr hc z.1).2 (z.2 _ hi)⟩
  invFun w := if h : ∀ i : Fin (n + 1), (i : ℕ) + 1 = n + 1 →
      0 ≤ (OpenPartialHomeomorph.univBall c.1 r).symm w.1 i then
    ⟨(OpenPartialHomeomorph.univBall c.1 r).symm w.1, h⟩ else w
  source := univ
  target := {w | w.1 ∈ ball c.1 r}
  map_source' z _ := by
    have h := (OpenPartialHomeomorph.univBall c.1 r).map_source
      (x := z.1) (by rw [OpenPartialHomeomorph.univBall_source]; exact mem_univ _)
    rwa [OpenPartialHomeomorph.univBall_target c.1 hr] at h
  map_target' _ _ := mem_univ _
  left_inv' z _ := by
    have h := (OpenPartialHomeomorph.univBall c.1 r).left_inv
      (x := z.1) (by rw [OpenPartialHomeomorph.univBall_source]; exact mem_univ _)
    have h2 : ∀ i : Fin (n + 1), (i : ℕ) + 1 = n + 1 →
        0 ≤ (OpenPartialHomeomorph.univBall c.1 r).symm
          (OpenPartialHomeomorph.univBall c.1 r z.1) i := by
      rw [h]
      exact z.2
    rw [dif_pos h2]
    exact Subtype.ext h
  right_inv' w hw := by
    rw [dif_pos (univBall_symm_apply_nonneg hr hc w hw)]
    exact Subtype.ext ((OpenPartialHomeomorph.univBall c.1 r).right_inv
      (by rw [OpenPartialHomeomorph.univBall_target c.1 hr]; exact hw))
  open_source := isOpen_univ
  open_target := isOpen_ball.preimage continuous_subtype_val
  continuousOn_toFun := Continuous.continuousOn (Continuous.subtype_mk
    ((OpenPartialHomeomorph.continuous_univBall c.1 r).comp continuous_subtype_val) _)
  continuousOn_invFun := by
    rw [Topology.IsEmbedding.subtypeVal.toIsInducing.continuousOn_iff]
    have hcont : ContinuousOn (fun w : ClosedUpperHalfSpace (n + 1) =>
        (OpenPartialHomeomorph.univBall c.1 r).symm w.1) {w | w.1 ∈ ball c.1 r} :=
      (OpenPartialHomeomorph.continuousOn_univBall_symm c.1 r).comp
        continuous_subtype_val.continuousOn fun _ hw => hw
    refine hcont.congr fun w hw => ?_
    simp only [Function.comp_apply]
    rw [dif_pos (univBall_symm_apply_nonneg hr hc w hw)]

/-- If an open partial homeomorphism `β` from a space `H'` to the model space `H` is defined
everywhere, and its image is contained in the image of the chart `Φ` and contains `Φ x`, then the
point `x` has an open neighbourhood homeomorphic to the whole of `H'`: the preimage under `Φ` of
the image of `β`. -/
theorem exists_isOpen_homeomorph_of_chart {H' : Type*} [TopologicalSpace H'] {x : X}
    (Φ : OpenPartialHomeomorph X H) (β : OpenPartialHomeomorph H' H) (hβ : β.source = univ)
    (hsub : β.target ⊆ Φ.target) (hx : x ∈ Φ.source) (hxβ : Φ x ∈ β.target) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ H') := by
  let Ψ := Φ.trans β.symm
  have hΨt : Ψ.target = univ := by
    rw [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
      OpenPartialHomeomorph.symm_symm, hβ, univ_inter]
    exact eq_univ_of_forall fun y => hsub (β.map_source (hβ ▸ mem_univ y))
  have hxΨ : x ∈ Ψ.source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hx, hxβ⟩
  exact ⟨Ψ.source, Ψ.open_source, hxΨ,
    ⟨Ψ.toHomeomorphSourceTarget.trans ((Homeomorph.setCongr hΨt).trans (Homeomorph.Set.univ _))⟩⟩

/-- A point has an open neighbourhood homeomorphic to the whole of `ℝⁿ` exactly when it lies in
the domain of an open partial homeomorphism to `ℝⁿ`: the preimage of a small ball is such a
neighbourhood. -/
theorem exists_isOpen_homeomorph_euclideanSpace_iff {n : ℕ} {x : X} :
    (∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin n))) ↔
      ∃ Ψ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)), x ∈ Ψ.source := by
  constructor
  · rintro ⟨U, hU, hxU, ⟨e⟩⟩
    obtain ⟨Ψ, hΨ, -⟩ := exists_chart_of_nhds_homeomorph (hU.mem_nhds hxU) isOpen_univ
      (e.trans (Homeomorph.Set.univ _).symm)
    exact ⟨Ψ, hΨ⟩
  · rintro ⟨Ψ, hΨ⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Ψ.open_target (Ψ x) (Ψ.map_source hΨ)
    exact exists_isOpen_homeomorph_of_chart Ψ (OpenPartialHomeomorph.univBall (Ψ x) r)
      (OpenPartialHomeomorph.univBall_source _ _)
      (by rw [OpenPartialHomeomorph.univBall_target _ hr]; exact hball) hΨ
      (by rw [OpenPartialHomeomorph.univBall_target _ hr]; exact mem_ball_self hr)

/-- A point in the domain of a chart with values in the closed upper half-space `Hⁿ⁺¹` has an
open neighbourhood homeomorphic to the whole of `ℝⁿ⁺¹` or to the whole of `Hⁿ⁺¹`: the preimage
of a small ball if the chart sends the point into the open half-space, and the preimage of a
small half-ball if it sends the point to the bounding hyperplane. -/
theorem exists_isOpen_homeomorph_euclideanSpace_or_closedUpperHalfSpace {n : ℕ} {x : X}
    (Φ : OpenPartialHomeomorph X (ClosedUpperHalfSpace (n + 1))) (hx : x ∈ Φ.source) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ (Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin (n + 1))) ∨
      Nonempty (U ≃ₜ ClosedUpperHalfSpace (n + 1))) := by
  by_cases h0 : 0 < (Φ x).1 (Fin.last n)
  · obtain ⟨U, hU, hxU, hUh⟩ := exists_isOpen_homeomorph_euclideanSpace_iff.2
      (exists_upperHalfSpace_chart_iff.1 ⟨Φ, hx, fun i hi => by
        rwa [show i = Fin.last n from Fin.ext (by rw [Fin.val_last]; omega)]⟩)
    exact ⟨U, hU, hxU, Or.inl hUh⟩
  · have h0' : (Φ x).1 (Fin.last n) = 0 :=
      le_antisymm (not_lt.1 h0) ((Φ x).2 (Fin.last n) rfl)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Φ.open_target (Φ x) (Φ.map_source hx)
    obtain ⟨U, hU, hxU, hUh⟩ := exists_isOpen_homeomorph_of_chart Φ
      (closedUpperHalfSpaceHalfBall (Φ x) hr h0') rfl (fun _ hw => hball hw) hx (mem_ball_self hr)
    exact ⟨U, hU, hxU, Or.inr hUh⟩

end TopManifold
