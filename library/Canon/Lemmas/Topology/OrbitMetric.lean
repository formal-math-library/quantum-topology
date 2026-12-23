import Mathlib.Topology.MetricSpace.IsometricSMul
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.ConditionallyCompleteLattice.Group

/-!
# The metric of an orbit space

Let a group `G` act by isometries on a metric space `E` so that every closed ball meets only
finitely many of its translates. Then the orbit space `E / G` is a metric space for the distance
`dist [x] [y] = ⨅ g, dist (g • x) y`, the infimum is attained, and the metric topology is the
quotient topology. If `E` is proper, so is `E / G`; in particular it is complete. If moreover the
action is free, the projection `E → E / G` restricts to an isometry from a small ball around each
point onto the ball of the same radius around its image.

## Main results

* `OrbitMetric.orbitDist`: the distance between two orbits;
* `OrbitMetric.exists_orbitDist_eq`: the infimum is attained;
* `OrbitMetric.quotientMetricSpace`: the metric on the orbit space, inducing the quotient topology;
* `OrbitMetric.image_mk_ball`, `OrbitMetric.image_mk_closedBall`: the projection maps balls onto
  balls;
* `OrbitMetric.properSpace_quotient`, `OrbitMetric.completeSpace_quotient`;
* `OrbitMetric.exists_forall_dist_mk_mk_eq`: the projection of a free action preserves the
  distances between the points of a small ball;
* `OrbitMetric.exists_metricSpace_of_homeomorph`: the same facts for a space homeomorphic to the
  orbit space.

The hypothesis on closed balls is the form of proper discontinuity that suits metric spaces; it
also says that the orbits are discrete and that the infimum defining the distance of two orbits is
a minimum.
-/

open Metric Set

namespace OrbitMetric

variable {G E : Type*} [Group G] [MetricSpace E] [MulAction G E]

/-- The distance between the orbits of two points `x` and `y` under an action of `G`: the
infimum of the distances from the points `g • x` to `y`. -/
noncomputable def orbitDist (G : Type*) {E : Type*} [Group G] [MetricSpace E] [MulAction G E]
    (x y : E) : ℝ :=
  ⨅ g : G, dist (g • x) y

/-- The distances from the translates of `x` to `y` are bounded below. -/
theorem bddBelow_range_dist_smul (x y : E) : BddBelow (range fun g : G => dist (g • x) y) :=
  ⟨0, by rintro _ ⟨g, rfl⟩; exact dist_nonneg⟩

/-- The orbit distance is nonnegative. -/
theorem orbitDist_nonneg (x y : E) : 0 ≤ orbitDist G x y :=
  le_ciInf fun _ => dist_nonneg

/-- The orbit distance is at most the distance from any translate of `x` to `y`. -/
theorem orbitDist_le_dist_smul (g : G) (x y : E) : orbitDist G x y ≤ dist (g • x) y :=
  ciInf_le (bddBelow_range_dist_smul x y) g

/-- The orbit distance is at most the distance. -/
theorem orbitDist_le_dist (x y : E) : orbitDist G x y ≤ dist x y := by
  simpa using orbitDist_le_dist_smul (1 : G) x y

/-- A point has orbit distance zero to itself. -/
theorem orbitDist_self (x : E) : orbitDist G x x = 0 :=
  le_antisymm (by simpa using orbitDist_le_dist (G := G) x x) (orbitDist_nonneg x x)

/-- The orbit distance does not change when the first point is moved in its orbit. -/
theorem orbitDist_smul_left (h : G) (x y : E) : orbitDist G (h • x) y = orbitDist G x y := by
  apply le_antisymm
  · refine le_ciInf fun g => ?_
    have := orbitDist_le_dist_smul (g * h⁻¹) (h • x) y
    rwa [mul_smul, inv_smul_smul] at this
  · refine le_ciInf fun g => ?_
    have := orbitDist_le_dist_smul (g * h) x y
    rwa [mul_smul] at this

/-- If every closed ball meets only finitely many of its translates, the orbit distance is the
distance from some translate of `x` to `y`. -/
theorem exists_orbitDist_eq
    (hfin : ∀ (c : E) (r : ℝ),
      {g : G | ((fun p => g • p) '' closedBall c r ∩ closedBall c r).Nonempty}.Finite)
    (x y : E) : ∃ g : G, orbitDist G x y = dist (g • x) y := by
  have hs : {g : G | dist (g • x) y ≤ dist x y}.Finite := by
    refine (hfin y (dist x y)).subset fun g hg => ⟨g • x, ⟨x, ?_, rfl⟩, ?_⟩
    · exact mem_closedBall.mpr le_rfl
    · exact mem_closedBall.mpr hg
  have hne : {g : G | dist (g • x) y ≤ dist x y}.Nonempty := ⟨1, by simp⟩
  obtain ⟨g₀, hg₀, hmin⟩ := Set.exists_min_image _ (fun g : G => dist (g • x) y) hs hne
  refine ⟨g₀, le_antisymm (orbitDist_le_dist_smul g₀ x y) (le_ciInf fun g => ?_)⟩
  by_cases hg : dist (g • x) y ≤ dist x y
  · exact hmin g hg
  · exact (show dist (g₀ • x) y ≤ dist x y from hg₀).trans (not_le.mp hg).le

/-- If every closed ball meets only finitely many of its translates, two points at orbit distance
zero lie in one orbit. -/
theorem exists_smul_eq_of_orbitDist_eq_zero
    (hfin : ∀ (c : E) (r : ℝ),
      {g : G | ((fun p => g • p) '' closedBall c r ∩ closedBall c r).Nonempty}.Finite)
    {x y : E} (h : orbitDist G x y = 0) : ∃ g : G, g • x = y := by
  obtain ⟨g, hg⟩ := exists_orbitDist_eq hfin x y
  exact ⟨g, dist_eq_zero.mp (hg ▸ h)⟩

/-- For a free action, the translates of a point by the elements other than `1` stay at a positive
distance from it. -/
theorem exists_pos_forall_le_dist_smul
    (hfin : ∀ (c : E) (r : ℝ),
      {g : G | ((fun p => g • p) '' closedBall c r ∩ closedBall c r).Nonempty}.Finite)
    (hfree : ∀ (g : G) (p : E), g • p = p → g = 1) (x : E) :
    ∃ δ > 0, ∀ g : G, g ≠ 1 → δ ≤ dist (g • x) x := by
  have hs : {g : G | g ≠ 1 ∧ dist (g • x) x ≤ 1}.Finite := by
    refine (hfin x 1).subset fun g hg => ⟨g • x, ⟨x, ?_, rfl⟩, ?_⟩
    · exact mem_closedBall_self zero_le_one
    · exact mem_closedBall.mpr hg.2
  rcases {g : G | g ≠ 1 ∧ dist (g • x) x ≤ 1}.eq_empty_or_nonempty with hempty | hne
  · refine ⟨1, one_pos, fun g hg => ?_⟩
    by_contra hlt
    have : g ∈ {g : G | g ≠ 1 ∧ dist (g • x) x ≤ 1} := ⟨hg, (not_le.mp hlt).le⟩
    rw [hempty] at this
    exact this
  · obtain ⟨g₀, hg₀, hmin⟩ := Set.exists_min_image _ (fun g : G => dist (g • x) x) hs hne
    have hpos : 0 < dist (g₀ • x) x :=
      dist_pos.mpr fun h => hg₀.1 (hfree g₀ x h)
    refine ⟨min 1 (dist (g₀ • x) x), lt_min one_pos hpos, fun g hg => ?_⟩
    by_cases hle : dist (g • x) x ≤ 1
    · exact (min_le_right _ _).trans (hmin g ⟨hg, hle⟩)
    · exact (min_le_left _ _).trans (not_le.mp hle).le

variable [IsIsometricSMul G E]

/-- The orbit distance is symmetric. -/
theorem orbitDist_comm (x y : E) : orbitDist G x y = orbitDist G y x := by
  have key : ∀ x y : E, orbitDist G x y ≤ orbitDist G y x := fun x y => by
    refine le_ciInf fun g => ?_
    have := orbitDist_le_dist_smul g⁻¹ x y
    rwa [← dist_smul g, smul_inv_smul, dist_comm] at this
  exact le_antisymm (key x y) (key y x)

/-- The orbit distance does not change when the second point is moved in its orbit. -/
theorem orbitDist_smul_right (h : G) (x y : E) : orbitDist G x (h • y) = orbitDist G x y := by
  rw [orbitDist_comm, orbitDist_smul_left, orbitDist_comm]

/-- The orbit distance satisfies the triangle inequality. -/
theorem orbitDist_triangle (x y z : E) :
    orbitDist G x z ≤ orbitDist G x y + orbitDist G y z := by
  refine le_ciInf_add_ciInf fun g₁ g₂ => ?_
  calc orbitDist G x z ≤ dist ((g₂ * g₁) • x) z := orbitDist_le_dist_smul _ x z
    _ ≤ dist ((g₂ * g₁) • x) (g₂ • y) + dist (g₂ • y) z := dist_triangle _ _ _
    _ = dist (g₁ • x) y + dist (g₂ • y) z := by rw [mul_smul, dist_smul]

/-- The distance on the orbit space: the orbit distance of representatives. -/
noncomputable def quotientDist (G : Type*) {E : Type*} [Group G] [MetricSpace E] [MulAction G E]
    [IsIsometricSMul G E] :
    MulAction.orbitRel.Quotient G E → MulAction.orbitRel.Quotient G E → ℝ :=
  Quotient.lift₂ (orbitDist G) (by
    rintro x₁ y₁ x₂ y₂ ⟨g, rfl⟩ ⟨h, rfl⟩
    rw [orbitDist_smul_left, orbitDist_smul_right])

/-- A set of orbits is open for the quotient topology exactly when it contains a ball of the
orbit distance around each of its points. -/
theorem isOpen_iff_quotientDist (s : Set (MulAction.orbitRel.Quotient G E)) :
    IsOpen s ↔ ∀ q ∈ s, ∃ ε > 0, ∀ q', quotientDist G q q' < ε → q' ∈ s := by
  rw [← isQuotientMap_quotient_mk'.isOpen_preimage, Metric.isOpen_iff]
  constructor
  · intro hs q hq
    induction q using Quotient.inductionOn with
    | _ x =>
      obtain ⟨ε, hε, hball⟩ := hs x hq
      refine ⟨ε, hε, fun q' hq' => ?_⟩
      induction q' using Quotient.inductionOn with
      | _ y =>
        obtain ⟨g, hg⟩ := exists_lt_of_ciInf_lt (show (⨅ g : G, dist (g • x) y) < ε from hq')
        have hmem : g⁻¹ • y ∈ ball x ε := by
          rw [mem_ball, ← dist_smul g, smul_inv_smul, dist_comm]
          exact hg
        have hs' : (Quotient.mk _ (g⁻¹ • y) : MulAction.orbitRel.Quotient G E) ∈ s := hball hmem
        rwa [MulAction.orbitRel.Quotient.quotient_smul_eq] at hs'
  · intro h x hx
    obtain ⟨ε, hε, hε'⟩ := h (Quotient.mk _ x) hx
    refine ⟨ε, hε, fun y hy => hε' (Quotient.mk _ y) ?_⟩
    exact (orbitDist_le_dist x y).trans_lt (mem_ball'.mp hy)

/-- The metric on the orbit space of an isometric action for which every closed ball meets only
finitely many of its translates: the distance of two orbits is the infimum of the distances
between their points. Its topology is the quotient topology. -/
noncomputable abbrev quotientMetricSpace
    (hfin : ∀ (c : E) (r : ℝ),
      {g : G | ((fun p => g • p) '' closedBall c r ∩ closedBall c r).Nonempty}.Finite) :
    MetricSpace (MulAction.orbitRel.Quotient G E) :=
  MetricSpace.ofDistTopology (quotientDist G)
    (fun q => Quotient.inductionOn q fun x => orbitDist_self x)
    (fun q q' => Quotient.inductionOn₂ q q' fun x y => orbitDist_comm x y)
    (fun q q' q'' => Quotient.inductionOn₃ q q' q'' fun x y z => orbitDist_triangle x y z)
    isOpen_iff_quotientDist
    (fun q q' => Quotient.inductionOn₂ q q' fun x y h => by
      obtain ⟨g, rfl⟩ := exists_smul_eq_of_orbitDist_eq_zero hfin (show orbitDist G x y = 0 from h)
      exact MulAction.orbitRel.Quotient.quotient_smul_eq.symm)

section Quotient

variable (hfin : ∀ (c : E) (r : ℝ),
  {g : G | ((fun p => g • p) '' closedBall c r ∩ closedBall c r).Nonempty}.Finite)

include hfin

/-- The distance of two orbits is attained between suitable points of them. -/
theorem exists_dist_mk_mk_eq (x y : E) :
    ∃ g : G, @dist _ (quotientMetricSpace hfin).toDist (Quotient.mk _ x) (Quotient.mk _ y) =
      dist (g • x) y :=
  exists_orbitDist_eq hfin x y

/-- The projection to the orbit space does not increase distances. -/
theorem dist_mk_mk_le (x y : E) :
    @dist _ (quotientMetricSpace hfin).toDist (Quotient.mk _ x) (Quotient.mk _ y) ≤ dist x y :=
  orbitDist_le_dist x y

/-- The projection maps the open ball around `x` onto the open ball of the same radius around
the orbit of `x`. -/
theorem image_mk_ball (x : E) (r : ℝ) :
    Quotient.mk (MulAction.orbitRel G E) '' ball x r =
      @ball _ (quotientMetricSpace hfin).toPseudoMetricSpace (Quotient.mk _ x) r := by
  let _ := quotientMetricSpace hfin
  ext q
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact mem_ball'.mpr ((dist_mk_mk_le hfin x y).trans_lt (mem_ball'.mp hy))
  · intro hq
    induction q using Quotient.inductionOn with
    | _ y =>
      obtain ⟨g, hg⟩ := exists_lt_of_ciInf_lt (show (⨅ g : G, dist (g • x) y) < r from
        mem_ball'.mp hq)
      refine ⟨g⁻¹ • y, ?_, MulAction.orbitRel.Quotient.quotient_smul_eq⟩
      rw [mem_ball, ← dist_smul g, smul_inv_smul, dist_comm]
      exact hg

/-- The projection maps the closed ball around `x` onto the closed ball of the same radius around
the orbit of `x`. -/
theorem image_mk_closedBall (x : E) (r : ℝ) :
    Quotient.mk (MulAction.orbitRel G E) '' closedBall x r =
      @closedBall _ (quotientMetricSpace hfin).toPseudoMetricSpace (Quotient.mk _ x) r := by
  let _ := quotientMetricSpace hfin
  ext q
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact mem_closedBall'.mpr ((dist_mk_mk_le hfin x y).trans (mem_closedBall'.mp hy))
  · intro hq
    induction q using Quotient.inductionOn with
    | _ y =>
      obtain ⟨g, hg⟩ := exists_dist_mk_mk_eq hfin x y
      refine ⟨g⁻¹ • y, ?_, MulAction.orbitRel.Quotient.quotient_smul_eq⟩
      rw [mem_closedBall, ← dist_smul g, smul_inv_smul, dist_comm, ← hg]
      exact mem_closedBall'.mp hq

/-- The orbit space of a proper metric space is proper. -/
theorem properSpace_quotient [ProperSpace E] :
    @ProperSpace _ (quotientMetricSpace hfin).toPseudoMetricSpace := by
  let _ := quotientMetricSpace hfin
  refine ⟨fun q r => ?_⟩
  induction q using Quotient.inductionOn with
  | _ x =>
    have h : IsCompact (Quotient.mk (MulAction.orbitRel G E) '' closedBall x r) :=
      (isCompact_closedBall x r).image continuous_quotient_mk'
    rwa [image_mk_closedBall hfin] at h

/-- The orbit space of a proper metric space is complete. -/
theorem completeSpace_quotient [ProperSpace E] :
    @CompleteSpace _ (quotientMetricSpace hfin).toUniformSpace := by
  let _ := quotientMetricSpace hfin
  have := properSpace_quotient hfin
  infer_instance

/-- For a free action, the projection to the orbit space preserves the distances between the points
of a small ball around any given point. -/
theorem exists_forall_dist_mk_mk_eq (hfree : ∀ (g : G) (p : E), g • p = p → g = 1) (x : E) :
    ∃ r > 0, ∀ y ∈ ball x r, ∀ z ∈ ball x r,
      @dist _ (quotientMetricSpace hfin).toDist (Quotient.mk _ y) (Quotient.mk _ z) = dist y z := by
  obtain ⟨δ, hδ, hδ'⟩ := exists_pos_forall_le_dist_smul hfin hfree x
  refine ⟨δ / 4, by positivity, fun y hy z hz => ?_⟩
  refine le_antisymm (dist_mk_mk_le hfin y z) (le_ciInf fun g => ?_)
  by_cases hg : g = 1
  · simp [hg]
  · have h1 : δ ≤ dist (g • x) x := hδ' g hg
    have h2 : dist (g • x) x ≤ dist (g • x) (g • y) + dist (g • y) z + dist z x :=
      dist_triangle4 _ _ _ _
    have h3 : dist (g • x) (g • y) = dist x y := dist_smul g x y
    have h4 : dist y z ≤ dist y x + dist x z := dist_triangle _ _ _
    have hy' : dist y x < δ / 4 := mem_ball.mp hy
    have hz' : dist z x < δ / 4 := mem_ball.mp hz
    rw [dist_comm x y] at h3
    rw [dist_comm x z] at h4
    linarith

/-- A space `X` that is homeomorphic to the orbit space of a free isometric action on a proper
metric space `E`, for which every closed ball meets only finitely many of its translates, carries
a metric with these properties: it induces the topology of `X`; its closed balls are compact, so
it is complete; the distance between the images of two points of `E` is the infimum of the
distances from the translates of the first point to the second; and the projection `E → X`
restricts, near each point `p`, to a distance-preserving map from a ball around `p` onto the ball
of the same radius around the image of `p`. -/
theorem exists_metricSpace_of_homeomorph [ProperSpace E]
    (hfree : ∀ (g : G) (p : E), g • p = p → g = 1) {X : Type*} [TopologicalSpace X]
    (h : X ≃ₜ MulAction.orbitRel.Quotient G E) :
    ∃ m : MetricSpace X, m.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace X› ∧
      @ProperSpace X m.toPseudoMetricSpace ∧ @CompleteSpace X m.toUniformSpace ∧
      (∀ p q : E, @dist X m.toDist (h.symm (Quotient.mk _ p)) (h.symm (Quotient.mk _ q)) =
        ⨅ g : G, dist (g • p) q) ∧
      ∀ p : E, ∃ r > 0,
        (∀ q ∈ ball p r, ∀ q' ∈ ball p r,
          @dist X m.toDist (h.symm (Quotient.mk _ q)) (h.symm (Quotient.mk _ q')) = dist q q') ∧
        (fun q => h.symm (Quotient.mk _ q)) '' ball p r =
          @ball X m.toPseudoMetricSpace (h.symm (Quotient.mk _ p)) r := by
  let mQ := quotientMetricSpace hfin
  have hproper : ProperSpace (MulAction.orbitRel.Quotient G E) := properSpace_quotient hfin
  let m : MetricSpace X := h.isEmbedding.comapMetricSpace h
  have hdist : ∀ p q : E, dist (h.symm (Quotient.mk _ p)) (h.symm (Quotient.mk _ q)) =
      ⨅ g : G, dist (g • p) q := fun p q => by
    change quotientDist G (h (h.symm (Quotient.mk _ p))) (h (h.symm (Quotient.mk _ q))) = _
    rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
    rfl
  have hpropX : ProperSpace X :=
    ⟨fun x r => h.isCompact_preimage.mpr (isCompact_closedBall (h x) r)⟩
  refine ⟨m, rfl, hpropX, inferInstance, hdist, fun p => ?_⟩
  obtain ⟨r, hr, hr'⟩ := exists_forall_dist_mk_mk_eq hfin hfree p
  refine ⟨r, hr, fun q hq q' hq' => (hdist q q').trans (hr' q hq q' hq'), ?_⟩
  rw [← image_image, image_mk_ball hfin, Homeomorph.image_symm]
  ext x
  have hx : dist x (h.symm (Quotient.mk _ p)) = dist (h x) (Quotient.mk _ p) := by
    change dist (h x) (h (h.symm (Quotient.mk _ p))) = _
    rw [Homeomorph.apply_symm_apply]
  rw [mem_preimage, mem_ball, mem_ball, hx]

end Quotient

end OrbitMetric
