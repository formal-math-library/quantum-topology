/-
A marked surface as the glueing of itself, with one more point, and a sphere.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.CapModel
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveGlueing.Classes
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveGlueing.Data
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.SingularCohomology.One
import Canon.Bordism.MarkedSurfaceUnion

/-!
# Capping a marked point

A coordinate disc of a marked surface which misses the marked points gives the surface one more
marked point, at its centre, and exhibits the surface as the glueing of that and the standard
sphere with one point: the collapse squashes the unit circle and opens the inside onto the sphere.
The squash is homotopic to the identity, so the induced Lagrangian subgroup is the given one.

## Main definitions and results

* `FarTopology.ConformalBlocks.CapChart`: the disc; `CapChart.base`, `CapChart.point`: the
  surface with one more point; `CapChart.collapse`: the collapse.
* `FarTopology.ConformalBlocks.CapChart.exists_glueing`: the glueing data.
-/

open Set Function Filter Metric AlgebraicTopology
open Manifold BordismB BordismB.MarkedSurface
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace FarTopology.ConformalBlocks

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- **A disc at which a marked surface can be capped.** -/
structure CapChart (X : MarkedSurface) where
  /-- The coordinates. -/
  toFun : E2 → X.surface.carrier
  /-- They are smooth coordinates. -/
  isLocalDiffeomorphAt : ∀ x ∈ ball (0 : E2) 4, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ toFun x
  /-- They are embedded. -/
  injOn : InjOn toFun (ball 0 4)
  /-- They reverse the standard orientation of the plane. -/
  preservesAt : ∀ x ∈ ball (0 : E2) 4,
    (-Orientation.euclidean 2).PreservesAt X.surface.orientation toFun x
  /-- They miss the marked points. -/
  notMem_points : ∀ x ∈ ball (0 : E2) 4, toFun x ∉ X.points

namespace CapChart

variable {X : MarkedSurface} (φ : CapChart X) (κ : CapModel)

/-- The surface with the centre of the disc for one more marked point. -/
def base : MarkedSurface where
  surface := X.surface
  points := by classical exact insert (φ.toFun 0) X.points
  ray p := by
    classical
    exact if h : (p : X.surface.carrier) ∈ X.points then X.ray ⟨p, h⟩ else
      Module.Ray.map (((φ.isLocalDiffeomorphAt 0 (mem_ball_self (by norm_num))
        ).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv) (planeRay 0)
  lagrangian := X.lagrangian
  isIntegralLagrangian := X.isIntegralLagrangian

/-- The added point. -/
def point : φ.base.points :=
  ⟨φ.toFun 0, by classical exact Finset.mem_insert_self _ _⟩

theorem mem_base_points {x : X.surface.carrier} :
    x ∈ φ.base.points ↔ x = φ.toFun 0 ∨ x ∈ X.points := by
  classical exact Finset.mem_insert

theorem base_ray_of_mem {x : φ.base.points} (h : x.1 ∈ X.points) :
    φ.base.ray x = X.ray ⟨x.1, h⟩ := by
  classical exact dif_pos h

/-- The collapse: the squash outside the unit circle, the circle to the centre, the opening
inside. -/
def collapse (y : X.surface.carrier) : (φ.base.union (standardSphere 1)).surface.carrier := by
  classical
  exact if y ∈ φ.toFun '' ball 0 4 then
      let x := invFunOn φ.toFun (ball 0 4) y
      if 1 < ‖x‖ then Sum.inl (φ.toFun (κ.squash x))
      else if ‖x‖ = 1 then Sum.inl (φ.toFun 0) else Sum.inr (κ.opening x)
    else Sum.inl y

theorem collapse_of_notMem {y : X.surface.carrier} (hy : y ∉ φ.toFun '' ball 0 4) :
    φ.collapse κ y = Sum.inl y := by
  classical exact if_neg hy

theorem collapse_of_one_lt {x : E2} (hx : ‖x‖ < 4) (h : 1 < ‖x‖) :
    φ.collapse κ (φ.toFun x) = Sum.inl (φ.toFun (κ.squash x)) := by
  classical
  refine (if_pos (mem_image_of_mem _ (mem_ball_zero_iff.2 hx))).trans ?_
  rw [φ.injOn.leftInvOn_invFunOn (mem_ball_zero_iff.2 hx)]
  exact if_pos h

theorem collapse_of_eq_one {x : E2} (h : ‖x‖ = 1) :
    φ.collapse κ (φ.toFun x) = Sum.inl (φ.toFun 0) := by
  classical
  have hx : x ∈ ball (0 : E2) 4 := mem_ball_zero_iff.2 (by rw [h]; norm_num)
  refine (if_pos (mem_image_of_mem _ hx)).trans ?_
  rw [φ.injOn.leftInvOn_invFunOn hx]
  exact (if_neg h.le.not_gt).trans (if_pos h)

theorem collapse_of_lt_one {x : E2} (h : ‖x‖ < 1) :
    φ.collapse κ (φ.toFun x) = Sum.inr (κ.opening x) := by
  classical
  have hx : x ∈ ball (0 : E2) 4 := mem_ball_zero_iff.2 (h.trans (by norm_num))
  refine (if_pos (mem_image_of_mem _ hx)).trans ?_
  rw [φ.injOn.leftInvOn_invFunOn hx]
  exact (if_neg h.not_gt).trans (if_neg h.ne)

theorem collapse_of_notMem_closedBall {y : X.surface.carrier}
    (hy : y ∉ φ.toFun '' closedBall 0 3) : φ.collapse κ y = Sum.inl y := by
  by_cases h : y ∈ φ.toFun '' ball 0 4
  · obtain ⟨x, hx, rfl⟩ := h
    have h3 : 3 < ‖x‖ := not_le.1 fun h => hy ⟨x, mem_closedBall_zero_iff.2 h, rfl⟩
    rw [φ.collapse_of_one_lt κ (mem_ball_zero_iff.1 hx) (by linarith), κ.squash_eq x h3.le]
  · exact φ.collapse_of_notMem κ h

/-- The two discs at the centres. -/
private def discs : Bool → E2 → (φ.base.union (standardSphere 1)).surface.carrier
  | true => Sum.inl ∘ φ.toFun
  | false => Sum.inr ∘ κ.disc

private theorem isClosed_image {r : ℝ} (hr : r < 4) : IsClosed (φ.toFun '' closedBall 0 r) :=
  ((isCompact_closedBall _ _).image_of_continuousOn fun x hx =>
    (φ.isLocalDiffeomorphAt x (closedBall_subset_ball hr hx)
      ).contMDiffAt.continuousAt.continuousWithinAt).isClosed

private theorem isCutAlong :
    CurveGlueing.IsCutAlong X.surface.orientation φ.toFun
      (φ.base.union (standardSphere 1)).surface.orientation (φ.discs κ) 4
      (min κ.width (Real.log 4)) (φ.collapse κ) := by
  classical
  have hK : ∀ {x : E2}, ‖x‖ < 4 → 1 < ‖x‖ → κ.squash x ∈ ball (0 : E2) 4 := fun hx h =>
    mem_ball_zero_iff.2 (κ.norm_squash_lt _ h hx)
  have hoff : ∀ {x : E2}, x ∈ ball (0 : E2) 4 → φ.toFun x ∉ φ.toFun '' sphere 0 1 → ‖x‖ ≠ 1 :=
    fun {x} _ hy h => hy ⟨x, mem_sphere_zero_iff_norm.2 h, rfl⟩
  have hside : ∀ {y}, y ∉ φ.toFun '' sphere 0 1 →
      (∃ x, ‖x‖ < 1 ∧ φ.toFun x = y) ∨ (∃ x, 1 < ‖x‖ ∧ ‖x‖ < 4 ∧ φ.toFun x = y) ∨
        y ∉ φ.toFun '' ball 0 4 := fun {y} hy => by
    by_cases h : y ∈ φ.toFun '' ball 0 4
    · obtain ⟨x, hx, rfl⟩ := h
      rcases (hoff hx hy).lt_or_gt with h | h
      · exact Or.inl ⟨x, h, rfl⟩
      · exact Or.inr (Or.inl ⟨x, h, mem_ball_zero_iff.1 hx, rfl⟩)
    · exact Or.inr (Or.inr h)
  have hmain : ∀ y ∉ φ.toFun '' sphere 0 1,
      IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (φ.collapse κ) y ∧
        X.surface.orientation.PreservesAt
          (φ.base.union (standardSphere 1)).surface.orientation (φ.collapse κ) y := by
    intro y hy
    by_cases hy3 : y ∈ φ.toFun '' closedBall 0 3
    swap
    · have hev : φ.collapse κ =ᶠ[𝓝 y] Sum.inl := eventually_of_mem
        ((φ.isClosed_image (by norm_num)).isOpen_compl.mem_nhds hy3)
        fun z hz => φ.collapse_of_notMem_closedBall κ hz
      exact ⟨Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (isLocalDiffeomorphAt_inl y)
          hev.symm,
        (Orientation.preserves_inl X.surface.orientation (standardSphere 1).surface.orientation y
          ).congr_of_eventuallyEq hev.symm⟩
    obtain ⟨x, hx, rfl⟩ := hy3
    have hx4 : x ∈ ball (0 : E2) 4 := closedBall_subset_ball (by norm_num) hx
    have hφ := φ.isLocalDiffeomorphAt x hx4
    suffices hg : ∃ g, φ.collapse κ ∘ φ.toFun =ᶠ[𝓝 x] g ∧
        IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ g x ∧ (-Orientation.euclidean 2).PreservesAt
          (φ.base.union (standardSphere 1)).surface.orientation g x by
      obtain ⟨g, he, hl, ho⟩ := hg
      have hl' : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (φ.collapse κ) (φ.toFun x) :=
        Manifold.isLocalDiffeomorphAt_of_comp_right hφ
          (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq hl he.symm)
      exact ⟨hl', (φ.preservesAt x hx4).of_comp_right (ho.congr_of_eventuallyEq he.symm)
        (hl'.mdifferentiableAt (by simp)) (hφ.mdifferentiableAt (by simp))⟩
    rcases (hoff hx4 hy).lt_or_gt with h | h
    · refine ⟨Sum.inr ∘ κ.opening, ?_,
        (κ.isLocalDiffeomorphAt_opening x (mem_ball_zero_iff.2 h)).comp (𝓡 2) _
          (isLocalDiffeomorphAt_inr _),
        (Orientation.preservesAt_inr_comp_iff X.surface.orientation _ _ _ _).2
          (κ.preservesAt_opening x (mem_ball_zero_iff.2 h))⟩
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h : x ∈ ball (0 : E2) 1)]
        with z hz using φ.collapse_of_lt_one κ (mem_ball_zero_iff.1 hz)
    · have hKx := hK (mem_ball_zero_iff.1 hx4) h
      refine ⟨Sum.inl ∘ (φ.toFun ∘ κ.squash), ?_,
        (((κ.isLocalDiffeomorphAt_squash x h).comp (𝓡 2) _
          (φ.isLocalDiffeomorphAt _ hKx)).comp (𝓡 2) _ (isLocalDiffeomorphAt_inl _)),
        (Orientation.preservesAt_inl_comp_iff X.surface.orientation _ _ _ _).2
          ((φ.preservesAt _ hKx).comp (κ.preservesAt_squash x h)
            ((φ.isLocalDiffeomorphAt _ hKx).mdifferentiableAt (by simp))
            ((κ.isLocalDiffeomorphAt_squash x h).mdifferentiableAt (by simp)))⟩
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h,
        isOpen_ball.mem_nhds hx4] with z hz hz4
        using φ.collapse_of_one_lt κ (mem_ball_zero_iff.1 hz4) hz
  refine ⟨by norm_num, lt_min κ.width_pos (Real.log_pos (by norm_num)), ?_, ?_, ?_, ?_, ?_,
    fun y hy => (hmain y hy).1, fun y hy => (hmain y hy).2, ?_, ?_⟩
  · rintro (_ | _) x hx
    · exact (κ.isLocalDiffeomorphAt_disc x).comp (𝓡 2) _ (isLocalDiffeomorphAt_inr _)
    · exact (φ.isLocalDiffeomorphAt x hx).comp (𝓡 2) _ (isLocalDiffeomorphAt_inl _)
  · rintro ⟨_ | _, x⟩ ⟨-, hx⟩ ⟨_ | _, y⟩ ⟨-, hy⟩ h
    · exact Prod.ext rfl (κ.injective_disc (Sum.inr_injective h))
    · exact absurd h Sum.inr_ne_inl
    · exact absurd h Sum.inl_ne_inr
    · exact Prod.ext rfl (φ.injOn hx hy (Sum.inl_injective h))
  · obtain ⟨w, hw⟩ : ∃ w, Orientation.ofModel (𝓡 2) w = -Orientation.euclidean 2 :=
      ⟨_, (Orientation.neg_ofModel _).symm⟩
    refine ⟨w, fun x hx => hw ▸ ⟨(Orientation.preservesAt_inl_comp_iff X.surface.orientation _ _
      _ _).2 (φ.preservesAt x hx), ?_⟩⟩
    show (-Orientation.euclidean 2).PreservesAt
      (-(X.surface.orientation.sum (standardSphere 1).surface.orientation)) (Sum.inr ∘ κ.disc) x
    rw [Orientation.neg_sum]
    exact (Orientation.preservesAt_inr_comp_iff (-X.surface.orientation) _ _ _ _).2
      (κ.preservesAt_disc x)
  · rintro _ ⟨x, hx, rfl⟩
    exact φ.collapse_of_eq_one κ (mem_sphere_zero_iff_norm.1 hx)
  · refine ⟨fun y hy => ?_, fun y hy z hz h => ?_, fun w hw => ?_⟩
    · rintro (h | h) <;> change φ.collapse κ y = _ at h
      · rcases hside hy with ⟨x, h1, rfl⟩ | ⟨x, h1, h4, rfl⟩ | hn
        · rw [φ.collapse_of_lt_one κ h1] at h
          exact Sum.inr_ne_inl h
        · rw [φ.collapse_of_one_lt κ h4 h1] at h
          exact κ.bijOn_squash.mapsTo h1
            (φ.injOn (hK h4 h1) (mem_ball_self (by norm_num)) (Sum.inl_injective h))
        · rw [φ.collapse_of_notMem κ hn] at h
          exact hn ⟨0, mem_ball_self (by norm_num), (Sum.inl_injective h).symm⟩
      · rcases hside hy with ⟨x, h1, rfl⟩ | ⟨x, h1, h4, rfl⟩ | hn
        · rw [φ.collapse_of_lt_one κ h1] at h
          exact κ.bijOn_opening.mapsTo (mem_ball_zero_iff.2 h1)
            ((Sum.inr_injective h).trans κ.disc_zero)
        · rw [φ.collapse_of_one_lt κ h4 h1] at h
          exact Sum.inl_ne_inr h
        · rw [φ.collapse_of_notMem κ hn] at h
          exact Sum.inl_ne_inr h
    · rcases hside hy with ⟨x, h1, rfl⟩ | ⟨x, h1, h4, rfl⟩ | hn <;>
        rcases hside hz with ⟨x', h1', rfl⟩ | ⟨x', h1', h4', rfl⟩ | hn'
      · rw [φ.collapse_of_lt_one κ h1, φ.collapse_of_lt_one κ h1'] at h
        rw [κ.bijOn_opening.injOn (mem_ball_zero_iff.2 h1) (mem_ball_zero_iff.2 h1')
          (Sum.inr_injective h)]
      · rw [φ.collapse_of_lt_one κ h1, φ.collapse_of_one_lt κ h4' h1'] at h
        exact absurd h Sum.inr_ne_inl
      · rw [φ.collapse_of_lt_one κ h1, φ.collapse_of_notMem κ hn'] at h
        exact absurd h Sum.inr_ne_inl
      · rw [φ.collapse_of_one_lt κ h4 h1, φ.collapse_of_lt_one κ h1'] at h
        exact absurd h Sum.inl_ne_inr
      · rw [φ.collapse_of_one_lt κ h4 h1, φ.collapse_of_one_lt κ h4' h1'] at h
        rw [κ.bijOn_squash.injOn h1 h1' (φ.injOn (hK h4 h1) (hK h4' h1') (Sum.inl_injective h))]
      · rw [φ.collapse_of_one_lt κ h4 h1, φ.collapse_of_notMem κ hn'] at h
        exact absurd ⟨_, hK h4 h1, Sum.inl_injective h⟩ hn'
      · rw [φ.collapse_of_notMem κ hn, φ.collapse_of_lt_one κ h1'] at h
        exact absurd h Sum.inl_ne_inr
      · rw [φ.collapse_of_notMem κ hn, φ.collapse_of_one_lt κ h4' h1'] at h
        exact absurd ⟨_, hK h4' h1', (Sum.inl_injective h).symm⟩ hn
      · rw [φ.collapse_of_notMem κ hn, φ.collapse_of_notMem κ hn'] at h
        exact Sum.inl_injective h
    · rcases w with a | b
      · by_cases ha : a ∈ φ.toFun '' ball 0 4
        · obtain ⟨v, hv, rfl⟩ := ha
          obtain ⟨x, hx, rfl⟩ := κ.bijOn_squash.surjOn (show v ∈ ({0}ᶜ : Set E2) from
            fun h => hw (Or.inl (by rw [mem_singleton_iff.1 h]; rfl)))
          have hx4 : ‖x‖ < 4 := not_le.1 fun h => by
            rw [κ.squash_eq x (by linarith)] at hv
            exact h.not_gt (mem_ball_zero_iff.1 hv)
          refine ⟨φ.toFun x, ?_, φ.collapse_of_one_lt κ hx4 hx⟩
          rintro ⟨z, hz, he⟩
          have hz4 : z ∈ ball (0 : E2) 4 := sphere_subset_closedBall.trans
            (closedBall_subset_ball (by norm_num)) hz
          rw [φ.injOn hz4 (mem_ball_zero_iff.2 hx4) he, mem_sphere_zero_iff_norm] at hz
          exact hx.ne' hz
        · exact ⟨a, fun ⟨z, hz, he⟩ => ha ⟨z, sphere_subset_closedBall.trans
            (closedBall_subset_ball (by norm_num)) hz, he⟩, φ.collapse_of_notMem κ ha⟩
      · obtain ⟨x, hx, rfl⟩ := κ.bijOn_opening.surjOn (show b ∈ ({standardPoint 1 0}ᶜ : Set _)
          from fun h => hw (Or.inr (by rw [mem_singleton_iff.1 h, ← κ.disc_zero]; rfl)))
        refine ⟨φ.toFun x, ?_, φ.collapse_of_lt_one κ (mem_ball_zero_iff.1 hx)⟩
        rintro ⟨z, hz, he⟩
        have hz4 : z ∈ ball (0 : E2) 4 := sphere_subset_closedBall.trans
          (closedBall_subset_ball (by norm_num)) hz
        rw [φ.injOn hz4 (ball_subset_ball (by norm_num) hx) he, mem_sphere_zero_iff_norm] at hz
        exact (mem_ball_zero_iff.1 hx).ne hz
  · intro r θ hr hr'
    obtain ⟨h1, h2⟩ := lt_min_iff.1 hr'
    have hn : ‖polar (Real.exp r) θ‖ = Real.exp r := CurveGlueing.norm_polar (Real.exp_pos r).le θ
    rw [φ.collapse_of_one_lt κ (hn.trans_lt ((Real.lt_log_iff_exp_lt (by norm_num)).1 h2))
      ((Real.one_lt_exp_iff.2 hr).trans_eq hn.symm), κ.squash_polar r θ hr h1]
    rfl
  · intro r θ hr hr'
    have hn : ‖polar (Real.exp r) θ‖ = Real.exp r := CurveGlueing.norm_polar (Real.exp_pos r).le θ
    rw [φ.collapse_of_lt_one κ (hn.trans_lt (Real.exp_lt_one_iff.2 hr')),
      κ.opening_polar r θ (lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hr) hr']
    rfl

/-- The disc carries the first direction to the ray of the added point. -/
theorem ray_point :
    φ.base.ray φ.point = Module.Ray.map (((φ.isLocalDiffeomorphAt 0
      (mem_ball_self (by norm_num))).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv)
        (planeRay 0) := by
  classical exact dif_neg (φ.notMem_points 0 (mem_ball_self (by norm_num)))

/-- The collapse followed by the fold of the sphere onto the centre is homotopic to the
identity. -/
private theorem homotopic_squash (g : C(X.surface.carrier, X.surface.carrier))
    (hg : ∀ y, g y = Sum.elim id (fun _ => φ.toFun 0) (φ.collapse κ y)) :
    g.Homotopic (ContinuousMap.id _) := by
  classical
  let f : ball (0 : E2) 4 → X.surface.carrier := fun x => φ.toFun x
  have hf : Topology.IsOpenEmbedding f := .of_continuous_injective_isOpenMap
    (continuous_iff_continuousAt.2 fun x =>
      (φ.isLocalDiffeomorphAt x x.2).contMDiffAt.continuousAt.comp
        continuous_subtype_val.continuousAt)
    (fun x y h => Subtype.ext (φ.injOn x.2 y.2 h)) <| isOpenMap_iff_nhds_le.2 fun x => by
      obtain ⟨Φ, hxΦ, hΦ⟩ := φ.isLocalDiffeomorphAt x x.2
      rw [show f = φ.toFun ∘ (Subtype.val : ball (0 : E2) 4 → E2) from rfl, ← Filter.map_map,
        isOpen_ball.isOpenEmbedding_subtypeVal.map_nhds_eq,
        Filter.map_congr (eventually_of_mem (Φ.open_source.mem_nhds hxΦ) hΦ), comp_apply, hΦ hxΦ]
      exact (Φ.toOpenPartialHomeomorph.map_nhds_eq hxΦ).ge
  let S : E2 → E2 := fun x => if 1 < ‖x‖ then κ.squash x else 0
  have hS : ∀ x : ball (0 : E2) 4, S x ∈ ball (0 : E2) 4 ∧ φ.toFun (S x) = g (f x) := fun x => by
    rw [hg]
    rcases lt_trichotomy ‖(x : E2)‖ 1 with h | h | h
    · rw [φ.collapse_of_lt_one κ h]
      simp [S, h.not_gt]
      rfl
    · rw [φ.collapse_of_eq_one κ h]
      simp [S, h]
    · rw [φ.collapse_of_one_lt κ (mem_ball_zero_iff.1 x.2) h]
      simp only [S, if_pos h, Sum.elim_inl, id, mem_ball_zero_iff, and_true]
      exact κ.norm_squash_lt _ h (mem_ball_zero_iff.1 x.2)
  let S' : ball (0 : E2) 4 → ball (0 : E2) 4 := fun x => ⟨S x, (hS x).1⟩
  have hS' : Continuous S' := hf.isEmbedding.continuous_iff.2 <| by
    rw [show f ∘ S' = g ∘ f from funext fun x => (hS x).2]
    exact g.continuous.comp hf.continuous
  let h : I × X.surface.carrier → X.surface.carrier := fun p =>
    if p.2 ∈ φ.toFun '' ball 0 4 then
      φ.toFun ((1 - (p.1 : ℝ)) • S (invFunOn φ.toFun (ball 0 4) p.2) +
        (p.1 : ℝ) • invFunOn φ.toFun (ball 0 4) p.2)
    else p.2
  have hh : ∀ t (x : ball (0 : E2) 4),
      h (t, f x) = φ.toFun ((1 - (t : ℝ)) • S x + (t : ℝ) • (x : E2)) := fun t x => by
    refine (if_pos (mem_image_of_mem _ x.2)).trans ?_
    rw [φ.injOn.leftInvOn_invFunOn x.2]
  have hfix : ∀ t, ∀ y ∉ φ.toFun '' closedBall 0 3, h (t, y) = y := fun t y hy => by
    by_cases hy4 : y ∈ φ.toFun '' ball 0 4
    · obtain ⟨x, hx, rfl⟩ := hy4
      have h3 : 3 < ‖x‖ := not_le.1 fun h => hy ⟨x, mem_closedBall_zero_iff.2 h, rfl⟩
      refine (hh t ⟨x, hx⟩).trans ?_
      simp [S, show 1 < ‖x‖ by linarith, κ.squash_eq x h3.le, ← add_smul]
    · exact if_neg hy4
  have hlin : ∀ t : I, ∀ x : ball (0 : E2) 4,
      (1 - (t : ℝ)) • S x + (t : ℝ) • (x : E2) ∈ ball (0 : E2) 4 := fun t x =>
    convex_ball _ _ (hS x).1 x.2 (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _)
  have hcont : Continuous h := continuous_iff_continuousAt.2 fun ⟨t, y⟩ => by
    by_cases hy : y ∈ φ.toFun '' closedBall 0 3
    · obtain ⟨x, hx, rfl⟩ := hy
      let x' : ball (0 : E2) 4 := ⟨x, closedBall_subset_ball (by norm_num) hx⟩
      refine ((Topology.IsOpenEmbedding.id.prodMap hf).continuousAt_iff
        (f := Prod.map id f) (x := (t, x'))).1 ?_
      rw [show h ∘ Prod.map id f = fun p : I × ball (0 : E2) 4 =>
        f ⟨_, hlin p.1 p.2⟩ from funext fun p => hh p.1 p.2]
      refine (hf.continuous.comp (Continuous.subtype_mk ?_ _)).continuousAt
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        ((continuous_subtype_val.comp hS').comp continuous_snd)).add
          ((continuous_subtype_val.comp continuous_fst).smul
            (continuous_subtype_val.comp continuous_snd))
    · refine continuousAt_snd.congr (eventually_of_mem
        (((φ.isClosed_image (by norm_num)).isOpen_compl.preimage continuous_snd).mem_nhds
          (x := (t, y)) hy) fun p hp => (hfix p.1 p.2 hp).symm)
  refine ⟨{ toFun := h, continuous_toFun := hcont
            map_zero_left := fun y => ?_, map_one_left := fun y => ?_ }⟩ <;>
    by_cases hy : y ∈ φ.toFun '' ball 0 4
  · obtain ⟨x, hx, rfl⟩ := hy
    refine (hh 0 ⟨x, hx⟩).trans ?_
    simpa using (hS ⟨x, hx⟩).2
  · refine (if_neg hy).trans ?_
    rw [hg, φ.collapse_of_notMem κ hy]
    rfl
  · obtain ⟨x, hx, rfl⟩ := hy
    refine (hh 1 ⟨x, hx⟩).trans ?_
    simp
  · exact if_neg hy

/-- **A marked surface is the glueing of itself with one more point and the sphere which caps
it.** -/
theorem exists_glueing :
    ∃ (c : Module.RaySpace (TangentSpace (𝓡 2) (φ.base.sumInl (standardSphere 1) φ.point :
          (φ.base.union (standardSphere 1)).surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2)
          (φ.base.sumInr (standardSphere 1) (standardNumbering 1 0) :
            (φ.base.union (standardSphere 1)).surface.carrier)))
      (G : (φ.base.union (standardSphere 1)).Glueing (φ.base.sumInl (standardSphere 1) φ.point)
        (φ.base.sumInr (standardSphere 1) (standardNumbering 1 0)) c X),
      G.collapse = φ.collapse κ ∧ range G.seam = φ.toFun '' sphere 0 1 := by
  classical
  have hc := φ.isCutAlong κ
  have hshell : IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ φ.toFun
      {x | (4 : ℝ)⁻¹ < ‖x‖ ∧ ‖x‖ < 4} :=
    fun x => φ.isLocalDiffeomorphAt x (mem_ball_zero_iff.2 x.2.2)
  have hinj : InjOn φ.toFun {x | (4 : ℝ)⁻¹ < ‖x‖ ∧ ‖x‖ < 4} :=
    φ.injOn.mono fun x hx => mem_ball_zero_iff.2 hx.2
  have hsph : ∀ x ∈ sphere (0 : E2) 1, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ φ.toFun x :=
    fun x hx => φ.isLocalDiffeomorphAt x
      (sphere_subset_closedBall.trans (closedBall_subset_ball (by norm_num)) hx)
  have hq : φ.discs κ false 0 = φ.base.sumInr (standardSphere 1) (standardNumbering 1 0) :=
    congrArg Sum.inr κ.disc_zero
  have hk : Continuous fun y => pinchMap
      (φ.base.sumInl (standardSphere 1) φ.point : (φ.base.union (standardSphere 1)).surface.carrier)
      (φ.base.sumInr (standardSphere 1) (standardNumbering 1 0)) (φ.collapse κ y) := by
    rw [← hq]
    exact hc.continuous_pinch hsph
  have h0 : (0 : E2) ∈ ball (0 : E2) 4 := mem_ball_self (by norm_num)
  refine ⟨_, CurveGlueing.IsCutAlong.exists_glueing_of hc (by norm_num) hshell hinj
    (p := φ.base.sumInl (standardSphere 1) φ.point)
    (q := φ.base.sumInr (standardSphere 1) (standardNumbering 1 0)) rfl hq
    (Dp := ((hc.isLocalDiffeomorphAt_disc true 0 h0).mfderivToContinuousLinearEquiv
      (by simp)).toLinearEquiv) (fun v => rfl) ?_
    (Dq := ((hc.isLocalDiffeomorphAt_disc false 0 h0).mfderivToContinuousLinearEquiv
      (by simp)).toLinearEquiv) (fun v => rfl) ?_ ?_ ?_ hk ?_⟩
  · show _ = φ.base.ray φ.point
    rw [ray_point]
    induction planeRay 0 using Module.Ray.ind with
    | h v hv =>
      refine (Module.Ray.map_apply _ v hv).trans (Eq.trans ?_ (Module.Ray.map_apply _ v hv).symm)
      congr 1
      exact DFunLike.congr_fun (Manifold.mfderiv_inl_comp φ.toFun 0) v
  · show _ = (standardSphere 1).ray (standardNumbering 1 0)
    rw [← κ.disc_ray]
    induction planeRay 0 using Module.Ray.ind with
    | h v hv =>
      refine (Module.Ray.map_apply _ v hv).trans (Eq.trans ?_ (Module.Ray.map_apply _ v hv).symm)
      congr 1
      exact DFunLike.congr_fun (Manifold.mfderiv_inr_comp κ.disc 0) v
  · intro y
    have hsub : φ.toFun '' sphere 0 1 ⊆ φ.toFun '' ball 0 4 :=
      image_mono (sphere_subset_closedBall.trans (closedBall_subset_ball (by norm_num)))
    have hmiss : ∀ {y}, y ∈ X.points → y ∉ φ.toFun '' ball 0 4 := by
      rintro _ hy ⟨x, hx, rfl⟩
      exact φ.notMem_points x hx hy
    refine ⟨fun hy => ⟨fun h => hmiss hy (hsub h), ?_⟩, fun ⟨hy, hcy⟩ => ?_⟩
    · rw [φ.collapse_of_notMem κ (hmiss hy)]
      exact Finset.inl_mem_disjSum.2 (φ.mem_base_points.2 (Or.inr hy))
    · have hne : φ.collapse κ y ≠ φ.discs κ true 0 ∧ φ.collapse κ y ≠ φ.discs κ false 0 :=
        ⟨fun h => hc.bijOn_collapse.mapsTo hy (Or.inl h),
          fun h => hc.bijOn_collapse.mapsTo hy (Or.inr h)⟩
      rcases hv : φ.collapse κ y with a | b <;> rw [hv] at hcy
      · rcases φ.mem_base_points.1 (Finset.inl_mem_disjSum.1 hcy) with rfl | ha
        · exact absurd hv hne.1
        · have he := hc.bijOn_collapse.injOn (fun h => hmiss ha (hsub h)) hy
            ((φ.collapse_of_notMem κ (hmiss ha)).trans hv.symm)
          exact he ▸ ha
      · obtain ⟨j, hj⟩ := (standardNumbering 1).surjective ⟨b, Finset.inr_mem_disjSum.1 hcy⟩
        rw [Subsingleton.elim j 0] at hj
        exact (hne.2 ((hv.trans (congrArg (fun z : (standardSphere 1).points => Sum.inr z.1)
          hj.symm)).trans hq.symm)).elim
  · rintro ⟨y, hy⟩ ⟨x, hx⟩ hyx
    have hy3 : y ∉ φ.toFun '' closedBall 0 3 := by
      rintro ⟨z, hz, rfl⟩
      exact φ.notMem_points z (closedBall_subset_ball (by norm_num) hz) hy
    have hev : φ.collapse κ =ᶠ[𝓝 y] Sum.inl := eventually_of_mem
      ((φ.isClosed_image (by norm_num)).isOpen_compl.mem_nhds hy3)
      fun z hz => φ.collapse_of_notMem_closedBall κ hz
    obtain rfl : Sum.inl y = x := (φ.collapse_of_notMem_closedBall κ hy3).symm.trans hyx
    refine ⟨LinearEquiv.refl ℝ _, fun v => ?_, ?_⟩
    · refine Eq.trans ?_ (DFunLike.congr_fun hev.mfderiv_eq v).symm
      refine Eq.trans ?_ (DFunLike.congr_fun (Manifold.mfderiv_inl_comp id y) v).symm
      exact (DFunLike.congr_fun mfderiv_id v).symm
    · show Module.Ray.map _ (X.ray ⟨y, hy⟩) = φ.base.ray ⟨y, Finset.inl_mem_disjSum.1 hx⟩
      rw [φ.base_ray_of_mem (x := ⟨y, Finset.inl_mem_disjSum.1 hx⟩) hy]
      induction X.ray ⟨y, hy⟩ using Module.Ray.ind with
      | h v hv => rfl
  · revert hk
    rw [← hq]
    intro hk
    let n : C((φ.base.union (standardSphere 1)).surface.carrier,
        Pinch (φ.discs κ true 0) (φ.discs κ false 0)) := pinchMap _ _
    let k : C(X.surface.carrier, Pinch (φ.discs κ true 0) (φ.discs κ false 0)) := ⟨_, hk⟩
    let il : C(X.surface.carrier, (φ.base.union (standardSphere 1)).surface.carrier) :=
      ⟨Sum.inl, continuous_inl⟩
    let ir : C((standardSphere 1).surface.carrier,
        (φ.base.union (standardSphere 1)).surface.carrier) := ⟨Sum.inr, continuous_inr⟩
    have : Subsingleton (singularCohomologyB ℤ (standardSphere 1).surface.carrier ℤ 1) :=
      subsingleton_singularCohomology_one_sphere ℤ ℤ le_rfl
    -- the fold back onto the surface
    let fold : X.surface.carrier ⊕ (standardSphere 1).surface.carrier → X.surface.carrier :=
      Sum.elim id fun _ => φ.toFun 0
    let ρ : C(Pinch (φ.discs κ true 0) (φ.discs κ false 0), X.surface.carrier) :=
      ⟨Quotient.lift fold fun a b h => by
        rcases h with h | ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [h]
        · rw [ha, hb]; rfl
        · rw [ha, hb]; rfl,
        (continuous_id.sumElim continuous_const).quotient_lift _⟩
    have hρl : ρ.comp (n.comp il) = ContinuousMap.id _ := ContinuousMap.ext fun y => rfl
    have hsq : (ρ.comp k).Homotopic (ContinuousMap.id _) := φ.homotopic_squash κ (ρ.comp k)
      (fun y => rfl)
    let H {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q] (f : C(P, Q)) :=
      singularCohomologyB.map ℤ ℤ 1 f
    have hcomp : ∀ {P Q R : Type} [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R]
        (g : C(Q, R)) (f : C(P, Q)) (a : singularCohomologyB ℤ R ℤ 1),
        H f (H g a) = H (g.comp f) a := fun g f a =>
      (LinearMap.congr_fun (singularCohomologyB.map_comp ℤ ℤ 1 g f) a).symm
    have hkρ : ∀ a, H k (H ρ a) = a := fun a => by
      rw [hcomp ρ k]
      exact (DFunLike.congr_fun (singularCohomologyB.map_eq_of_homotopic ℤ ℤ 1 hsq) a).trans
        (by rw [singularCohomologyB.map_id]; rfl)
    have hker : ∀ b, H n b = 0 → H k b = 0 := fun b hb => by
      obtain ⟨β, hβ⟩ := CurveGlueing.exists_isCupPairing_one ℤ
        (φ.base.union (standardSphere 1)).surface
      obtain ⟨β', hβ'⟩ := CurveGlueing.exists_isCupPairing_one ℤ X.surface
      refine CurveGlueing.eq_zero_of_forall_apply_eq_zero hβ' fun a => ?_
      rw [← hkρ a]
      exact (hc.apply_map_pinch (fun x hx => (hsph x hx).contMDiffAt.continuousAt
        |>.continuousWithinAt) hk hβ hβ' b (H ρ a)).trans (by
          show β (H n b) _ = 0
          rw [hb, map_zero, LinearMap.zero_apply])
    have hkey : ∀ b, H k b = H il (H n b) := fun b => by
      have h : H n (b - H ρ (H il (H n b))) = 0 := by
        refine singularCohomologyB.eq_zero_of_map_inl_eq_zero_of_map_inr_eq_zero
          (X := X.surface.carrier) (Y := (standardSphere 1).surface.carrier) ℤ ℤ 1 _ ?_
          (Subsingleton.elim _ _)
        show H il (H n (b - H ρ (H il (H n b)))) = 0
        rw [map_sub, map_sub, hcomp ρ n, hcomp (ρ.comp n) il, sub_eq_zero]
        show _ = H (ρ.comp (n.comp il)) _
        rw [hρl]
        show _ = singularCohomologyB.map ℤ ℤ 1 (ContinuousMap.id _) _
        rw [singularCohomologyB.map_id]
        rfl
      have := hker _ h
      rwa [map_sub, hkρ, sub_eq_zero] at this
    ext a
    constructor
    · intro ha
      refine ⟨H ρ a, ?_, hkρ a⟩
      refine ⟨?_, ?_⟩
      · show H il (H n (H ρ a)) ∈ X.lagrangian
        rw [← hkey, hkρ]
        exact ha
      · show H ir (H n (H ρ a)) ∈ (standardSphere 1).lagrangian
        rw [Subsingleton.elim (H ir _) 0]
        exact Submodule.zero_mem _
    · rintro ⟨b, ⟨hb, -⟩, rfl⟩
      exact (congrArg (· ∈ X.lagrangian) (hkey b)).mpr hb

end CapChart

end FarTopology.ConformalBlocks

end
