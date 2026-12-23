import Canon.Lemmas.Surface.CircleAnnulus
import Canon.Lemmas.Surface.CommaRegion
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# A neighbourhood of a circle with an S-shaped chord

The disc of radius `5 / 4` without a smaller half disc in each half of the unit disc, turned to the
circle with its S-shaped chord, is a compact neighbourhood of this track that shrinks onto it.
Without the track it falls into three pieces, one outside the circle and one in each comma.

## Main results

* `CommaTrack.exists_deformation_hull`, `CommaTrack.exists_halfPlane_chart_hull`,
  `CommaTrack.connectedComponentIn_image_hull`.
-/

open Filter Set Topology TopologicalSpace Real
open scoped InnerProductSpace

noncomputable section

namespace CommaTrack

open AxisTrack Surface.TrackDouble

/-! ### The half discs, seen from the removed points -/

/-- The half disc with the sign `σ`, moved so that the removed point is the origin. -/
def halfDisc (σ : ℝ) : Set Plane := {v | ‖core σ + v‖ < 1 ∧ 0 < σ * (core σ + v) 1}

/-- The position of a point on the ray from the removed point of a half disc: one on the sides. -/
def depth (σ : ℝ) (w : Plane) : ℝ := gauge (halfDisc σ) (w - core σ)

variable {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)

/-- The half disc is open. -/
theorem isOpen_halfDisc : IsOpen (halfDisc σ) := by
  have h : Continuous fun v : Plane => core σ + v := continuous_const.add continuous_id
  exact (isOpen_lt h.norm continuous_const).inter (isOpen_lt continuous_const
    (continuous_const.mul ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp h)))

/-- The half disc is convex. -/
theorem convex_halfDisc : Convex ℝ (halfDisc σ) := by
  have e : (fun v => core σ + v) ⁻¹' (Metric.ball (0 : Plane) 1 ∩ {q | 0 < σ * q 1}) = halfDisc σ :=
    Set.ext fun v => and_congr mem_ball_zero_iff Iff.rfl
  exact e ▸ ((convex_ball (0 : Plane) 1).inter convex_half).translate_preimage_right (core σ)

include hσ in
/-- The removed point is inside the half disc. -/
theorem halfDisc_mem_nhds : halfDisc σ ∈ 𝓝 0 := by
  obtain ⟨h1, h2⟩ := core_mem hσ
  exact isOpen_halfDisc.mem_nhds ⟨by norm_num [h1], by norm_num [h2]⟩

/-- The half disc is bounded. -/
theorem isVonNBounded_halfDisc : Bornology.IsVonNBounded ℝ (halfDisc σ) := by
  refine (NormedSpace.isVonNBounded_iff ℝ).2
    ((Metric.isBounded_ball (x := -core σ) (r := 1)).subset fun v hv => ?_)
  rw [mem_ball_iff_norm, sub_neg_eq_add, add_comm]
  exact hv.1

include hσ in
/-- The depth is continuous. -/
theorem continuous_depth : Continuous (depth σ) :=
  (continuous_gauge convex_halfDisc (halfDisc_mem_nhds hσ)).comp
    (continuous_id.sub continuous_const)

include hσ in
/-- The points of depth less than one are those of the half disc. -/
theorem depth_lt_one {w : Plane} : depth σ w < 1 ↔ ‖w‖ < 1 ∧ 0 < σ * w 1 := by
  rw [depth, gauge_lt_one_iff_mem_interior convex_halfDisc (halfDisc_mem_nhds hσ),
    isOpen_halfDisc.interior_eq]
  simp [halfDisc]

include hσ in
/-- The points of depth at most one lie in the closed half disc. -/
theorem mem_of_depth_le_one {w : Plane} (h : depth σ w ≤ 1) : ‖w‖ ≤ 1 ∧ 0 ≤ σ * w 1 := by
  rw [depth, gauge_le_one_iff_mem_closure convex_halfDisc (halfDisc_mem_nhds hσ)] at h
  have hc : Continuous fun v : Plane => core σ + v := continuous_const.add continuous_id
  have := closure_minimal (s := halfDisc σ) (t := {v | ‖core σ + v‖ ≤ 1 ∧ 0 ≤ σ * (core σ + v) 1})
    (fun v hv => ⟨hv.1.le, hv.2.le⟩) ((isClosed_le hc.norm continuous_const).inter
      (isClosed_le continuous_const (continuous_const.mul
        ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp hc)))) h
  simpa using this

/-- The depth grows evenly along the rays from the removed point. -/
theorem depth_ray {a : ℝ} (ha : 0 ≤ a) (w : Plane) :
    depth σ (core σ + a • (w - core σ)) = a * depth σ w := by
  rw [depth, add_sub_cancel_left, gauge_smul_of_nonneg ha, smul_eq_mul, depth]

/-! ### Shrinking onto the track -/

/-- The step of a point from the removed point of a half disc to the sides. -/
def push (σ : ℝ) (w : Plane) : Plane := ((min (depth σ w) 1)⁻¹ - 1) • (w - core σ)

/-- The step of a point outside the unit circle to the circle. -/
def pull (w : Plane) : Plane := ((max ‖w‖ 1)⁻¹ - 1) • w

/-- The point `w` after the part `t` of its way to the circle and its diameter. -/
def shrink (t : ℝ) (w : Plane) : Plane := w + t • (pull w + (push 1 w + push (-1) w))

/-- Points off the half disc are not pushed. -/
theorem push_eq_zero {w : Plane} (h : 1 ≤ depth σ w) : push σ w = 0 := by
  rw [push, min_eq_right h, inv_one, sub_self, zero_smul]

/-- Points of the unit disc are not pulled. -/
theorem pull_eq_zero {w : Plane} (h : ‖w‖ ≤ 1) : pull w = 0 := by
  rw [pull, max_eq_right h, inv_one, sub_self, zero_smul]

/-- The disc of radius `5 / 4` without a smaller half disc in each of the two halves of the unit
disc. -/
def body : Set Plane := {w | ‖w‖ ≤ 5 / 4 ∧ 1 / 2 ≤ depth 1 w ∧ 1 / 2 ≤ depth (-1) w}

/-- The unit circle with its diameter. -/
def spine : Set Plane := {w | ‖w‖ = 1 ∨ ‖w‖ ≤ 1 ∧ w 1 = 0}

/-- On and outside the circle the depth is at least one. -/
theorem one_le_depth_of_one_le {w : Plane} (hσ : σ = 1 ∨ σ = -1) (h : 1 ≤ ‖w‖) : 1 ≤ depth σ w :=
  not_lt.1 fun h' => ((depth_lt_one hσ).1 h').1.not_ge h

/-- The circle and its diameter stay fixed. -/
theorem shrink_eq_self {w : Plane} (h : w ∈ spine) (t : ℝ) : shrink t w = w := by
  have h1 {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : 1 ≤ depth σ w := by
    rcases h with h | h
    · exact one_le_depth_of_one_le hσ h.ge
    · exact not_lt.1 fun h' => by simpa [h.2] using ((depth_lt_one hσ).1 h').2
  rw [shrink, push_eq_zero (h1 (Or.inl rfl)), push_eq_zero (h1 (Or.inr rfl)),
    pull_eq_zero (h.elim le_of_eq And.left)]
  simp

/-- Outside the circle the distance from the origin shrinks evenly to one. -/
theorem shrink_of_one_le {w : Plane} (h : 1 ≤ ‖w‖) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖shrink t w‖ = (1 - t) * ‖w‖ + t := by
  have h0 : 0 < ‖w‖ := one_pos.trans_le h
  have e : shrink t w = (1 - t + t / ‖w‖) • w := by
    rw [shrink, push_eq_zero (one_le_depth_of_one_le (Or.inl rfl) h),
      push_eq_zero (one_le_depth_of_one_le (Or.inr rfl) h), pull, max_eq_left h]
    module
  rw [e, norm_smul, Real.norm_of_nonneg (add_nonneg (sub_nonneg.2 ht.2) (div_nonneg ht.1 h0.le)),
    add_mul, div_mul_cancel₀ _ h0.ne']

/-- Inside a half disc the depth grows evenly to one. -/
theorem shrink_of_depth_le_one {w : Plane} (hσ : σ = 1 ∨ σ = -1) (h : depth σ w < 1)
    (h0 : 0 < depth σ w) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    depth σ (shrink t w) = (1 - t) * depth σ w + t := by
  have hw := (depth_lt_one hσ).1 h
  have h' : 1 ≤ depth (-σ) w := not_lt.1 fun h' => by
    linarith [((depth_lt_one (σ := -σ) (by rcases hσ with rfl | rfl <;> simp)).1 h').2, hw.2]
  have e : push 1 w + push (-1) w = push σ w := by
    rcases hσ with rfl | rfl
    · rw [push_eq_zero h', add_zero]
    · rw [neg_neg] at h'; rw [push_eq_zero h', zero_add]
  have e' : shrink t w = core σ + (1 - t + t / depth σ w) • (w - core σ) := by
    rw [shrink, e, pull_eq_zero hw.1.le, zero_add, push, min_eq_left h.le]
    module
  rw [e', depth_ray (add_nonneg (sub_nonneg.2 ht.2) (div_nonneg ht.1 h0.le)), add_mul,
    div_mul_cancel₀ _ h0.ne']

/-- The body shrinks inside itself onto the circle and its diameter. -/
theorem shrink_mem {w : Plane} (hw : w ∈ body) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    shrink t w ∈ body ∧ (t = 1 → shrink t w ∈ spine) := by
  have hbody {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {p : Plane} (h1 : ‖p‖ ≤ 5 / 4) (h2 : 1 / 2 ≤ depth σ p)
      (h3 : 1 / 2 ≤ depth (-σ) p) : p ∈ body := by
    rcases hσ with rfl | rfl
    · exact ⟨h1, h2, h3⟩
    · exact ⟨h1, by rwa [neg_neg] at h3, h2⟩
  by_cases h1 : 1 ≤ ‖w‖
  · have h := shrink_of_one_le h1 ht
    have hb : 1 ≤ (1 - t) * ‖w‖ + t ∧ (1 - t) * ‖w‖ + t ≤ 5 / 4 := by
      constructor <;> nlinarith [hw.1, ht.1, ht.2]
    rw [← h] at hb
    refine ⟨⟨hb.2, ?_, ?_⟩, fun h1 => Or.inl (by rw [h, h1]; ring)⟩
    · linarith [one_le_depth_of_one_le (Or.inl rfl) hb.1]
    · linarith [one_le_depth_of_one_le (Or.inr rfl) hb.1]
  by_cases h0 : w 1 = 0
  · have hs : w ∈ spine := Or.inr ⟨(not_le.1 h1).le, h0⟩
    rw [shrink_eq_self hs]
    exact ⟨hw, fun _ => hs⟩
  obtain ⟨σ, hσ, hσw⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * w 1 := by
    rcases lt_or_gt_of_ne h0 with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  have hlt := (depth_lt_one hσ).2 ⟨not_le.1 h1, hσw⟩
  have hge : 1 / 2 ≤ depth σ w := by rcases hσ with rfl | rfl; exacts [hw.2.1, hw.2.2]
  have h := shrink_of_depth_le_one hσ hlt (by linarith) ht
  have hb : 1 / 2 ≤ (1 - t) * depth σ w + t ∧ (1 - t) * depth σ w + t ≤ 1 := by
    constructor <;> nlinarith [ht.1, ht.2]
  rw [← h] at hb
  have hm := mem_of_depth_le_one hσ hb.2
  have h' : 1 ≤ depth (-σ) (shrink t w) := not_lt.1 fun h' => by
    linarith [((depth_lt_one (σ := -σ) (by rcases hσ with rfl | rfl <;> simp)).1 h').2, hm.2]
  refine ⟨hbody hσ (by linarith [hm.1]) hb.1 (by linarith), fun h1 => ?_⟩
  rcases lt_or_eq_of_le hm.1 with hn | hn
  · refine Or.inr ⟨hm.1, ?_⟩
    have h0 : σ * (shrink t w) 1 = 0 := le_antisymm
      (not_lt.1 fun h' => ((depth_lt_one hσ).2 ⟨hn, h'⟩).ne (by rw [h, h1]; ring)) hm.2
    exact (mul_eq_zero.1 h0).resolve_left (by rcases hσ with rfl | rfl <;> norm_num)
  · exact Or.inl hn

/-- The shrinking is continuous on the body. -/
theorem continuousOn_shrink :
    ContinuousOn (fun p : ℝ × Plane => shrink p.1 p.2) (univ ×ˢ body) := by
  have hpush {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hb : ∀ w ∈ body, 1 / 2 ≤ depth σ w) :
      ContinuousOn (fun p : ℝ × Plane => push σ p.2) (univ ×ˢ body) := by
    refine ContinuousOn.smul (((((continuous_depth hσ).comp continuous_snd).min
      continuous_const).continuousOn.inv₀ fun p hp => ?_).sub continuousOn_const)
      (continuous_snd.sub continuous_const).continuousOn
    exact (lt_min (show 0 < depth σ p.2 by linarith [hb _ hp.2]) one_pos).ne'
  have hpull : Continuous fun p : ℝ × Plane => pull p.2 :=
    (((continuous_snd.norm.max continuous_const).inv₀ fun p =>
      (one_pos.trans_le (le_max_right _ _)).ne').sub continuous_const).smul continuous_snd
  exact continuous_snd.continuousOn.add (continuous_fst.continuousOn.smul
    (hpull.continuousOn.add ((hpush (Or.inl rfl) fun w hw => hw.2.1).add
      (hpush (Or.inr rfl) fun w hw => hw.2.2))))

/-! ### The neighbourhood -/

/-- The opposite twist undoes the twist. -/
theorem twist_neg_twist (w : Plane) : twist (-1) (twist 1 w) = w := twist_twist (by norm_num) w

/-- The body, turned to a neighbourhood of the track. -/
def hull : Set space := {x | twist (-1) (x : Plane) ∈ body}

/-- The body avoids the removed points. -/
theorem twist_mem_space {w : Plane} (hw : w ∈ body) : twist 1 w ∈ space := by
  rintro ⟨a, ha, e⟩
  have hc {σ : ℝ} (hσ : pt a = pt (-σ * (3 / 5))) : depth σ w = 0 := by
    rw [depth, ← show core σ = w by rw [core, ← hσ, e, twist_neg_twist], sub_self,
      gauge_zero]
  simp only [removed, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
    mem_singleton_iff] at ha
  rcases ha with rfl | rfl | rfl
  · linarith [hw.2.1, hc (σ := 1) (by norm_num)]
  · linarith [hw.2.2, hc (σ := -1) (by norm_num)]
  · have := hw.1
    rw [← norm_twist (δ := 1) (by norm_num), ← e, norm_pt] at this
    norm_num at this

/-- The body is closed. -/
theorem isClosed_body : IsClosed body :=
  (isClosed_le continuous_norm continuous_const).inter
    ((isClosed_le continuous_const (continuous_depth (Or.inl rfl))).inter
      (isClosed_le continuous_const (continuous_depth (Or.inr rfl))))

/-- The neighbourhood is compact. -/
theorem isCompact_hull : IsCompact hull := by
  have h : (Subtype.val '' hull : Set Plane) = twist 1 '' body := by
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨_, hx, twist_one_twist _⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨twist 1 w, twist_mem_space hw⟩,
        show twist (-1) (twist 1 w) ∈ body by rwa [twist_neg_twist], rfl⟩
  refine IsInducing.subtypeVal.isCompact_iff.2 ((congrArg IsCompact h).mpr ?_)
  exact ((isCompact_closedBall (0 : Plane) (5 / 4)).of_isClosed_subset isClosed_body fun w hw =>
    mem_closedBall_zero_iff.2 hw.1).image (continuous_twist 1)

/-- The track is the turned circle with its diameter. -/
theorem mem_carrier_iff {x : space} : x ∈ carrier ↔ twist (-1) (x : Plane) ∈ spine := by
  show ‖(x : Plane)‖ = 1 ∨ ‖(x : Plane)‖ ≤ 1 ∧ _ ↔ ‖twist (-1) (x : Plane)‖ = 1 ∨ _
  rw [norm_twist (by norm_num)]

/-- The track is inside the neighbourhood. -/
theorem carrier_subset_interior_hull : carrier ⊆ interior hull := by
  have hc (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) : Continuous fun x : space => depth σ (twist (-1) x) :=
    (continuous_depth hσ).comp ((continuous_twist _).comp continuous_subtype_val)
  have h : IsOpen {x : space | ‖(x : Plane)‖ < 5 / 4 ∧ 1 / 2 < depth 1 (twist (-1) x) ∧
      1 / 2 < depth (-1) (twist (-1) x)} :=
    (isOpen_lt continuous_norm_coe continuous_const).inter
      ((isOpen_lt continuous_const (hc _ (Or.inl rfl))).inter
        (isOpen_lt continuous_const (hc _ (Or.inr rfl))))
  refine fun x hx => interior_maximal (fun y hy => ?_) h ?_
  · exact ⟨by rw [norm_twist (by norm_num)]; exact hy.1.le, hy.2.1.le, hy.2.2.le⟩
  · have hx' := mem_carrier_iff.1 hx
    have h1 {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : 1 ≤ depth σ (twist (-1) (x : Plane)) := by
      rcases hx' with h | h
      · exact one_le_depth_of_one_le hσ h.ge
      · exact not_lt.1 fun h' => by simpa [h.2] using ((depth_lt_one hσ).1 h').2
    refine ⟨?_, by linarith [h1 (Or.inl rfl)], by linarith [h1 (Or.inr rfl)]⟩
    rcases hx with h | h
    · rw [show ‖(x : Plane)‖ = 1 from h]; norm_num
    · linarith [h.1]

/-- The neighbourhood shrinks onto the track. -/
theorem exists_deformation_hull : ∃ H : C(unitInterval × hull, hull),
    (∀ u, H (0, u) = u) ∧ (∀ u, (H (1, u) : space) ∈ carrier) ∧
      ∀ (t : unitInterval) (u : hull), (u : space) ∈ carrier → H (t, u) = u := by
  let f (p : unitInterval × hull) : Plane := shrink p.1 (twist (-1) ((p.2 : space) : Plane))
  have hf : Continuous f := continuousOn_shrink.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk ((continuous_twist _).comp
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))))
    fun p => ⟨trivial, p.2.2⟩
  have hm (p : unitInterval × hull) := shrink_mem p.2.2 p.1.2
  refine ⟨⟨fun p => ⟨⟨twist 1 (f p), twist_mem_space (hm p).1⟩,
      show twist (-1) (twist 1 (f p)) ∈ body by rw [twist_neg_twist]; exact (hm p).1⟩,
    (((continuous_twist 1).comp hf).subtype_mk _).subtype_mk _⟩, fun u => ?_, fun u => ?_,
    fun t u hu => ?_⟩
  · refine Subtype.ext (Subtype.ext ?_)
    show twist 1 (shrink 0 _) = _
    rw [shrink, zero_smul, add_zero, twist_one_twist]
  · refine mem_carrier_iff.2 ?_
    show twist (-1) (twist 1 (f (1, u))) ∈ spine
    rw [twist_neg_twist]
    exact (hm (1, u)).2 rfl
  · refine Subtype.ext (Subtype.ext ?_)
    show twist 1 (shrink t _) = _
    rw [shrink_eq_self (mem_carrier_iff.1 hu), twist_one_twist]

/-- A set that is bounded near a point by a circle of some coordinates has a half-plane chart
there. -/
theorem exists_halfPlane_chart_of_norm (E : Plane ≃ₜ Plane) {r s : ℝ} (hr : 0 < r) (hs : s * s = 1)
    {x : space} (hx : ‖E x‖ = r) {O A : Set space} (hO : IsOpen O) (hxO : x ∈ O)
    (hA : ∀ y ∈ O, y ∈ A ↔ 0 ≤ s * (‖E y‖ - r)) : ∃ e : OpenPartialHomeomorph space Plane,
      x ∈ e.source ∧ ∀ y ∈ e.source, y ∈ A ↔ 0 ≤ e y 1 := by
  have hn : ‖r⁻¹ • E x‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, hx, inv_mul_cancel₀ hr.ne']
  refine ⟨((space.openPartialHomeomorphSubtypeCoe ⟨x⟩).trans (E.toOpenPartialHomeomorph.trans
    (CircleTrack.boundaryChart hn hs (r := r)))).restrOpen O hO, ⟨⟨trivial, trivial, ?_⟩, hxO⟩,
    fun y hy => (hA y hy.2).trans ?_⟩
  · show 0 < ⟪r⁻¹ • E x, E x⟫_ℝ
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hx]
    positivity
  · show _ ↔ 0 ≤ CircleTrack.boundaryChart hn hs (r := r) (E y) 1
    rw [CircleTrack.boundaryChart_apply]

/-- Coordinates of the plane in which a half disc is the unit disc. -/
def straighten (hσ : σ = 1 ∨ σ = -1) : Plane ≃ₜ Plane :=
  (show Plane ≃ₜ Plane from
    { toFun := twist (-1)
      invFun := twist 1
      left_inv := twist_one_twist
      right_inv := twist_neg_twist
      continuous_toFun := continuous_twist _
      continuous_invFun := continuous_twist _ }).trans
  ((Homeomorph.subRight (core σ)).trans
    (gaugeRescaleHomeomorph (halfDisc σ) (Metric.ball 0 1) convex_halfDisc (halfDisc_mem_nhds hσ)
      isVonNBounded_halfDisc (convex_ball 0 1) (Metric.ball_mem_nhds 0 one_pos)
      (NormedSpace.isVonNBounded_ball ℝ Plane 1)))

/-- In these coordinates the depth is the distance from the origin. -/
theorem norm_straighten (hσ : σ = 1 ∨ σ = -1) (q : Plane) :
    ‖straighten hσ q‖ = depth σ (twist (-1) q) := by
  rw [← gauge_unit_ball]
  exact gauge_gaugeRescale _ (absorbent_nhds_zero (Metric.ball_mem_nhds 0 one_pos))
    (NormedSpace.isVonNBounded_ball ℝ Plane 1) _

/-- The neighbourhood has half-plane charts at its frontier. -/
theorem exists_halfPlane_chart_hull {x : space} (hx : x ∈ frontier hull) :
    ∃ e : OpenPartialHomeomorph space Plane,
      x ∈ e.source ∧ ∀ y ∈ e.source, y ∈ hull ↔ 0 ≤ e y 1 := by
  have hc {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : Continuous fun x : space => depth σ (twist (-1) x) :=
    (continuous_depth hσ).comp ((continuous_twist _).comp continuous_subtype_val)
  have hn (y : space) : ‖twist (-1) (y : Plane)‖ = ‖(y : Plane)‖ := norm_twist (by norm_num) _
  have hinner {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (h : depth σ (twist (-1) (x : Plane)) = 1 / 2)
      (hh : ∀ y : space, y ∈ hull ↔ ‖(y : Plane)‖ ≤ 5 / 4 ∧
        1 / 2 ≤ depth σ (twist (-1) (y : Plane)) ∧ 1 / 2 ≤ depth (-σ) (twist (-1) (y : Plane))) :
      ∃ e : OpenPartialHomeomorph space Plane,
        x ∈ e.source ∧ ∀ y ∈ e.source, y ∈ hull ↔ 0 ≤ e y 1 := by
    refine exists_halfPlane_chart_of_norm (straighten hσ) (r := 1 / 2) (s := 1) (by norm_num)
      (by norm_num) ((norm_straighten hσ _).trans h)
      (O := {y | depth σ (twist (-1) (y : Plane)) < 1})
      (isOpen_lt (hc hσ) continuous_const) (show depth σ (twist (-1) (x : Plane)) < 1 by
        rw [h]; norm_num) fun y hy => ?_
    have hy' := (depth_lt_one hσ).1 hy
    have h' : 1 ≤ depth (-σ) (twist (-1) (y : Plane)) := not_lt.1 fun h' => by
      linarith [((depth_lt_one (σ := -σ) (by rcases hσ with rfl | rfl <;> simp)).1 h').2, hy'.2]
    rw [hh, norm_straighten, one_mul, sub_nonneg]
    rw [hn] at hy'
    exact ⟨fun h => h.2.1, fun h => ⟨by linarith [hy'.1], h, by linarith⟩⟩
  have hxh : twist (-1) (x : Plane) ∈ body := isCompact_hull.isClosed.frontier_subset hx
  by_cases h1 : depth 1 (twist (-1) (x : Plane)) = 1 / 2
  · exact hinner (Or.inl rfl) h1 fun y => by rw [← hn]; exact Iff.rfl
  by_cases h2 : depth (-1) (twist (-1) (x : Plane)) = 1 / 2
  · exact hinner (Or.inr rfl) h2 fun y => by
      rw [← hn, neg_neg, and_comm (a := 1 / 2 ≤ depth (-1) _)]; exact Iff.rfl
  have h3 : ‖(x : Plane)‖ = 5 / 4 := by
    by_contra h3
    refine hx.2 (interior_maximal (s := hull) (t := {x : space | ‖(x : Plane)‖ < 5 / 4 ∧
      1 / 2 < depth 1 (twist (-1) x) ∧ 1 / 2 < depth (-1) (twist (-1) x)})
      (fun y hy => ⟨(hn y).trans_le hy.1.le, hy.2.1.le, hy.2.2.le⟩)
      ((isOpen_lt continuous_norm_coe continuous_const).inter
      ((isOpen_lt continuous_const (hc (Or.inl rfl))).inter
        (isOpen_lt continuous_const (hc (Or.inr rfl))))) ⟨lt_of_le_of_ne ?_ h3,
          lt_of_le_of_ne hxh.2.1 (Ne.symm h1), lt_of_le_of_ne hxh.2.2 (Ne.symm h2)⟩)
    exact (hn x).ge.trans hxh.1
  refine exists_halfPlane_chart_of_norm (Homeomorph.refl _) (r := 5 / 4) (s := -1) (by norm_num)
    (by norm_num) h3 (O := {y | 1 < ‖(y : Plane)‖}) (isOpen_lt continuous_const continuous_norm_coe)
    (show 1 < ‖(x : Plane)‖ by rw [h3]; norm_num) fun y hy => ?_
  have hy : 1 ≤ ‖twist (-1) (y : Plane)‖ := by rw [hn]; exact le_of_lt hy
  have h4 := one_le_depth_of_one_le (Or.inl rfl) hy
  have h5 := one_le_depth_of_one_le (Or.inr rfl) hy
  show ‖twist (-1) (y : Plane)‖ ≤ 5 / 4 ∧ _ ↔ 0 ≤ -1 * (‖(y : Plane)‖ - 5 / 4)
  rw [hn]
  exact ⟨fun h => by linarith [h.1], fun h => ⟨by linarith, by linarith, by linarith⟩⟩

/-! ### The pieces -/

/-- The points whose gauge lies in an interval of positive numbers form a connected set. -/
theorem isPreconnected_gauge_shell {s : Set Plane} (hs : Convex ℝ s) (h0 : s ∈ 𝓝 0)
    (hb : Bornology.IsVonNBounded ℝ s) (c : Plane) {J : Set ℝ} (hJ : Convex ℝ J)
    (hpos : ∀ r ∈ J, 0 < r) : IsPreconnected {w : Plane | gauge s (w - c) ∈ J} := by
  have hg {v : Plane} (hv : v ≠ 0) : 0 < gauge s v := (gauge_pos (absorbent_nhds_zero h0) hb).2 hv
  have h : {w : Plane | gauge s (w - c) ∈ J} =
      (fun p : ℝ × Plane => c + (p.1 / gauge s p.2) • p.2) '' (J ×ˢ {0}ᶜ) := by
    ext w
    constructor
    · intro hw
      have hw : gauge s (w - c) ∈ J := hw
      refine ⟨(gauge s (w - c), w - c), ⟨hw, fun h => ?_⟩, ?_⟩
      · rw [show w - c = 0 from h, gauge_zero] at hw
        exact (hpos _ hw).false
      · simp [div_self (hpos _ hw).ne']
    · rintro ⟨⟨r, v⟩, ⟨hr, hv⟩, rfl⟩
      show gauge s (c + (r / gauge s v) • v - c) ∈ J
      rw [add_sub_cancel_left, gauge_smul_of_nonneg (div_pos (hpos r hr) (hg hv)).le, smul_eq_mul,
        div_mul_cancel₀ _ (hg hv).ne']
      exact hr
  rw [h]
  refine (hJ.isPreconnected.prod (isConnected_compl_singleton_of_one_lt_rank (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0).isPreconnected).image _
    (continuousOn_const.add ((continuous_fst.continuousOn.div ((continuous_gauge hs h0).comp
      continuous_snd).continuousOn fun p hp => (hg hp.2).ne').smul continuous_snd.continuousOn))

/-- A connected part of the body gives a connected part of the neighbourhood. -/
theorem isPreconnected_twist_mem {W : Set Plane} (hW : IsPreconnected W) (hsub : W ⊆ body) :
    IsPreconnected {x : space | twist (-1) (x : Plane) ∈ W} := by
  have h : (Subtype.val '' {x : space | twist (-1) (x : Plane) ∈ W} : Set Plane) =
      twist 1 '' W := by
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨_, hx, twist_one_twist _⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨twist 1 w, twist_mem_space (hsub hw)⟩,
        show twist (-1) (twist 1 w) ∈ W by rwa [twist_neg_twist], rfl⟩
  exact IsInducing.subtypeVal.isPreconnected_image.1 ((congrArg IsPreconnected h).mpr
    (hW.image _ (continuous_twist 1).continuousOn))

/-- The points of the body outside the circle. -/
theorem mem_body_of_one_lt {w : Plane} (h : ‖w‖ ∈ Ioc (1 : ℝ) (5 / 4)) : w ∈ body :=
  ⟨h.2, by linarith [one_le_depth_of_one_le (Or.inl rfl) h.1.le],
    by linarith [one_le_depth_of_one_le (Or.inr rfl) h.1.le]⟩

include hσ in
/-- The points of the body inside a half disc. -/
theorem mem_body_of_depth {w : Plane} (h : depth σ w ∈ Ico (1 / 2 : ℝ) 1) : w ∈ body := by
  have hw := (depth_lt_one hσ).1 h.2
  have h' : 1 ≤ depth (-σ) w := not_lt.1 fun h' => by
    linarith [((depth_lt_one (σ := -σ) (by rcases hσ with rfl | rfl <;> simp)).1 h').2, hw.2]
  refine ⟨by linarith [hw.1], ?_⟩
  rcases hσ with rfl | rfl
  · exact ⟨h.1, by linarith⟩
  · rw [neg_neg] at h'; exact ⟨by linarith, h.1⟩

/-- The part of the neighbourhood outside the circle is connected. -/
theorem isPreconnected_hull_inter_outside : IsPreconnected (hull ∩ outside) := by
  have h := isPreconnected_gauge_shell (convex_ball (0 : Plane) 1) (Metric.ball_mem_nhds 0 one_pos)
    (NormedSpace.isVonNBounded_ball ℝ Plane 1) 0 (convex_Ioc 1 (5 / 4 : ℝ))
    fun r hr => one_pos.trans hr.1
  simp only [sub_zero, gauge_unit_ball] at h
  have e : hull ∩ outside =
      {x : space | twist (-1) (x : Plane) ∈ {w : Plane | ‖w‖ ∈ Ioc (1 : ℝ) (5 / 4)}} := by
    ext x
    have hn : ‖twist (-1) (x : Plane)‖ = ‖(x : Plane)‖ := norm_twist (by norm_num) _
    exact ⟨fun hx => ⟨hx.2.trans_eq hn.symm, hx.1.1⟩,
      fun hx => ⟨mem_body_of_one_lt hx, lt_of_lt_of_eq hx.1 hn⟩⟩
  exact e ▸ isPreconnected_twist_mem h fun w hw => mem_body_of_one_lt hw

include hσ in
/-- The part of the neighbourhood inside a comma is connected. -/
theorem isPreconnected_hull_inter_comma : IsPreconnected (hull ∩ comma σ) := by
  have h := isPreconnected_gauge_shell convex_halfDisc (halfDisc_mem_nhds hσ) isVonNBounded_halfDisc
    (core σ) (convex_Ico (1 / 2 : ℝ) 1) fun r hr => one_half_pos.trans_le hr.1
  have e : hull ∩ comma σ =
      {x : space | twist (-1) (x : Plane) ∈ {w : Plane | depth σ w ∈ Ico (1 / 2 : ℝ) 1}} := by
    ext x
    have hn : ‖twist (-1) (x : Plane)‖ = ‖(x : Plane)‖ := norm_twist (by norm_num) _
    refine ⟨fun hx => ⟨?_, (depth_lt_one hσ).2 ⟨hn.trans_lt hx.2.1, hx.2.2⟩⟩, fun hx => ?_⟩
    · rcases hσ with rfl | rfl
      exacts [hx.1.2.1, hx.1.2.2]
    · have := (depth_lt_one hσ).1 hx.2
      exact ⟨mem_body_of_depth hσ hx, hn.symm.trans_lt this.1, this.2⟩
  exact e ▸ isPreconnected_twist_mem h fun w hw => mem_body_of_depth hσ hw

/-- The cusp of a comma. -/
def cusp : space := ⟨!₂[0, -σ], curve_subset_space (Or.inl (by
  rcases hσ with rfl | rfl <;> simp [EuclideanSpace.norm_eq]))⟩

/-- The cusp lies on the track. -/
theorem cusp_mem_carrier : cusp hσ ∈ carrier :=
  Or.inl (by rcases hσ with rfl | rfl <;> simp [cusp, EuclideanSpace.norm_eq])

/-- The cusp is a limit of points of its comma. -/
theorem cusp_mem_closure : cusp hσ ∈ closure (comma σ) := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let w (t : ℝ) : Plane := σ • !₂[t - 1, t]
  have hw : Continuous w := (continuous_vec₂ (continuous_id.sub continuous_const)
    continuous_id).const_smul σ
  have h0 : twist 1 (w 0) = (cusp hσ : Plane) := by
    rw [← twist_one_twist (cusp hσ : Plane)]
    congr 1
    have hr : rad (cusp hσ : Plane) = 1 := by
      rcases hσ with rfl | rfl <;> simp [rad, cusp, EuclideanSpace.norm_eq]
    ext i
    fin_cases i
    · rw [Fin.zero_eta, twist_zero_apply, hr]; simp [w, cusp]
    · rw [Fin.mk_one, twist_one_apply, hr]; simp [w, cusp]
  rw [closure_subtype, ← h0]
  refine mem_closure_of_tendsto ((((continuous_twist 1).comp hw).tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))) ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
  have hn : ‖w t‖ < 1 := by
    refine lt_of_pow_lt_pow_left₀ 2 zero_le_one ?_
    rw [CircleTrack.norm_sq_eq]
    simp only [w, PiLp.smul_apply, smul_eq_mul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith [ht.1, ht.2, show (σ * (t - 1)) ^ 2 + (σ * t) ^ 2 = (t - 1) ^ 2 + t ^ 2 by
      linear_combination ((t - 1) ^ 2 + t ^ 2) * hσ2]
  have h1 : 0 < σ * (w t) 1 := by
    simp only [w, PiLp.smul_apply, smul_eq_mul, ← mul_assoc, hσ2]
    simpa using ht.1
  have hn' : ‖twist 1 (w t)‖ < 1 := (norm_twist (by norm_num) _).trans_lt hn
  have h1' : 0 < σ * (twist (-1) (twist 1 (w t))) 1 := by rwa [twist_neg_twist]
  refine ⟨⟨twist 1 (w t), mem_space_of_norm_le hσ hn'.le h1'.le fun h => ?_⟩, ⟨hn', h1'⟩, rfl⟩
  have h := congrArg (twist (-1)) h
  rw [twist_neg_twist, ← core, core_eq hσ] at h
  have e0 := congrArg (fun q : Plane => σ * q 0) h
  have e1 := congrArg (fun q : Plane => σ * q 1) h
  simp only [w, PiLp.smul_apply, smul_eq_mul, ← mul_assoc, hσ2] at e0 e1
  simp at e0 e1
  linarith

include hσ in
/-- A comma avoids the track. -/
theorem comma_subset_compl : comma σ ⊆ carrierᶜ := by
  rw [compl_eq]
  rcases hσ with rfl | rfl
  exacts [fun x hx => Or.inr (Or.inl hx), fun x hx => Or.inr (Or.inr hx)]

include hσ in
/-- The neighbourhood meets each comma. -/
theorem hull_inter_comma_nonempty : (hull ∩ comma σ).Nonempty :=
  (mem_closure_iff.1 (cusp_mem_closure hσ) _ isOpen_interior
    (carrier_subset_interior_hull (cusp_mem_carrier hσ))).mono
    (inter_subset_inter_left _ interior_subset)

/-- The components of the neighbourhood without the track: one outside the circle and one in each
comma. -/
theorem connectedComponentIn_hull {R : Set space} (hR : IsPreconnected (hull ∩ R))
    (hc : ∀ x ∈ R, connectedComponentIn carrierᶜ x = R) (hsub : R ⊆ carrierᶜ) {x : space}
    (hx : x ∈ hull ∩ R) : connectedComponentIn (hull \ carrier) x = hull ∩ R :=
  Subset.antisymm (subset_inter ((connectedComponentIn_subset _ _).trans sdiff_subset)
      ((connectedComponentIn_mono x fun _ h => h.2).trans (hc x hx.2).subset))
    (hR.subset_connectedComponentIn hx fun _ h => ⟨h.1, hsub h.2⟩)

/-- Without the track the neighbourhood falls into three pieces. -/
theorem connectedComponentIn_image_hull :
    connectedComponentIn (hull \ carrier) '' (hull \ carrier) =
      {hull ∩ outside, hull ∩ comma 1, hull ∩ comma (-1)} := by
  have ho {x : space} (hx : x ∈ hull ∩ outside) :=
    connectedComponentIn_hull isPreconnected_hull_inter_outside (fun _ h => component_outside h)
      (compl_eq ▸ subset_union_left) hx
  have hc {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {x : space} (hx : x ∈ hull ∩ comma σ) :=
    connectedComponentIn_hull (isPreconnected_hull_inter_comma hσ) (fun _ h => component_comma hσ h)
      (comma_subset_compl hσ) hx
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, ⟨hx, hxc⟩, rfl⟩
    rcases compl_eq.subset hxc with h | h | h
    · exact Or.inl (ho ⟨hx, h⟩)
    · exact Or.inr (Or.inl (hc (Or.inl rfl) ⟨hx, h⟩))
    · exact Or.inr (Or.inr (hc (Or.inr rfl) ⟨hx, h⟩))
  · rintro _ (rfl | rfl | rfl)
    · have hp : ‖pt (9 / 8)‖ ∈ Ioc (1 : ℝ) (5 / 4) := by rw [norm_pt]; norm_num
      have hx : (⟨twist 1 (pt (9 / 8)), twist_mem_space (mem_body_of_one_lt hp)⟩ : space) ∈
          hull ∩ outside :=
        ⟨show twist (-1) (twist 1 _) ∈ body by rw [twist_neg_twist]; exact mem_body_of_one_lt hp,
          show 1 < ‖twist 1 _‖ by rw [norm_twist (by norm_num)]; exact hp.1⟩
      exact ⟨_, ⟨hx.1, (compl_eq ▸ subset_union_left : outside ⊆ carrierᶜ) hx.2⟩, ho hx⟩
    · obtain ⟨x, hx⟩ := hull_inter_comma_nonempty (σ := 1) (Or.inl rfl)
      exact ⟨x, ⟨hx.1, comma_subset_compl (Or.inl rfl) hx.2⟩, hc (Or.inl rfl) hx⟩
    · obtain ⟨x, hx⟩ := hull_inter_comma_nonempty (σ := -1) (Or.inr rfl)
      exact ⟨x, ⟨hx.1, comma_subset_compl (Or.inr rfl) hx.2⟩, hc (Or.inr rfl) hx⟩

end CommaTrack
