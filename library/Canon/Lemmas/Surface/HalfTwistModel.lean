/-
The half twist of the standard pair of pants and the marking it gives.
-/
import Canon.Lemmas.Surface.PantsModel
import Canon.Lemmas.Topology.OrientationPreserving
import Mathlib.Analysis.Convex.Segment

/-!
# The half twist of the standard pair of pants

The half twist is a homeomorphism of the plane which fixes the outer circle, translates each
hole onto the other and preserves orientation.  It carries the standard seams to seams.

## Main results

* `Surface.Planar.halfTwistHomeo` and its values on the circles.
* `Surface.Planar.isPantsSeams_standardSeams`.
* `Surface.PantsModel.isPieceChart_lift_halfTwist`.
-/

open scoped Manifold Topology
open Metric Set

noncomputable section

namespace Surface.Planar

theorem continuous_profile (r s : ℝ) : Continuous (profile r s) := by
  unfold profile; fun_prop

theorem continuous_turn (a : ℂ) (θ r s : ℝ) : Continuous (turn a θ r s) := by
  unfold turn
  have := continuous_profile r s
  fun_prop

theorem norm_turn_sub (a : ℂ) (θ r s : ℝ) (z : ℂ) : ‖turn a θ r s z - a‖ = ‖z - a‖ := by
  rw [turn, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

theorem turn_neg (a : ℂ) (θ r s : ℝ) (z : ℂ) : turn a (-θ) r s (turn a θ r s z) = z := by
  rw [turn, norm_turn_sub, turn, add_sub_cancel_left, mul_assoc, ← Complex.exp_add]
  push_cast
  ring_nf
  simp

/-- A turn as a homeomorphism of the plane. -/
def turnHomeo (a : ℂ) (θ r s : ℝ) : ℂ ≃ₜ ℂ where
  toFun := turn a θ r s
  invFun := turn a (-θ) r s
  left_inv := turn_neg a θ r s
  right_inv z := by simpa using turn_neg a (-θ) r s z
  continuous_toFun := continuous_turn a θ r s
  continuous_invFun := continuous_turn a (-θ) r s

/-- The half twist as a homeomorphism of the plane. -/
def halfTwistHomeo : ℂ ≃ₜ ℂ :=
  ((turnHomeo 1 (-Real.pi) (1 / 2) (3 / 5)).trans (turnHomeo (-1) (-Real.pi) (1 / 2) (3 / 5))).trans
    (turnHomeo 0 Real.pi (8 / 5) 2)

theorem coe_halfTwistHomeo : ⇑halfTwistHomeo = halfTwist := rfl

theorem profile_eq_one {r s x : ℝ} (hrs : r < s) (hx : x ≤ r) : profile r s x = 1 := by
  have h : 1 ≤ (s - x) / (s - r) := by rw [le_div_iff₀ (sub_pos.2 hrs)]; linarith
  rw [profile, min_eq_left h, max_eq_right zero_le_one]

theorem profile_eq_zero {r s x : ℝ} (hrs : r < s) (hx : s ≤ x) : profile r s x = 0 := by
  have h : (s - x) / (s - r) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hx) (sub_pos.2 hrs).le
  rw [profile, max_eq_left ((min_le_right _ _).trans h)]

theorem turn_of_le {a : ℂ} {θ r s : ℝ} (hrs : r < s) {z : ℂ} (hz : ‖z - a‖ ≤ r) :
    turn a θ r s z = a + (z - a) * Complex.exp ((θ : ℂ) * Complex.I) := by
  rw [turn, profile_eq_one hrs hz, mul_one]

theorem turn_of_ge {a : ℂ} {θ r s : ℝ} (hrs : r < s) {z : ℂ} (hz : s ≤ ‖z - a‖) :
    turn a θ r s z = z := by
  rw [turn, profile_eq_zero hrs hz]
  simp

/-- Inside the disc of radius `8/5` the damped rotation is the point reflection. -/
theorem turn_pi_of_le {z : ℂ} (hz : ‖z‖ ≤ 8 / 5) : turn 0 Real.pi (8 / 5) 2 z = -z := by
  rw [turn_of_le (by norm_num) (by simpa using hz), Complex.exp_pi_mul_I]
  ring

theorem turn_negPi_of_le {a z : ℂ} (hz : ‖z - a‖ ≤ 1 / 2) :
    turn a (-Real.pi) (1 / 2) (3 / 5) z = 2 * a - z := by
  rw [turn_of_le (by norm_num) hz]
  push_cast
  rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
  ring

/-- The half twist translates the right hole onto the left one. -/
theorem halfTwist_right {z : ℂ} (hz : ‖z - 1‖ ≤ 1 / 2) : halfTwist z = z - 2 := by
  have h1 : turn 1 (-Real.pi) (1 / 2) (3 / 5) z = 2 - z := by
    rw [turn_negPi_of_le hz]; ring
  have h2 : turn (-1) (-Real.pi) (1 / 2) (3 / 5) (2 - z) = 2 - z := by
    refine turn_of_ge (by norm_num) ?_
    have h := norm_sub_norm_le (2 : ℂ) (z - 1)
    rw [Complex.norm_ofNat, show (2 : ℂ) - (z - 1) = 2 - z - -1 by ring] at h
    linarith
  have h3 : ‖2 - z‖ ≤ 8 / 5 := by
    have h := norm_sub_le (1 : ℂ) (z - 1)
    rw [norm_one, show (1 : ℂ) - (z - 1) = 2 - z by ring] at h
    linarith
  simp only [halfTwist, Function.comp_apply, h1, h2, turn_pi_of_le h3, neg_sub]

/-- The half twist translates the left hole onto the right one. -/
theorem halfTwist_left {z : ℂ} (hz : ‖z + 1‖ ≤ 1 / 2) : halfTwist z = z + 2 := by
  have h1 : turn 1 (-Real.pi) (1 / 2) (3 / 5) z = z := by
    refine turn_of_ge (by norm_num) ?_
    have h := norm_sub_le (z + 1) (z - 1)
    rw [show z + 1 - (z - 1) = (2 : ℂ) by ring, Complex.norm_ofNat] at h
    linarith
  have h2 : turn (-1) (-Real.pi) (1 / 2) (3 / 5) z = -2 - z := by
    rw [turn_negPi_of_le (by rwa [sub_neg_eq_add])]; ring
  have h3 : ‖-2 - z‖ ≤ 8 / 5 := by
    have h := norm_sub_le (-1 : ℂ) (z + 1)
    rw [norm_neg, norm_one, show (-1 : ℂ) - (z + 1) = -2 - z by ring] at h
    linarith
  rw [halfTwist, Function.comp_apply, Function.comp_apply, h1, h2, turn_pi_of_le h3]
  ring

/-- The half twist is the identity outside the disc of radius `2`. -/
theorem halfTwist_outer {z : ℂ} (hz : 2 ≤ ‖z‖) : halfTwist z = z := by
  have h1 : 3 / 5 ≤ ‖z - 1‖ := by
    have := norm_sub_norm_le z 1
    rw [norm_one] at this
    linarith
  have h2 : 3 / 5 ≤ ‖z - -1‖ := by
    have := norm_sub_norm_le z (-1)
    rw [norm_neg, norm_one] at this
    linarith
  rw [halfTwist, Function.comp_apply, Function.comp_apply, turn_of_ge (by norm_num) h1,
    turn_of_ge (by norm_num) h2, turn_of_ge (by norm_num) (by simpa using hz)]

theorem mem_openHoledDisc_pants {z : ℂ} :
    z ∈ openHoledDisc 2 pantsHoles ↔ ‖z‖ < 2 ∧ 1 / 2 < ‖z + 1‖ ∧ 1 / 2 < ‖z - 1‖ := by
  simp [openHoledDisc, pantsHoles, dist_eq_norm]

/-- The half twist maps the open pair of pants to itself. -/
theorem halfTwist_mem_iff {z : ℂ} :
    halfTwist z ∈ openHoledDisc 2 pantsHoles ↔ z ∈ openHoledDisc 2 pantsHoles := by
  have hinj : Function.Injective halfTwist := coe_halfTwistHomeo ▸ halfTwistHomeo.injective
  simp only [mem_openHoledDisc_pants]
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨?_, ?_, ?_⟩
    · by_contra h
      rw [halfTwist_outer (not_lt.1 h)] at h0
      exact h h0
    · by_contra h
      rw [halfTwist_left (not_lt.1 h), show z + 2 - 1 = z + 1 by ring] at h2
      exact h h2
    · by_contra h
      rw [halfTwist_right (not_lt.1 h), show z - 2 + 1 = z - 1 by ring] at h1
      exact h h1
  · rintro ⟨h0, h1, h2⟩
    refine ⟨?_, ?_, ?_⟩
    · by_contra h
      have := hinj (halfTwist_outer (not_lt.1 h))
      rw [this] at h
      exact h h0
    · by_contra h
      have e : halfTwist (halfTwist z + 2) = halfTwist z := by
        rw [halfTwist_right (by rw [show halfTwist z + 2 - 1 = halfTwist z + 1 by ring]
                                exact not_lt.1 h)]
        ring
      rw [← hinj e, show halfTwist z + 2 - 1 = halfTwist z + 1 by ring] at h2
      exact h h2
    · by_contra h
      have e : halfTwist (halfTwist z - 2) = halfTwist z := by
        rw [halfTwist_left (by rw [show halfTwist z - 2 + 1 = halfTwist z - 1 by ring]
                               exact not_lt.1 h)]
        ring
      rw [← hinj e, show halfTwist z - 2 + 1 = halfTwist z - 1 by ring] at h1
      exact h h1

/-- The half twist carries the open pair of pants onto itself. -/
theorem halfTwist_image_open :
    halfTwist '' openHoledDisc 2 pantsHoles = openHoledDisc 2 pantsHoles := by
  ext z
  refine ⟨?_, fun hz => ?_⟩
  · rintro ⟨w, hw, rfl⟩
    exact halfTwist_mem_iff.2 hw
  · obtain ⟨w, hw⟩ := halfTwistHomeo.surjective z
    rw [coe_halfTwistHomeo] at hw
    exact ⟨w, halfTwist_mem_iff.1 (hw.symm ▸ hz), hw⟩

/-- A turn preserves orientation. -/
theorem isOrientationPreservingAt_turn (a : ℂ) (θ r s : ℝ) (x : ℂ) :
    IsOrientationPreservingAt (turn a θ r s) x := by
  have hp := continuous_profile r s
  refine isOrientationPreservingAt_of_homotopy (continuous_turn a θ r s).continuousAt one_pos
    (fun t y => turn a ((1 - t) * θ) r s y - turn a ((1 - t) * θ) r s x) ?_
    (fun y _ => by simp) (fun y _ => by simp [turn]) fun t _ y hy => ?_
  · unfold turn
    fun_prop
  · rw [sub_ne_zero]
    exact (turnHomeo a ((1 - t) * θ) r s).injective.ne hy.2

/-- The half twist preserves orientation. -/
theorem isOrientationPreservingAt_halfTwist (x : ℂ) : IsOrientationPreservingAt halfTwist x :=
  (isOrientationPreservingAt_turn _ _ _ _ _).comp
    ((isOrientationPreservingAt_turn _ _ _ _ _).comp (isOrientationPreservingAt_turn _ _ _ _ x))

theorem halfTwist_leftPoint : halfTwist leftPoint = rightPoint := by
  rw [halfTwist_left (by rw [leftPoint, show (-1 - Complex.I / 2 + 1 : ℂ) = -(Complex.I / 2) by ring]
                         simp)]
  simp only [leftPoint, rightPoint]; ring

theorem halfTwist_rightPoint : halfTwist rightPoint = leftPoint := by
  rw [halfTwist_right (by simp [rightPoint])]
  simp only [leftPoint, rightPoint]; ring

theorem halfTwist_outerPoint : halfTwist outerPoint = outerPoint :=
  halfTwist_outer (by simp [outerPoint])

/-- A segment of which all inner points lie in the open pair of pants is an arc. -/
theorem isPantsArc_segment {p q : ℂ} (hpq : p ≠ q)
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, AffineMap.lineMap p q t ∈ openHoledDisc 2 pantsHoles) :
    IsPantsArc (segment ℝ p q) p q := by
  refine ⟨fun t => AffineMap.lineMap p q (t : ℝ), ?_, ?_, by simp, by simp, fun t h0 h1 => ?_⟩
  · refine (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
    · exact AffineMap.lineMap_continuous.comp continuous_subtype_val
    · exact (AffineMap.lineMap_injective ℝ hpq).comp Subtype.val_injective
  · rw [segment_eq_image_lineMap, ← Subtype.range_val (s := Icc (0 : ℝ) 1), ← range_comp]
    rfl
  · exact h t ⟨lt_of_le_of_ne t.2.1 fun e => h0 (Subtype.ext e.symm),
      lt_of_le_of_ne t.2.2 fun e => h1 (Subtype.ext e)⟩

theorem sq_bounds {z : ℂ} (h0 : z.re * z.re + z.im * z.im < 4)
    (h1 : 1 / 4 < (z.re + 1) * (z.re + 1) + z.im * z.im)
    (h2 : 1 / 4 < (z.re - 1) * (z.re - 1) + z.im * z.im) : z ∈ openHoledDisc 2 pantsHoles := by
  rw [mem_openHoledDisc_pants]
  have e0 := Complex.sq_norm z
  have e1 := Complex.sq_norm (z + 1)
  have e2 := Complex.sq_norm (z - 1)
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, add_zero, sub_zero] at e0 e1 e2
  exact ⟨by nlinarith [norm_nonneg z], by nlinarith [norm_nonneg (z + 1)],
    by nlinarith [norm_nonneg (z - 1)]⟩

theorem isPantsArc_leftRight :
    IsPantsArc (segment ℝ leftPoint rightPoint) leftPoint rightPoint := by
  refine isPantsArc_segment (by simp [leftPoint, rightPoint]; norm_num) fun t ⟨h0, h1⟩ => ?_
  refine sq_bounds ?_ ?_ ?_ <;>
    simp [AffineMap.lineMap_apply_module, leftPoint, rightPoint] <;> nlinarith

theorem isPantsArc_leftOuter :
    IsPantsArc (segment ℝ leftPoint outerPoint) leftPoint outerPoint := by
  refine isPantsArc_segment ?_ fun t ⟨h0, h1⟩ => ?_
  · intro h
    have := congrArg Complex.re h
    simp [leftPoint, outerPoint] at this
  · refine sq_bounds ?_ ?_ ?_ <;>
      simp [AffineMap.lineMap_apply_module, leftPoint, outerPoint] <;> nlinarith

theorem isPantsArc_rightOuter :
    IsPantsArc (segment ℝ rightPoint outerPoint) rightPoint outerPoint := by
  refine isPantsArc_segment ?_ fun t ⟨h0, h1⟩ => ?_
  · intro h
    have := congrArg Complex.re h
    simp [rightPoint, outerPoint] at this
  · refine sq_bounds ?_ ?_ ?_ <;>
      simp [AffineMap.lineMap_apply_module, rightPoint, outerPoint] <;> nlinarith

/-- The three standard segments form seams. -/
theorem isPantsSeams_standardSeams : IsPantsSeams standardSeams := by
  refine ⟨_, _, _, isPantsArc_leftRight, isPantsArc_leftOuter, isPantsArc_rightOuter, ?_, ?_, ?_,
    rfl⟩ <;>
  · refine subset_antisymm ?_ (singleton_subset_iff.2 ⟨?_, ?_⟩)
    · rintro z ⟨ha, hb⟩
      rw [segment_eq_image_lineMap] at ha hb
      obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := ha
      obtain ⟨t, ⟨ht0, ht1⟩, h⟩ := hb
      rw [Complex.ext_iff] at h
      simp [AffineMap.lineMap_apply_module, leftPoint, rightPoint, outerPoint] at h
      rw [mem_singleton_iff, Complex.ext_iff]
      simp [AffineMap.lineMap_apply_module, leftPoint, rightPoint, outerPoint]
      obtain ⟨h₁, h₂⟩ := h
      constructor <;> nlinarith
    all_goals first | exact left_mem_segment ℝ _ _ | exact right_mem_segment ℝ _ _

/-- An arc read backwards is an arc. -/
theorem IsPantsArc.symm {A : Set ℂ} {p q : ℂ} (h : IsPantsArc A p q) : IsPantsArc A q p := by
  obtain ⟨γ, hγ, hr, h0, h1, hi⟩ := h
  refine ⟨γ ∘ unitInterval.symm, hγ.comp unitInterval.symmHomeomorph.isEmbedding, ?_, by simp [h1],
    by simp [h0], fun t ht0 ht1 => hi _ ?_ ?_⟩
  · rw [range_comp, show range unitInterval.symm = univ from
      unitInterval.symmHomeomorph.surjective.range_eq, image_univ, hr]
  · exact fun e => ht1 (unitInterval.symmHomeomorph.injective (e.trans unitInterval.symm_one.symm))
  · exact fun e => ht0 (unitInterval.symmHomeomorph.injective (e.trans unitInterval.symm_zero.symm))

/-- The half twist carries arcs to arcs. -/
theorem IsPantsArc.halfTwist {A : Set ℂ} {p q : ℂ} (h : IsPantsArc A p q) :
    IsPantsArc (Planar.halfTwist '' A) (Planar.halfTwist p) (Planar.halfTwist q) := by
  obtain ⟨γ, hγ, hr, h0, h1, hi⟩ := h
  refine ⟨Planar.halfTwist ∘ γ, halfTwistHomeo.isEmbedding.comp hγ, by rw [range_comp, hr],
    by simp [h0], by simp [h1], fun t ht0 ht1 => halfTwist_mem_iff.2 (hi t ht0 ht1)⟩

/-- The half twist carries seams to seams. -/
theorem IsPantsSeams.halfTwist {T : Set (Set ℂ)} (h : IsPantsSeams T) :
    IsPantsSeams ((fun s => Planar.halfTwist '' s) '' T) := by
  obtain ⟨A, B, C, hA, hB, hC, hAB, hAC, hBC, rfl⟩ := h
  have hinj : Function.Injective Planar.halfTwist := halfTwistHomeo.injective
  refine ⟨Planar.halfTwist '' A, Planar.halfTwist '' C, Planar.halfTwist '' B, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · simpa [halfTwist_leftPoint, halfTwist_rightPoint] using hA.halfTwist.symm
  · simpa [halfTwist_rightPoint, halfTwist_outerPoint] using hC.halfTwist
  · simpa [halfTwist_leftPoint, halfTwist_outerPoint] using hB.halfTwist
  · rw [← image_inter hinj, hAC, image_singleton, halfTwist_rightPoint]
  · rw [← image_inter hinj, hAB, image_singleton, halfTwist_leftPoint]
  · rw [← image_inter hinj, inter_comm, hBC, image_singleton, halfTwist_outerPoint]
  · simp [image_insert_eq, pair_comm]

end Surface.Planar

namespace Surface.PantsModel

open Planar (pantsHoles)

theorem isPantsArc_subset {A : Set ℂ} {p q : ℂ} (h : Planar.IsPantsArc A p q)
    (hp : p ∈ pants.carrier) (hq : q ∈ pants.carrier) :
    A ⊆ pants.carrier ∧ (A ∩ pants.inner).Nonempty := by
  obtain ⟨γ, -, rfl, h0, h1, hi⟩ := h
  refine ⟨?_, γ ⟨1 / 2, by norm_num, by norm_num⟩, mem_range_self _, ?_⟩
  · rintro z ⟨t, rfl⟩
    by_cases ht0 : t = 0
    · rwa [ht0, h0]
    by_cases ht1 : t = 1
    · rwa [ht1, h1]
    exact pants.inner_subset_carrier (inner_eq ▸ hi t ht0 ht1)
  · rw [inner_eq]
    refine hi _ (fun e => ?_) (fun e => ?_) <;> · rw [Subtype.ext_iff] at e; norm_num at e

theorem vertex_mem {z : ℂ} (hz : z ∈ ({Planar.leftPoint, Planar.rightPoint,
    Planar.outerPoint} : Set ℂ)) : z ∈ pants.carrier := by
  refine (vertices_subset ?_).1
  rw [vertices_eq]
  simp only [mem_insert_iff, mem_singleton_iff] at hz ⊢
  tauto

/-- Seams lie in the pair of pants and meet its interior. -/
theorem seams_subset {T : Set (Set ℂ)} (hT : Planar.IsPantsSeams T) {A : Set ℂ} (hA : A ∈ T) :
    A ⊆ pants.carrier ∧ (A ∩ pants.inner).Nonempty := by
  obtain ⟨A', B, C, hA', hB, hC, -, -, -, rfl⟩ := hT
  rcases hA with rfl | rfl | rfl
  · exact isPantsArc_subset hA' (vertex_mem (by simp)) (vertex_mem (by simp))
  · exact isPantsArc_subset hB (vertex_mem (by simp)) (vertex_mem (by simp))
  · exact isPantsArc_subset hC (vertex_mem (by simp)) (vertex_mem (by simp))

/-- In the pair of pants every lifted seam meets the interior. -/
theorem seamsIn_lift {T : Set (Set ℂ)} (hT : Planar.IsPantsSeams T) :
    seamsIn ((fun s => lift '' s) '' T) (lift '' Planar.openHoledDisc 2 pantsHoles) =
      (fun s => lift '' s) '' T := by
  refine subset_antisymm (fun _ h => h.1) ?_
  rintro _ ⟨A, hA, rfl⟩
  obtain ⟨z, hzA, hz⟩ := (seams_subset hT hA).2
  exact ⟨mem_image_of_mem _ hA, lift z, mem_image_of_mem _ hzA, mem_image_of_mem _ (inner_eq ▸ hz)⟩

/-- Without curves the interior is the only piece. -/
theorem eq_of_isCutComponent {U : Set Pants} (hU : IsCutComponent (𝓡∂ 2) ∅ U) :
    U = lift '' pants.inner := by
  obtain ⟨x, hx, rfl⟩ := hU
  obtain ⟨y, hy, e⟩ := isCutComponent_lift
  rw [e]
  refine (connectedComponentIn_eq ?_).symm
  rw [← e, lift_image pants.inner_subset_carrier]
  rw [sdiff_boundary] at hx
  exact hx

/-- Each lowest point of a circle is a limit of interior points. -/
theorem vertex_mem_closure {v : ℂ} (hv : v ∈ Planar.vertices 2 pantsHoles) :
    lift v ∈ closure (lift '' pants.inner : Set Pants) := by
  have key : ∀ {A : Set ℂ} {p q : ℂ}, Planar.IsPantsArc A p q → p ∈ pants.carrier →
      q ∈ pants.carrier → lift p ∈ closure (lift '' pants.inner : Set Pants) := by
    rintro A p q h hp hq
    have hA := (isPantsArc_subset h hp hq).1
    obtain ⟨γ, hγ, rfl, h0, -, hi⟩ := h
    have hc : Continuous (lift ∘ γ) :=
      continuousOn_lift.comp_continuous hγ.continuous fun t => hA (mem_range_self t)
    have hd : (0 : unitInterval) ∈ closure (Ioo 0 1) := by
      rw [closure_Ioo (zero_ne_one)]
      exact left_mem_Icc.2 zero_le_one
    refine h0 ▸ closure_mono ?_ (image_closure_subset_closure_image hc (mem_image_of_mem _ hd))
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨γ t, inner_eq ▸ hi t ht.1.ne' ht.2.ne, rfl⟩
  rw [vertices_eq] at hv
  rcases hv with rfl | rfl | rfl
  · exact key Planar.isPantsArc_leftOuter.symm (vertex_mem (by simp)) (vertex_mem (by simp))
  · exact key Planar.isPantsArc_leftRight (vertex_mem (by simp)) (vertex_mem (by simp))
  · exact key Planar.isPantsArc_rightOuter (vertex_mem (by simp)) (vertex_mem (by simp))

/-- In a chart of the pair of pants without curves the lowest points of the three circles have
three different images, which lie on the boundary. -/
theorem injOn_vertices {φ : ℂ → Pants}
    (hφ : IsPieceChart eSurface ∅ (∅ ∪ eSurface.markedPoints) 2 pantsHoles φ) :
    InjOn φ (Planar.vertices 2 pantsHoles) ∧
      MapsTo φ (Planar.vertices 2 pantsHoles) ((𝓡∂ 2).boundary Pants) := by
  obtain ⟨hcont, -, hcut, -, hcirc, hv⟩ := hφ
  have hmark : MapsTo φ (Planar.vertices 2 pantsHoles) eSurface.markedPoints := fun z hz =>
    (hv hz).resolve_left (notMem_empty _)
  refine ⟨?_, fun z hz => eSurface.markedPoints_subset (hmark hz)⟩
  have hU := eq_of_isCutComponent hcut
  have hclosed : IsClosed (φ '' pants.carrier) := by
    have hk : IsCompact pants.carrier := by
      have := pants.compactSpace (by simp [pants])
      exact isCompact_iff_compactSpace.2 this
    exact (hk.image_of_continuousOn (hcont.mono carrier_eq.subset)).isClosed
  have hsub : eSurface.markedPoints ⊆ φ '' Planar.vertices 2 pantsHoles := by
    intro m hm
    have hmb := eSurface.markedPoints_subset hm
    have hmem : m ∈ φ '' pants.carrier := by
      refine hclosed.closure_subset_iff.2 ?_ (by
        have h := vertex_mem_closure hm
        rwa [lift_val] at h)
      rw [← hU, ← inner_eq]
      exact image_mono pants.inner_subset_carrier
    obtain ⟨z, hz, rfl⟩ := hmem
    obtain ⟨k, hk⟩ : ∃ k, z ∈ sphere (pants.centre k) (pants.radius k) := by
      refine pants.mem_sdiff_inner.1 ⟨hz, fun hzi => ?_⟩
      have h1 : φ z ∈ φ '' Planar.openHoledDisc 2 pantsHoles :=
        mem_image_of_mem _ (inner_eq ▸ hzi)
      rw [hU, lift_image pants.inner_subset_carrier] at h1
      rw [boundary_eq] at hmb
      exact hmb.2 h1
    have hC : sphere (pants.centre k) (pants.radius k) ∈ Planar.circles 2 pantsHoles :=
      circles_eq ▸ mem_range_self k
    obtain ⟨y, hy, he⟩ := ((hcirc _ hC).2).resolve_left (notMem_empty _)
    let w : Fin 3 → ℂ := ![Planar.outerPoint, Planar.leftPoint, Planar.rightPoint]
    have hw : w k ∈ Planar.vertices 2 pantsHoles ∧
        w k ∈ sphere (pants.centre k) (pants.radius k) := by
      rw [vertices_eq]
      fin_cases k <;> simp [w, pants, Planar.outerPoint, Planar.leftPoint, Planar.rightPoint]
      rw [show (-1 - Complex.I / 2 + 1 : ℂ) = -(Complex.I / 2) by ring]
      simp
    refine ⟨w k, hw.1, ?_⟩
    have h1 : φ z ∈ connectedComponentIn ((𝓡∂ 2).boundary Pants) y := he ▸ mem_image_of_mem φ hk
    have h2 : φ (w k) ∈ connectedComponentIn ((𝓡∂ 2).boundary Pants) y :=
      he ▸ mem_image_of_mem φ hw.2
    obtain ⟨r, -, huniq⟩ := eSurface.existsUnique_markedPoint y hy
    exact (huniq _ ⟨hmark hw.1, h2⟩).trans (huniq _ ⟨hm, h1⟩).symm
  have hfin : (Planar.vertices 2 pantsHoles).Finite := by
    rw [vertices_eq]; exact toFinite _
  have himg : φ '' Planar.vertices 2 pantsHoles = eSurface.markedPoints :=
    subset_antisymm hmark.image_subset hsub
  have hinjv : InjOn lift (Planar.vertices 2 pantsHoles) :=
    injOn_lift.mono fun z hz => (vertices_subset hz).1
  have hlift : lift '' Planar.vertices 2 pantsHoles = eSurface.markedPoints := by
    rw [lift_image fun z hz => (vertices_subset hz).1]
    rfl
  refine injOn_of_ncard_image_eq ?_ hfin
  rw [himg, ← hlift, hinjv.ncard_image]

/-- The lift after the half twist is a chart. -/
theorem isPieceChart_lift_halfTwist :
    IsPieceChart eSurface ∅ (∅ ∪ eSurface.markedPoints) 2 pantsHoles
      (lift ∘ Planar.halfTwist) := by
  have hopen : (lift ∘ Planar.halfTwist) '' Planar.openHoledDisc 2 pantsHoles =
      lift '' Planar.openHoledDisc 2 pantsHoles := by
    rw [image_comp, Planar.halfTwist_image_open]
  obtain ⟨hc, hi, hcut, hori, hcirc, hv⟩ := isPieceChart_lift
  have hcircles : ∀ C ∈ Planar.circles 2 pantsHoles,
      Planar.halfTwist '' C ∈ Planar.circles 2 pantsHoles := by
    intro C hC
    simp only [Planar.circles, pantsHoles, Finset.coe_insert, Finset.coe_singleton,
      image_insert_eq, image_singleton, mem_insert_iff, mem_singleton_iff] at hC ⊢
    rcases hC with rfl | rfl | rfl
    · refine Or.inl ((image_congr fun z hz => Planar.halfTwist_outer ?_).trans (image_id' _))
      simp [mem_sphere_iff_norm] at hz
      exact hz.ge
    · refine Or.inr (Or.inr ((image_congr fun z hz => Planar.halfTwist_left ?_).trans ?_))
      · simp [mem_sphere_iff_norm] at hz ⊢
        exact hz.le
      · ext z
        simp only [mem_image, mem_sphere_iff_norm]
        exact ⟨fun ⟨w, hw, e⟩ => by rw [← e]; ring_nf at hw ⊢; exact hw,
          fun h => ⟨z - 2, by ring_nf at h ⊢; exact h, by ring⟩⟩
    · refine Or.inr (Or.inl ((image_congr fun z hz => Planar.halfTwist_right ?_).trans ?_))
      · simp [mem_sphere_iff_norm] at hz ⊢
        exact hz.le
      · ext z
        simp only [mem_image, mem_sphere_iff_norm]
        exact ⟨fun ⟨w, hw, e⟩ => by rw [← e]; ring_nf at hw ⊢; exact hw,
          fun h => ⟨z + 2, by ring_nf at h ⊢; exact h, by ring⟩⟩
  have hmaps : MapsTo Planar.halfTwist (Planar.holedDisc 2 pantsHoles)
      (Planar.holedDisc 2 pantsHoles) := by
    intro z hz
    rw [← carrier_eq] at hz ⊢
    by_cases hzi : z ∈ pants.inner
    · rw [inner_eq] at hzi
      exact pants.inner_subset_carrier (inner_eq ▸ Planar.halfTwist_mem_iff.2 hzi)
    · obtain ⟨k, hk⟩ := pants.mem_sdiff_inner.1 ⟨hz, hzi⟩
      obtain ⟨j, hj⟩ := circles_eq ▸ hcircles _ (circles_eq ▸ mem_range_self k)
      have hmem : Planar.halfTwist z ∈ Planar.halfTwist '' sphere (pants.centre k) (pants.radius k) :=
        mem_image_of_mem _ hk
      rw [← hj] at hmem
      exact pants.sphere_subset_carrier j hmem
  have hcont : Continuous Planar.halfTwist := Planar.halfTwistHomeo.continuous
  refine ⟨hc.comp hcont.continuousOn hmaps,
    hi.comp Planar.halfTwistHomeo.injective.injOn fun z hz => Planar.halfTwist_mem_iff.2 hz,
    hopen ▸ hcut, fun z hz => ?_, fun C hC => ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨A, hA, hdeg⟩ := hori _ (Planar.halfTwist_mem_iff.2 hz)
    exact ⟨A, hA, hdeg.comp (Planar.isOrientationPreservingAt_halfTwist z)⟩
  · exact (hcirc _ (hcircles C hC)).1.comp Planar.halfTwistHomeo.injective.injOn
      (mapsTo_image _ _)
  · rw [image_comp]
    exact (hcirc _ (hcircles C hC)).2
  · refine hv.comp fun z hz => ?_
    rw [vertices_eq] at hz ⊢
    rcases hz with rfl | rfl | rfl <;>
      simp [Planar.halfTwist_leftPoint, Planar.halfTwist_rightPoint, Planar.halfTwist_outerPoint]

end Surface.PantsModel
