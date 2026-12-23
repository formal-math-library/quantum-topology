/-
Volumes of double wedges and the angle sum at the apex of a polyhedral cone.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# The angle sum at the apex of a polyhedral cone

The vectors of the unit ball of Euclidean 3-space whose orthogonal plane separates two given
vectors fill the part `angle / π` of the ball.  A plane through the apex of a convex cone with
interior either supports the cone or crosses its frontier in two rays.  Hence, if sectors cover
the frontier of the cone, their angles add up to at least `2π` less `4π` times the part of the
ball filled by the polar cone.

## Main results

* `LowDimensionalTopology.Polyhedron.volume_doubleWedge`
* `LowDimensionalTopology.Polyhedron.two_pi_sub_sum_angle_le`
-/

open MeasureTheory Set Real InnerProductGeometry
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace LowDimensionalTopology.Polyhedron

/-- Euclidean 3-space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The vectors of the unit ball whose orthogonal plane strictly separates `a` and `b`. -/
def doubleWedge (a b : E3) : Set E3 := {u | u ∈ Metric.ball 0 1 ∧ ⟪u, a⟫ * ⟪u, b⟫ < 0}

/-- The volume of the unit ball. -/
def ballVolume : ℝ := volume.real (Metric.ball (0 : E3) 1)

/-- The unit ball has positive volume. -/
theorem ballVolume_pos : 0 < ballVolume :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : E3) one_pos).ne' measure_ball_lt_top.ne

/-- The orthogonal plane of a nonzero vector is null. -/
theorem ae_inner_ne_zero {a : E3} (ha : a ≠ 0) : ∀ᵐ u : E3, ⟪u, a⟫ ≠ 0 := by
  have h : volume ((innerSL ℝ a).toLinearMap.ker : Set E3) = 0 := by
    refine Measure.addHaar_submodule _ _ fun h => ha ?_
    have h1 : a ∈ (innerSL ℝ a).toLinearMap.ker := h ▸ Submodule.mem_top
    simpa using h1
  rw [ae_iff]
  refine measure_mono_null (fun u hu => ?_) h
  simp only [mem_ofPred_eq, ne_eq, not_not] at hu
  simpa [real_inner_comm] using hu

/-- A double wedge is measurable. -/
theorem measurableSet_doubleWedge (a b : E3) : MeasurableSet (doubleWedge a b) :=
  measurableSet_ball.inter (isOpen_lt (f := fun u : E3 => ⟪u, a⟫ * ⟪u, b⟫)
    (g := fun _ => (0 : ℝ)) (by fun_prop) continuous_const).measurableSet

/-- Positive factors do not change a double wedge. -/
theorem doubleWedge_smul {a b : E3} {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    doubleWedge (r • a) (s • b) = doubleWedge a b := by
  ext u
  simp only [doubleWedge, mem_ofPred_eq, real_inner_smul_right]
  refine and_congr_right fun _ => ?_
  rw [show r * ⟪u, a⟫ * (s * ⟪u, b⟫) = r * s * (⟪u, a⟫ * ⟪u, b⟫) by ring]
  exact ⟨fun h => by nlinarith [mul_pos hr hs], fun h => mul_neg_of_pos_of_neg (mul_pos hr hs) h⟩

/-- A linear isometry does not change the volume of a double wedge. -/
theorem volume_doubleWedge_map (f : E3 ≃ₗᵢ[ℝ] E3) (a b : E3) :
    volume.real (doubleWedge (f a) (f b)) = volume.real (doubleWedge a b) := by
  have h : f ⁻¹' doubleWedge (f a) (f b) = doubleWedge a b := by
    ext u
    simp [doubleWedge, f.inner_map_map]
  rw [← h, measureReal_def, measureReal_def,
    f.measurePreserving.measure_preimage (measurableSet_doubleWedge _ _).nullMeasurableSet]

/-- The unit vector at angle `θ` in the plane of the first two coordinates. -/
def planeDir (θ : ℝ) : E3 := !₂[cos θ, sin θ, 0]

/-- The direction is a unit vector. -/
theorem norm_planeDir (θ : ℝ) : ‖planeDir θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, sqrt_eq_one, Fin.sum_univ_three]
  simp [planeDir, cos_sq_add_sin_sq]

/-- The directions do not vanish. -/
theorem planeDir_ne_zero (θ : ℝ) : planeDir θ ≠ 0 := fun h => by
  simpa [h] using norm_planeDir θ

/-- The wedge function `θ ↦ volume`. -/
def wedgeFun (θ : ℝ) : ℝ := volume.real (doubleWedge (planeDir 0) (planeDir θ))

/-- A direction between two others splits their double wedge. -/
theorem volume_doubleWedge_add {a b c : E3} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : c = -a ∨ ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ b = α • a + β • c) :
    volume.real (doubleWedge a c) =
      volume.real (doubleWedge a b) + volume.real (doubleWedge b c) := by
  have hfin : ∀ x y : E3, volume (doubleWedge x y) ≠ ∞ := fun x y =>
    ((measure_mono fun u hu => hu.1).trans_lt measure_ball_lt_top).ne
  have hdis : Disjoint (doubleWedge a b) (doubleWedge b c) := by
    refine disjoint_left.2 fun u hu hu' => ?_
    obtain ⟨-, h1⟩ := hu
    obtain ⟨-, h2⟩ := hu'
    rcases h with rfl | ⟨α, β, hα, hβ, rfl⟩
    · rw [inner_neg_right] at h2
      nlinarith
    · have hac : 0 < ⟪u, a⟫ * ⟪u, c⟫ := by
        by_contra hn
        nlinarith [mul_pos (neg_pos.2 h1) (neg_pos.2 h2), sq_nonneg ⟪u, α • a + β • c⟫]
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at h1
      nlinarith [mul_nonneg hα (sq_nonneg ⟪u, a⟫), mul_nonneg hβ hac.le]
  rw [← measureReal_union hdis (measurableSet_doubleWedge b c) (hfin a b) (hfin b c)]
  refine measureReal_congr ?_
  filter_upwards [ae_inner_ne_zero ha, ae_inner_ne_zero hb, ae_inner_ne_zero hc] with u h1 h2 h3
  refine propext ⟨fun hu => ?_, fun hu => ?_⟩
  · rcases lt_trichotomy (⟪u, a⟫ * ⟪u, b⟫) 0 with h4 | h4 | h4
    · exact Or.inl ⟨hu.1, h4⟩
    · exact absurd h4 (mul_ne_zero h1 h2)
    · refine Or.inr ⟨hu.1, ?_⟩
      by_contra hn
      nlinarith [mul_pos h4 ((not_lt.1 hn).lt_of_ne (mul_ne_zero h2 h3).symm), hu.2,
        mul_self_pos.2 h2]
  · obtain ⟨hb1, h4⟩ | ⟨hb1, h4⟩ := hu
    all_goals refine ⟨hb1, ?_⟩
    all_goals rcases h with rfl | ⟨α, β, hα, hβ, rfl⟩
    any_goals (rw [inner_neg_right]; nlinarith [mul_self_pos.2 h1])
    all_goals
      by_contra hn
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at h4
      nlinarith [mul_nonneg hα (sq_nonneg ⟪u, a⟫), mul_nonneg hβ (sq_nonneg ⟪u, c⟫),
        mul_nonneg hβ (not_lt.1 hn), mul_nonneg hα (not_lt.1 hn)]

/-- The wedge function is additive on `[0, π]`. -/
theorem wedgeFun_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t ≤ π) :
    wedgeFun (s + t) = wedgeFun s + wedgeFun t := by
  have hrot : volume.real (doubleWedge (planeDir s) (planeDir (s + t))) = wedgeFun t := by
    set g : E3 →ₗ[ℝ] E3 :=
      { toFun := fun x => !₂[cos s * x 0 - sin s * x 1, sin s * x 0 + cos s * x 1, x 2]
        map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun r x => by ext i; fin_cases i <;> simp <;> ring } with hg
    have hn : ∀ x, ‖g x‖ = ‖x‖ := fun x => by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      simp only [Fin.sum_univ_three, hg, LinearMap.coe_mk, AddHom.coe_mk, norm_eq_abs, sq_abs]
      simp
      linear_combination (x 0 ^ 2 + x 1 ^ 2) * sin_sq_add_cos_sq s
    let f : E3 ≃ₗᵢ[ℝ] E3 := LinearIsometry.toLinearIsometryEquiv ⟨g, hn⟩ rfl
    have hf : ∀ r, f (planeDir r) = planeDir (s + r) := fun r => by
      show g (planeDir r) = _
      ext i
      fin_cases i <;> simp [hg, planeDir, cos_add, sin_add]
    have h := volume_doubleWedge_map f (planeDir 0) (planeDir t)
    rwa [hf, hf, add_zero] at h
  unfold wedgeFun at hrot ⊢
  rw [← hrot]
  refine volume_doubleWedge_add (planeDir_ne_zero _) (planeDir_ne_zero _) (planeDir_ne_zero _) ?_
  rcases hst.lt_or_eq with h | h
  · rcases eq_or_ne (s + t) 0 with h0 | h0
    · refine Or.inr ⟨1, 0, zero_le_one, le_rfl, ?_⟩
      rw [show s = 0 by linarith]
      simp
    · have hpos : 0 < sin (s + t) :=
        sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne (add_nonneg hs ht) h0.symm) h
      refine Or.inr ⟨sin t / sin (s + t), sin s / sin (s + t),
        div_nonneg (sin_nonneg_of_nonneg_of_le_pi ht (by linarith)) hpos.le,
        div_nonneg (sin_nonneg_of_nonneg_of_le_pi hs (by linarith)) hpos.le, ?_⟩
      have hc := sin_add s t
      ext i
      fin_cases i <;> simp [planeDir, cos_add]
      · field_simp
        linear_combination (cos s) * hc + sin t * sin_sq_add_cos_sq s
      · field_simp
  · left
    rw [h]
    ext i
    fin_cases i <;> simp [planeDir]

/-- The wedge function of a straight angle is the volume of the ball. -/
theorem wedgeFun_pi : wedgeFun π = ballVolume := by
  refine measureReal_congr ?_
  filter_upwards [ae_inner_ne_zero (planeDir_ne_zero 0)] with u hu
  have h : planeDir π = -planeDir 0 := by ext i; fin_cases i <;> simp [planeDir]
  refine propext ⟨fun h' => h'.1, fun h' => ⟨h', ?_⟩⟩
  rw [h, inner_neg_right]
  nlinarith [mul_self_pos.2 hu]

/-- The wedge function is proportional to the angle. -/
theorem wedgeFun_eq {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    wedgeFun θ = θ / π * ballVolume := by
  have hmono : ∀ s t, 0 ≤ s → s ≤ t → t ≤ π → wedgeFun s ≤ wedgeFun t := fun s t hs hst ht => by
    have h := wedgeFun_add hs (sub_nonneg.2 hst) (by linarith)
    rw [add_sub_cancel] at h
    have h0 : 0 ≤ wedgeFun (t - s) := measureReal_nonneg
    linarith
  have hnat : ∀ n : ℕ, 0 < n → ∀ j : ℕ, j ≤ n →
      wedgeFun (j * (π / n)) = j / n * ballVolume := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hu : ∀ j : ℕ, j ≤ n → wedgeFun (j * (π / n)) = j * wedgeFun (π / n) := by
      intro j
      induction j with
      | zero =>
        intro _
        have h := wedgeFun_add le_rfl le_rfl (by simpa using pi_pos.le)
        simp only [add_zero] at h
        simp only [Nat.cast_zero, zero_mul]
        linarith
      | succ j ih =>
        intro hj
        have hle : ((j : ℝ) + 1) * (π / n) ≤ π := by
          rw [mul_div_assoc', div_le_iff₀ hn', mul_comm π]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) pi_pos.le
        push_cast
        rw [add_one_mul, wedgeFun_add (by positivity) (by positivity) (by linarith),
          ih (by omega)]
        ring
    have hπn := hu n le_rfl
    rw [mul_div_cancel₀ _ hn'.ne', wedgeFun_pi] at hπn
    intro j hj
    rw [hu j hj, hπn]
    field_simp
  refine le_antisymm ?_ ?_ <;> refine le_of_forall_pos_le_add fun ε hε => ?_
  all_goals
    obtain ⟨n, hn⟩ := exists_nat_gt (ballVolume / ε)
    have hn0 : (0 : ℝ) < n := lt_trans (div_pos ballVolume_pos hε) hn
    have hnN : 0 < n := by exact_mod_cast hn0
    have hVe : ballVolume / n ≤ ε := by
      rw [div_lt_iff₀ hε] at hn
      rw [div_le_iff₀ hn0]
      linarith
    set j := ⌊θ / π * n⌋₊
    have hj0 : (j : ℝ) ≤ θ / π * n := Nat.floor_le (by positivity)
    have hj1 : θ / π * n < j + 1 := Nat.lt_floor_add_one _
    have hjn : j ≤ n := by
      refine Nat.floor_le_of_le ?_
      exact mul_le_of_le_one_left hn0.le ((div_le_one pi_pos).2 hπ)
    have hθj : (j : ℝ) * (π / n) ≤ θ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ pi_pos] at hj0
      rw [mul_div_assoc', div_le_iff₀ hn0]
      linarith
    have hV := ballVolume_pos
  · rcases hjn.lt_or_eq with h | h
    · have hθ' : θ ≤ ((j + 1 : ℕ) : ℝ) * (π / n) := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ pi_pos] at hj1
        push_cast
        rw [mul_div_assoc', le_div_iff₀ hn0]
        linarith
      have hle : ((j + 1 : ℕ) : ℝ) * (π / n) ≤ π := by
        rw [mul_div_assoc', div_le_iff₀ hn0, mul_comm π]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) pi_pos.le
      calc wedgeFun θ ≤ wedgeFun (((j + 1 : ℕ) : ℝ) * (π / n)) := hmono _ _ h0 hθ' hle
        _ = ((j + 1 : ℕ) : ℝ) / n * ballVolume := hnat n hnN (j + 1) h
        _ ≤ (θ / π + 1 / n) * ballVolume := by
          refine mul_le_mul_of_nonneg_right ?_ hV.le
          rw [div_le_iff₀ hn0]
          push_cast
          field_simp at hj0 ⊢
          linarith
        _ = θ / π * ballVolume + ballVolume / n := by ring
        _ ≤ _ := by linarith
    · have hθπ : θ = π := by
        refine le_antisymm hπ ?_
        rwa [h, mul_div_cancel₀ _ hn0.ne'] at hθj
      rw [hθπ, wedgeFun_pi, div_self pi_pos.ne', one_mul]
      linarith
  · calc θ / π * ballVolume ≤ (j + 1) / n * ballVolume := by
          refine mul_le_mul_of_nonneg_right ?_ hV.le
          rw [le_div_iff₀ hn0]
          linarith
      _ = j / n * ballVolume + ballVolume / n := by ring
      _ = wedgeFun (j * (π / n)) + ballVolume / n := by rw [hnat n hnN j hjn]
      _ ≤ wedgeFun θ + ε := by linarith [hmono _ _ (by positivity) hθj hπ]

/-- **The volume of a double wedge.** -/
theorem volume_doubleWedge {a b : E3} (ha : a ≠ 0) (hb : b ≠ 0) :
    volume.real (doubleWedge a b) = angle a b / π * ballVolume := by
  rw [← wedgeFun_eq (angle_nonneg a b) (angle_le_pi a b)]
  set a₁ := ‖a‖⁻¹ • a
  set b₁ := ‖b‖⁻¹ • b
  have han : ‖a₁‖ = 1 := norm_smul_inv_norm ha
  have hbn : ‖b₁‖ = 1 := norm_smul_inv_norm hb
  have h1 : doubleWedge a₁ b₁ = doubleWedge a b :=
    doubleWedge_smul (inv_pos.2 (norm_pos_iff.2 ha)) (inv_pos.2 (norm_pos_iff.2 hb))
  have hang : angle a₁ b₁ = angle a b := by
    rw [angle_smul_left_of_pos _ _ (inv_pos.2 (norm_pos_iff.2 ha)),
      angle_smul_right_of_pos _ _ (inv_pos.2 (norm_pos_iff.2 hb))]
  have hcos : cos (angle a b) = ⟪a₁, b₁⟫ := by
    rw [← hang, cos_angle, han, hbn, one_mul, div_one]
  obtain ⟨w, hw, hwa, hdec⟩ : ∃ w : E3, ‖w‖ = 1 ∧ ⟪a₁, w⟫ = 0 ∧
      b₁ = cos (angle a b) • a₁ + sin (angle a b) • w := by
    set r := b₁ - ⟪a₁, b₁⟫ • a₁ with hr
    have haa : ⟪a₁, a₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, han, one_pow]
    have hbb : ⟪b₁, b₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hbn, one_pow]
    have hr2 : ‖r‖ = sin (angle a b) := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (sin_angle_nonneg _ _), sin_sq, hcos,
        ← real_inner_self_eq_norm_sq]
      simp only [hr, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        haa, hbb, real_inner_comm a₁ b₁]
      ring
    rcases eq_or_ne r 0 with h0 | h0
    · obtain ⟨w, hw⟩ : ∃ w : E3, w ∈ (ℝ ∙ a₁)ᗮ ∧ w ≠ 0 := by
        refine Submodule.exists_mem_ne_zero_of_ne_bot fun hb => ?_
        have := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ a₁)
        rw [hb, finrank_bot, finrank_span_singleton (norm_ne_zero_iff.1 (by simp [han])),
          finrank_euclideanSpace_fin] at this
        omega
      refine ⟨‖w‖⁻¹ • w, norm_smul_inv_norm hw.2, ?_, ?_⟩
      · rw [real_inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.1 hw.1,
          mul_zero]
      · rw [← hr2, h0, norm_zero, zero_smul, add_zero, hcos, ← sub_eq_zero]
        exact h0
    · refine ⟨‖r‖⁻¹ • r, norm_smul_inv_norm h0, ?_, ?_⟩
      · simp only [real_inner_smul_right, hr, inner_sub_right, haa]
        ring
      · rw [← hr2, smul_smul ‖r‖, mul_inv_cancel₀ (norm_ne_zero_iff.2 h0), one_smul, hcos, hr]
        abel
  have hon : Orthonormal ℝ (({0, 1} : Set (Fin 3)).domRestrict (![a₁, w, 0] : Fin 3 → E3)) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      simp [Set.domRestrict, Subtype.ext_iff, han, hw, hwa, real_inner_comm a₁ w]
  obtain ⟨e, he⟩ := hon.exists_orthonormalBasis_extension_of_card_eq
    (card_ι := by simp)
  set f := (EuclideanSpace.basisFun (Fin 3) ℝ).equiv e (Equiv.refl _)
  have hf : ∀ θ, f (planeDir θ) = cos θ • a₁ + sin θ • w := fun θ => by
    have hd : planeDir θ = cos θ • EuclideanSpace.basisFun (Fin 3) ℝ 0 +
        sin θ • EuclideanSpace.basisFun (Fin 3) ℝ 1 := by
      ext i; fin_cases i <;> simp [planeDir]
    rw [hd, map_add, map_smul, map_smul, OrthonormalBasis.equiv_apply_basis,
      OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply, Equiv.refl_apply, he 0 (by simp),
      he 1 (by simp)]
    simp
  rw [← h1, wedgeFun, ← volume_doubleWedge_map f (planeDir 0), hf, hf, cos_zero, sin_zero,
    one_smul, zero_smul, add_zero, ← hdec]

/-- The polar cone of a set in the unit ball. -/
def polarBall (C : Set E3) : Set E3 := {u | u ∈ Metric.ball 0 1 ∧ ∀ y ∈ C, ⟪u, y⟫ ≤ 0}

/-- The polar cone is measurable. -/
theorem measurableSet_polarBall (C : Set E3) : MeasurableSet (polarBall C) := by
  refine measurableSet_ball.inter (IsClosed.measurableSet (?_ : IsClosed {u : E3 | ∀ y ∈ C, _}))
  rw [show {u : E3 | ∀ y ∈ C, ⟪u, y⟫ ≤ 0} = ⋂ y ∈ C, {u : E3 | ⟪u, y⟫ ≤ 0} by ext; simp]
  exact isClosed_biInter fun y _ =>
    isClosed_le (continuous_id.inner continuous_const) continuous_const

/-- A plane that does not support a cone with interior meets its frontier in two rays. -/
theorem exists_two_frontier_directions {s : Finset E3} (hs : s.Nonempty) {w : E3}
    (hw : ∀ a ∈ s, ⟪a, w⟫ < 0) {u : E3}
    (h₁ : ∃ y, (∀ a ∈ s, ⟪a, y⟫ ≤ 0) ∧ 0 < ⟪u, y⟫)
    (h₂ : ∃ y, (∀ a ∈ s, ⟪a, y⟫ ≤ 0) ∧ ⟪u, y⟫ < 0) :
    ∃ y₁ y₂ : E3, (∀ r : ℝ, 0 ≤ r → y₂ ≠ r • y₁) ∧ y₁ ≠ 0 ∧ y₂ ≠ 0 ∧
      ∀ y ∈ ({y₁, y₂} : Set E3), ⟪u, y⟫ = 0 ∧ (∀ a ∈ s, ⟪a, y⟫ ≤ 0) ∧
        ∃ a ∈ s, ⟪a, y⟫ = 0 := by
  obtain ⟨p, hp, hpu⟩ := h₁
  obtain ⟨q, hq, hqu⟩ := h₂
  obtain ⟨w₀, hw₀, hw₀u⟩ : ∃ w₀, (∀ a ∈ s, ⟪a, w₀⟫ < 0) ∧ ⟪u, w₀⟫ = 0 := by
    rcases lt_trichotomy ⟪u, w⟫ 0 with h | h | h
    · refine ⟨⟪u, p⟫ • w + (-⟪u, w⟫) • p, fun a ha => ?_, ?_⟩
      · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
        nlinarith [hw a ha, hp a ha]
      · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
        ring
    · exact ⟨w, hw, h⟩
    · refine ⟨(-⟪u, q⟫) • w + ⟪u, w⟫ • q, fun a ha => ?_, ?_⟩
      · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
        nlinarith [hw a ha, hq a ha]
      · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
        ring
  have hw₀0 : w₀ ≠ 0 := fun h => by
    obtain ⟨a, ha⟩ := hs
    simpa [h] using hw₀ a ha
  obtain ⟨v, hv, hv0⟩ : ∃ v : E3, v ∈ (Submodule.span ℝ ({u, w₀} : Set E3))ᗮ ∧ v ≠ 0 := by
    refine Submodule.exists_mem_ne_zero_of_ne_bot fun hb => ?_
    have h1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({u, w₀} : Set E3))
    have h2 : Module.finrank ℝ (Submodule.span ℝ ({u, w₀} : Set E3)) ≤ 2 := by
      have := finrank_span_finset_le_card (R := ℝ) ({u, w₀} : Finset E3)
      simp only [Finset.coe_pair] at this
      exact this.trans Finset.card_le_two
    rw [hb, finrank_bot, finrank_euclideanSpace_fin] at h1
    omega
  have hvu : ⟪u, v⟫ = 0 := Submodule.inner_right_of_mem_orthogonal
    (Submodule.subset_span (by simp)) hv
  have hvw : ⟪w₀, v⟫ = 0 := Submodule.inner_right_of_mem_orthogonal
    (Submodule.subset_span (by simp)) hv
  set g : ℝ → ℝ := fun φ => s.sup' hs fun a => ⟪a, cos φ • w₀ + sin φ • v⟫ with hg
  have hgc : Continuous g := Continuous.finset_sup'_apply hs fun a _ => by fun_prop
  have hg0 : g 0 < 0 := by
    simp only [hg, cos_zero, sin_zero, one_smul, zero_smul, add_zero]
    exact (Finset.sup'_lt_iff hs).2 hw₀
  obtain ⟨a₀, ha₀⟩ := hs
  have hgπ : ∀ φ, cos φ = -1 → sin φ = 0 → 0 < g φ := fun φ hc hsn => by
    simp only [hg, hc, hsn, neg_smul, one_smul, zero_smul, add_zero]
    refine (Finset.lt_sup'_iff _).2 ⟨a₀, ha₀, ?_⟩
    rw [inner_neg_right]
    linarith [hw₀ a₀ ha₀]
  obtain ⟨φ₁, hφ₁, hz₁⟩ := intermediate_value_Ioo pi_pos.le hgc.continuousOn
    ⟨hg0, hgπ π cos_pi sin_pi⟩
  obtain ⟨φ₂, hφ₂, hz₂⟩ := intermediate_value_Ioo' (neg_nonpos.2 pi_pos.le) hgc.continuousOn
    ⟨hg0, hgπ (-π) (by simp) (by simp)⟩
  have hmem : ∀ φ, g φ = 0 → ⟪u, cos φ • w₀ + sin φ • v⟫ = 0 ∧
      (∀ a ∈ s, ⟪a, cos φ • w₀ + sin φ • v⟫ ≤ 0) ∧
      ∃ a ∈ s, ⟪a, cos φ • w₀ + sin φ • v⟫ = 0 := fun φ hφ => by
    refine ⟨by simp [inner_add_right, real_inner_smul_right, hw₀u, hvu], fun a ha => ?_, ?_⟩
    · rw [← hφ]
      exact Finset.le_sup' (fun a => ⟪a, cos φ • w₀ + sin φ • v⟫) ha
    · obtain ⟨a, ha, h⟩ := s.exists_mem_eq_sup' _ fun a => ⟪a, cos φ • w₀ + sin φ • v⟫
      exact ⟨a, ha, h.symm.trans hφ⟩
  have hcoord : ∀ φ, ⟪v, cos φ • w₀ + sin φ • v⟫ = sin φ * ‖v‖ ^ 2 := fun φ => by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm w₀ v, hvw,
      real_inner_self_eq_norm_sq]
    ring
  have hs₁ : 0 < sin φ₁ := sin_pos_of_pos_of_lt_pi hφ₁.1 hφ₁.2
  have hs₂ : sin φ₂ < 0 := sin_neg_of_neg_of_neg_pi_lt hφ₂.2 hφ₂.1
  have hv2 : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.2 hv0) 2
  refine ⟨cos φ₁ • w₀ + sin φ₁ • v, cos φ₂ • w₀ + sin φ₂ • v, fun r hr h => ?_, fun h => ?_,
    fun h => ?_, fun y hy => ?_⟩
  · have := congrArg (fun x => ⟪v, x⟫) h
    simp only [real_inner_smul_right, hcoord] at this
    nlinarith [mul_nonneg hr (mul_pos hs₁ hv2).le, mul_neg_of_neg_of_pos hs₂ hv2]
  · have := hcoord φ₁
    rw [h, inner_zero_right] at this
    nlinarith [mul_pos hs₁ hv2]
  · have := hcoord φ₂
    rw [h, inner_zero_right] at this
    nlinarith [mul_neg_of_neg_of_pos hs₂ hv2]
  · rcases hy with rfl | rfl
    exacts [hmem _ hz₁, hmem _ hz₂]

/-- **The angle sum at an apex.** If sectors spanned by the pairs `S` cover the frontier of the
cone `{y | ∀ a ∈ s, ⟪a, y⟫ ≤ 0}`, which has interior, their angles miss at most the part of
`4π` that the polar cone fills in the ball. -/
theorem two_pi_sub_sum_angle_le {ι : Type*} (S : Finset ι) (p q : ι → E3)
    (hp : ∀ i ∈ S, p i ≠ 0) (hq : ∀ i ∈ S, q i ≠ 0) {s : Finset E3} (hs : s.Nonempty) {w : E3}
    (hw : ∀ a ∈ s, ⟪a, w⟫ < 0)
    (hcover : ∀ y, y ≠ 0 → (∀ a ∈ s, ⟪a, y⟫ ≤ 0) → (∃ a ∈ s, ⟪a, y⟫ = 0) →
      ∃ i ∈ S, ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ y = α • p i + β • q i) :
    2 * π - ∑ i ∈ S, angle (p i) (q i) ≤
      4 * π * volume.real (polarBall {y | ∀ a ∈ s, ⟪a, y⟫ ≤ 0}) / ballVolume := by
  classical
  set C : Set E3 := {y | ∀ a ∈ s, ⟪a, y⟫ ≤ 0}
  set N := polarBall C
  set N' := (fun u : E3 => -u) ⁻¹' N
  set B := Metric.ball (0 : E3) 1
  have hfin : ∀ A : Set E3, A ⊆ B → volume A ≠ ∞ := fun A h =>
    ((measure_mono h).trans_lt measure_ball_lt_top).ne
  have hN'B : N' ⊆ B := fun u hu => by simpa [B] using hu.1
  have hN' : volume.real N' = volume.real N := by
    rw [measureReal_def, measureReal_def]
    exact congrArg ENNReal.toReal ((LinearIsometryEquiv.neg ℝ).measurePreserving.measure_preimage
      (measurableSet_polarBall C).nullMeasurableSet)
  have hind : ∀ᵐ u : E3, 2 * B.indicator (1 : E3 → ℝ) u ≤
      ∑ i ∈ S, (doubleWedge (p i) (q i)).indicator (1 : E3 → ℝ) u +
        2 * (N.indicator (1 : E3 → ℝ) u + N'.indicator (1 : E3 → ℝ) u) := by
    have hne : ∀ᵐ u : E3, u ≠ 0 ∧ ∀ i ∈ S, ⟪u, p i⟫ ≠ 0 ∧ ⟪u, q i⟫ ≠ 0 := by
      refine Filter.Eventually.and (ae_iff.2 (by simp)) ?_
      refine (Filter.eventually_all_finset S).2 fun i hi => ?_
      exact (ae_inner_ne_zero (hp i hi)).and (ae_inner_ne_zero (hq i hi))
    filter_upwards [hne] with u ⟨hu0, hu⟩
    have hnn : ∀ A : Set E3, 0 ≤ A.indicator (1 : E3 → ℝ) u :=
      fun A => indicator_nonneg (fun _ _ => zero_le_one) u
    have hsum : 0 ≤ ∑ i ∈ S, (doubleWedge (p i) (q i)).indicator (1 : E3 → ℝ) u :=
      Finset.sum_nonneg fun i _ => hnn _
    by_cases huB : u ∈ B
    swap
    · rw [indicator_of_notMem huB]
      linarith [hnn N, hnn N']
    rw [indicator_of_mem huB]
    by_cases h1 : u ∈ N
    · rw [indicator_of_mem h1]
      simp only [Pi.one_apply]
      linarith [hnn N']
    by_cases h2 : u ∈ N'
    · rw [indicator_of_mem h2]
      simp only [Pi.one_apply]
      linarith [hnn N]
    obtain ⟨y₁, hy₁, hy₁u⟩ : ∃ y ∈ C, 0 < ⟪u, y⟫ := by
      by_contra h
      push Not at h
      exact h1 ⟨huB, h⟩
    obtain ⟨y₂, hy₂, hy₂u⟩ : ∃ y ∈ C, ⟪u, y⟫ < 0 := by
      by_contra h
      push Not at h
      refine h2 ⟨by simpa [B] using huB, fun y hy => ?_⟩
      rw [inner_neg_left]
      linarith [h y hy]
    obtain ⟨z₁, z₂, hne12, hz₁, hz₂, hz⟩ := exists_two_frontier_directions hs hw
      ⟨y₁, hy₁, hy₁u⟩ ⟨y₂, hy₂, hy₂u⟩
    obtain ⟨hu1, hc1, he1⟩ := hz z₁ (Or.inl rfl)
    obtain ⟨hu2, hc2, he2⟩ := hz z₂ (Or.inr rfl)
    obtain ⟨i, hi, α, β, hα, hβ, hzi⟩ := hcover z₁ hz₁ hc1 he1
    obtain ⟨j, hj, α', β', hα', hβ', hzj⟩ := hcover z₂ hz₂ hc2 he2
    have key : ∀ {k : ι} {z : E3} {a b : ℝ}, k ∈ S → z ≠ 0 → 0 ≤ a → 0 ≤ b →
        z = a • p k + b • q k → ⟪u, z⟫ = 0 →
        0 < a ∧ 0 < b ∧ a * ⟪u, p k⟫ + b * ⟪u, q k⟫ = 0 ∧ u ∈ doubleWedge (p k) (q k) := by
      intro k z a b hk hz0 ha hb hze hzu
      rw [hze, inner_add_right, real_inner_smul_right, real_inner_smul_right] at hzu
      obtain ⟨hp', hq'⟩ := hu k hk
      have ha' : 0 < a := ha.lt_of_ne' fun h => by
        subst h
        rcases mul_eq_zero.1 (by linarith : b * ⟪u, q k⟫ = 0) with h | h
        · exact hz0 (by simp [hze, h])
        · exact hq' h
      have hb' : 0 < b := hb.lt_of_ne' fun h => by
        subst h
        rcases mul_eq_zero.1 (by linarith : a * ⟪u, p k⟫ = 0) with h | h
        · exact ha'.ne' h
        · exact hp' h
      refine ⟨ha', hb', hzu, huB, ?_⟩
      have h : b * (⟪u, p k⟫ * ⟪u, q k⟫) = -(a * ⟪u, p k⟫ ^ 2) := by
        linear_combination ⟪u, p k⟫ * hzu
      have h' : 0 < a * ⟪u, p k⟫ ^ 2 := mul_pos ha' (by positivity)
      nlinarith
    obtain ⟨ha, hb, hr, hwi⟩ := key hi hz₁ hα hβ hzi hu1
    obtain ⟨ha', -, hr', hwj⟩ := key hj hz₂ hα' hβ' hzj hu2
    have hij : i ≠ j := by
      rintro rfl
      refine hne12 (α' / α) (by positivity) ?_
      have hab : β' = α' / α * β := by
        obtain ⟨-, hq'⟩ := hu i hi
        field_simp
        refine mul_right_cancel₀ hq' ?_
        linear_combination α * hr' - α' * hr
      rw [hzj, hzi, smul_add, smul_smul, smul_smul, ← hab, div_mul_cancel₀ _ ha.ne']
    have h2le : (2 : ℝ) ≤ ∑ k ∈ S, (doubleWedge (p k) (q k)).indicator (1 : E3 → ℝ) u := by
      refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg
        (show ({i, j} : Finset ι) ⊆ S by simp [Finset.insert_subset_iff, hi, hj])
        fun k _ _ => hnn _)
      rw [Finset.sum_pair hij, indicator_of_mem hwi, indicator_of_mem hwj]
      norm_num
    simp only [Pi.one_apply]
    linarith [hnn N, hnn N']
  have hI : ∀ A : Set E3, MeasurableSet A → A ⊆ B →
      Integrable (A.indicator (1 : E3 → ℝ)) ∧ ∫ u, A.indicator (1 : E3 → ℝ) u = volume.real A :=
    fun A hA hAB => ⟨(integrable_indicator_iff hA).2
      (integrableOn_const (hfin A hAB)), integral_indicator_one hA⟩
  obtain ⟨iB, eB⟩ := hI B measurableSet_ball subset_rfl
  obtain ⟨iN, eN⟩ := hI N (measurableSet_polarBall C) fun u hu => hu.1
  obtain ⟨iN', eN'⟩ := hI N' ((measurableSet_polarBall C).preimage measurable_neg) hN'B
  have hiW := fun i => hI _ (measurableSet_doubleWedge (p i) (q i)) fun u hu => hu.1
  have hS : Integrable fun u => ∑ i ∈ S, (doubleWedge (p i) (q i)).indicator (1 : E3 → ℝ) u :=
    integrable_finsetSum S fun i _ => (hiW i).1
  have hNN : Integrable fun u => N.indicator (1 : E3 → ℝ) u + N'.indicator (1 : E3 → ℝ) u :=
    iN.add iN'
  have hmain := integral_mono_ae (iB.const_mul 2) (hS.add (hNN.const_mul 2)) hind
  rw [integral_const_mul, eB, integral_add' hS (hNN.const_mul 2), integral_const_mul,
    integral_add iN iN', eN, eN', hN', integral_finsetSum _ fun i _ => (hiW i).1] at hmain
  have hsum : ∑ i ∈ S, ∫ u, (doubleWedge (p i) (q i)).indicator (1 : E3 → ℝ) u =
      (∑ i ∈ S, angle (p i) (q i)) / π * ballVolume := by
    rw [Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi => by
      rw [(hiW i).2, volume_doubleWedge (hp i hi) (hq i hi)]
  rw [hsum] at hmain
  change 2 * ballVolume ≤ _ at hmain
  rw [le_div_iff₀ ballVolume_pos]
  field_simp at hmain
  nlinarith [pi_pos, ballVolume_pos]

end LowDimensionalTopology.Polyhedron
