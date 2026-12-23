import Canon.Other.Proofs.Lemmas.Knot.Polygon.CrossedFamily
import Canon.Other.Proofs.Lemmas.Knot.PolygonDiagram.Basic
import Canon.Other.Proofs.Lemmas.Knot.ProjectionBasic

/-!
# The code of a path drawing

The polygons of a path drawing, rounded off by a small width, form a link in general position
whose projection has the drawn code.

## Main results

* `Canon.LinkDiagram.PathDrawing.exists_isProjectionOf`, and
  `Canon.LinkDiagram.PathDrawing.exists_isProjectionVia`, which says on which component each
  strand is placed.
-/

noncomputable section

open Set Function
open scoped RealInnerProductSpace

namespace Canon

/-- A linear map carries the curve of a polygon to the curve of the image. -/
theorem Polygon.curve_linearMap {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] (f : E →ₗ[ℝ] F) (m : ℕ) (p : ℕ → E) (τ : ℕ → ℝ) (r : ℝ → ℝ) (t : ℝ) :
    Polygon.curve m (fun k => f (p k)) τ r t = f (Polygon.curve m p τ r t) := by
  simp [Polygon.curve, Polygon.hinged, Polygon.bend, Polygon.velocity, map_sum]

namespace LinkDiagram.PathDrawing

/-- The plane. -/
private abbrev Plane := EuclideanSpace ℝ (Fin 2)

open Polygon

variable {D : LinkDiagram} (P : D.PathDrawing)

/-- The shadow of a component. -/
private def shadowPolygon (i : Fin P.numPolygons) (k : ℕ) : Plane := planar (P.polygon i k)

/-- The curve of the shadow of a component with hinges of some shape. -/
private def shadowCurve (i : Fin P.numPolygons) (r : ℝ → ℝ) : ℝ → Plane :=
  curve (P.size i) (P.shadowPolygon i) (uniformTime (P.size i)) r

/-- The shadow of a component, timed uniformly. -/
private theorem isTimed_shadow (i : Fin P.numPolygons) :
    IsTimed (P.size i) (P.shadowPolygon i) (uniformTime (P.size i)) :=
  have h := isTimed_uniformTime (P.size_pos i) (P.polygon_size i)
  ⟨h.pos, congrArg planar h.closed, h.time_zero, h.time_last, h.time_lt⟩

/-- The projected curve is the curve of the shadow. -/
private theorem planar_curve (i : Fin P.numPolygons) (r : ℝ → ℝ) (t : ℝ) :
    planar (curve (P.size i) (P.polygon i) (uniformTime (P.size i)) r t) = P.shadowCurve i r t :=
  (curve_linearMap (planar : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] Plane) _ _ _ _ _).symm

/-- The velocity of the shadow on the step at a place. -/
private theorem velocity_shadow (i : Fin P.numPolygons) (k : ℕ) :
    velocity (P.size i) (P.shadowPolygon i) (uniformTime (P.size i)) k =
      (P.size i : ℝ) • P.step (P.place i k) := by
  have hm : (P.size i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (P.size_pos i).ne'
  rw [← P.place_mod i k, velocity]
  congr 1
  · rw [uniformTime, uniformTime, ← sub_div, inv_div]
    push_cast
    simp
  · simp [shadowPolygon, polygon, step, place_succ]

/-- The velocity with which the shadow arrives at a place. -/
private theorem velocity_shadow_pred (i : Fin P.numPolygons) (k : ℕ) :
    velocity (P.size i) (P.shadowPolygon i) (uniformTime (P.size i)) (k + (P.size i - 1)) =
      (P.size i : ℝ) • P.step (P.next.symm (P.place i k)) := by
  rw [velocity_shadow]
  congr 2
  rw [Equiv.eq_symm_apply, ← place_succ, show k + (P.size i - 1) + 1 = k + P.size i by
    have := P.size_pos i; omega, place_add_size]

/-- Two non-zero vectors that are not opposite make acute angles with some direction. -/
private theorem exists_acute_direction {v w : Plane} (hv : v ≠ 0) (hw : w ≠ 0)
    (h : ∀ c : ℝ, 0 < c → w ≠ -c • v) : ∃ a : Plane, 0 < ⟪a, v⟫ ∧ 0 < ⟪a, w⟫ := by
  have hv' := norm_pos_iff.2 hv
  have hw' := norm_pos_iff.2 hw
  have key : -⟪w, v⟫ < ‖w‖ * ‖v‖ := by
    rw [← inner_neg_left, ← norm_neg w, inner_lt_norm_mul_iff_real]
    intro e
    rw [norm_neg, smul_neg] at e
    refine h (‖w‖ / ‖v‖) (div_pos hw' hv') ?_
    rw [neg_smul, eq_neg_iff_add_eq_zero]
    refine (smul_eq_zero.1 (?_ : ‖v‖ • (w + (‖w‖ / ‖v‖) • v) = 0)).resolve_left hv'.ne'
    rw [smul_add, smul_smul, mul_div_cancel₀ _ hv'.ne', ← e]
    simp
  refine ⟨‖v‖⁻¹ • v + ‖w‖⁻¹ • w, ?_, ?_⟩
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
    nlinarith
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_comm]
    field_simp
    nlinarith

/-- At each place some direction makes acute angles with both steps there. -/
theorem exists_acute_step (x : P.Place) :
    ∃ a : Plane, 0 < ⟪a, P.step (P.next.symm x)⟫ ∧ 0 < ⟪a, P.step x⟫ :=
  exists_acute_direction (P.step_ne_zero _) (P.step_ne_zero x) fun c hc => by
    simpa using P.step_next_ne (P.next.symm x) hc

/-- The shadow makes acute angles with some direction at each vertex. -/
private theorem acute_shadow (i : Fin P.numPolygons) (j : ℕ) :
    ∃ a : Plane,
      0 < ⟪a, velocity (P.size i) (P.shadowPolygon i) (uniformTime (P.size i))
        (j + (P.size i - 1))⟫ ∧
      0 < ⟪a, velocity (P.size i) (P.shadowPolygon i) (uniformTime (P.size i)) j⟫ := by
  have hm : (0 : ℝ) < P.size i := Nat.cast_pos.2 (P.size_pos i)
  obtain ⟨a, ha, ha'⟩ := P.exists_acute_step (P.place i j)
  refine ⟨a, ?_, ?_⟩
  · rw [velocity_shadow_pred, real_inner_smul_right]; positivity
  · rw [velocity_shadow, real_inner_smul_right]; positivity

/-- On a step the plain shadow is the affine motion. -/
private theorem exists_mem_step (i : Fin P.numPolygons) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    ∃ k < P.size i, ∃ a ∈ Ico (0 : ℝ) 1, s = ((k : ℝ) + a) / P.size i ∧
      P.shadowCurve i (max · 0) s = planar (P.point (P.place i k)) + a • P.step (P.place i k) := by
  have hm : (0 : ℝ) < P.size i := Nat.cast_pos.2 (P.size_pos i)
  obtain ⟨k, hk, h1, h2⟩ := (P.isTimed_shadow i).exists_time_mem hs
  refine ⟨k, hk, s * P.size i - k, ⟨?_, ?_⟩, by field_simp; ring, ?_⟩
  · rw [uniformTime, div_le_iff₀ hm] at h1; linarith
  · rw [uniformTime, lt_div_iff₀ hm] at h2; push_cast at h2; linarith
  · rw [shadowCurve, (P.isTimed_shadow i).curve_max_eq_of_mem_Icc hk ⟨h1, h2.le⟩,
      velocity_shadow, smul_smul]
    congr 2
    rw [uniformTime]
    field_simp

/-- Where a visit is on the polygons. -/
private def visitPlace (w : Fin D.numCrossings × Bool) : Fin P.numPolygons × ℕ :=
  ((P.exists_place (P.atVisit w)).choose, (P.exists_place (P.atVisit w)).choose_spec.choose)

/-- The recorded place of a visit is that visit. -/
private theorem visitPlace_spec (w : Fin D.numCrossings × Bool) :
    (P.visitPlace w).2 < P.size (P.visitPlace w).1 ∧
      P.place (P.visitPlace w).1 (P.visitPlace w).2 = P.atVisit w :=
  (P.exists_place (P.atVisit w)).choose_spec.choose_spec

/-- The time of a visit on the polygons. -/
private def visitPoint (w : Fin D.numCrossings × Bool) : Fin P.numPolygons × ℝ :=
  ((P.visitPlace w).1, uniformTime (P.size (P.visitPlace w).1) (P.visitPlace w).2)

/-- The time of a visit is in the unit interval. -/
private theorem visitPoint_mem (w : Fin D.numCrossings × Bool) :
    (P.visitPoint w).2 ∈ Ico (0 : ℝ) 1 := by
  refine ⟨by simp only [visitPoint, uniformTime]; positivity, ?_⟩
  simp only [visitPoint, uniformTime]
  rw [div_lt_one (Nat.cast_pos.2 (P.size_pos _))]
  exact_mod_cast (P.visitPlace_spec w).1

/-- A place at a visit fixes the time of the visit. -/
private theorem visitPoint_eq {w : Fin D.numCrossings × Bool} {i : Fin P.numPolygons} {k : ℕ}
    (hk : k < P.size i) (h : P.place i k = P.atVisit w) :
    P.visitPoint w = (i, uniformTime (P.size i) k) := by
  obtain ⟨h1, h2⟩ := P.place_inj (P.visitPlace_spec w).1 hk ((P.visitPlace_spec w).2.trans h.symm)
  simp only [visitPoint, h1, h2]

/-- Different visits are at different times. -/
private theorem visitPoint_injective : Injective P.visitPoint := by
  intro w w' h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  simp only [visitPoint, uniformTime] at h1 h2
  rw [h1, div_left_inj' (Nat.cast_ne_zero.2 (P.size_pos _).ne'), Nat.cast_inj] at h2
  have := (P.visitPlace_spec w).2.symm
  rw [h1, h2, (P.visitPlace_spec w').2] at this
  exact congrArg Sigma.fst this

/-- At the time of a visit the shadow is over its crossing. -/
private theorem curve_visitPoint (w : Fin D.numCrossings × Bool) :
    P.shadowCurve (P.visitPoint w).1 (max · 0) (P.visitPoint w).2 =
      planar (P.point (P.atVisit w)) := by
  simp only [shadowCurve, visitPoint]
  rw [(P.isTimed_shadow _).curve_max_time (P.visitPlace_spec w).1.le, shadowPolygon, polygon,
    (P.visitPlace_spec w).2]

/-- Steps forward from a visit follow its path. -/
private theorem iterate_next_atVisit (w : Fin D.numCrossings × Bool) :
    ∀ {a : ℕ} (ha : a < P.length w), P.next^[a] (P.atVisit w) = ⟨w, ⟨a, ha⟩⟩
  | 0, _ => rfl
  | a + 1, ha => by
    rw [iterate_succ_apply', iterate_next_atVisit w (Nat.lt_of_succ_lt ha)]
    show P.nextFun _ = _
    rw [nextFun, dif_pos ha]

/-- A path ends at the next visit. -/
private theorem iterate_next_length (w : Fin D.numCrossings × Bool) :
    P.next^[P.length w] (P.atVisit w) = P.atVisit (D.visitPerm w) := by
  have h := P.two_le_length w
  conv_lhs => rw [show P.length w = P.length w - 1 + 1 by omega]
  rw [iterate_succ_apply', P.iterate_next_atVisit w (a := P.length w - 1) (by omega)]
  show P.nextFun _ = _
  rw [nextFun, dif_neg (by simp only; omega)]

/-- The other visit of the crossing. -/
private abbrev other (w : Fin D.numCrossings × Bool) : Fin D.numCrossings × Bool := (w.1, !w.2)

/-- Both visits of a crossing are seen at one point. -/
private theorem meets_other (w : Fin D.numCrossings × Bool) :
    planar (P.point (P.atVisit (other w))) = planar (P.point (P.atVisit w)) := by
  obtain ⟨c, b⟩ := w
  have h := P.shadow_meets c
  cases b
  exacts [h.symm, h]

/-- The two shadows through a crossing cross there. -/
private theorem linearIndependent_other (w : Fin D.numCrossings × Bool) {s t : ℝ} (hs : s ≠ 0)
    (ht : t ≠ 0) :
    LinearIndependent ℝ ![s • P.step (P.atVisit w), t • P.step (P.atVisit (other w))] := by
  obtain ⟨c, b⟩ := w
  obtain ⟨hne, -⟩ := P.turn c
  have key : ∀ b', P.step (P.atVisit (c, b')) =
      planar (P.vertex (c, b') 1) - planar (P.vertex (c, b') 0) := fun b' => by
    simp only [step, point_next]; rfl
  simp only [Link.planeCross] at hne
  rw [LinearIndependent.pair_iff]
  intro x y hxy
  have h0 := congrArg (fun v : Plane => v 0) hxy
  have h1 := congrArg (fun v : Plane => v 1) hxy
  simp only [key, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at h0 h1
  cases b <;> cases hd : D.isPositive c <;>
    simp only [hd, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true] at hne h0 h1 <;>
    (generalize (planar (P.vertex (c, false) 1) - planar (P.vertex (c, false) 0)) = u at *
     generalize (planar (P.vertex (c, true) 1) - planar (P.vertex (c, true) 0)) = v at *
     refine ⟨?_, ?_⟩
     · refine (mul_eq_zero.1 (?_ : x * s = 0)).resolve_right hs
       refine (mul_eq_zero.1 (?_ : x * s * (u 0 * v 1 - u 1 * v 0) = 0)).resolve_right
         fun e => hne (by linarith)
       first
         | linear_combination v 1 * h0 - v 0 * h1
         | linear_combination -(u 1 * h0) + u 0 * h1
     · refine (mul_eq_zero.1 (?_ : y * t = 0)).resolve_right ht
       refine (mul_eq_zero.1 (?_ : y * t * (u 0 * v 1 - u 1 * v 0) = 0)).resolve_right
         fun e => hne (by linarith)
       first
         | linear_combination v 1 * h0 - v 0 * h1
         | linear_combination -(u 1 * h0) + u 0 * h1)

/-- **Small roundings of the shadow** are immersed, have just the visits as double points and run
along the paths there. -/
private theorem exists_smoothed_shadow : ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀,
    (∀ i t, deriv (P.shadowCurve i (smoothedMax δ)) t ≠ 0) ∧
    (∀ i, ∀ s ∈ Ico (0 : ℝ) 1, ∀ j, ∀ t ∈ Ico (0 : ℝ) 1,
      P.shadowCurve i (smoothedMax δ) s = P.shadowCurve j (smoothedMax δ) t ↔
        (i, s) = (j, t) ∨ ∃ w, (i, s) = P.visitPoint w ∧ (j, t) = P.visitPoint (other w)) ∧
    ∀ w, HasDerivAt (P.shadowCurve (P.visitPoint w).1 (smoothedMax δ))
      ((P.size (P.visitPoint w).1 : ℝ) • P.step (P.atVisit w)) (P.visitPoint w).2 := by
  classical
  let X := Finset.univ.image P.visitPoint
  have hX : ∀ x, x ∈ X ↔ ∃ w, P.visitPoint w = x := by simp [X]
  let σ := Function.extend P.visitPoint (fun w => P.visitPoint (other w)) id
  let v := Function.extend P.visitPoint
    (fun w => (P.size (P.visitPoint w).1 : ℝ) • P.step (P.atVisit w)) 0
  have hσ : ∀ w, σ (P.visitPoint w) = P.visitPoint (other w) := fun w =>
    P.visitPoint_injective.extend_apply _ _ w
  have hv : ∀ w, v (P.visitPoint w) =
      (P.size (P.visitPoint w).1 : ℝ) • P.step (P.atVisit w) := fun w =>
    P.visitPoint_injective.extend_apply _ _ w
  have hm : ∀ i, (0 : ℝ) < P.size i := fun i => Nat.cast_pos.2 (P.size_pos i)
  obtain ⟨δ₀, hδ₀, H⟩ := exists_crossedFamily_width P.isTimed_shadow
    (fun i j _ => P.acute_shadow i j) X σ v
    (fun x hx => by obtain ⟨w, rfl⟩ := (hX x).1 hx; exact P.visitPoint_mem w)
    (fun x hx => by
      obtain ⟨w, rfl⟩ := (hX x).1 hx
      refine ⟨(hX _).2 ⟨_, (hσ w).symm⟩, ?_, ?_⟩
      · rw [hσ, hv, hv]
        exact P.linearIndependent_other w (hm _).ne' (hm _).ne'
      · rw [hσ]
        exact ((P.curve_visitPoint _).trans (P.meets_other w)).trans (P.curve_visitPoint w).symm)
    (fun x hx => by
      obtain ⟨w, rfl⟩ := (hX x).1 hx
      obtain ⟨hk, hpl⟩ := P.visitPlace_spec w
      refine ⟨1 / (3 * P.size (P.visitPlace w).1), by have := hm (P.visitPlace w).1; positivity,
        fun δ hδ d hd => ?_⟩
      have hbase := P.curve_visitPoint w
      simp only [shadowCurve] at hbase
      rw [hbase, hv]
      simp only [visitPoint] at hd ⊢
      set i := (P.visitPlace w).1
      set k := (P.visitPlace w).2
      obtain ⟨hd1, hd2⟩ := abs_lt.1 hd
      obtain ⟨hδ1, hδ2⟩ := hδ
      have hgap : 1 / (3 * (P.size i : ℝ)) + 1 / (3 * P.size i) < 1 / P.size i := by
        have := hm i
        rw [← add_div, div_lt_div_iff₀ (by positivity) this]
        nlinarith
      have e := (P.isTimed_shadow i).curve_eq_corner (isHinge_smoothedMax hδ1) hk (x := d)
        ⟨?_, ?_⟩ 0
      · rw [Int.cast_zero, zero_add] at e
        rw [e, corner, bend, velocity_shadow_pred, velocity_shadow, hpl, step_pred_atVisit,
          sub_self, smul_zero, add_zero, shadowPolygon, polygon, hpl]
      · have : prevTime (P.size i) (uniformTime (P.size i)) k =
            uniformTime (P.size i) k - 1 / P.size i := by
          have := hm i
          rcases Nat.eq_zero_or_pos k with h0 | h0
          · rw [prevTime, if_pos h0, h0, uniformTime, uniformTime,
              Nat.cast_sub (P.size_pos i)]
            field_simp
            push_cast
            ring
          · rw [prevTime, if_neg (by omega), uniformTime, uniformTime, Nat.cast_sub h0, ← sub_div]
            push_cast
            rfl
        rw [this]
        linarith
      · rw [uniformTime, uniformTime, Nat.cast_succ, add_div]
        linarith)
    (fun i s hs j t ht e => by
      obtain ⟨k, hk, a, ha, rfl, es⟩ := P.exists_mem_step i hs
      obtain ⟨l, hl, b, hb, rfl, et⟩ := P.exists_mem_step j ht
      change P.shadowCurve i _ _ = P.shadowCurve j _ _ at e
      rw [es, et] at e
      rcases ha.1.eq_or_lt with rfl | ha0
      · rcases hb.1.eq_or_lt with rfl | hb0
        · simp only [zero_smul, add_zero] at e
          rcases P.shadow_point e with e' | ⟨w, w', e₁, e₂, hc, hne⟩
          · obtain ⟨rfl, rfl⟩ := P.place_inj hk hl e'
            exact .inl rfl
          · have hw' : w' = other w := by
              obtain ⟨c, x⟩ := w
              obtain ⟨c', y⟩ := w'
              cases x <;> cases y <;> simp_all
            simp only [add_zero]
            rw [show ((k : ℝ)) / P.size i = uniformTime (P.size i) k from rfl,
              show ((l : ℝ)) / P.size j = uniformTime (P.size j) l from rfl,
              ← P.visitPoint_eq hk e₁, ← P.visitPoint_eq hl e₂, hw']
            exact .inr ⟨(hX _).2 ⟨w, rfl⟩, (hσ w).symm⟩
        · obtain ⟨e', hab⟩ := P.shadow_step_place ⟨hb0, hb.2⟩ ha e.symm
          obtain ⟨rfl, rfl⟩ := P.place_inj hl hk e'
          exact .inl (by rw [hab])
      · obtain ⟨e', hab⟩ := P.shadow_step_place ⟨ha0, ha.2⟩ hb e
        obtain ⟨rfl, rfl⟩ := P.place_inj hk hl e'
        exact .inl (by rw [hab]))
  refine ⟨δ₀, hδ₀, fun δ hδ => ?_⟩
  obtain ⟨himm, hmeet, hder⟩ := H δ hδ
  refine ⟨himm, fun i s hs j t ht => (hmeet i s hs j t ht).trans (or_congr_right ⟨?_, ?_⟩),
    fun w => ?_⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨w, hw⟩ := (hX _).1 h1
    exact ⟨w, hw.symm, h2.trans (by rw [← hw, hσ])⟩
  · rintro ⟨w, h1, h2⟩
    exact ⟨(hX _).2 ⟨w, h1.symm⟩, by rw [h2, h1, hσ]⟩
  · have := (hder _ ((hX _).2 ⟨w, rfl⟩)).2
    rwa [hv] at this

/-- Small roundings of the polygons of a drawing are placed on its code, each strand on the
component of its visit. -/
theorem exists_isProjectionVia (hfree : D.numFreeCircles = 0) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ (L : Link) (h : L.numComponents = P.numPolygons),
      (∀ i, L.curve i = curve (P.size (Fin.cast h i)) (P.polygon (Fin.cast h i))
        (uniformTime (P.size (Fin.cast h i))) (smoothedMax δ)) →
      L.IsGeneric ∧ ∃ strand, D.IsProjectionVia L strand ∧
        ∀ x : Fin D.numCrossings × Bool, Quotient.mk _
          (P.atVisit (x.1, xor x.2 (D.isPositive x.1))) = P.cycle (Fin.cast h (strand x).1) := by
  classical
  obtain ⟨a, ha, H⟩ := P.exists_smoothed_shadow
  set B := fun i => ∑ k ∈ Finset.range (P.size i + 1),
    ‖bend (P.size i) (P.polygon i) (uniformTime (P.size i)) k‖
  have hτ := fun i => isTimed_uniformTime (P.size_pos i) (P.polygon_size i)
  have hhigh : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Ioi 0), ∀ w w' : Fin D.numCrossings × Bool,
      P.point (P.atVisit w) 2 < P.point (P.atVisit w') 2 →
      δ * B (P.visitPoint w).1 + δ * B (P.visitPoint w').1 <
        P.point (P.atVisit w') 2 - P.point (P.atVisit w) 2 := by
    refine Filter.eventually_all.2 fun w => Filter.eventually_all.2 fun w' => ?_
    by_cases hlt : P.point (P.atVisit w) 2 < P.point (P.atVisit w') 2
    · exact ((((continuous_id.mul continuous_const).add (continuous_id.mul
        continuous_const)).tendsto' 0 (0 : ℝ) (by simp)).eventually_lt_const
          (sub_pos.2 hlt) |>.filter_mono nhdsWithin_le_nhds).mono fun _ h _ => h
    · exact Filter.Eventually.of_forall fun _ h => absurd h hlt
  obtain ⟨δ₀, hδ₀, hall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hhigh.and (Ioo_mem_nhdsGT ha))
  refine ⟨δ₀, hδ₀, fun δ hδ L h hL => ?_⟩
  obtain ⟨hz, hδa⟩ := hall hδ
  obtain ⟨himm, hmeet, hder⟩ := H δ hδa
  obtain ⟨n, cv, c₁, c₂, c₃, c₄⟩ := L
  dsimp only at h
  subst h
  simp only [Fin.cast_eq_self] at hL
  set L : Link := ⟨P.numPolygons, cv, c₁, c₂, c₃, c₄⟩
  have hpl : ∀ i t, planar (L.curve i t) = P.shadowCurve i (smoothedMax δ) t := fun i t => by
    rw [show L.curve i = _ from hL i, P.planar_curve]
  have hsh : ∀ i t, L.shadow i t =
      (P.shadowCurve i (smoothedMax δ) t 0, P.shadowCurve i (smoothedMax δ) t 1) := fun i t => by
    rw [← hpl, (planar_apply _).1, (planar_apply _).2]
    rfl
  have hsame : ∀ i j s t, L.shadow i s = L.shadow j t ↔
      P.shadowCurve i (smoothedMax δ) s = P.shadowCurve j (smoothedMax δ) t := fun i j s t => by
    rw [hsh, hsh, Prod.mk.injEq]
    exact ⟨fun h01 => PiLp.ext (Fin.forall_fin_two.2 h01),
      fun e => by rw [e]; exact ⟨rfl, rfl⟩⟩
  have hderiv : ∀ i t u, HasDerivAt (P.shadowCurve i (smoothedMax δ)) u t →
      HasDerivAt (L.shadow i) (u 0, u 1) t := fun i t u hu => by
    rw [funext (hsh i)]
    exact ((EuclideanSpace.proj (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt t hu).prodMk
      ((EuclideanSpace.proj (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt t hu)
  have hdouble : ∀ i u, L.IsDoublePoint (i, u) ↔ ∃ w, (i, Int.fract u) = P.visitPoint w := by
    intro i u
    have hu : Int.fract u ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    have hfr : L.shadow i u = L.shadow i (Int.fract u) := by
      rw [← L.shadow_add_int i (Int.fract u) ⌊u⌋, Int.fract_add_floor]
    constructor
    · rintro ⟨q, hq, hne, e⟩
      rcases (hmeet q.1 q.2 hq i _ hu).1 ((hsame _ _ _ _).1 (e.trans hfr)) with e' | ⟨w, -, e'⟩
      · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 e'
        exact absurd ⟨h1, ⌊u⌋, by simp only at h2 ⊢; rw [h2, Int.fract_add_floor]⟩ hne
      · exact ⟨_, e'⟩
    · rintro ⟨w, e⟩
      refine ⟨P.visitPoint (other w), P.visitPoint_mem _, fun ⟨h1, z, h2⟩ => ?_, ?_⟩
      · have : P.visitPoint (other w) = (i, Int.fract u) := by
          refine Prod.ext h1 ?_
          simp only at h2 ⊢
          rw [h2, Int.fract_add_intCast,
            Int.fract_eq_self.2 (P.visitPoint_mem (other w))]
        have := congrArg Prod.snd (P.visitPoint_injective (this.trans e))
        simp at this
      · refine ((hsame _ _ _ _).2 ?_).trans hfr.symm
        exact (hmeet _ _ (P.visitPoint_mem _) i _ hu).2
          (.inr ⟨other w, rfl, by simp [other, e]⟩)
  have hvel : ∀ w, deriv (L.shadow (P.visitPoint w).1) (P.visitPoint w).2 =
      (P.size (P.visitPoint w).1 : ℝ) •
        ((P.step (P.atVisit w) 0, P.step (P.atVisit w) 1) : ℝ × ℝ) := fun w => by
    rw [(hderiv _ _ _ (hder w)).deriv]
    simp
  have hstep : ∀ w, P.step (P.atVisit w) = planar (P.vertex w 1) - planar (P.vertex w 0) :=
    fun w => by simp only [step, point_next]; rfl
  have hcross : ∀ c, Link.planeCross
        (deriv (L.shadow (P.visitPoint (c, xor true (D.isPositive c))).1)
          (P.visitPoint (c, xor true (D.isPositive c))).2)
        (deriv (L.shadow (P.visitPoint (c, xor false (D.isPositive c))).1)
          (P.visitPoint (c, xor false (D.isPositive c))).2) ≠ 0 ∧
      (D.isPositive c = true ↔ 0 < Link.planeCross
        (deriv (L.shadow (P.visitPoint (c, xor true (D.isPositive c))).1)
          (P.visitPoint (c, xor true (D.isPositive c))).2)
        (deriv (L.shadow (P.visitPoint (c, xor false (D.isPositive c))).1)
          (P.visitPoint (c, xor false (D.isPositive c))).2)) := fun c => by
    obtain ⟨h1, h2⟩ := P.turn c
    have hpos : ∀ w, (0 : ℝ) < P.size (P.visitPoint w).1 := fun w =>
      Nat.cast_pos.2 (P.size_pos _)
    have hmul : ∀ (x y : ℝ) (u v : ℝ × ℝ),
        Link.planeCross (x • u) (y • v) = x * y * Link.planeCross u v := fun x y u v => by
      simp only [Link.planeCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    simp only [hvel, hstep, hmul]
    exact ⟨mul_ne_zero (mul_ne_zero (hpos _).ne' (hpos _).ne') h1,
      h2.trans (mul_pos_iff_of_pos_left (mul_pos (hpos _) (hpos _))).symm⟩
  refine ⟨⟨fun i t => ?_, fun p q r hp hq hr h1 h2 => ?_, fun p q hp hq hne e => ?_⟩,
    fun x => P.visitPoint (x.1, xor x.2 (D.isPositive x.1)),
    ⟨?_, fun p => ⟨?_, ?_⟩, fun c => ⟨?_, ?_, ?_⟩, fun c b => ?_, ?_⟩, fun x => ?_⟩
  · -- immersed
    intro h0
    have hd : HasDerivAt (P.shadowCurve i (smoothedMax δ)) (planar (deriv (L.curve i) t)) t := by
      rw [show P.shadowCurve i (smoothedMax δ) = planar ∘ L.curve i from
        funext fun t => (hpl i t).symm]
      exact planar.hasFDerivAt.comp_hasDerivAt t
        (((L.smooth i).differentiable (by simp)) t).hasDerivAt
    refine himm i t (hd.deriv.trans ?_)
    rw [(hderiv i t _ hd).deriv] at h0
    ext l
    fin_cases l
    · exact congrArg Prod.fst h0
    · exact congrArg Prod.snd h0
  · -- no triple points
    rcases (hmeet _ _ hp _ _ hq).1 ((hsame _ _ _ _).1 h1) with e | ⟨w, ep, eq⟩
    · exact .inl e
    rcases (hmeet _ _ hp _ _ hr).1 ((hsame _ _ _ _).1 h2) with e | ⟨w', ep', er⟩
    · exact .inr (.inl e)
    obtain rfl := P.visitPoint_injective (ep.symm.trans ep')
    exact .inr (.inr (eq.trans er.symm))
  · -- transversality
    rcases (hmeet _ _ hp _ _ hq).1 ((hsame _ _ _ _).1 e) with e' | ⟨w, ep, eq⟩
    · exact absurd e' hne
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ep
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 eq
    simp only at h1 h2 h3 h4
    rw [h1, h2, h3, h4]
    obtain ⟨c, x⟩ := w
    have key := (hcross c).1
    cases x <;> cases hd : D.isPositive c <;>
      simp only [hd, other, Bool.xor_false, Bool.xor_true, Bool.not_false,
        Bool.not_true] at key ⊢ <;>
      first
        | exact key
        | (intro h0; exact key (by simp only [Link.planeCross] at h0 ⊢; linarith))
  · -- the placing is injective
    intro x y e
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (P.visitPoint_injective e)
    simp only at h1 h2
    refine Prod.ext h1 ?_
    rw [h1] at h2
    simpa using h2
  · rintro ⟨x, rfl⟩
    refine ⟨P.visitPoint_mem _, (hdouble _ _).2 ⟨(x.1, xor x.2 (D.isPositive x.1)), ?_⟩⟩
    exact Prod.ext rfl (Int.fract_eq_self.2 (P.visitPoint_mem _))
  · rintro ⟨hp, hd⟩
    obtain ⟨w, e⟩ := (hdouble _ _).1 hd
    refine ⟨(w.1, xor w.2 (D.isPositive w.1)), ?_⟩
    rw [Int.fract_eq_self.2 hp] at e
    simp only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    exact e.symm
  · -- the strands meet
    refine (hsame _ _ _ _).2 <| (hmeet _ _ (P.visitPoint_mem _) _ _ (P.visitPoint_mem _)).2
      (.inr ⟨(c, xor true (D.isPositive c)), rfl, ?_⟩)
    simp [other]
  · -- the upper one is higher
    have key : ∀ w, |L.curve (P.visitPoint w).1 (P.visitPoint w).2 2 - P.point (P.atVisit w) 2| ≤
        δ * B (P.visitPoint w).1 := fun w => by
      have e : curve (P.size (P.visitPoint w).1) (P.polygon (P.visitPoint w).1)
          (uniformTime (P.size (P.visitPoint w).1)) (max · 0) (P.visitPoint w).2 =
          P.point (P.atVisit w) := by
        simp only [visitPoint]
        rw [(hτ _).curve_max_time (P.visitPlace_spec w).1.le, polygon, (P.visitPlace_spec w).2]
      have h1 := IsTimed.norm_curve_smoothedMax_sub_le (m := P.size (P.visitPoint w).1)
        (p := P.polygon (P.visitPoint w).1) (τ := uniformTime (P.size (P.visitPoint w).1))
        hδ.1 (P.visitPoint w).2
      rw [e] at h1
      rw [show L.curve (P.visitPoint w).1 = _ from hL _]
      exact (PiLp.norm_apply_le (p := 2) _ (2 : Fin 3)).trans h1
    have hlt := hz _ _ (P.higher c)
    have h1 := abs_le.1 (key (c, xor false (D.isPositive c)))
    have h2 := abs_le.1 (key (c, xor true (D.isPositive c)))
    simp only [point, atVisit] at hlt h1 h2 ⊢
    linarith [h1.2, h2.1]
  · exact (hcross c).2
  · -- the edge to the next visit
    set w : Fin D.numCrossings × Bool := (c, xor b (D.isPositive c)) with hw
    set w' := D.visitPerm w with hw'
    obtain ⟨hk, hpl'⟩ := P.visitPlace_spec w
    set i := (P.visitPlace w).1
    set k := (P.visitPlace w).2
    have hi : (P.visitPoint w).1 = i := rfl
    have hu : (P.visitPoint w).2 = uniformTime (P.size i) k := rfl
    have hstep' : ∀ a, P.place i (k + a) = P.next^[a] (P.atVisit w) := fun a => by
      rw [← hpl', add_comm k a, place, iterate_add_apply]
      rfl
    have hlen : P.length w ≤ P.size i := by
      by_contra hlt
      push Not at hlt
      have e := (hstep' (P.size i)).symm.trans ((P.place_add_size i k).trans hpl')
      rw [P.iterate_next_atVisit w hlt] at e
      exact (P.size_pos i).ne' (congrArg (fun x : P.Place => (x.2 : ℕ)) e :)
    have hlast : P.visitPoint w' = (i, uniformTime (P.size i) ((k + P.length w) % P.size i)) :=
      P.visitPoint_eq (Nat.mod_lt _ (P.size_pos i))
        (by rw [place_mod, hstep', iterate_next_length])
    have hm : (0 : ℝ) < P.size i := Nat.cast_pos.2 (P.size_pos i)
    refine ⟨w'.1, xor w'.2 (D.isPositive w'.1), ?_, ?_, (P.length w : ℝ) / P.size i, ?_, ?_,
      ⟨((k + P.length w) / P.size i : ℕ), ?_⟩, fun u hu' hd => ?_⟩
    · have e := D.visitIn_visitPerm w
      rw [← hw'] at e
      simp only [visitIn, visitOut, hw, Bool.xor_assoc, Bool.xor_self, Bool.xor_false] at e
      exact e.symm
    · simp only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      exact (congrArg Prod.fst hlast :).trans hi.symm
    · exact div_pos (Nat.cast_pos.2 (zero_lt_two.trans_le (P.two_le_length w))) hm
    · rw [div_le_one hm]
      exact_mod_cast hlen
    · simp only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      rw [congrArg Prod.snd hlast, hu]
      simp only [uniformTime]
      have := congrArg (Nat.cast : ℕ → ℝ) (Nat.mod_add_div (k + P.length w) (P.size i))
      simp only [Int.cast_natCast, Nat.cast_add, Nat.cast_mul] at this ⊢
      field_simp
      linarith
    · obtain ⟨v, e⟩ := (hdouble _ _).1 hd
      replace e : (i, Int.fract u) = P.visitPoint v := e
      rw [hu] at hu'
      obtain ⟨hu1, hu2⟩ := hu'
      obtain ⟨hl, hlv⟩ := P.visitPlace_spec v
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 e
      simp only [visitPoint] at h1 h2
      rw [← h1] at h2 hl hlv
      set l := (P.visitPlace v).2
      -- the double point is a whole number of steps after the start
      simp only [uniformTime] at hu1 hu2 h2
      have hval : u * P.size i = l + ⌊u⌋ * P.size i := by
        have := Int.fract_add_floor u
        rw [h2] at this
        calc u * P.size i = ((l : ℝ) / P.size i + ⌊u⌋) * P.size i := by rw [this]
          _ = _ := by field_simp
      rw [div_lt_iff₀ hm] at hu1
      rw [← add_div, lt_div_iff₀ hm] at hu2
      rw [hval] at hu1 hu2
      have hK1 : (k : ℤ) < l + ⌊u⌋ * P.size i := by exact_mod_cast hu1
      have hK2 : (l : ℤ) + ⌊u⌋ * P.size i < k + P.length w := by exact_mod_cast hu2
      obtain ⟨j, hj⟩ : ∃ j : ℕ, (l : ℤ) + ⌊u⌋ * P.size i = k + j :=
        ⟨((l : ℤ) + ⌊u⌋ * P.size i - k).toNat, by omega⟩
      have hmod : (k + j) % P.size i = l := by
        have := congrArg (· % (P.size i : ℤ)) hj
        simp only [Int.add_mul_emod_self_right] at this
        rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hl)] at this
        exact_mod_cast this.symm
      have hjlt : j < P.length w := by omega
      have hj0 : 0 < j := by omega
      have e' := hlv
      rw [← hmod, place_mod, hstep', P.iterate_next_atVisit w hjlt] at e'
      obtain ⟨rfl, e''⟩ := Sigma.mk.inj_iff.1 e'
      exact hj0.ne' (congrArg Fin.val (eq_of_heq e''))
  · -- every component has a crossing
    rw [hfree]
    refine (Nat.card_eq_zero.2 (.inl ⟨fun ⟨i, hi⟩ => ?_⟩)).symm
    set x := P.place i 0 with hx
    refine hi (x.1.1, xor x.1.2 (D.isPositive x.1.1)) (P.cycle.injective ?_)
    simp only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false, visitPoint]
    rw [← P.mk_place _ (P.visitPlace x.1).2, (P.visitPlace_spec x.1).2, ← P.mk_place i 0]
    refine Quotient.sound ⟨((x.2 : ℕ) : ℤ), ?_⟩
    rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow, P.iterate_next_atVisit x.1 x.2.2]
  · -- each strand is on the component of its visit
    have := P.mk_place (P.visitPlace (x.1, xor x.2 (D.isPositive x.1))).1
      (P.visitPlace (x.1, xor x.2 (D.isPositive x.1))).2
    rwa [(P.visitPlace_spec _).2] at this

/-- **Small roundings of the polygons of a drawing have the drawn code as projection.** -/
theorem exists_isProjectionOf (hfree : D.numFreeCircles = 0) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ (L : Link) (h : L.numComponents = P.numPolygons),
      (∀ i, L.curve i = curve (P.size (Fin.cast h i)) (P.polygon (Fin.cast h i))
        (uniformTime (P.size (Fin.cast h i))) (smoothedMax δ)) →
      D.IsProjectionOf L := by
  obtain ⟨δ₀, hδ₀, H⟩ := P.exists_isProjectionVia hfree
  refine ⟨δ₀, hδ₀, fun δ hδ L h hL => ?_⟩
  obtain ⟨hg, strand, hs, -⟩ := H δ hδ L h hL
  exact ⟨hg, strand, hs⟩

end LinkDiagram.PathDrawing

end Canon
