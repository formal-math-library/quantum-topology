/-
The link of the complex of a closed braid in the 3-sphere.
-/
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.Reroute
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.Sphere
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.Triangulation

/-!
# The link in the sphere

The map of the complex to the sphere takes the edges of the diagram to the closed braid and the
segments from the poles to the ends of the cut edge into the wall over that edge.  So the link is
the closed braid with the cut edge rerouted through the poles.

## Main definitions

* `QuantumHyperbolic.BraidComplex.cutColat`, `cutHeight`: an edge as a graph over the angle.
* `QuantumHyperbolic.BraidComplex.cutPath`: the path through the poles in place of an edge.

## Main results

* `QuantumHyperbolic.BraidComplex.linkSet_eq_rerouted`: the link.
* `QuantumHyperbolic.BraidComplex.cutEdge_free`: what the other edges leave free.
* `QuantumHyperbolic.BraidComplex.exists_homeomorph_toSphere_carrier`: the link of the complex
  is carried to the closed braid.
-/

noncomputable section

open Real Set Metric TuraevViro
open scoped Manifold unitInterval

namespace QuantumHyperbolic.BraidComplex

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- The time of an angle. -/
def angleTime (θ : ℝ) : ℝ := w.length * θ / (2 * π)

/-- The colatitude of an edge as a function of the angle. -/
def cutColat (e : Edge w) (θ : ℝ) : ℝ := slotColat w (slot w (source w e)) (angleTime w θ)

/-- The height of an edge as a function of the angle. -/
def cutHeight (e : Edge w) (θ : ℝ) : ℝ := edgeElevation w e (angleTime w θ)

/-- The angle at a place along an edge. -/
def edgeAngle (e : Edge w) (s : ℝ) : ℝ := timeAngle w (edgeTime w e s)

/-- How far the path from a pole bends into the wall: not at all, or over the whole edge. -/
def bendWidth (e : Edge w) (z : Bool) (h : End w) : ℝ :=
  bif hasCorner w z h then edgeAngle w e 1 - edgeAngle w e 0 else 0

/-- The path through the poles in place of an edge. -/
def cutPath (e : Edge w) : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  reroutedPath (edgeAngle w e 0) (edgeAngle w e 1) (bendWidth w e true (source w e))
    (bendWidth w e false (target w e)) (cutColat w e) (cutHeight w e)

variable {w}

/-- The time of the angle of a time. -/
theorem angleTime_timeAngle (hw : 0 < w.length) (τ : ℝ) : angleTime w (timeAngle w τ) = τ := by
  have hl : (w.length : ℝ) ≠ 0 := by exact_mod_cast hw.ne'
  unfold angleTime timeAngle
  field_simp

/-- The angle along an edge is affine in the place. -/
theorem edgeAngle_eq (e : Edge w) (s : ℝ) :
    edgeAngle w e s = edgeAngle w e 0 + s * (edgeAngle w e 1 - edgeAngle w e 0) := by
  simp only [edgeAngle, timeAngle, edgeTime]
  ring

/-- The edge starts before it stops. -/
theorem edgeAngle_lt (e : Edge w) : edgeAngle w e 0 < edgeAngle w e 1 := by
  have hl : (0 : ℝ) < w.length := by exact_mod_cast e.1.pos
  have hd : (1 : ℝ) ≤ offset w e := by exact_mod_cast one_le_offset w e
  simp only [edgeAngle, timeAngle, edgeTime]
  rw [div_lt_div_iff_of_pos_right hl]
  nlinarith [pi_pos]

/-- An edge shorter than a turn spans less than a turn. -/
theorem edgeAngle_lt_add_two_pi {e : Edge w} (h : offset w e < w.length) :
    edgeAngle w e 1 < edgeAngle w e 0 + 2 * π := by
  have hl : (0 : ℝ) < w.length := by exact_mod_cast e.1.pos
  have hd : (offset w e : ℝ) < w.length := by exact_mod_cast h
  simp only [edgeAngle, timeAngle, edgeTime]
  field_simp
  nlinarith [pi_pos]

/-- A second crossing at its slot keeps an edge shorter than a turn. -/
theorem offset_lt_length {e : Edge w} {c : Fin w.length}
    (hc : MeetsSlot w c (slot w (source w e))) (hne : c ≠ e.1) : offset w e < w.length := by
  refine lt_of_le_of_ne (offset_le w e) fun h => ?_
  rcases lt_trichotomy c.val e.1.val with hlt | heq | hlt
  · refine not_meetsSlot_of_lt w e (k := c.val + w.length - e.1.val) (by omega) (by omega) ?_
    convert hc using 1
    refine Fin.ext ?_
    show (e.1.val + _) % w.length = c.val
    rw [Nat.add_sub_cancel' (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt c.isLt]
  · exact hne (Fin.ext heq)
  · refine not_meetsSlot_of_lt w e (k := c.val - e.1.val) (by omega) (by omega) ?_
    convert hc using 1
    refine Fin.ext ?_
    show (e.1.val + _) % w.length = c.val
    rw [Nat.add_sub_cancel' hlt.le, Nat.mod_eq_of_lt c.isLt]

/-- The colatitude of an edge is continuous in the angle. -/
theorem continuous_cutColat (e : Edge w) : Continuous (cutColat w e) :=
  (continuous_slotColat (slot_source_lt e)).comp (by unfold angleTime; fun_prop)

/-- The height of an edge is continuous in the angle. -/
theorem continuous_cutHeight (e : Edge w) : Continuous (cutHeight w e) :=
  (continuous_edgeElevation e).comp (by unfold angleTime; fun_prop)

/-- The colatitude of an edge is less than one in absolute value. -/
theorem abs_cutColat_lt_one (e : Edge w) (θ : ℝ) : |cutColat w e θ| < 1 :=
  abs_slotColat_lt_one (slot_source_lt e) _

/-- The height of an edge is less than one in absolute value. -/
theorem abs_cutHeight_lt_one (e : Edge w) (θ : ℝ) : |cutHeight w e θ| < 1 :=
  abs_edgeElevation_lt_one e _

/-- A path bends over no more than the edge. -/
theorem bendWidth_mem (e : Edge w) (z : Bool) (h : End w) :
    bendWidth w e z h ∈ Icc 0 (edgeAngle w e 1 - edgeAngle w e 0) := by
  unfold bendWidth
  cases hasCorner w z h <;> simp [(edgeAngle_lt e).le]

/-- The place at a margin in the wall is a bend. -/
theorem edgeAngle_margin (e : Edge w) (z : Bool) (h : End w) (A : ℝ) :
    edgeAngle w e (margin (hasCorner w z h) A) =
      edgeAngle w e 0 + A * (1 - A) * bendWidth w e z h := by
  rw [edgeAngle_eq, bendWidth]
  cases hasCorner w z h <;> simp [margin]

/-- The place at a margin from the last end. -/
theorem edgeAngle_one_sub_margin (e : Edge w) (z : Bool) (h : End w) (A : ℝ) :
    edgeAngle w e (1 - margin (hasCorner w z h) A) =
      edgeAngle w e 1 - A * (1 - A) * bendWidth w e z h := by
  rw [edgeAngle_eq, bendWidth]
  cases hasCorner w z h <;> simp [margin]
  ring

/-- A point of an edge by its angle. -/
theorem edgePoint_eq_graph (e : Edge w) (s : ℝ) :
    edgePoint w e s = suspensionPoint (edgeAngle w e s) (cutColat w e (edgeAngle w e s))
      (cutHeight w e (edgeAngle w e s)) := by
  simp only [cutColat, cutHeight, edgeAngle, angleTime_timeAngle e.1.pos]
  rfl

/-- **An edge is a graph** over its interval of angles. -/
theorem image_edgePoint_eq_graph (e : Edge w) :
    edgePoint w e '' Icc 0 1 = (fun θ => suspensionPoint θ (cutColat w e θ) (cutHeight w e θ)) ''
      Icc (edgeAngle w e 0) (edgeAngle w e 1) := by
  have h := edgeAngle_lt e
  ext p
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨_, by rw [edgeAngle_eq e s]; constructor <;> nlinarith [hs.1, hs.2],
      (edgePoint_eq_graph e s).symm⟩
  · rintro ⟨θ, hθ, rfl⟩
    refine ⟨(θ - edgeAngle w e 0) / (edgeAngle w e 1 - edgeAngle w e 0),
      ⟨div_nonneg (by linarith [hθ.1]) (by linarith),
        (div_le_one (by linarith)).2 (by linarith [hθ.2])⟩, ?_⟩
    rw [edgePoint_eq_graph, edgeAngle_eq e (_ / _), div_mul_cancel₀ _ (by linarith),
      add_sub_cancel]

/-- A point over a point of the equator. -/
theorem joinVec_suspensionPoint {c h : ℝ} (hc : |c| ≤ 1) (hh : |h| ≤ 1) (θ : ℝ) :
    joinVec h (suspensionPoint θ c 0).1 = (suspensionPoint θ c h).1 := by
  rw [suspensionPoint_val hc (by simp), suspensionPoint_val hc hh]
  ext i
  fin_cases i <;> simp [joinVec, suspensionVec] <;> ring

/-- Inside the band a point has one height and one point of the equator under it. -/
theorem suspensionPoint_inj {c c' h h' θ θ' : ℝ} (hc : |c| ≤ 1) (hc' : |c'| ≤ 1) (hh : |h| < 1)
    (hh' : |h'| ≤ 1) (he : suspensionPoint θ c h = suspensionPoint θ' c' h') :
    h = h' ∧ suspensionPoint θ c 0 = suspensionPoint θ' c' 0 := by
  have h' := congrArg Subtype.val he
  rw [← joinVec_suspensionPoint hc hh.le, ← joinVec_suspensionPoint hc' hh'] at h'
  have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 2) h'
  rw [suspensionPoint_val hc (by simp), suspensionPoint_val hc' (by simp)] at h2
  simp [joinVec, suspensionVec] at h2
  refine ⟨h2, Subtype.ext ?_⟩
  rw [joinVec, joinVec, ← h2, add_left_inj] at h'
  exact smul_right_injective _
    (sqrt_pos.2 (sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 hh))).ne' h'

/-- The pole over every colatitude and angle. -/
theorem suspensionPoint_pole (θ θ' : ℝ) {c c' : ℝ} (hc : |c| ≤ 1) (hc' : |c'| ≤ 1) {ε : ℝ}
    (hε : |ε| = 1) : suspensionPoint θ c ε = suspensionPoint θ' c' ε := by
  refine Subtype.ext ?_
  have : √(1 - ε ^ 2) = 0 := by rw [← sq_abs, hε]; simp
  rw [suspensionPoint_val hc hε.le, suspensionPoint_val hc' hε.le]
  simp [suspensionVec, this]

variable (hgen : ∀ k, k + 1 < n → ∃ c, gen w c = k)

include hgen in
/-- **A point of a half wall in the sphere** is over the edge. -/
theorem columnPoint_halfWall_eq (l : Edge w × Bool) (z : Bool) {s A : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hA : A ∈ Icc (0 : ℝ) 1) :
    columnPoint (chart w (tetFace w (.inr l))) (chart_apply_two _) (halfWall w l z (s, A)) =
      suspensionPoint (edgeAngle w l.1 s) (cutColat w l.1 (edgeAngle w l.1 s))
        (wallHeight (poleValue z) (cutHeight w l.1 (edgeAngle w l.1 s)) A) := by
  simp only [cutColat, cutHeight, edgeAngle, angleTime_timeAngle l.1.1.pos]
  set τ := edgeTime w l.1 s
  set H := wallHeight (poleValue z) (edgeElevation w l.1 τ) A
  set m := slot w (source w l.1)
  have hH : |H| ≤ 1 :=
    abs_wallHeight_le_one (abs_poleValue z) (abs_edgeElevation_lt_one _ _).le hA.1 hA.2
  have hc : |slotColat w m τ| ≤ 1 := (abs_slotColat_lt_one (slot_source_lt l.1) _).le
  refine Subtype.ext ?_
  show joinVec (max (-1) (min H 1)) (chart w (tetFace w (.inr l))
    ((1 - |H|)⁻¹ • (1 - |H|) • lanePlace w l s)).1 = _
  obtain ⟨h1, h2⟩ := abs_le.1 hH
  rw [min_eq_left h2, max_eq_right h1]
  rcases hH.eq_or_lt with he | hlt
  · have h0 : √(1 - H ^ 2) = 0 := by rw [← sq_abs, he]; simp
    rw [suspensionPoint_val hc hH]
    ext i
    fin_cases i <;> simp [joinVec, suspensionVec, h0]
  · rw [inv_smul_smul₀ (sub_ne_zero.2 hlt.ne'), chart_lanePlace hgen l hs.1 hs.2]
    exact joinVec_suspensionPoint hc hH _

/-- The coordinates on the segment from one place to another. -/
def segmentVec (a b : Fin 4) (r : ℝ) : Fin 4 → ℝ :=
  fun k => (if k = a then 1 - r else 0) + if k = b then r else 0

include hgen in
/-- The edge of the diagram in the tetrahedron beside it. -/
theorem tetPoint_edge (e : Edge w) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    tetPoint w (.inr (e, false)) (segmentVec 2 3 r) =
      edgePoint w e (bif reversed w e then 1 - r else r) := by
  have hcone : coneMap (tetTriangle w (.inr (e, false)) true)
      (tetTriangle w (.inr (e, false)) false) (segmentVec 2 3 r) =
      tetTriangle w (.inr (e, false)) true ![0, 1 - r, r] := by
    simp [coneMap, coneRadius, coneBase, segmentVec]
  have hsrc : sourceFirst w e ![0, 1 - r, r] =
      ![0, 1 - (bif reversed w e then 1 - r else r), bif reversed w e then 1 - r else r] := by
    unfold sourceFirst
    cases reversed w e <;> funext j <;> fin_cases j <;> simp [Equiv.swap_apply_of_ne_of_ne]
  have hm : ∀ k, margin k 0 = 0 := fun k => by cases k <;> simp [margin]
  unfold tetPoint
  rw [hcone]
  simp only [tetTriangle, hsrc, middleWall, Matrix.cons_val, hm, sub_zero, div_one, mul_one,
    zero_add]
  rw [columnPoint_halfWall_eq hgen (e, false) true
    (by cases reversed w e <;> simp <;> constructor <;> linarith [hr.1, hr.2]) (by simp),
    edgePoint_eq_graph]
  simp [wallHeight]

include hgen in
/-- The segment from a pole to an end of an edge lies in the wall. -/
theorem tetPoint_poleSegment (e : Edge w) (z : Bool) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    tetPoint w (.inr (e, false)) (segmentVec (polePlace z) (pointPlace (z == reversed w e)) r) =
      bif z then
        suspensionPoint (edgeAngle w e 0 + (1 - r) * r * bendWidth w e true (source w e))
          (cutColat w e (edgeAngle w e 0 + (1 - r) * r * bendWidth w e true (source w e)))
          (wallHeight 1 (cutHeight w e
            (edgeAngle w e 0 + (1 - r) * r * bendWidth w e true (source w e))) (1 - r))
      else
        suspensionPoint (edgeAngle w e 1 - (1 - r) * r * bendWidth w e false (target w e))
          (cutColat w e (edgeAngle w e 1 - (1 - r) * r * bendWidth w e false (target w e)))
          (wallHeight (-1) (cutHeight w e
            (edgeAngle w e 1 - (1 - r) * r * bendWidth w e false (target w e))) (1 - r)) := by
  set x := segmentVec (polePlace z) (pointPlace (z == reversed w e)) r with hx
  have hbase : coneMap (tetTriangle w (.inr (e, false)) true)
      (tetTriangle w (.inr (e, false)) false) x = tetTriangle w (.inr (e, false)) z
        ![1 - r, bif z == reversed w e then 0 else r, bif z == reversed w e then r else 0] := by
    cases z <;> cases hv : reversed w e <;>
      simp [hx, hv, coneMap, coneRadius, coneBase, segmentVec, polePlace, pointPlace,
        min_eq_left (sub_nonneg.2 hr.2), min_eq_right (sub_nonneg.2 hr.2),
        abs_of_nonneg (sub_nonneg.2 hr.2)] <;>
      first
        | exact fun h => absurd hr.2 h.not_ge
        | (rw [abs_of_nonpos (sub_nonpos.2 hr.2), neg_sub]
           split_ifs with h
           · refine tetTriangle_agree hgen _ ⟨fun i => ?_, ?_⟩ (by simp [le_antisymm h hr.2])
             · fin_cases i <;> simp [hr.1, hr.2]
             · simp [Fin.sum_univ_three]
           · rfl)
  have hsrc : sourceFirst w e
      ![1 - r, bif z == reversed w e then 0 else r, bif z == reversed w e then r else 0] =
      ![1 - r, bif z then r else 0, bif z then 0 else r] := by
    unfold sourceFirst
    cases z <;> cases reversed w e <;> funext j <;> fin_cases j <;>
      simp [Equiv.swap_apply_of_ne_of_ne]
  have hA : (1 - r) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
  unfold tetPoint
  rw [hbase]
  simp only [tetTriangle, hsrc]
  obtain ⟨m0, m1⟩ := margin_mem (hasCorner w z (bif z then source w e else target w e)) hA.1 hA.2
  cases z
  · simp only [cond_false] at m0 m1 ⊢
    rcases eq_or_ne r 0 with rfl | hr0
    · have hq : (middleWall (hasCorner w false (source w e)) (hasCorner w false (target w e))
          ![(1 : ℝ) - 0, 0, 0]) = (0, 1) := by
        have : ∀ k, margin k 1 = 0 := fun k => by cases k <;> simp [margin]
        simp [middleWall, this]
      rw [hq, columnPoint_halfWall_eq hgen (e, false) false (by simp) (by simp)]
      simp only [wallHeight, sub_zero, mul_one, add_sub_cancel, poleValue, Bool.false_eq_true,
        if_false]
      exact suspensionPoint_pole _ _ (abs_cutColat_lt_one e _).le (abs_cutColat_lt_one e _).le
        (by simp)
    · have hq : middleWall (hasCorner w false (source w e)) (hasCorner w false (target w e))
          ![1 - r, 0, r] = (1 - margin (hasCorner w false (target w e)) (1 - r), 1 - r) := by
        simp [middleWall, div_self hr0]
        ring
      rw [hq, columnPoint_halfWall_eq hgen (e, false) false ⟨by linarith, by linarith⟩ hA,
        edgeAngle_one_sub_margin, show (1 - r) * (1 - (1 - r)) = (1 - r) * r by ring]
      rfl
  · simp only [cond_true] at m0 m1 ⊢
    have hq : middleWall (hasCorner w true (source w e)) (hasCorner w true (target w e))
        ![1 - r, r, 0] = (margin (hasCorner w true (source w e)) (1 - r), 1 - r) := by
      simp [middleWall]
    rw [hq, columnPoint_halfWall_eq hgen (e, false) true ⟨m0, by linarith⟩ hA, edgeAngle_margin,
      show (1 - r) * (1 - (1 - r)) = (1 - r) * r by ring]
    rfl

/-- **The edge of the poles in the outer face** is the outer meridian. -/
theorem tetPoint_outer {c₀ : Fin w.length} (h₀ : gen w c₀ = 0) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    tetPoint w (.inl (c₀, true, false)) (segmentVec 0 1 r) =
      suspensionPoint 0 1 (1 - 2 * r) := by
  have hF : tetFace w (.inl (c₀, true, false)) = .inr false := by
    simp [tetFace, regionLabel, cornerStrip, regionAt, h₀, faceOfLabel]
  set ρ := coneRadius (segmentVec 0 1 r) with hρ
  have hone : ∀ z, ρ ≠ 0 → tetTriangle w (.inl (c₀, true, false)) z
      (coneBase (segmentVec 0 1 r)) = (poleValue z, 0) := fun z hne => by
    have hb : coneBase (segmentVec 0 1 r) = ![1, 0, 0] := by
      have : |1 - r - r| = ρ := by
        simp only [hρ, coneRadius, segmentVec]
        simp
        rcases le_total (1 - r) r with h | h
        · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
        · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
      funext i
      fin_cases i <;> simp [coneBase, segmentVec, ← hρ, this, hne]
    rw [hb]
    cases z <;> simp [tetTriangle, cornerWall, halfWall, wallPoint, wallHeight, poleValue,
      inward, Equiv.swap_apply_of_ne_of_ne]
  have hmap : coneMap (tetTriangle w (.inl (c₀, true, false)) true)
      (tetTriangle w (.inl (c₀, true, false)) false) (segmentVec 0 1 r) = (1 - 2 * r, 0) := by
    rcases eq_or_ne ρ 0 with h0 | h0
    · have : 1 - 2 * r = 0 := by
        simp only [hρ, coneRadius, segmentVec] at h0
        simp at h0
        rcases min_cases (1 - r) r with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h0 <;> linarith
      simp [coneMap, ← hρ, h0, this, Prod.mk_zero_zero]
    · simp only [coneMap, ← hρ, hone _ h0]
      simp only [hρ, coneRadius, segmentVec]
      simp
      split_ifs with h
      · rw [min_eq_right h]; simp [poleValue]
      · rw [min_eq_left (le_of_not_ge h)]; simp [poleValue]; ring
  unfold tetPoint
  rw [hmap]
  refine Subtype.ext ?_
  show joinVec (max (-1) (min (1 - 2 * r) 1))
    (chart w (tetFace w _) ((1 - |1 - 2 * r|)⁻¹ • (0 : ℂ))).1 = _
  rw [smul_zero, hF, min_eq_left (by linarith [hr.1]), max_eq_right (by linarith [hr.2])]
  have hc : chart w (.inr false) 0 = suspensionPoint (timeAngle w (polarTime w 0)) 1 0 := by
    simp [chart, polarColat, polarSign, diagramPoint]
  rw [hc, joinVec_suspensionPoint (by simp) (abs_le.2 ⟨by linarith [hr.2], by linarith [hr.1]⟩),
    suspensionPoint_eq_of_abs_colat (by simp)
      (abs_le.2 ⟨by linarith [hr.2], by linarith [hr.1]⟩) _ 0]

/-- The outer meridian by its height. -/
theorem outerMeridian_eq_image :
    outerMeridian = (fun r => suspensionPoint 0 1 (1 - 2 * r)) '' Icc 0 1 := by
  ext p
  constructor
  · rintro ⟨h0, h1, h3⟩
    have hs := sum_sq_coord p
    rw [h0, h1] at hs
    have h2 : |p.1 2| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 (by nlinarith)
    obtain ⟨a, b⟩ := abs_le.1 h2
    refine ⟨(1 - p.1 2) / 2, ⟨by linarith, by linarith⟩, Subtype.ext ?_⟩
    dsimp only
    rw [show 1 - 2 * ((1 - p.1 2) / 2) = p.1 2 by ring, suspensionPoint_val (by simp) h2]
    have : √(1 - p.1 2 ^ 2) = p.1 3 := by
      rw [show 1 - p.1 2 ^ 2 = p.1 3 ^ 2 by linarith, sqrt_sq h3]
    ext i
    fin_cases i <;> simp [suspensionVec, h0, h1, this]
  · rintro ⟨r, hr, rfl⟩
    have h2 : |1 - 2 * r| ≤ 1 := abs_le.2 ⟨by linarith [hr.2], by linarith [hr.1]⟩
    refine ⟨?_, ?_, ?_⟩ <;> rw [suspensionPoint_val (by simp) h2] <;> simp [suspensionVec]

section Link

variable (φ : GluedSpace (side w) (perm w) (fun _ _ => False) ≃ₜ
  sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (hφ : ⇑φ = sphereMap w hgen)

include hφ in
/-- A segment of the triangulation in the sphere. -/
theorem range_edgePath_eq_image (t : Tet w) (a b : Fin 4) :
    range (edgePath (tri w φ) (not_ideal w φ) t a b) =
      (fun r => tetPoint w t (segmentVec a b r)) '' Icc 0 1 := by
  have key : ∀ r : I, edgePath (tri w φ) (not_ideal w φ) t a b r =
      tetPoint w t (segmentVec a b r) := fun r => by
    have e : ∀ q, φ q = sphereMap w hgen q := fun q => congrFun hφ q
    refine (e _).trans (congrArg (tetPoint w t) (funext fun k => ?_))
    simp [segmentVec, Pi.single_apply]
  ext p
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨r, r.2, (key r).symm⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, key ⟨r, hr⟩⟩

include hφ in
/-- **The link is the closed braid with the cut edge rerouted through the poles.** -/
theorem linkSet_eq_rerouted {e₀ : Edge w} (hcut : isCut w e₀ = true)
    (huniq : ∀ e, isCut w e = true → e = e₀) :
    linkSet w φ = (⋃ (e : Edge w) (_ : isCut w e = false), edgePoint w e '' Icc 0 1) ∪
      cutPath w e₀ := by
  have hslot : slot w (source w e₀) = 0 := by simpa [isCut] using (Bool.and_eq_true_iff.1 hcut).2
  have h₀ : gen w e₀.1 = 0 := by
    simp only [slot, source] at hslot
    omega
  have flip : (fun r : ℝ => 1 - r) '' Icc 0 1 = Icc 0 1 := by simp
  have hedge : ∀ e : Edge w, range (edgePath (tri w φ) (not_ideal w φ) (.inr (e, false)) 2 3) =
      edgePoint w e '' Icc 0 1 := fun e => by
    rw [range_edgePath_eq_image hgen φ hφ]
    have h := image_congr fun r (hr : r ∈ Icc (0 : ℝ) 1) => tetPoint_edge hgen e hr
    rw [h]
    cases reversed w e
    · rfl
    · conv_rhs => rw [← flip, image_image]
      rfl
  have hpole : ∀ (z : Bool) (G : ℝ → ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (∀ r ∈ Icc (0 : ℝ) 1, tetPoint w (.inr (e₀, false))
        (segmentVec (polePlace z) (pointPlace (z == reversed w e₀)) r) = G ((1 - r) * r) (1 - r)) →
      range (edgePath (tri w φ) (not_ideal w φ) (.inr (e₀, false)) (polePlace z)
        (pointPlace (z == reversed w e₀))) = (fun t => G (t * (1 - t)) t) '' Icc 0 1 :=
    fun z G hG => by
      rw [range_edgePath_eq_image hgen φ hφ, image_congr hG]
      conv_rhs => rw [← flip, image_image]
      exact image_congr fun r _ => by ring_nf
  have hX := hpole true (fun m t => suspensionPoint
      (edgeAngle w e₀ 0 + m * bendWidth w e₀ true (source w e₀))
      (cutColat w e₀ (edgeAngle w e₀ 0 + m * bendWidth w e₀ true (source w e₀)))
      (wallHeight 1 (cutHeight w e₀
        (edgeAngle w e₀ 0 + m * bendWidth w e₀ true (source w e₀))) t))
    fun r hr => tetPoint_poleSegment hgen e₀ true hr
  have hY := hpole false (fun m t => suspensionPoint
      (edgeAngle w e₀ 1 - m * bendWidth w e₀ false (target w e₀))
      (cutColat w e₀ (edgeAngle w e₀ 1 - m * bendWidth w e₀ false (target w e₀)))
      (wallHeight (-1) (cutHeight w e₀
        (edgeAngle w e₀ 1 - m * bendWidth w e₀ false (target w e₀))) t))
    fun r hr => tetPoint_poleSegment hgen e₀ false hr
  have houter : range (edgePath (tri w φ) (not_ideal w φ) (.inl (e₀.1, true, false)) 0 1) =
      outerMeridian := by
    rw [range_edgePath_eq_image hgen φ hφ, outerMeridian_eq_image]
    exact image_congr fun r hr => tetPoint_outer h₀ hr
  have hends : ∀ h : End w, isCut w (edgeAt w h) = true → h = source w e₀ ∨ h = target w e₀ := by
    intro h hc
    have hh := end_edgeAt w h
    rw [huniq _ hc] at hh
    cases hl : h.2.1 <;> simp [hl] at hh <;> simp [← hh]
  have hP : cutPath w e₀ =
      range (edgePath (tri w φ) (not_ideal w φ) (.inl (e₀.1, true, false)) 0 1) ∪
        (poleSegment w φ (source w e₀) ∪ poleSegment w φ (target w e₀)) := by
    have sY : poleSegment w φ (target w e₀) = range (edgePath (tri w φ) (not_ideal w φ)
        (.inr (e₀, false)) (polePlace false) (pointPlace (false == reversed w e₀))) := by
      unfold poleSegment
      have := edgeAt_target w e₀
      generalize edgeAt w (target w e₀) = e' at this ⊢
      subst this
      rfl
    rw [houter, show poleSegment w φ (source w e₀) = _ from hX, sY.trans hY, cutPath, reroutedPath,
      union_comm outerMeridian, union_right_comm]
    congr 1
    congr 1
    all_goals refine image_congr fun t _ => ?_; simp only [wallHeight]; congr 1; ring
  rw [hP]
  ext p
  rw [mem_linkSet_iff w φ hgen h₀]
  simp only [mem_union, mem_iUnion, exists_prop, ← hedge]
  refine or_congr Iff.rfl (or_congr Iff.rfl ?_)
  constructor
  · rintro ⟨h, hc, hp⟩
    rcases hends h hc with rfl | rfl
    exacts [Or.inl hp, Or.inr hp]
  · rintro (hp | hp)
    · exact ⟨_, by rwa [edgeAt_source], hp⟩
    · exact ⟨_, by rwa [edgeAt_target], hp⟩

end Link

/-- **Over the cut edge, to the outer point, the other edges are met only at its ends**, in the
point of the other strand of the crossing there, which the path to the pole goes round. -/
theorem cutEdge_free {e₀ e : Edge w} (hslot : slot w (source w e₀) = 0) (hne : e ≠ e₀) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {θ c h : ℝ}
    (hθ : θ ∈ Icc (edgeAngle w e₀ 0) (edgeAngle w e₀ 1)) (hc : c ∈ Icc (cutColat w e₀ θ) 1)
    (hh : h ∈ Icc (-1 : ℝ) 1) (hp : edgePoint w e s = suspensionPoint θ c h) :
    let a := edgeAngle w e₀ 0
    let b := edgeAngle w e₀ 1
    suspensionPoint θ c h = suspensionPoint a (cutColat w e₀ a) (cutHeight w e₀ a) ∨
      suspensionPoint θ c h = suspensionPoint b (cutColat w e₀ b) (cutHeight w e₀ b) ∨
      (θ = a ∧ c = cutColat w e₀ a ∧ |h| < 1 ∧
        (h < cutHeight w e₀ a ∨
          cutHeight w e₀ a < h ∧ 0 < bendWidth w e₀ true (source w e₀))) ∨
      (θ = b ∧ c = cutColat w e₀ b ∧ |h| < 1 ∧
        (cutHeight w e₀ b < h ∨
          h < cutHeight w e₀ b ∧ 0 < bendWidth w e₀ false (target w e₀))) := by
  intro a b
  have hab : a < b := edgeAngle_lt e₀
  obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Icc (0 : ℝ) 1, θ = edgeAngle w e₀ t := by
    refine ⟨(θ - a) / (b - a), ⟨div_nonneg (by linarith [hθ.1]) (by linarith),
      (div_le_one (by linarith)).2 (by linarith [hθ.2])⟩, ?_⟩
    rw [edgeAngle_eq e₀ (_ / _), div_mul_cancel₀ _ (by linarith), add_sub_cancel]
  set τ := edgeTime w e s
  set τ₀ := edgeTime w e₀ t
  set m := slot w (source w e)
  have hcol : cutColat w e₀ (edgeAngle w e₀ t) = slotColat w 0 τ₀ := by
    rw [cutColat, edgeAngle, angleTime_timeAngle e₀.1.pos, hslot]
  rw [hcol] at hc
  have hm := abs_slotColat_lt_one (w := w) (slot_source_lt e) τ
  have hc1 : |c| ≤ 1 := abs_le.2
    ⟨(abs_lt.1 (abs_slotColat_lt_one (w := w) (hslot ▸ slot_source_lt e₀) τ₀)).1.le.trans hc.1,
      hc.2⟩
  obtain ⟨hhe, hd⟩ := suspensionPoint_inj hm.le hc1 (abs_edgeElevation_lt_one e τ)
    (abs_le.2 hh) (hp : suspensionPoint (timeAngle w τ) _ _ = _)
  obtain ⟨hce, hj⟩ := (diagramPoint_eq_iff e.1.pos hm.le hc1).1 hd
  obtain ⟨j, hj⟩ := hj.resolve_left hm.ne
  have hle : slotColat w m τ₀ ≤ slotColat w 0 τ₀ :=
    slotColat_le (Nat.zero_le m) (slot_source_lt e) τ₀
  have hc0 : c = slotColat w 0 τ₀ :=
    le_antisymm ((hce.symm.trans (slotColat_of_time_eq hj m)).trans_le hle) hc.1
  have hpt : diagramPoint w τ (slotColat w m τ) =
      diagramPoint w τ₀ (slotColat w (slot w (source w e₀)) τ₀) := by
    rw [hslot, ← hc0]
    exact hd
  have hs01 : s = 0 ∨ s = 1 := by
    by_contra hne'
    simp only [not_or] at hne'
    exact hne (edge_point_unique (hs.1.lt_of_ne' hne'.1) (hs.2.lt_of_ne hne'.2) ht.1 ht.2 hpt).1
  have ht01 : t = 0 ∨ t = 1 := by
    by_contra hne'
    simp only [not_or] at hne'
    exact hne (edge_point_unique (ht.1.lt_of_ne' hne'.1) (ht.2.lt_of_ne hne'.2) hs.1 hs.2
      hpt.symm).1.symm
  obtain ⟨x, hx, hxs⟩ : ∃ x : End w, edgeAt w x = e ∧ endParam w x = s := by
    rcases hs01 with h | h
    · exact ⟨source w e, edgeAt_source w e, by simp [endParam, source, h]⟩
    · exact ⟨target w e, edgeAt_target w e, by simp [endParam, h]⟩
  obtain ⟨y, hy, hyt⟩ : ∃ y : End w, edgeAt w y = e₀ ∧ endParam w y = t := by
    rcases ht01 with h | h
    · exact ⟨source w e₀, edgeAt_source w e₀, by simp [endParam, source, h]⟩
    · exact ⟨target w e₀, edgeAt_target w e₀, by simp [endParam, h]⟩
  obtain ⟨i, hi⟩ := edgeTime_endParam (w := w) x
  obtain ⟨k, hk⟩ := edgeTime_endParam (w := w) y
  rw [hx, hxs] at hi
  rw [hy, hyt] at hk
  have hxy : x.1 = y.1 := crossing_time_inj (j := k + j - i) (by
    rw [edgeTime] at hi
    push_cast
    linarith)
  have ex := edgeElevation_endParam (w := w) x
  have ey := edgeElevation_endParam (w := w) y
  rw [hx, hxs, hxy] at ex
  rw [hy, hyt] at ey
  have hη : cutHeight w e₀ (edgeAngle w e₀ t) = poleValue (isOver w y) * crossingHeight w y.1 := by
    rw [cutHeight, edgeAngle, angleTime_timeAngle e₀.1.pos, ey]
  have hlt : |h| < 1 := hhe ▸ abs_edgeElevation_lt_one e τ
  obtain ⟨hE, -⟩ := crossingHeight_mem (w := w) y.1
  rw [hhe] at ex
  have hend := end_edgeAt w y
  rw [hy] at hend
  have hwidth : ∀ z, hasCorner w z y = true → 0 < bendWidth w e₀ z y := fun z hz => by
    rw [bendWidth, hz, cond_true]
    linarith
  rw [hc0, ← hcol]
  cases hl : y.2.1 <;> simp only [hl, cond_false, cond_true] at hend <;>
    simp only [endParam, hl, Bool.false_eq_true, if_false, if_true] at hyt <;>
    subst hyt <;> rcases eq_or_ne (isOver w x) (isOver w y) with hxy' | hxy'
  · exact Or.inr (Or.inl (by rw [hη, ex, hxy']))
  · refine Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hlt, ?_⟩))
    rw [hη, ex, hend]
    cases hox : isOver w x <;> cases hoy : isOver w y <;> simp [hox, hoy] at hxy' <;>
      simp [poleValue]
    · exact Or.inr ⟨by linarith, hwidth false (by simp [hasCorner, hoy])⟩
    · exact Or.inl (by linarith)
  · exact Or.inl (by rw [hη, ex, hxy'])
  · refine Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hlt, ?_⟩))
    rw [hη, ex, hend]
    cases hox : isOver w x <;> cases hoy : isOver w y <;> simp [hox, hoy] at hxy' <;>
      simp [poleValue]
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, hwidth true (by simp [hasCorner, hoy])⟩

include hgen in
/-- **The closed braid is carried to the link of its complex.** -/
theorem exists_homeomorph_linkSet
    (φ : GluedSpace (side w) (perm w) (fun _ _ => False) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (hφ : ⇑φ = sphereMap w hgen)
    {e₀ : Edge w} (hcut : isCut w e₀ = true) (huniq : ∀ e, isCut w e = true → e = e₀)
    (hlen : offset w e₀ < w.length) :
    ∃ Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (∀ μ, IsOrientationPreserving μ μ Φ) ∧
        Φ '' (⋃ e : Edge w, edgePoint w e '' Icc 0 1) = linkSet w φ := by
  have hslot : slot w (source w e₀) = 0 := by simpa [isCut] using (Bool.and_eq_true_iff.1 hcut).2
  set C := ⋃ (e : Edge w) (_ : isCut w e = false), edgePoint w e '' Icc 0 1
  have hC : IsClosed C := isClosed_iUnion_of_finite fun e => isClosed_iUnion_of_finite fun _ => by
    refine (isCompact_Icc.image ?_).isClosed
    have hT : Continuous fun s : ℝ => startTime w e + s * offset w e := by fun_prop
    exact continuous_suspensionPoint.comp (((by unfold timeAngle; fun_prop :
      Continuous fun s : ℝ => timeAngle w (startTime w e + s * offset w e))).prodMk
      (((continuous_slotColat (slot_source_lt e)).comp hT).prodMk
        ((continuous_edgeElevation e).comp hT)))
  obtain ⟨Φ, hμ, hfix, himg⟩ := exists_reroute (edgeAngle_lt e₀) (edgeAngle_lt_add_two_pi hlen)
    (continuous_cutColat e₀) (continuous_cutHeight e₀) (abs_cutColat_lt_one e₀)
    (abs_cutHeight_lt_one e₀) (bendWidth_mem e₀ true (source w e₀))
    (bendWidth_mem e₀ false (target w e₀)) hC fun θ hθ c hc h hh hp => by
      simp only [C, mem_iUnion, exists_prop] at hp
      obtain ⟨e, he, s, hs, hes⟩ := hp
      exact cutEdge_free hslot (fun h => by simp [h, hcut] at he) hs hθ hc hh hes
  refine ⟨Φ, hμ, ?_⟩
  rw [linkSet_eq_rerouted hgen φ hφ hcut huniq]
  have hsplit : (⋃ e : Edge w, edgePoint w e '' Icc 0 1) = C ∪ edgePoint w e₀ '' Icc 0 1 := by
    ext p
    simp only [C, mem_union, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨e, he⟩
      cases hc : isCut w e
      · exact Or.inl ⟨e, hc, he⟩
      · exact Or.inr (huniq e hc ▸ he)
    · rintro (⟨e, -, he⟩ | he)
      exacts [⟨e, he⟩, ⟨e₀, he⟩]
  rw [hsplit, image_union, (image_congr hfix).trans (image_id' C), image_edgePoint_eq_graph, himg]
  rfl

include hgen in
/-- **The link of the complex is carried to the closed braid**, when two letters cross the first
two strands. -/
theorem exists_homeomorph_toSphere_carrier (hn : 2 ≤ n)
    (φ : GluedSpace (side w) (perm w) (fun _ _ => False) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (hφ : ⇑φ = sphereMap w hgen)
    {μ : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) μ} (hL : Braid.IsClosedBraid w L)
    (h2 : ∃ c c' : Fin w.length, c ≠ c' ∧ gen w c = 0 ∧ gen w c' = 0) :
    ∃ f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (∀ ν, IsOrientationPreserving ν ν f) ∧ f '' linkSet w φ = L.toSphere.carrier := by
  obtain ⟨c, c', hne, hc, hc'⟩ := h2
  obtain ⟨e₀, hcut, huniq⟩ := existsUnique_isCut (w := w) ⟨(c, false, false), by simp [slot, hc]⟩
  have hslot : slot w (source w e₀) = 0 := by simpa [isCut] using (Bool.and_eq_true_iff.1 hcut).2
  have hlen : offset w e₀ < w.length := by
    rcases eq_or_ne c e₀.1 with h | h
    · exact offset_lt_length (Or.inl (by omega : gen w c' = _)) (h ▸ hne.symm)
    · exact offset_lt_length (Or.inl (by omega : gen w c = _)) h
  obtain ⟨Φ, hμ, himg⟩ := exists_homeomorph_linkSet hgen φ hφ hcut huniq hlen
  have hmet : ∀ m : Fin n, ∃ d, MeetsSlot w d m.val := fun m => by
    rcases Nat.lt_or_ge (m.val + 1) n with h | h
    · obtain ⟨d, hd⟩ := hgen m.val h
      exact ⟨d, Or.inl hd⟩
    · obtain ⟨d, hd⟩ := hgen (m.val - 1) (by omega)
      exact ⟨d, Or.inr (by omega)⟩
  refine ⟨Φ.symm, fun ν y => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := Φ.surjective y
    have h := AlgebraicTopology.homologyAlong.map_map ℤ Φ Φ.continuous Φ.injective Φ.symm
      Φ.symm.continuous
      Φ.symm.injective x 3 (ν.toFun x).val
    rw [hμ ν x] at h
    exact h.trans (AlgebraicTopology.homologyAlong.map_eq_of_eq_id ℤ _ _ _
      (fun z => Φ.symm_apply_apply z)
      (fun z => (ν.toFun z).val) x)
  · rw [← himg, carrier_toSphere_eq hmet hL, Homeomorph.image_symm,
      Φ.injective.preimage_image]

end QuantumHyperbolic.BraidComplex

end
