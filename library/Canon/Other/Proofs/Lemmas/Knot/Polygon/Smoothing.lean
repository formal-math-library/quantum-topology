import Canon.Other.Proofs.Lemmas.Knot.Polygon.Corner
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.Order.Lattice

/-!
# Smoothing polygons

With the hinge `max x 0` rounded off over an interval of half-width `δ`, the curve of an embedded
polygon is smooth; for all small `δ`, uniformly over a compact family of polygons, it is immersed
and injective modulo its period.
-/

noncomputable section

open Finset Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace Canon.Polygon

/-- The hinge `max x 0` rounded off over `[-δ, δ]`. -/
def smoothedMax (δ x : ℝ) : ℝ := δ * Braiding.ramp (x / δ)

/-- The plain hinge. -/
theorem isHinge_max {δ : ℝ} (hδ : 0 ≤ δ) : IsHinge (max · 0) δ :=
  ⟨hδ, fun _ hx => max_eq_right (by linarith), fun _ hx => max_eq_left (by linarith)⟩

/-- The rounded hinge agrees with `max x 0` for `δ ≤ |x|`. -/
theorem isHinge_smoothedMax {δ : ℝ} (hδ : 0 < δ) : IsHinge (smoothedMax δ) δ := by
  refine ⟨hδ.le, fun x hx => ?_, fun x hx => ?_⟩
  · rw [smoothedMax, Braiding.ramp_eq_zero (by rw [div_le_iff₀ hδ]; linarith), mul_zero]
  · rw [smoothedMax, Braiding.ramp_eq_self (by rw [le_div_iff₀ hδ]; linarith)]
    field_simp

/-- The rounded hinge is within `δ` of the plain one. -/
theorem abs_smoothedMax_sub_max_le {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    |smoothedMax δ x - max x 0| ≤ δ := by
  have hm : Monotone Braiding.ramp := monotone_of_deriv_nonneg
    (fun y => (Braiding.hasDerivAt_ramp y).differentiableAt) fun y => by
      rw [(Braiding.hasDerivAt_ramp y).deriv]; exact Real.smoothTransition.nonneg _
  rcases le_total x (-δ) with h | h
  · rw [(isHinge_smoothedMax hδ).eq_zero x h, max_eq_right (by linarith), sub_zero, abs_zero]
    exact hδ.le
  rcases le_total δ x with h' | h'
  · rw [(isHinge_smoothedMax hδ).eq_self x h', max_eq_left (by linarith), sub_self, abs_zero]
    exact hδ.le
  have h0 : 0 ≤ Braiding.ramp (x / δ) := by
    rw [← Braiding.ramp_eq_zero le_rfl]
    exact hm (by rw [le_div_iff₀ hδ]; linarith)
  have h1 : Braiding.ramp (x / δ) ≤ 1 := by
    rw [← Braiding.ramp_eq_self (le_refl (1 : ℝ))]
    exact hm (by rw [div_le_iff₀ hδ]; linarith)
  rw [abs_le, smoothedMax]
  constructor <;> nlinarith [max_le h' hδ.le, le_max_right x 0]

/-- The slope of the rounded hinge. -/
theorem hasDerivAt_smoothedMax {δ : ℝ} (hδ : δ ≠ 0) (x : ℝ) :
    HasDerivAt (smoothedMax δ) (Braiding.rampSlope (x / δ)) x := by
  have := ((Braiding.hasDerivAt_ramp (x / δ)).comp x ((hasDerivAt_id x).div_const δ)).const_mul δ
  refine this.congr_deriv ?_
  field_simp

/-- An embedded closed polygon: `m` half-open edges, no two points of which agree. -/
structure IsEmbedded {E : Type*} [AddCommGroup E] [Module ℝ E] (m : ℕ) (p : ℕ → E) : Prop where
  pos : 0 < m
  closed : p m = p 0
  injective : ∀ i < m, ∀ j < m, ∀ a ∈ Set.Ico (0 : ℝ) 1, ∀ b ∈ Set.Ico (0 : ℝ) 1,
    p i + a • (p (i + 1) - p i) = p j + b • (p (j + 1) - p j) → i = j ∧ a = b

namespace IsEmbedded

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ} {p : ℕ → E} (h : IsEmbedded m p)
include h

/-- No edge of an embedded polygon is a point. -/
theorem edge_ne_zero {i : ℕ} (hi : i < m) : p (i + 1) - p i ≠ 0 := fun e => by
  have := (h.injective i hi i hi 0 ⟨le_rfl, one_pos⟩ (1 / 2) ⟨by norm_num, by norm_num⟩
    (by simp [e])).2
  norm_num at this

/-- At no vertex does an embedded polygon turn straight back. -/
theorem edge_ne_neg_smul {i j : ℕ} (hi : i < m) (hj : j < m) (hij : p (i + 1) = p j) {c : ℝ}
    (hc : 0 < c) : p (j + 1) - p j ≠ -c • (p (i + 1) - p i) := fun e => by
  set w := min c 1 / 2
  have hw : 0 < w := by positivity
  have hwc : w < c := lt_of_lt_of_le (half_lt_self (by positivity)) (min_le_left _ _)
  have hw1 : w < 1 := lt_of_lt_of_le (half_lt_self (by positivity)) (min_le_right _ _)
  have key := h.injective i hi j hj (1 - w) ⟨by linarith, by linarith⟩ (w / c)
    ⟨by positivity, (div_lt_one hc).2 hwc⟩ (by
      rw [e, ← hij, smul_smul, show w / c * -c = -w by field_simp]
      module)
  obtain ⟨rfl, -⟩ := key
  refine h.edge_ne_zero hi ?_
  have : (1 + c) • (p (i + 1) - p i) = 0 := by
    rw [add_smul, one_smul]
    linear_combination (norm := module) e
  exact (smul_eq_zero.1 this).resolve_left (by linarith)

/-- The plain hinge carries an embedded polygon to a curve injective modulo its period. -/
theorem coe_eq_of_curve_max_eq {τ : ℕ → ℝ} (hτ : IsTimed m p τ) {s t : ℝ}
    (e : curve m p τ (max · 0) s = curve m p τ (max · 0) t) : (s : UnitAddCircle) = t := by
  have split : ∀ u : ℝ, ∃ k < m, ∃ (n : ℤ) (a : ℝ), a ∈ Set.Ico (0 : ℝ) 1 ∧
      u = n + (τ k + a * (τ (k + 1) - τ k)) ∧
      curve m p τ (max · 0) u = p k + a • (p (k + 1) - p k) := fun u => by
    classical
    have hs0 := Int.fract_nonneg u
    have hlast : Int.fract u < τ (m - 1 + 1) := by
      rw [Nat.sub_add_cancel h.pos, hτ.time_last]; exact Int.fract_lt_one u
    have hex : ∃ k, Int.fract u < τ (k + 1) := ⟨m - 1, hlast⟩
    have hk : Nat.find hex < m :=
      (Nat.find_min' hex hlast).trans_lt (Nat.sub_lt h.pos one_pos)
    have hk1 := Nat.find_spec hex
    have hk0 : τ (Nat.find hex) ≤ Int.fract u := by
      rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
      · rw [h0, hτ.time_zero]; exact hs0
      · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
        rw [Nat.sub_add_cancel h0] at this
        exact not_lt.1 this
    set k := Nat.find hex
    have hg : 0 < τ (k + 1) - τ k := sub_pos.2 (hτ.time_lt k hk)
    refine ⟨k, hk, ⌊u⌋, (Int.fract u - τ k) / (τ (k + 1) - τ k),
      ⟨div_nonneg (by linarith) hg.le, (div_lt_one hg).2 (by linarith)⟩, ?_, ?_⟩
    · rw [div_mul_cancel₀ _ hg.ne']
      linarith [Int.floor_add_fract u]
    · conv_lhs => rw [show u = ⌊u⌋ + (τ k + (Int.fract u - τ k)) by
        linarith [Int.floor_add_fract u]]
      rw [hτ.curve_max_eq hk (by linarith) (by linarith), velocity_of_lt hk, smul_smul,
        div_eq_mul_inv]
  obtain ⟨i, hi, n, a, ha, hs, es⟩ := split s
  obtain ⟨j, hj, n', b, hb, ht, et⟩ := split t
  obtain ⟨rfl, rfl⟩ := h.injective i hi j hj a ha b hb (es.symm.trans (e.trans et))
  refine QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨n' - n, ?_⟩)
  rw [hs, ht]
  simp only [zsmul_eq_mul, Int.cast_sub, mul_one]
  ring

end IsEmbedded

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}

/-- At each vertex of an embedded polygon some direction makes an acute angle with both edges. -/
theorem IsEmbedded.exists_acute {p : ℕ → E} (h : IsEmbedded m p) {τ : ℕ → ℝ} (hτ : IsTimed m p τ)
    {j : ℕ} (hj : j < m) :
    ∃ a : E, 0 < ⟪a, velocity m p τ (j + (m - 1))⟫ ∧ 0 < ⟪a, velocity m p τ j⟫ := by
  obtain ⟨i, hi, hij, hv⟩ : ∃ i < m, p (i + 1) = p j ∧
      velocity m p τ (j + (m - 1)) = velocity m p τ i := by
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · exact ⟨m - 1, Nat.sub_lt h.pos one_pos, by rw [show m - 1 + 1 = m by omega, h.closed],
        by rw [Nat.zero_add]⟩
    · exact ⟨j - 1, by omega, by rw [Nat.sub_add_cancel h0],
        by rw [show j + (m - 1) = j - 1 + m by omega, velocity_add_self]⟩
  rw [hv]
  set v := velocity m p τ i
  set w := velocity m p τ j
  have gi : 0 < τ (i + 1) - τ i := sub_pos.2 (hτ.time_lt i hi)
  have gj : 0 < τ (j + 1) - τ j := sub_pos.2 (hτ.time_lt j hj)
  have hv0 : v ≠ 0 := by
    simpa [v, velocity_of_lt hi, gi.ne'] using h.edge_ne_zero hi
  have hw0 : w ≠ 0 := by
    simpa [w, velocity_of_lt hj, gj.ne'] using h.edge_ne_zero hj
  have key : -⟪w, v⟫ < ‖w‖ * ‖v‖ := by
    rw [← inner_neg_left, ← norm_neg w, inner_lt_norm_mul_iff_real]
    intro e
    rw [norm_neg] at e
    have he : w = -(‖w‖ / ‖v‖) • v := by
      rw [neg_smul, eq_neg_iff_add_eq_zero]
      refine (smul_eq_zero.1 (?_ : ‖v‖ • (w + (‖w‖ / ‖v‖) • v) = 0)).resolve_left
        (norm_ne_zero_iff.2 hv0)
      rw [smul_add, smul_smul, mul_div_cancel₀ _ (norm_ne_zero_iff.2 hv0), ← e]
      simp
    refine h.edge_ne_neg_smul hi hj hij
      (c := (‖w‖ / ‖v‖) * (τ (j + 1) - τ j) / (τ (i + 1) - τ i)) (by positivity) ?_
    have e2 := hτ.edge_eq hj
    rw [show velocity m p τ j = w from rfl, he] at e2
    rw [e2, add_sub_cancel_left, show v = (τ (i + 1) - τ i)⁻¹ • (p (i + 1) - p i) from
      velocity_of_lt hi, smul_smul, smul_smul]
    congr 1
    field_simp
  refine ⟨‖v‖⁻¹ • v + ‖w‖⁻¹ • w, ?_, ?_⟩
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have := norm_pos_iff.2 hv0
    have := norm_pos_iff.2 hw0
    field_simp
    nlinarith
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_comm]
    have := norm_pos_iff.2 hv0
    have := norm_pos_iff.2 hw0
    field_simp
    nlinarith

namespace IsTimed

variable {p : ℕ → E} {τ : ℕ → ℝ} {δ : ℝ}

/-- The motion at a rounded corner climbs steadily in any direction that makes an acute angle with
both edges. -/
theorem exists_hasDerivAt_corner (hδ : 0 < δ) {j : ℕ} {a : E}
    (ha : 0 < ⟪a, velocity m p τ (j + (m - 1))⟫) (ha' : 0 < ⟪a, velocity m p τ j⟫) (x : ℝ) :
    ∃ d : E, 0 < ⟪a, d⟫ ∧ HasDerivAt (corner m p τ (smoothedMax δ) j) d x := by
  refine ⟨_, ?_, (((hasDerivAt_id x).smul_const _).const_add _).add
    ((hasDerivAt_smoothedMax hδ.ne' x).smul_const _)⟩
  have h0 := Real.smoothTransition.nonneg ((x / δ + 1) / 2)
  have h1 := Real.smoothTransition.le_one ((x / δ + 1) / 2)
  simp only [inner_add_right, real_inner_smul_right, bend, inner_sub_right, Braiding.rampSlope,
    one_mul]
  rcases le_total (Real.smoothTransition ((x / δ + 1) / 2)) (1 / 2) with hh | hh <;> nlinarith

variable (h : IsTimed m p τ) (hδ : 0 < δ)
  (hacute : ∀ j < m, ∃ a : E, 0 < ⟪a, velocity m p τ (j + (m - 1))⟫ ∧ 0 < ⟪a, velocity m p τ j⟫)
include h hδ hacute

/-- A smoothed polygon without straight turns back is immersed. -/
theorem deriv_curve_smoothedMax_ne_zero (hgap : ∀ k < m, 2 * δ < τ (k + 1) - τ k) (t : ℝ) :
    deriv (curve m p τ (smoothedMax δ)) t ≠ 0 := by
  obtain ⟨j, n, x, hj, ht, hdom⟩ := h.exists_inDomain hgap t
  obtain ⟨a, ha, ha'⟩ := hacute j hj
  obtain ⟨d, hd, hder⟩ := exists_hasDerivAt_corner hδ ha ha' x
  have hsh : HasDerivAt (fun t' : ℝ => t' - n - τ j) 1 t :=
    ((hasDerivAt_id' t).sub_const (n : ℝ)).sub_const (τ j)
  have hx : x = t - n - τ j := by rw [ht]; ring
  have hd' : HasDerivAt (fun t' => corner m p τ (smoothedMax δ) j (t' - n - τ j)) ((1 : ℝ) • d) t :=
    HasDerivAt.scomp (g₁ := corner m p τ (smoothedMax δ) j) (g₁' := d) t (hx ▸ hder) hsh
  have hev : curve m p τ (smoothedMax δ) =ᶠ[𝓝 t]
      fun t' => corner m p τ (smoothedMax δ) j (t' - n - τ j) := by
    have hlo : n + (prevTime m τ j + δ) < t := by linarith [hdom.1]
    have hhi : t < n + (τ (j + 1) - δ) := by linarith [hdom.2]
    filter_upwards [Ioo_mem_nhds hlo hhi] with t' ht'
    have := h.curve_eq_corner (isHinge_smoothedMax hδ) hj (x := t' - n - τ j)
      ⟨by linarith [ht'.1], by linarith [ht'.2]⟩ n
    rwa [show (n : ℝ) + (τ j + (t' - n - τ j)) = t' by ring] at this
  rw [hev.deriv_eq, hd'.deriv, one_smul]
  exact fun e => by simp [e] at hd

/-- Near times at which a smoothed polygon takes one value agree modulo the period. -/
theorem coe_eq_of_near {g ρ : ℝ} (hg : ∀ k < m, g ≤ τ (k + 1) - τ k) (hsum : ρ + δ < g / 2)
    {s t : ℝ} (hD : ‖((s - t : ℝ) : UnitAddCircle)‖ < ρ)
    (e : curve m p τ (smoothedMax δ) s = curve m p τ (smoothedMax δ) t) :
    (s : UnitAddCircle) = t := by
  have hr := isHinge_smoothedMax hδ
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hD.le
  rw [UnitAddCircle.norm_eq] at hD
  set z := round (s - t)
  obtain ⟨j, n, x, hj, hs, hlo, hhi⟩ := h.exists_near_vertex s
  set y := t + z - n - τ j with hy
  have hxy : |y - x| ≤ ρ := by
    rw [hy, show t + z - n - τ j - x = -(s - t - z) by rw [hs]; ring, abs_neg]
    exact hD.le
  have es : curve m p τ (smoothedMax δ) s = corner m p τ (smoothedMax δ) j x := by
    rw [hs]
    exact h.curve_eq_corner hr hj (h.inDomain_of_near hg hsum hj hlo hhi (by simpa using hρ)) n
  have et : curve m p τ (smoothedMax δ) t = corner m p τ (smoothedMax δ) j y := by
    rw [← h.curve_eq_corner hr hj (h.inDomain_of_near hg hsum hj hlo hhi hxy) n]
    rw [show (n : ℝ) + (τ j + y) = t + z by rw [hy]; ring]
    exact (((curve_periodic (smoothedMax δ)).int_mul z t).symm.trans (by rw [mul_one]))
  obtain ⟨a, ha, ha'⟩ := hacute j hj
  have hmono : StrictMono fun x => ⟪a, corner m p τ (smoothedMax δ) j x⟫ :=
    strictMono_of_deriv_pos fun x => by
      obtain ⟨d, hd, hder⟩ := exists_hasDerivAt_corner hδ ha ha' x
      have hi : HasDerivAt (fun x => ⟪a, corner m p τ (smoothedMax δ) j x⟫) ⟪a, d⟫ x :=
        (innerSL ℝ a).hasFDerivAt.comp_hasDerivAt x hder
      rwa [hi.deriv]
  have hxyeq : x = y := hmono.injective (by rw [← es, ← et, e])
  refine QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨-z, ?_⟩)
  simp only [zsmul_eq_mul, mul_one, Int.cast_neg]
  rw [hy] at hxyeq
  linarith [hs]

omit h hacute in
/-- Rounding the hinges moves the curve by no more than the width times the sum of the bends. -/
theorem norm_curve_smoothedMax_sub_le (t : ℝ) :
    ‖curve m p τ (smoothedMax δ) t - curve m p τ (max · 0) t‖ ≤
      δ * ∑ k ∈ range (m + 1), ‖bend m p τ k‖ := by
  simp only [curve, hinged, add_sub_add_left_eq_sub, ← sum_sub_distrib, ← sub_smul]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum fun k _ => (norm_smul_le _ _).trans
    (mul_le_mul_of_nonneg_right (abs_smoothedMax_sub_max_le hδ _) (norm_nonneg _))).trans ?_
  rw [← mul_sum]

end IsTimed

section Family

variable {U : Type*} [TopologicalSpace U] {P : U → ℕ → E} {T : U → ℕ → ℝ}

/-- The velocities of a continuous family of timed polygons are continuous. -/
theorem continuous_velocity (hP : ∀ k, Continuous fun u => P u k)
    (hT : ∀ k, Continuous fun u => T u k) (h : ∀ u, IsTimed m (P u) (T u)) (k : ℕ) :
    Continuous fun u => velocity m (P u) (T u) k :=
  (((hT _).sub (hT _)).inv₀ fun u =>
    (sub_pos.2 ((h u).time_lt _ (Nat.mod_lt k (h u).pos))).ne').smul ((hP _).sub (hP _))

/-- The bends of a continuous family of timed polygons are continuous. -/
theorem continuous_bend (hP : ∀ k, Continuous fun u => P u k)
    (hT : ∀ k, Continuous fun u => T u k) (h : ∀ u, IsTimed m (P u) (T u)) (k : ℕ) :
    Continuous fun u => bend m (P u) (T u) k :=
  (continuous_velocity hP hT h _).sub (continuous_velocity hP hT h _)

/-- Around any time and member of a family the curve is the motion at one corner. -/
theorem eventually_eq_corner {δ : U → ℝ} {r : U → ℝ → ℝ} (hT : ∀ k, Continuous fun u => T u k)
    (hδ : Continuous δ) (h : ∀ u, IsTimed m (P u) (T u)) (hr : ∀ u, IsHinge (r u) (δ u))
    (q : U × ℝ) (hgap : ∀ k < m, 2 * δ q.1 < T q.1 (k + 1) - T q.1 k) :
    ∃ (j : ℕ) (n : ℤ), j < m ∧ ∀ᶠ q' in 𝓝 q, curve m (P q'.1) (T q'.1) (r q'.1) q'.2 =
      corner m (P q'.1) (T q'.1) (r q'.1) j (q'.2 - n - T q'.1 j) := by
  obtain ⟨j, n, x, hj, ht, hdom⟩ := (h q.1).exists_inDomain hgap q.2
  refine ⟨j, n, hj, ?_⟩
  have hc : Continuous fun q' : U × ℝ => prevTime m (T q'.1) j := by
    unfold prevTime
    split
    · exact ((hT _).comp continuous_fst).sub continuous_const
    · exact (hT _).comp continuous_fst
  have hx : Continuous fun q' : U × ℝ => q'.2 - n - T q'.1 j :=
    (continuous_snd.sub continuous_const).sub ((hT _).comp continuous_fst)
  have hxq : q.2 - n - T q.1 j = x := by rw [ht]; ring
  have e1 := Filter.Tendsto.eventually_lt (hc.add (hδ.comp continuous_fst)).continuousAt
    (((hT j).comp continuous_fst).add hx).continuousAt
    (show prevTime m (T q.1) j + δ q.1 < T q.1 j + (q.2 - n - T q.1 j) by rw [hxq]; exact hdom.1)
  have e2 := Filter.Tendsto.eventually_lt (((hT j).comp continuous_fst).add hx).continuousAt
    (((hT (j + 1)).comp continuous_fst).sub (hδ.comp continuous_fst)).continuousAt
    (show T q.1 j + (q.2 - n - T q.1 j) < T q.1 (j + 1) - δ q.1 by rw [hxq]; exact hdom.2)
  filter_upwards [e1, e2] with q' h1 h2
  rw [← (h q'.1).curve_eq_corner (hr q'.1) hj ⟨h1, h2⟩ n]
  congr 1
  ring

/-- A continuous family of polygons with plain hinges moves continuously. -/
theorem continuous_curve_max (hP : ∀ k, Continuous fun u => P u k)
    (hT : ∀ k, Continuous fun u => T u k) (h : ∀ u, IsTimed m (P u) (T u)) :
    Continuous fun q : U × ℝ => curve m (P q.1) (T q.1) (max · 0) q.2 := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  obtain ⟨j, n, -, e⟩ := eventually_eq_corner (δ := fun _ => 0) (r := fun _ => (max · 0)) hT
    continuous_const h (fun _ => isHinge_max le_rfl) q
    (fun k hk => by linarith [(h q.1).time_lt k hk])
  refine ContinuousAt.congr ?_ (EventuallyEq.symm e)
  have hx : Continuous fun q' : U × ℝ => q'.2 - n - T q'.1 j :=
    (continuous_snd.sub continuous_const).sub ((hT _).comp continuous_fst)
  exact ((((hP j).comp continuous_fst).add
    (hx.smul ((continuous_velocity hP hT h _).comp continuous_fst))).add
    ((hx.max continuous_const).smul ((continuous_bend hP hT h _).comp continuous_fst))).continuousAt

/-- For all small widths, uniformly over a compact family of embedded polygons, the smoothed
curves are immersed and injective modulo the period. -/
theorem exists_width {K : Set U} (hK : IsCompact K) (hne : K.Nonempty)
    (hP : ∀ k, Continuous fun u => P u k) (hT : ∀ k, Continuous fun u => T u k)
    (h : ∀ u, IsTimed m (P u) (T u)) (he : ∀ u ∈ K, IsEmbedded m (P u)) :
    ∃ δ₀ > 0, ∀ u ∈ K, ∀ δ ∈ Set.Ioo 0 δ₀,
      (∀ k < m, 2 * δ < T u (k + 1) - T u k) ∧
      (∀ t, deriv (curve m (P u) (T u) (smoothedMax δ)) t ≠ 0) ∧
      ∀ s t, curve m (P u) (T u) (smoothedMax δ) s = curve m (P u) (T u) (smoothedMax δ) t →
        (s : UnitAddCircle) = t := by
  obtain ⟨u₀, hu₀⟩ := hne
  have hne' : (range m).Nonempty := nonempty_range_iff.2 (h u₀).pos.ne'
  obtain ⟨g, hg0, hg⟩ := hK.exists_forall_le'
    (f := fun u => (range m).inf' hne' fun k => T u (k + 1) - T u k) (a := 0)
    (continuous_iff_continuousAt.2 fun u => ContinuousAt.finset_inf'_apply hne' fun k _ =>
      ((hT _).sub (hT _)).continuousAt).continuousOn
    fun u _ => (lt_inf'_iff _).2 fun k hk => sub_pos.2 ((h u).time_lt k (mem_range.1 hk))
  have hgap : ∀ u ∈ K, ∀ k < m, g ≤ T u (k + 1) - T u k := fun u hu k hk =>
    (hg u hu).trans (inf'_le (fun k => T u (k + 1) - T u k) (mem_range.2 hk))
  set ρ := g / 4 with hρ
  let F : U → ℝ → E := fun u => curve m (P u) (T u) (max · 0)
  let D : U × ℝ × ℝ → ℝ := fun z => ‖((z.2.1 - z.2.2 : ℝ) : UnitAddCircle)‖
  have hDc : Continuous D :=
    (continuous_quotient_mk'.comp (continuous_snd.fst.sub continuous_snd.snd)).norm
  have hS : IsCompact ((K ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) ∩ {z | ρ ≤ D z}) :=
    (hK.prod (isCompact_Icc.prod isCompact_Icc)).inter_right (isClosed_le continuous_const hDc)
  have hF := continuous_curve_max hP hT h
  obtain ⟨c, hc0, hc⟩ := hS.exists_forall_le' (a := 0)
    (f := fun z : U × ℝ × ℝ => ‖F z.1 z.2.1 - F z.1 z.2.2‖)
    ((hF.comp (continuous_fst.prodMk continuous_snd.fst)).sub
      (hF.comp (continuous_fst.prodMk continuous_snd.snd))).norm.continuousOn
    fun z hz => norm_pos_iff.2 (sub_ne_zero.2 fun e => by
      have hd : ρ ≤ ‖((z.2.1 - z.2.2 : ℝ) : UnitAddCircle)‖ := hz.2
      have := (he z.1 hz.1.1).coe_eq_of_curve_max_eq (h z.1) e
      rw [AddCircle.coe_sub, this, sub_self, norm_zero] at hd
      linarith)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (f := fun u => ∑ k ∈ range (m + 1), ‖bend m (P u) (T u) k‖)
    (continuous_finsetSum _ fun k _ => (continuous_bend hP hT h k).norm).continuousOn
  set B' := max B 0
  refine ⟨min (g / 8) (c / (2 * B' + 1)),
    lt_min (by linarith) (div_pos hc0 (by positivity)), fun u hu δ hδ => ?_⟩
  obtain ⟨hδ0, hδ1⟩ := hδ
  have hδg : δ < g / 8 := hδ1.trans_le (min_le_left _ _)
  have hδc : δ * (2 * B' + 1) < c :=
    (lt_div_iff₀ (by positivity)).1 (hδ1.trans_le (min_le_right _ _))
  have hsum : ρ + δ < g / 2 := by linarith
  have gap : ∀ k < m, 2 * δ < T u (k + 1) - T u k := fun k hk => by linarith [hgap u hu k hk]
  have hac := fun j hj => (he u hu).exists_acute (h u) (j := j) hj
  refine ⟨gap, (h u).deriv_curve_smoothedMax_ne_zero hδ0 hac gap,
    fun s t e => (h u).coe_eq_of_near hδ0 hac (hgap u hu) hsum ?_ e⟩
  set γ := curve m (P u) (T u) (smoothedMax δ)
  have close : ∀ v, ‖γ v - F u v‖ ≤ δ * B' := fun v =>
    (IsTimed.norm_curve_smoothedMax_sub_le hδ0 v).trans (mul_le_mul_of_nonneg_left
      (((le_abs_self _).trans (hB u hu)).trans (le_max_left _ _)) hδ0.le)
  by_contra hge
  have hmem : (u, Int.fract s, Int.fract t) ∈
      (K ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) ∩ {z | ρ ≤ D z} := by
    refine ⟨⟨hu, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩,
      Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
    show ρ ≤ ‖((Int.fract s - Int.fract t : ℝ) : UnitAddCircle)‖
    have : ((Int.fract s - Int.fract t : ℝ) : UnitAddCircle) = ((s - t : ℝ) : UnitAddCircle) :=
      QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨⌊s⌋ - ⌊t⌋, by
        simp only [zsmul_eq_mul, mul_one, Int.cast_sub, Int.fract]; ring⟩)
    rw [this]; exact not_lt.1 hge
  have hfr : ∀ v, F u (Int.fract v) = F u v := fun v => by simp [F, curve]
  have hbig : c ≤ ‖F u (Int.fract s) - F u (Int.fract t)‖ := hc _ hmem
  rw [hfr, hfr] at hbig
  have h3 : ‖F u s - F u t‖ ≤ δ * B' + δ * B' := by
    refine le_trans ?_ (add_le_add (close s) (close t))
    rw [show F u s - F u t = (F u s - γ s) + (γ t - F u t) by rw [e]; abel]
    exact (norm_add_le _ _).trans_eq (by rw [norm_sub_rev (F u s)])
  nlinarith

end Family

/-- A smooth family of timed polygons has smoothed curves that depend smoothly on member and
time together. -/
theorem contDiff_curve_smoothedMax {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {P : U → ℕ → E} {T : U → ℕ → ℝ} {δ : U → ℝ} (hP : ∀ k, ContDiff ℝ ∞ fun u => P u k)
    (hT : ∀ k, ContDiff ℝ ∞ fun u => T u k) (hδ : ContDiff ℝ ∞ δ)
    (h : ∀ u, IsTimed m (P u) (T u)) (hpos : ∀ u, 0 < δ u)
    (hgap : ∀ u, ∀ k < m, 2 * δ u < T u (k + 1) - T u k) :
    ContDiff ℝ ∞ fun q : U × ℝ => curve m (P q.1) (T q.1) (smoothedMax (δ q.1)) q.2 := by
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  obtain ⟨j, n, hj, e⟩ := eventually_eq_corner (r := fun u => smoothedMax (δ u))
    (fun k => (hT k).continuous) hδ.continuous h (fun u => isHinge_smoothedMax (hpos u)) q
    (hgap q.1)
  refine ContDiffAt.congr_of_eventuallyEq ?_ e
  have hv : ∀ k, ContDiff ℝ ∞ fun u => velocity m (P u) (T u) k := fun k =>
    (((hT _).sub (hT _)).inv fun u =>
      (sub_pos.2 ((h u).time_lt _ (Nat.mod_lt k (h u).pos))).ne').smul ((hP _).sub (hP _))
  have hx : ContDiff ℝ ∞ fun q' : U × ℝ => q'.2 - n - T q'.1 j :=
    (contDiff_snd.sub contDiff_const).sub ((hT j).comp contDiff_fst)
  exact ((((hP j).comp contDiff_fst).add (hx.smul ((hv _).comp contDiff_fst))).add
    (((hδ.comp contDiff_fst).mul (Braiding.contDiff_ramp.comp
      (hx.div (hδ.comp contDiff_fst) fun q' => (hpos q'.1).ne'))).smul
      (((hv _).sub (hv _)).comp contDiff_fst))).contDiffAt

end Canon.Polygon
