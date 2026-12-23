/-
A circle on the surface of genus two of the great circle with one tunnel.
-/
import Canon.Knot.Sphere
import Canon.Lemmas.EulerStructure.SphereTwist
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold3.HandlebodyTwoGenerators
import Canon.Lemmas.Manifold3.TunnelOne
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.HeegaardSplitting

/-!
# A circle on a Heegaard surface of genus two of the three-sphere

The tube of the great circle with one tunnel and the closure of its complement split the
three-sphere with genus two.  The circle `(sin t, -cos t, cos t, sin t) / √2` runs on the torus of
the tube away from the feet of the tunnel, so on the common surface.  Each side maps to the plane
without two points so that this circle, with one more loop through or around the tunnel, goes to
the two standard loops; so the circle is primitive on both sides.

## Main results

* `Manifold3.TunnelOne.isSmoothHeegaardSplitting_sides`: the splitting of genus two.
* `Manifold3.TunnelOne.isPrimitiveElement_circleLoop_one`,
  `Manifold3.TunnelOne.isPrimitiveElement_circleLoop_two`: the circle is primitive on both sides.
-/

open Set Metric Complex Filter Manifold3.TunnelFilling Surface Surface.PointPush
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace Manifold3.TunnelOne

attribute [local instance] Knot.SphereTunnel.fact_finrank

open Knot.SphereTunnel (S3)

/-! ### The two sides -/

/-- The tube of the great circle with the tunnel. -/
def sideOne : Set S3 :=
  (Knot.SphereTube.tube 0).closedTube ∪ oneTunnelChart '' tunnelModel

/-- The closure of its complement. -/
def sideTwo : Set S3 := closure sideOneᶜ

/-- The closed tube in coordinates. -/
theorem mem_closedTube_iff (y : S3) :
    y ∈ (Knot.SphereTube.tube 0).closedTube ↔ y.1 2 ^ 2 + y.1 3 ^ 2 ≤ 1 / 2 :=
  Knot.SphereTube.mem_closedTube_tube_iff 0 y

/-- The chart of the tunnel meets the tube in `1 ≤ |z|`. -/
theorem isTunnelCharts_oneTunnelChart :
    IsTunnelCharts (Knot.SphereTube.tube 0).closedTube fun _ : Fin 1 => oneTunnelChart :=
  ⟨fun _ => ⟨isLocalDiffeomorph_oneTunnelChart, injective_oneTunnelChart⟩,
    fun i j hij => absurd (Subsingleton.elim i j) hij, fun _ => Set.ext fun q =>
      (mem_closedTube_iff _).trans (oneTunnelChart_mem_tube q)⟩

/-- The first side is a handlebody of genus two. -/
theorem isSmoothHandlebody_sideOne : IsSmoothHandlebody 2 sideOne := by
  have h := isSmoothHandlebody_union_tunnels (Manifold.sphereOrientation 3)
    (Knot.SphereTube.tube 0) isTunnelCharts_oneTunnelChart
  rwa [iUnion_const] at h

/-- The second side is a handlebody of genus two. -/
theorem isSmoothHandlebody_sideTwo : IsSmoothHandlebody 2 sideTwo := by
  have h : (Knot.SphereTube.tube 0).closedTube = {y : S3 | y.1 2 ^ 2 + y.1 3 ^ 2 ≤ 1 / 2} :=
    Set.ext mem_closedTube_iff
  rw [sideTwo, sideOne, h]
  exact isSmoothHandlebody_closure_compl

/-- **The two sides split the three-sphere smoothly with genus two.** -/
theorem isSmoothHeegaardSplitting_sides : IsSmoothHeegaardSplitting 2 sideOne sideTwo where
  isSmoothHandlebody_fst := isSmoothHandlebody_sideOne
  isSmoothHandlebody_snd := isSmoothHandlebody_sideTwo
  union_eq_univ := eq_univ_of_univ_subset
    ((union_compl_self sideOne).ge.trans (union_subset_union_right _ subset_closure))
  inter_eq_frontier_fst := by
    rw [sideTwo, frontier_eq_closure_inter_closure,
      isSmoothHandlebody_sideOne.isCompact.isClosed.closure_eq]
  inter_eq_frontier_snd := by
    rw [sideTwo, frontier_eq_closure_inter_closure (s := closure sideOneᶜ), closure_closure,
      ← interior_compl, compl_compl, closure_interior_of_isSmoothHandlebody
        isSmoothHandlebody_sideOne, inter_comm]

/-! ### Where the tunnel is -/

/-- Bounds for a point of the disc of squared radius `d` about the centre of the hole, in the
direction about the axis and in the height over the middle circle. -/
theorem hole_bounds {v : ℂ} {δ a b : ℝ} (hδ : normSq (v - holeCentre) ≤ δ ^ 2) (h0 : 0 ≤ δ)
    (h1 : δ ≤ 117 / 1000) (ha : 0 ≤ a)
    (hA : 1620 / 1000 * δ + δ ^ 2 ≤ a * (1 - (810 / 1000) ^ 2 +
      2 / 10 * (1 - (810 / 1000 + δ) ^ 2)))
    (hB : δ ≤ b * (795 / 1000 - δ)) :
    ((normSq v - holeCentre ^ 2) / denom (normSq v)) ^ 2 ≤ a ^ 2 ∧
      v.im ^ 2 / normSq v ≤ b ^ 2 := by
  obtain ⟨s1, s2⟩ := slope_bounds
  obtain ⟨c1, c2⟩ := holeCentre_bounds
  have hsq : (v.re - holeCentre) ^ 2 + v.im ^ 2 ≤ δ ^ 2 := by
    simp [normSq_apply] at hδ
    linarith
  have hre : -δ ≤ v.re - holeCentre ∧ v.re - holeCentre ≤ δ :=
    abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg v.im]) h0)
  have hv : normSq v = v.re ^ 2 + v.im ^ 2 := by rw [normSq_apply]; ring
  have hc0 : 0 ≤ holeCentre := by linarith
  have p1 : holeCentre * (v.re - holeCentre) ≤ 810 / 1000 * δ :=
    (mul_le_mul_of_nonneg_left hre.2 hc0).trans (mul_le_mul_of_nonneg_right (by linarith) h0)
  have p2 : -(810 / 1000 * δ) ≤ holeCentre * (v.re - holeCentre) := by
    have h := mul_le_mul_of_nonneg_left hre.1 hc0
    have h' := mul_le_mul_of_nonneg_right (show holeCentre ≤ 810 / 1000 by linarith) h0
    linarith [mul_neg holeCentre δ]
  have hexp : normSq v - holeCentre ^ 2 =
      ((v.re - holeCentre) ^ 2 + v.im ^ 2) + 2 * (holeCentre * (v.re - holeCentre)) := by
    rw [hv]; ring
  have hup : normSq v - holeCentre ^ 2 ≤ 1620 / 1000 * δ + δ ^ 2 := by linarith
  have hlow : -(1620 / 1000 * δ + δ ^ 2) ≤ normSq v - holeCentre ^ 2 := by
    linarith [sq_nonneg (v.re - holeCentre), sq_nonneg v.im, sq_nonneg δ]
  have hs : normSq v ≤ (810 / 1000 + δ) ^ 2 := by
    have hc2 : holeCentre ^ 2 ≤ (810 / 1000) ^ 2 := pow_le_pow_left₀ hc0 (by linarith) 2
    linarith [show (810 / 1000 + δ) ^ 2 = (810 / 1000) ^ 2 + 1620 / 1000 * δ + δ ^ 2 by ring]
  have hle1 : (810 / 1000 + δ) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hden : 1 - (810 / 1000) ^ 2 + 2 / 10 * (1 - (810 / 1000 + δ) ^ 2) ≤ denom (normSq v) := by
    have h2 := mul_le_mul_of_nonneg_right (le_of_lt s2) (show 0 ≤ 1 - normSq v by linarith)
    unfold denom offset
    linarith [pow_le_pow_left₀ hc0 (show holeCentre ≤ 810 / 1000 by linarith) 2]
  have hpos : 0 < denom (normSq v) := denom_pos_of_le_one (by linarith)
  have hA' := hA.trans (mul_le_mul_of_nonneg_left hden ha)
  refine ⟨?_, ?_⟩
  · refine sq_le_sq.2 ?_
    rw [abs_div, abs_of_pos hpos, abs_of_nonneg ha, div_le_iff₀ hpos, abs_le]
    constructor <;> linarith
  · have hr : 795 / 1000 - δ ≤ v.re := by linarith
    have hd0 : 0 < 795 / 1000 - δ := by linarith
    have hn : (795 / 1000 - δ) ^ 2 ≤ normSq v := by
      linarith [pow_le_pow_left₀ hd0.le hr 2, sq_nonneg v.im]
    rw [div_le_iff₀ (lt_of_lt_of_le (pow_pos hd0 2) hn)]
    calc v.im ^ 2 ≤ δ ^ 2 := by linarith [sq_nonneg (v.re - holeCentre)]
      _ ≤ (b * (795 / 1000 - δ)) ^ 2 := pow_le_pow_left₀ h0 hB 2
      _ = b ^ 2 * (795 / 1000 - δ) ^ 2 := by ring
      _ ≤ b ^ 2 * normSq v := by gcongr

/-- A point of the tunnel in the coordinates of the ambient space: it lies near the point where
the torus of the middle meets the half plane of the tunnel, and nearer on the middle level. -/
theorem oneTunnelChart_bounds {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ tunnelModel) :
    0 < (oneTunnelChart q).1 2 ^ 2 + (oneTunnelChart q).1 3 ^ 2 ∧
    ((oneTunnelChart q).1 1 ^ 2 ≤ (7 / 10) ^ 2 *
          ((oneTunnelChart q).1 2 ^ 2 + (oneTunnelChart q).1 3 ^ 2) ∧
      (oneTunnelChart q).1 3 ^ 2 ≤ (19 / 100) ^ 2 *
          ((oneTunnelChart q).1 2 ^ 2 + (oneTunnelChart q).1 3 ^ 2)) ∧
    ((oneTunnelChart q).1 0 = 0 →
      (oneTunnelChart q).1 1 ^ 2 ≤ (43 / 100) ^ 2 *
          ((oneTunnelChart q).1 2 ^ 2 + (oneTunnelChart q).1 3 ^ 2) ∧
      (oneTunnelChart q).1 3 ^ 2 ≤ (13 / 100) ^ 2 *
          ((oneTunnelChart q).1 2 ^ 2 + (oneTunnelChart q).1 3 ^ 2)) := by
  set v := chartBase (planePart q)
  obtain ⟨hv, hd⟩ : 0 < normSq v ∧ 0 < denom (normSq v) := chartBase_dom (planePart q)
  obtain ⟨hr0, hr1, hr2⟩ := chartRadius_spec
  set p := flatChart q
  set N := ‖CliffordSplitting.lift p‖⁻¹
  have hN : 0 < N := inv_pos.2 (norm_pos_iff.2 (CliffordSplitting.lift_ne_zero p))
  have hp : planePart p = radial v := by simp [p, v, flatChart, planePart_spacePoint]
  have hax : CliffordSplitting.axisDist p = level (normSq v) := by
    rw [axisDist_eq, hp, normSq_radial hv hd]
  have hL : 0 < level (normSq v) := level_pos hv hd
  have h01 := CliffordSplitting.lift_fst_sq (q := p) (hax ▸ hL)
  have hy : ∀ i, (oneTunnelChart q).1 i = reorder (N • CliffordSplitting.lift p) i := fun i => rfl
  obtain ⟨e0, e1, e2, e3⟩ := reorder_apply (N • CliffordSplitting.lift p)
  have hR : (oneTunnelChart q).1 2 ^ 2 + (oneTunnelChart q).1 3 ^ 2 = N ^ 2 := by
    rw [hy, hy, e2, e3, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    linear_combination N ^ 2 * h01
  have h1 : (oneTunnelChart q).1 1 ^ 2 =
      N ^ 2 * ((normSq v - holeCentre ^ 2) / denom (normSq v)) ^ 2 := by
    have hl : CliffordSplitting.lift p 2 = (normSq v - holeCentre ^ 2) / denom (normSq v) := by
      rw [show CliffordSplitting.lift p 2 = (9 * CliffordSplitting.axisDist p - 5) / 4 by
        simp [CliffordSplitting.lift], hax]
      have hd0 : denom (normSq v) ≠ 0 := hd.ne'
      unfold level
      field_simp
      unfold denom
      ring
    rw [hy, e1, PiLp.smul_apply, smul_eq_mul, mul_pow, hl]
  have h3 : (oneTunnelChart q).1 3 ^ 2 = N ^ 2 * (v.im ^ 2 / normSq v) := by
    have hp1 : p 1 = √(level (normSq v) / normSq v) * v.im := by
      rw [← (planePart_re_im p).2, hp, radial]
      simp
    have hl : CliffordSplitting.lift p 1 ^ 2 = v.im ^ 2 / normSq v := by
      rw [show CliffordSplitting.lift p 1 = p 1 / √(CliffordSplitting.axisDist p) by
        simp [CliffordSplitting.lift], hp1, hax, div_pow, mul_pow,
        Real.sq_sqrt (div_nonneg hL.le hv.le), Real.sq_sqrt hL.le]
      field_simp
    rw [hy, e3, PiLp.smul_apply, smul_eq_mul, mul_pow, hl]
  have hdist : holeDist v = bendSq (5 / 4) (normSq (planePart q)) := holeDist_chartBase _
  refine ⟨hR ▸ by positivity, ?_, fun h0 => ?_⟩
  · have hlt : normSq (v - holeCentre) ≤ (117 / 1000) ^ 2 := by
      have h := holeDist_chartBase (planePart q) ▸ bendSq_lt (by norm_num : (1 : ℝ) < 5 / 4)
        (normSq (planePart q))
      rw [holeDist, div_lt_iff₀ (pow_pos hr0 2)] at h
      nlinarith
    obtain ⟨b1, b2⟩ := hole_bounds hlt (by norm_num) le_rfl (a := 7 / 10) (by norm_num)
      (by norm_num) (b := 19 / 100) (by norm_num)
    rw [hR, h1, h3]
    exact ⟨(mul_le_mul_of_nonneg_left b1 (sq_nonneg N)).trans_eq (mul_comm _ _),
      (mul_le_mul_of_nonneg_left b2 (sq_nonneg N)).trans_eq (mul_comm _ _)⟩
  · have hq2 : q 2 = 0 := by
      rw [hy, e0, PiLp.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right hN.ne',
        show CliffordSplitting.lift p 3 = 9 * p 2 / 4 by simp [CliffordSplitting.lift]] at h0
      have hp2 : p 2 = q 2 * √(thickness (radial v)) := by simp [p, v, flatChart, spacePoint_two]
      rw [hp2] at h0
      have := Real.sqrt_pos.2 (thickness_chart_pos (planePart q))
      by_contra hne
      exact mul_ne_zero hne this.ne' (by linarith)
    have hcov : ¬ cover (holeDist v) < 1 / 2 := by
      have hn : normSq (planePart q) = q 0 ^ 2 + q 1 ^ 2 := by
        simp [normSq_apply, planePart]; ring
      rw [tunnelModel, mem_ofPred_eq, hq2] at hq
      rw [hdist, cover_eq (bendSq_sq_lt (by norm_num) _), unbendSq_bendSq (by norm_num), hn]
      intro hc
      nlinarith
    rw [cover_lt_half_iff, not_lt, holeDist, div_le_iff₀ (pow_pos hr0 2), mul_comm, hr2] at hcov
    have hrad : holeRadius ≤ 85 / 1000 ∧ 0 ≤ holeRadius := by
      obtain ⟨⟨l1, l2⟩, u1, u2⟩ := lowEnd_bounds, highEnd_bounds
      unfold holeRadius; constructor <;> linarith
    obtain ⟨b1, b2⟩ := hole_bounds (hcov.trans (pow_le_pow_left₀ hrad.2 hrad.1 2)) (by norm_num)
      (by norm_num) (a := 43 / 100) (by norm_num) (by norm_num) (b := 13 / 100) (by norm_num)
    rw [hR, h1, h3]
    exact ⟨(mul_le_mul_of_nonneg_left b1 (sq_nonneg N)).trans_eq (mul_comm _ _),
      (mul_le_mul_of_nonneg_left b2 (sq_nonneg N)).trans_eq (mul_comm _ _)⟩

/-- Points outside the open tube and away from the tunnel are limits of points outside both. -/
theorem mem_sideTwo_of_away {y : S3} (hR : 1 / 2 ≤ y.1 2 ^ 2 + y.1 3 ^ 2)
    (h : (7 / 10) ^ 2 * (y.1 2 ^ 2 + y.1 3 ^ 2) < y.1 1 ^ 2 ∨
      (19 / 100) ^ 2 * (y.1 2 ^ 2 + y.1 3 ^ 2) < y.1 3 ^ 2 ∨
      y.1 0 = 0 ∧ ((43 / 100) ^ 2 * (y.1 2 ^ 2 + y.1 3 ^ 2) < y.1 1 ^ 2 ∨
        (13 / 100) ^ 2 * (y.1 2 ^ 2 + y.1 3 ^ 2) < y.1 3 ^ 2)) :
    y ∈ sideTwo := by
  -- the scaled points
  let v : ℝ → EuclideanSpace ℝ (Fin 4) := fun c => !₂[y.1 0, y.1 1, c * y.1 2, c * y.1 3]
  have hy1 : ‖y.1‖ = 1 := norm_eq_of_mem_sphere y
  have hv1 : v 1 = y.1 := by ext i; fin_cases i <;> simp [v]
  have hsum : y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2 + y.1 3 ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq y.1
    rw [hy1, Fin.sum_univ_four] at h
    linarith
  have hn : ∀ c, 1 ≤ c → 1 ≤ ‖v c‖ ^ 2 := fun c hc => by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
    simp [v]
    nlinarith [mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 2) hc) (sq_nonneg (y.1 2)),
      mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 2) hc) (sq_nonneg (y.1 3))]
  have hpos : ∀ c, 1 ≤ c → 0 < ‖v c‖ := fun c hc => by
    nlinarith [hn c hc, norm_nonneg (v c)]
  let z : ℕ → S3 := fun n => ⟨‖v (1 + 1 / ((n : ℝ) + 1))‖⁻¹ • v (1 + 1 / ((n : ℝ) + 1)), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (hpos _ (le_add_of_nonneg_right (by positivity))).ne']⟩
  have hz : Tendsto z atTop (𝓝 y) := by
    rw [tendsto_subtype_rng]
    have hc : Continuous v := by fun_prop
    have h1 := (hc.tendsto 1).comp
      (by simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) :
        Tendsto (fun n : ℕ => (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1))
    rw [hv1] at h1
    simpa [hy1, z] using (h1.norm.inv₀ (by rw [hy1]; exact one_ne_zero)).smul h1
  have hout : ∀ n, 1 / 2 < (z n).1 2 ^ 2 + (z n).1 3 ^ 2 := fun n => by
    set c := 1 + 1 / ((n : ℝ) + 1)
    have hc : 1 < c := lt_add_of_pos_right 1 (by positivity)
    show 1 / 2 < (‖v c‖⁻¹ * (v c) 2) ^ 2 + (‖v c‖⁻¹ * (v c) 3) ^ 2
    rw [mul_pow, mul_pow, ← mul_add, inv_pow, inv_mul_eq_div,
      lt_div_iff₀ (pow_pos (hpos c hc.le) 2), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
    simp [v]
    nlinarith [mul_lt_mul_of_pos_right (one_lt_pow₀ hc two_ne_zero)
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hR)]
  refine mem_closure_of_tendsto hz ?_
  have hzero : y.1 0 = 0 → ∀ n, (z n).1 0 = 0 := fun h0 n => by simp [z, v, h0]
  have key : ∀ᶠ n in atTop, ∀ q ∈ tunnelModel, oneTunnelChart q ≠ z n := by
    rcases h with hA | hA | ⟨h0, hA⟩
    · filter_upwards [hz.eventually ((isOpen_lt (f := fun x : S3 => (7 / 10) ^ 2 *
        (x.1 2 ^ 2 + x.1 3 ^ 2)) (g := fun x : S3 => x.1 1 ^ 2) (by fun_prop)
        (by fun_prop)).mem_nhds hA)]
        with n hn q hq he
      exact not_le.2 hn (he ▸ (oneTunnelChart_bounds hq).2.1.1)
    · filter_upwards [hz.eventually ((isOpen_lt (f := fun x : S3 => (19 / 100) ^ 2 *
        (x.1 2 ^ 2 + x.1 3 ^ 2)) (g := fun x : S3 => x.1 3 ^ 2) (by fun_prop)
        (by fun_prop)).mem_nhds hA)]
        with n hn q hq he
      exact not_le.2 hn (he ▸ (oneTunnelChart_bounds hq).2.1.2)
    · rcases hA with hA | hA
      · filter_upwards [hz.eventually ((isOpen_lt (f := fun x : S3 => (43 / 100) ^ 2 *
          (x.1 2 ^ 2 + x.1 3 ^ 2)) (g := fun x : S3 => x.1 1 ^ 2) (by fun_prop)
        (by fun_prop)).mem_nhds hA)]
          with n hn q hq he
        exact not_le.2 hn (he ▸ ((oneTunnelChart_bounds hq).2.2 (he ▸ hzero h0 n)).1)
      · filter_upwards [hz.eventually ((isOpen_lt (f := fun x : S3 => (13 / 100) ^ 2 *
          (x.1 2 ^ 2 + x.1 3 ^ 2)) (g := fun x : S3 => x.1 3 ^ 2) (by fun_prop)
        (by fun_prop)).mem_nhds hA)]
          with n hn q hq he
        exact not_le.2 hn (he ▸ ((oneTunnelChart_bounds hq).2.2 (he ▸ hzero h0 n)).2)
  filter_upwards [key] with n hn
  rintro (hT | ⟨q, hq, he⟩)
  · exact absurd ((mem_closedTube_iff _).1 hT) (not_le.2 (hout n))
  · exact hn q hq he

/-- The axis of the tunnel lies in the interior of the first side. -/
theorem mem_interior_sideOne {y : S3} (h1 : y.1 1 = 0) (h3 : y.1 3 = 0) (h2 : 0 < y.1 2) :
    y ∈ interior sideOne := by
  set q : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, y.1 0 / y.1 2]
  have he : oneTunnelChart q = y := by
    rw [oneTunnelChart_axis (by simp [q]) (by simp [q])]
    apply Subtype.ext
    rw [Knot.SphereTunnel.coe_chartMap_axis (by simp [q]) (by simp [q])]
    have hsum := EuclideanSpace.real_norm_sq_eq y.1
    rw [norm_eq_of_mem_sphere, Fin.sum_univ_four, h1, h3] at hsum
    have hs : √(1 + (y.1 0 / y.1 2) ^ 2) = (y.1 2)⁻¹ := by
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
      field_simp
      linarith
    ext i
    fin_cases i <;> simp [q, hs, h1, h3]
    field_simp
  set U : Set (EuclideanSpace ℝ (Fin 3)) :=
    {q | Real.smoothTransition (q 0 ^ 2 + q 1 ^ 2) < 1 / 2}
  have hU : IsOpen U := isOpen_lt
    (Real.smoothTransition.continuous.comp (by fun_prop)) continuous_const
  have hsub : oneTunnelChart '' U ⊆ sideOne := by
    rintro _ ⟨p, hp, rfl⟩
    exact Or.inr ⟨p, by
      show (1 : ℝ) ≤ p 2 ^ 2 + 2 * (1 - Real.smoothTransition (p 0 ^ 2 + p 1 ^ 2))
      nlinarith [show Real.smoothTransition (p 0 ^ 2 + p 1 ^ 2) < 1 / 2 from hp], rfl⟩
  exact interior_maximal hsub (isLocalDiffeomorph_oneTunnelChart.isOpenMap U hU)
    ⟨q, by simp [U, q], he⟩

/-- The second side lies outside the open tube and off the axis of the tunnel. -/
theorem sideTwo_bounds {y : S3} (hy : y ∈ sideTwo) :
    1 / 2 ≤ y.1 2 ^ 2 + y.1 3 ^ 2 ∧ ¬ (y.1 1 = 0 ∧ y.1 3 = 0 ∧ 0 < y.1 2) := by
  refine ⟨?_, fun ⟨h1, h3, h2⟩ => ?_⟩
  · have hsub : sideOneᶜ ⊆ {x : S3 | 1 / 2 < x.1 2 ^ 2 + x.1 3 ^ 2} := fun x hx =>
      not_le.1 fun h => hx (Or.inl ((mem_closedTube_iff x).2 h))
    exact closure_lt_subset_le continuous_const (by fun_prop) (closure_mono hsub hy)
  · have h := mem_interior_sideOne h1 h3 h2
    rw [sideTwo, closure_compl] at hy
    exact hy h

/-- The first side misses the two points of the middle level at height `±1/2`. -/
theorem sideOne_bounds {y : S3} (hy : y ∈ sideOne) (h0 : y.1 0 = 0) : y.1 1 ^ 2 ≠ 1 / 4 := by
  intro h1
  have hsum := EuclideanSpace.real_norm_sq_eq y.1
  rw [norm_eq_of_mem_sphere, Fin.sum_univ_four, h0, h1] at hsum
  rcases hy with hT | ⟨q, hq, rfl⟩
  · linarith [(mem_closedTube_iff y).1 hT]
  · linarith [((oneTunnelChart_bounds hq).2.2 h0).1]

/-! ### The circle and the maps to the plane without two points -/

/-- The length `1/√2`. -/
def side : ℝ := √2 / 2

theorem side_spec : side ^ 2 = 1 / 2 ∧ 7 / 10 < side ∧ side < 71 / 100 := by
  have h : side ^ 2 = 1 / 2 := by
    rw [side, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h0 : 0 ≤ side := by unfold side; positivity
  exact ⟨h, by nlinarith, by nlinarith⟩

/-- The curve `(sin t, -cos t, cos t, sin t) / √2`. -/
def circleFnVec (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[side * Real.sin t, -(side * Real.cos t), side * Real.cos t, side * Real.sin t]

theorem circleFnVec_mem (t : ℝ) :
    circleFnVec t ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
  simp [circleFnVec]
  linear_combination 2 * side ^ 2 * Real.sin_sq_add_cos_sq t + 2 * side_spec.1

/-- The circle, as a knot. -/
def circleKnot : Knot.Link (𝓡 3) S3 1 :=
  Knot.Link.ofSphereCurve (fun _ => circleFnVec)
    (fun _ => contDiff_piLp' 2 fun i => by fin_cases i <;> simp [circleFnVec] <;> fun_prop)
    (fun _ t => circleFnVec_mem t)
    (fun _ t => by ext i; fin_cases i <;> simp [circleFnVec])
    (fun _ t h => by
      have hd : ∀ j : Fin 4, HasDerivAt (fun s => circleFnVec s j)
          ((![side * Real.cos t, side * Real.sin t, -(side * Real.sin t),
            side * Real.cos t] : Fin 4 → ℝ) j) t := fun j => by
        fin_cases j <;> simp [circleFnVec]
        · exact (Real.hasDerivAt_sin t).const_mul side
        · simpa using ((Real.hasDerivAt_cos t).const_mul side).fun_neg
        · simpa using (Real.hasDerivAt_cos t).const_mul side
        · exact (Real.hasDerivAt_sin t).const_mul side
      have hV : HasDerivAt circleFnVec (WithLp.toLp 2 ![side * Real.cos t, side * Real.sin t,
          -(side * Real.sin t), side * Real.cos t]) t :=
        (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t
          (hasDerivAt_pi.2 hd)
      rw [hV.deriv] at h
      have hs : 0 < side := by linarith [side_spec.2.1]
      have e0 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 0) h
      have e1 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 1) h
      simp [hs.ne'] at e0 e1
      nlinarith [Real.sin_sq_add_cos_sq t])
    (fun i j s t h => ⟨Subsingleton.elim i j, by
      have hs : side ≠ 0 := by linarith [side_spec.2.1]
      have e0 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 2) h
      have e1 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 3) h
      simp [circleFnVec, hs] at e0 e1
      obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj e0 e1)
      exact ⟨k, by rw [hk]; ring⟩⟩)

theorem circleKnot_apply (t : ℝ) : (circleKnot 0 t).1 = circleFnVec t := rfl

/-- The circle lies on both sides. -/
theorem circleKnot_mem (t : ℝ) : circleKnot 0 t ∈ sideOne ∧ circleKnot 0 t ∈ sideTwo := by
  obtain ⟨h2, -, -⟩ := side_spec
  have hsc := Real.sin_sq_add_cos_sq t
  have hR : (circleKnot 0 t).1 2 ^ 2 + (circleKnot 0 t).1 3 ^ 2 = 1 / 2 := by
    simp [circleKnot_apply, circleFnVec]
    linear_combination side ^ 2 * hsc + h2
  refine ⟨Or.inl ((mem_closedTube_iff _).2 hR.le), mem_sideTwo_of_away hR.ge ?_⟩
  rw [hR]
  simp [circleKnot_apply, circleFnVec, mul_pow, h2]
  by_cases hc : Real.cos t ^ 2 ≤ (7 / 10) ^ 2
  · right; left
    nlinarith
  · left
    nlinarith

/-- The loop that the circle runs through, on one side. -/
def circleLoop (H : Set S3) (h : ∀ t, circleKnot 0 t ∈ H) :
    Path (⟨circleKnot 0 0, h 0⟩ : H) ⟨circleKnot 0 0, h 0⟩ where
  toFun s := ⟨circleKnot 0 (2 * Real.pi * s), h _⟩
  continuous_toFun := ((circleKnot.contMDiff 0).continuous.comp (by fun_prop)).subtype_mk _
  source' := by simp
  target' := Subtype.ext <| by simpa using circleKnot.periodic 0 0

/-- Two loops of the plane without `0` and `1` joined by a family of points of that plane are
homotopic. -/
theorem homotopic_of_family {γ δ : Path pantsBase pantsBase} (F : ℝ → ℝ → ℂ)
    (hc : Continuous fun p : I × I => F p.1 p.2)
    (hm : ∀ s t : I, F s t ∈ twicePuncturedPlane) (h0 : ∀ t : I, F 0 t = γ t)
    (h1 : ∀ t : I, F 1 t = δ t) (hs : ∀ s : I, F s 0 = 1 / 2) (ht : ∀ s : I, F s 1 = 1 / 2) :
    γ.Homotopic δ :=
  ⟨⟨⟨⟨fun p => ⟨F p.1 p.2, hm _ _⟩, hc.subtype_mk _⟩, fun t => Subtype.ext (h0 t),
    fun t => Subtype.ext (h1 t)⟩, fun s x hx => by
      apply Subtype.ext
      rcases hx with rfl | rfl
      · exact (hs s).trans (congrArg Subtype.val γ.source).symm
      · exact (ht s).trans (congrArg Subtype.val γ.target).symm⟩⟩

/-- The real and imaginary parts of a point of the unit circle. -/
theorem exp_mul_I_re_im (θ : ℝ) :
    (Complex.exp (θ * Complex.I)).re = Real.cos θ ∧ (Complex.exp (θ * Complex.I)).im = Real.sin θ :=
  ⟨Complex.exp_ofReal_mul_I_re θ, Complex.exp_ofReal_mul_I_im θ⟩

theorem coe_pantsLoopZero (t : I) : ((pantsLoopZero t : ↥twicePuncturedPlane) : ℂ) =
    1 / 2 * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) := by
  simp [pantsLoopZero, Circle.loop, Circle.coe_exp]
  ring_nf

theorem coe_pantsLoopOne (t : I) : ((pantsLoopOne t : ↥twicePuncturedPlane) : ℂ) =
    1 - 1 / 2 * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) := by
  simp [pantsLoopOne, Circle.loop, Circle.coe_exp]
  ring_nf

/-! ### The second side -/

/-- The direction about the great circle, scaled by the height over the middle torus. -/
def outerValue (y : S3) : ℂ :=
  (((1 + y.1 1 * side) / √(y.1 2 ^ 2 + y.1 3 ^ 2) : ℝ) : ℂ) *
    ((y.1 2 : ℂ) + (y.1 3 : ℂ) * Complex.I)

theorem outerValue_mem {y : S3} (hy : y ∈ sideTwo) : outerValue y ∈ twicePuncturedPlane := by
  obtain ⟨hR, hax⟩ := sideTwo_bounds hy
  obtain ⟨h2, hl, hu⟩ := side_spec
  have hsum := EuclideanSpace.real_norm_sq_eq y.1
  rw [norm_eq_of_mem_sphere, Fin.sum_univ_four] at hsum
  have hy1 : -1 ≤ y.1 1 ∧ y.1 1 ≤ 1 := abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith))
  set R := √(y.1 2 ^ 2 + y.1 3 ^ 2)
  have hR2 : R ^ 2 = y.1 2 ^ 2 + y.1 3 ^ 2 := Real.sq_sqrt (by positivity)
  have hR0 : 0 < R := Real.sqrt_pos.2 (by linarith)
  have hk : 0 < (1 + y.1 1 * side) / R := div_pos (by nlinarith) hR0
  refine mem_twicePuncturedPlane.2 ⟨?_, fun h => hax ?_⟩
  · refine mul_ne_zero (Complex.ofReal_ne_zero.2 hk.ne') fun h => ?_
    have e1 := congrArg Complex.re h
    have e2 := congrArg Complex.im h
    simp at e1 e2
    rw [e1, e2] at hR
    norm_num at hR
  · have e1 := congrArg Complex.re h
    have e2 := congrArg Complex.im h
    simp [outerValue] at e1 e2
    have h3 : y.1 3 = 0 := by
      rcases e2 with e2 | e2
      · exact absurd e2 (by intro h'; rcases h' with h' | h' <;> nlinarith)
      · exact e2
    have h2pos : 0 < y.1 2 := by
      by_contra hle
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hk.le (not_lt.1 hle)]
    have hRy : R = y.1 2 := by
      rw [show R = √(y.1 2 ^ 2 + y.1 3 ^ 2) from rfl, h3]
      simp [Real.sqrt_sq h2pos.le]
    rw [← show R = √(y.1 2 ^ 2 + y.1 3 ^ 2) from rfl, hRy, div_mul_cancel₀ _ h2pos.ne'] at e1
    exact ⟨by nlinarith, h3, h2pos⟩

theorem continuous_outerValue : Continuous fun y : sideTwo => outerValue y := by
  unfold outerValue
  refine Continuous.mul (Complex.continuous_ofReal.comp (Continuous.div (by fun_prop)
    (by fun_prop) fun y => (Real.sqrt_pos.2 ?_).ne')) (by fun_prop)
  linarith [(sideTwo_bounds y.2).1]

/-- The second side goes to the plane without `0` and `1`. -/
def outerMap : C(↥sideTwo, ↥twicePuncturedPlane) :=
  ⟨fun y => ⟨outerValue y, outerValue_mem y.2⟩, continuous_outerValue.subtype_mk _⟩

/-- The loop around the tunnel, as a curve of the ambient space. -/
def outerLoopVec (θ : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  let w : ℂ := 1 - 1 / 2 * Complex.exp (θ * Complex.I)
  let h : ℝ := (‖w‖ - 1) / side
  !₂[0, h, √(1 - h ^ 2) * (w.re / ‖w‖), √(1 - h ^ 2) * (w.im / ‖w‖)]

theorem outerLoop_spec (θ : ℝ) :
    let w : ℂ := 1 - 1 / 2 * Complex.exp (θ * Complex.I)
    1 / 2 ≤ ‖w‖ ∧ ((‖w‖ - 1) / side) ^ 2 ≤ 1 / 2 ∧
      ((43 / 100) ^ 2 * (1 - ((‖w‖ - 1) / side) ^ 2) < ((‖w‖ - 1) / side) ^ 2 ∨
        (13 / 100) ^ 2 * ‖w‖ ^ 2 < w.im ^ 2) := by
  intro w
  obtain ⟨h2, hl, hu⟩ := side_spec
  have hsc := Real.sin_sq_add_cos_sq θ
  have hre : w.re = 1 - Real.cos θ / 2 := by simp [w, exp_mul_I_re_im θ]; ring
  have him : w.im = -(Real.sin θ / 2) := by simp [w, exp_mul_I_re_im θ]; ring
  have hw : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by rw [Complex.sq_norm, normSq_apply]; ring
  have hlo : 1 / 2 ≤ ‖w‖ := by
    have := abs_re_le_norm w
    nlinarith [Real.neg_one_le_cos θ, Real.cos_le_one θ, le_abs_self w.re]
  have hw2 : ‖w‖ ^ 2 = 5 / 4 - Real.cos θ := by
    rw [hw, hre, him]; linear_combination (1 / 4 : ℝ) * hsc
  have hhi : ‖w‖ ≤ 3 / 2 := by nlinarith [Real.neg_one_le_cos θ]
  refine ⟨hlo, ?_, ?_⟩
  · rw [div_pow, h2, div_le_iff₀ (by norm_num)]
    nlinarith
  · rw [div_pow (‖w‖ - 1) side 2, h2]
    by_contra hcon
    rw [not_or, not_lt, not_lt] at hcon
    obtain ⟨c1, c2⟩ := hcon
    have hn : (‖w‖ - 1) ^ 2 ≤ 93 / 1000 := by nlinarith [sq_nonneg (‖w‖ - 1)]
    have hn2 : ‖w‖ ≤ 131 / 100 := by nlinarith
    have hkey : (‖w‖ - w.re) * (‖w‖ + w.re) = w.im ^ 2 := by linear_combination hw
    have hone : (‖w‖ - 1) ^ 2 + 2 * (‖w‖ - w.re) = 1 / 4 := by
      rw [hre]; linear_combination hw2
    have hrepos : 1 / 2 ≤ w.re := by nlinarith [Real.cos_le_one θ]
    have hd : 0 ≤ ‖w‖ - w.re := by linarith [re_le_norm w]
    nlinarith [mul_le_mul_of_nonneg_left (show ‖w‖ ≤ ‖w‖ + w.re by linarith) hd]

theorem scaled_direction {w : ℂ} {h : ℝ} (hw : 0 < ‖w‖) (hh : h ^ 2 ≤ 1 / 2) :
    (√(1 - h ^ 2) * (w.re / ‖w‖)) ^ 2 + (√(1 - h ^ 2) * (w.im / ‖w‖)) ^ 2 = 1 - h ^ 2 := by
  have hnn : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by rw [Complex.sq_norm, normSq_apply]; ring
  rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), ← mul_add, div_pow, div_pow, ← add_div, hnn,
    div_self (pow_ne_zero 2 hw.ne'), mul_one]

theorem outerLoopVec_mem (θ : ℝ) :
    outerLoopVec θ ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  obtain ⟨hw, hh, -⟩ := outerLoop_spec θ
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
  set w : ℂ := 1 - 1 / 2 * Complex.exp (θ * Complex.I)
  set h : ℝ := (‖w‖ - 1) / side
  show (0 : ℝ) ^ 2 + h ^ 2 + (√(1 - h ^ 2) * (w.re / ‖w‖)) ^ 2 +
    (√(1 - h ^ 2) * (w.im / ‖w‖)) ^ 2 = 1 ^ 2
  linarith [scaled_direction (lt_of_lt_of_le (by norm_num) hw) hh]

/-- The loop around the tunnel lies on the second side. -/
theorem outerLoop_mem_sideTwo (θ : ℝ) :
    (⟨outerLoopVec θ, outerLoopVec_mem θ⟩ : S3) ∈ sideTwo := by
  obtain ⟨hw, hh, hout⟩ := outerLoop_spec θ
  set w : ℂ := 1 - 1 / 2 * Complex.exp (θ * Complex.I) with hwdef
  set h : ℝ := (‖w‖ - 1) / side with hhdef
  have hn : 0 < ‖w‖ := by linarith
  have hR := scaled_direction hn hh
  apply mem_sideTwo_of_away
  · show 1 / 2 ≤ (√(1 - h ^ 2) * (w.re / ‖w‖)) ^ 2 + (√(1 - h ^ 2) * (w.im / ‖w‖)) ^ 2
    linarith
  · refine Or.inr (Or.inr ⟨rfl, ?_⟩)
    show (43 / 100) ^ 2 * ((√(1 - h ^ 2) * (w.re / ‖w‖)) ^ 2 + (√(1 - h ^ 2) * (w.im / ‖w‖)) ^ 2)
        < h ^ 2 ∨
      (13 / 100) ^ 2 * ((√(1 - h ^ 2) * (w.re / ‖w‖)) ^ 2 + (√(1 - h ^ 2) * (w.im / ‖w‖)) ^ 2)
        < (√(1 - h ^ 2) * (w.im / ‖w‖)) ^ 2
    rw [hR]
    refine hout.imp id fun hi => ?_
    rw [mul_pow, Real.sq_sqrt (by linarith), div_pow w.im, mul_div_assoc',
      lt_div_iff₀ (pow_pos hn 2)]
    nlinarith [mul_lt_mul_of_pos_left hi (show (0 : ℝ) < 1 - h ^ 2 by linarith)]

theorem continuous_outerLoopVec : Continuous outerLoopVec := by
  unfold outerLoopVec
  have hne : ∀ θ : ℝ, ‖(1 : ℂ) - 1 / 2 * Complex.exp (θ * Complex.I)‖ ≠ 0 := fun θ =>
    ne_of_gt (lt_of_lt_of_le (by norm_num) (outerLoop_spec θ).1)
  have hne' : ∀ θ : ℝ, ‖(1 : ℂ) - 2⁻¹ * Complex.exp (θ * Complex.I)‖ ≠ 0 := fun θ => by
    simpa using hne θ
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop (disch := exact hne')

/-- The loop around the tunnel at the point of parameter `0` of the circle. -/
def outerLoop : Path (⟨circleKnot 0 0, (circleKnot_mem 0).2⟩ : sideTwo)
    ⟨circleKnot 0 0, (circleKnot_mem 0).2⟩ where
  toFun s := ⟨⟨outerLoopVec (2 * Real.pi * s), outerLoopVec_mem _⟩, outerLoop_mem_sideTwo _⟩
  continuous_toFun :=
    ((continuous_outerLoopVec.comp (by fun_prop)).subtype_mk _).subtype_mk _
  source' := Subtype.ext <| Subtype.ext <| by
    obtain ⟨h2, hl, hu⟩ := side_spec
    have hh : ((2 : ℝ)⁻¹ - 1) / side = -side := by field_simp; linarith
    have h1 : √(1 - side ^ 2) = side := by
      rw [Real.sqrt_eq_iff_eq_sq (by linarith) (by linarith)]; linarith
    ext i
    fin_cases i <;>
      simp [outerLoopVec, circleKnot_apply, circleFnVec,
        show (1 : ℂ) - 2⁻¹ = ((1 / 2 : ℝ) : ℂ) by norm_num,
        hh, h1]
  target' := Subtype.ext <| Subtype.ext <| by
    obtain ⟨h2, hl, hu⟩ := side_spec
    have hh : ((2 : ℝ)⁻¹ - 1) / side = -side := by field_simp; linarith
    have h1 : √(1 - side ^ 2) = side := by
      rw [Real.sqrt_eq_iff_eq_sq (by linarith) (by linarith)]; linarith
    ext i
    fin_cases i <;>
      simp [outerLoopVec, circleKnot_apply, circleFnVec,
        show (1 : ℂ) - 2⁻¹ = ((1 / 2 : ℝ) : ℂ) by norm_num,
        hh, h1]

theorem outerMap_base :
    outerMap ⟨circleKnot 0 0, (circleKnot_mem 0).2⟩ = pantsBase := by
  obtain ⟨h2, hl, hu⟩ := side_spec
  apply Subtype.ext
  show outerValue _ = 1 / 2
  simp [outerValue, circleKnot_apply, circleFnVec, Real.sqrt_sq (show (0 : ℝ) ≤ side by linarith)]
  rw [div_mul_cancel₀ _ (by exact_mod_cast (show side ≠ 0 by linarith))]
  rw [show (side : ℂ) * side = ((side ^ 2 : ℝ) : ℂ) by push_cast; ring, h2]
  norm_num

theorem outerMap_circleKnot (t : ℝ) (h : circleKnot 0 t ∈ sideTwo) :
    ((outerMap ⟨circleKnot 0 t, h⟩ : ↥twicePuncturedPlane) : ℂ) =
      ((1 - Real.cos t / 2 : ℝ) : ℂ) * Complex.exp (t * Complex.I) := by
  obtain ⟨h2, hl, hu⟩ := side_spec
  show outerValue _ = _
  have hR : √((side * Real.cos t) ^ 2 + (side * Real.sin t) ^ 2) = side := by
    rw [show (side * Real.cos t) ^ 2 + (side * Real.sin t) ^ 2 = side ^ 2 by
      linear_combination side ^ 2 * Real.sin_sq_add_cos_sq t, Real.sqrt_sq (by linarith)]
  have hs : side ≠ 0 := by linarith
  rw [outerValue]
  apply Complex.ext <;> simp [circleKnot_apply, circleFnVec, hR, exp_mul_I_re_im t,
    -Complex.ofReal_cos, -Complex.ofReal_sin] <;> field_simp <;>
    rw [h2] <;> ring

theorem outerMap_outerLoop (s : I) :
    ((outerMap (outerLoop s) : ↥twicePuncturedPlane) : ℂ) = pantsLoopOne s := by
  rw [coe_pantsLoopOne]
  set θ : ℝ := 2 * Real.pi * s
  show outerValue ⟨outerLoopVec θ, _⟩ = _
  obtain ⟨hw, hh, -⟩ := outerLoop_spec θ
  set w : ℂ := 1 - 1 / 2 * Complex.exp (θ * Complex.I) with hwdef
  set h : ℝ := (‖w‖ - 1) / side with hhdef
  have hn : 0 < ‖w‖ := by linarith
  have hs : side ≠ 0 := by linarith [side_spec.2.1]
  have hR : √((√(1 - h ^ 2) * (w.re / ‖w‖)) ^ 2 + (√(1 - h ^ 2) * (w.im / ‖w‖)) ^ 2) =
      √(1 - h ^ 2) := by rw [scaled_direction hn hh]
  have hr : √(1 - h ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  have hk : 1 + h * side = ‖w‖ := by rw [hhdef]; field_simp; ring
  show (((1 + h * side) / √((√(1 - h ^ 2) * (w.re / ‖w‖)) ^ 2 +
      (√(1 - h ^ 2) * (w.im / ‖w‖)) ^ 2) : ℝ) : ℂ) *
    (((√(1 - h ^ 2) * (w.re / ‖w‖) : ℝ) : ℂ) +
      ((√(1 - h ^ 2) * (w.im / ‖w‖) : ℝ) : ℂ) * Complex.I) = w
  rw [hR, hk]
  apply Complex.ext <;> simp <;> field_simp

/-- The circle goes to the loop around `0` under the map of the second side. -/
theorem homotopic_outerMap_circleLoop :
    (((circleLoop sideTwo fun t => (circleKnot_mem t).2).map outerMap.continuous).cast
      outerMap_base.symm outerMap_base.symm).Homotopic pantsLoopZero := by
  refine homotopic_of_family (fun s t => (((1 - s) * (1 - Real.cos (2 * Real.pi * t) / 2) +
    s / 2 : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)) (by fun_prop) ?_ ?_ ?_
    ?_ ?_
  · intro s t
    have hs0 := s.2.1
    have hs1 := s.2.2
    have hc := Real.cos_le_one (2 * Real.pi * (t : ℝ))
    set r : ℝ := (1 - (s : ℝ)) * (1 - Real.cos (2 * Real.pi * t) / 2) + s / 2 with hr
    have hr0 : 1 / 2 ≤ r := by nlinarith
    refine mem_twicePuncturedPlane.2 ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 (by linarith))
      (Complex.exp_ne_zero _), fun h => ?_⟩
    have e1 := congrArg Complex.re h
    have e2 := congrArg Complex.im h
    simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, exp_mul_I_re_im, Complex.one_re,
      Complex.one_im] at e1 e2
    have hsin : Real.sin (2 * Real.pi * t) = 0 :=
      (mul_eq_zero.1 e2).resolve_left (by linarith)
    have hcos : 0 < Real.cos (2 * Real.pi * t) := by
      by_contra hle; nlinarith
    have : Real.cos (2 * Real.pi * t) = 1 := by
      nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * (t : ℝ))]
    rw [hr, this] at e1
    linarith
  · intro t
    refine Eq.trans ?_ (outerMap_circleKnot (2 * Real.pi * t) (circleKnot_mem _).2).symm
    simp
  · intro t
    rw [coe_pantsLoopZero]
    simp
  · intro s
    simp
    ring
  · intro s
    simp [Complex.exp_two_pi_mul_I]
    ring

/-- **The circle is primitive on the second side.** -/
theorem isPrimitiveElement_circleLoop_two :
    IsFreeGroup.IsPrimitiveElement (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (circleLoop sideTwo fun t => (circleKnot_mem t).2))) :=
  isPrimitiveElement_of_pantsLoops isSmoothHandlebody_sideTwo outerMap outerMap_base _
    outerLoop homotopic_outerMap_circleLoop
    ⟨(Path.Homotopy.refl pantsLoopOne).cast
      (Path.ext (funext fun s => Subtype.ext (outerMap_outerLoop s).symm)) rfl⟩

/-! ### The first side -/

/-- The stretch of the radius about the midpoint. -/
def stretch (m : ℝ) : ℝ :=
  1 + (3 / (2 * side) - 1) / (side - 1 / 2) * max 0 (m - 1 / 2)

theorem stretch_spec (m : ℝ) : 1 ≤ stretch m ∧ stretch side * side = 3 / 2 := by
  obtain ⟨h2, hl, hu⟩ := side_spec
  have hk : 0 ≤ (3 / (2 * side) - 1) / (side - 1 / 2) :=
    div_nonneg (sub_nonneg.2 ((le_div_iff₀ (by linarith)).2 (by linarith))) (by linarith)
  refine ⟨le_add_of_nonneg_right (mul_nonneg hk (le_max_left _ _)), ?_⟩
  rw [stretch, max_eq_right (by linarith), div_mul_cancel₀ _ (by linarith)]
  field_simp
  ring

/-- The stretched position of the first two coordinates. -/
def innerPoint (x : ℂ) : ℂ := 1 / 2 + (stretch ‖x‖ : ℂ) * x

theorem innerPoint_ne {x : ℂ} (hx : ¬ (x.im = 0 ∧ x.re ^ 2 = 1 / 4)) :
    innerPoint x ≠ 0 ∧ innerPoint x ≠ 1 := by
  have key : ∀ c : ℝ, c ^ 2 = 1 / 4 → (stretch ‖x‖ : ℂ) * x ≠ (c : ℂ) := fun c hc h => by
    have e1 := congrArg Complex.re h
    have e2 := congrArg Complex.im h
    simp at e1 e2
    obtain ⟨hs, -⟩ := stretch_spec ‖x‖
    have him : x.im = 0 := e2.resolve_left (by linarith)
    refine hx ⟨him, ?_⟩
    have hn : ‖x‖ ^ 2 = x.re ^ 2 := by rw [Complex.sq_norm, normSq_apply, him]; ring
    have hsq : stretch ‖x‖ ^ 2 * x.re ^ 2 = 1 / 4 := by rw [← mul_pow, e1, hc]
    have hle : ‖x‖ ≤ 1 / 2 := by
      nlinarith [mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 2) hs) (sq_nonneg x.re),
        norm_nonneg x]
    have h1 : stretch ‖x‖ = 1 := by rw [stretch, max_eq_left (by linarith), mul_zero, add_zero]
    rw [h1, one_mul] at e1
    rw [e1, hc]
  refine ⟨fun h => key (-1 / 2) (by norm_num) ?_, fun h => key (1 / 2) (by norm_num) ?_⟩ <;>
    rw [innerPoint] at h <;> push_cast <;> linear_combination h

/-- The map of the first side, before inversion. -/
def innerArg (y : S3) : ℂ := -((y.1 1 : ℂ) + (y.1 0 : ℂ) * Complex.I)

theorem innerMap_mem {y : S3} (hy : y ∈ sideOne) :
    (innerPoint (innerArg y))⁻¹ ∈ twicePuncturedPlane := by
  obtain ⟨h0, h1⟩ := innerPoint_ne (x := innerArg y) fun ⟨hi, hr⟩ => by
    simp [innerArg] at hi hr
    exact sideOne_bounds hy hi (by linarith)
  exact mem_twicePuncturedPlane.2 ⟨inv_ne_zero h0, fun h => h1 (inv_eq_one.1 h)⟩

theorem continuous_stretch : Continuous stretch := by unfold stretch; fun_prop

theorem continuous_innerPoint : Continuous innerPoint := by
  unfold innerPoint
  exact continuous_const.add
    ((Complex.continuous_ofReal.comp (continuous_stretch.comp continuous_norm)).mul continuous_id)

/-- The first side goes to the plane without `0` and `1`. -/
def innerMap : C(↥sideOne, ↥twicePuncturedPlane) where
  toFun y := ⟨(innerPoint (innerArg y))⁻¹, innerMap_mem y.2⟩
  continuous_toFun := (Continuous.inv₀ (continuous_innerPoint.comp (by unfold innerArg; fun_prop))
    fun y h => (mem_twicePuncturedPlane.1 (innerMap_mem y.2)).1 (inv_eq_zero.2 h)).subtype_mk _

/-- The loop through the tunnel, as a curve of the ambient space. -/
def innerLoopVec (θ : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[-(side * Real.sin θ), -(side * max 0 (Real.cos θ)),
    √(1 - side ^ 2 * (Real.sin θ ^ 2 + max 0 (Real.cos θ) ^ 2)), 0]

theorem innerLoopVec_mem (θ : ℝ) :
    innerLoopVec θ ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  have hle : max 0 (Real.cos θ) ^ 2 ≤ Real.cos θ ^ 2 := by
    rcases le_total 0 (Real.cos θ) with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h, zero_pow two_ne_zero]; positivity
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
  simp [innerLoopVec]
  rw [Real.sq_sqrt (by rw [side_spec.1]; nlinarith [Real.sin_sq_add_cos_sq θ])]
  ring

/-- The loop through the tunnel lies on the first side. -/
theorem innerLoop_mem_sideOne (θ : ℝ) :
    (⟨innerLoopVec θ, innerLoopVec_mem θ⟩ : S3) ∈ sideOne := by
  obtain ⟨h2, -, -⟩ := side_spec
  have hsc := Real.sin_sq_add_cos_sq θ
  rcases le_total 0 (Real.cos θ) with h | h
  · refine Or.inl ((mem_closedTube_iff _).2 ?_)
    simp [innerLoopVec, max_eq_right h]
    rw [Real.sq_sqrt (by rw [h2]; nlinarith), h2]
    linarith
  · refine interior_subset (mem_interior_sideOne ?_ rfl ?_)
    · simp [innerLoopVec, max_eq_left h]
    · simp [innerLoopVec, max_eq_left h]
      nlinarith [sq_nonneg (Real.cos θ)]

theorem continuous_innerLoopVec : Continuous innerLoopVec := by unfold innerLoopVec; fun_prop

/-- The loop through the tunnel at the point of parameter `0` of the circle. -/
def innerLoop : Path (⟨circleKnot 0 0, (circleKnot_mem 0).1⟩ : sideOne)
    ⟨circleKnot 0 0, (circleKnot_mem 0).1⟩ where
  toFun s := ⟨⟨innerLoopVec (2 * Real.pi * s), innerLoopVec_mem _⟩, innerLoop_mem_sideOne _⟩
  continuous_toFun :=
    ((continuous_innerLoopVec.comp (by fun_prop)).subtype_mk _).subtype_mk _
  source' := Subtype.ext <| Subtype.ext <| by
    obtain ⟨h2, hl, hu⟩ := side_spec
    have h1 : √(1 - side ^ 2) = side := by
      rw [Real.sqrt_eq_iff_eq_sq (by linarith) (by linarith)]; linarith
    ext i
    fin_cases i <;> simp [innerLoopVec, circleKnot_apply, circleFnVec, h1]
  target' := Subtype.ext <| Subtype.ext <| by
    obtain ⟨h2, hl, hu⟩ := side_spec
    have h1 : √(1 - side ^ 2) = side := by
      rw [Real.sqrt_eq_iff_eq_sq (by linarith) (by linarith)]; linarith
    ext i
    fin_cases i <;> simp [innerLoopVec, circleKnot_apply, circleFnVec, h1]

theorem innerMap_circleKnot (t : ℝ) (h : circleKnot 0 t ∈ sideOne) :
    ((innerMap ⟨circleKnot 0 t, h⟩ : ↥twicePuncturedPlane) : ℂ) =
      (1 / 2 + 3 / 2 * Complex.exp (((-t : ℝ) : ℂ) * Complex.I))⁻¹ := by
  show (innerPoint (innerArg _))⁻¹ = _
  have hx : innerArg (circleKnot 0 t) = (side : ℂ) * Complex.exp (((-t : ℝ) : ℂ) * Complex.I) := by
    apply Complex.ext <;>
      simp only [innerArg, circleKnot_apply, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
        exp_mul_I_re_im] <;> simp [circleFnVec, -Complex.ofReal_cos, -Complex.ofReal_sin]
  have hn : ‖innerArg (circleKnot 0 t)‖ = side := by
    rw [hx, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [side_spec.2.1])]
  rw [innerPoint, hn, hx, ← mul_assoc, ← Complex.ofReal_mul, (stretch_spec side).2]
  norm_num

theorem innerMap_base :
    innerMap ⟨circleKnot 0 0, (circleKnot_mem 0).1⟩ = pantsBase := by
  apply Subtype.ext
  rw [innerMap_circleKnot]
  simp [pantsBase]
  norm_num

/-- The circle goes to the loop around `0` under the map of the first side. -/
theorem homotopic_innerMap_circleLoop :
    (((circleLoop sideOne fun t => (circleKnot_mem t).1).map innerMap.continuous).cast
      innerMap_base.symm innerMap_base.symm).Homotopic pantsLoopZero := by
  have hW : ∀ s θ : ℝ, 0 ≤ s → s ≤ 1 →
      (((1 - s) / 2 : ℝ) : ℂ) + ((3 / 2 + s / 2 : ℝ) : ℂ) *
          Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) ∈ twicePuncturedPlane := fun s θ h0 h1 => by
    set r : ℝ := 3 / 2 + s / 2 with hr
    have hn : ‖((r : ℝ) : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)‖ = r := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    refine mem_twicePuncturedPlane.2 ⟨fun h => ?_, fun h => ?_⟩
    · rw [eq_neg_of_add_eq_zero_right h, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)] at hn
      linarith
    · rw [eq_sub_of_add_eq' h, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)] at hn
      linarith
  refine homotopic_of_family (fun s t => ((((1 - s) / 2 : ℝ) : ℂ) + ((3 / 2 + s / 2 : ℝ) : ℂ) *
    Complex.exp (((-(2 * Real.pi * t) : ℝ) : ℂ) * Complex.I))⁻¹) ?_ ?_ ?_ ?_ ?_ ?_
  · refine Continuous.inv₀ (by fun_prop) fun p => ?_
    exact (mem_twicePuncturedPlane.1 (hW _ _ p.1.2.1 p.1.2.2)).1
  · intro s t
    obtain ⟨h0, h1⟩ := mem_twicePuncturedPlane.1 (hW s (2 * Real.pi * t) s.2.1 s.2.2)
    exact mem_twicePuncturedPlane.2 ⟨inv_ne_zero h0, fun h => h1 (inv_eq_one.1 h)⟩
  · intro t
    refine Eq.trans ?_ (innerMap_circleKnot (2 * Real.pi * t) (circleKnot_mem _).1).symm
    norm_num
  · intro t
    rw [coe_pantsLoopZero]
    norm_num [Complex.exp_neg]
    ring
  · intro s
    norm_num
    ring
  · intro s
    norm_num [Complex.exp_neg, Complex.exp_two_pi_mul_I]
    ring

/-- **The circle is primitive on the first side.** -/
theorem isPrimitiveElement_circleLoop_one :
    IsFreeGroup.IsPrimitiveElement (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (circleLoop sideOne fun t => (circleKnot_mem t).1))) := by
  refine isPrimitiveElement_of_pantsLoops isSmoothHandlebody_sideOne innerMap innerMap_base _
    innerLoop homotopic_innerMap_circleLoop ?_
  set U : ℝ → ℂ := fun θ =>
    innerPoint ((side : ℂ) * ((max 0 (Real.cos θ) : ℝ) + (Real.sin θ : ℂ) * Complex.I))
  set V : ℝ → ℂ := fun θ => (1 - 1 / 2 * Complex.exp (θ * Complex.I))⁻¹
  obtain ⟨h2, hl, hu⟩ := side_spec
  have hU : ∀ θ, 1 / 2 ≤ (U θ).re ∧
      ∃ k : ℝ, 0 < k ∧ (U θ).im = k * Real.sin θ ∧
        (U θ).re = 1 / 2 + k * max 0 (Real.cos θ) := fun θ => by
    set x : ℂ := (side : ℂ) * ((max 0 (Real.cos θ) : ℝ) + (Real.sin θ : ℂ) * Complex.I)
    obtain ⟨hs, -⟩ := stretch_spec ‖x‖
    have hk : 0 < stretch ‖x‖ * side := by nlinarith
    have e : (U θ).re = 1 / 2 + stretch ‖x‖ * side * max 0 (Real.cos θ) := by
      show (innerPoint x).re = _
      simp [innerPoint, x, mul_assoc, -Complex.ofReal_sin]
    refine ⟨?_, _, hk, ?_, e⟩
    · rw [e]; linarith [mul_nonneg hk.le (le_max_left 0 (Real.cos θ))]
    · show (innerPoint x).im = _
      simp [innerPoint, x, mul_assoc, -Complex.ofReal_sin]
  have hV : ∀ θ, 0 < (V θ).re ∧ ∃ k : ℝ, 0 < k ∧ (V θ).im = k * Real.sin θ ∧
      (V θ).re = k * (2 - Real.cos θ) := fun θ => by
    have hre : (1 - 1 / 2 * Complex.exp (θ * Complex.I) : ℂ).re = 1 - Real.cos θ / 2 := by
      simp [exp_mul_I_re_im θ]; ring
    have him : (1 - 1 / 2 * Complex.exp (θ * Complex.I) : ℂ).im = -(Real.sin θ / 2) := by
      simp [exp_mul_I_re_im θ]; ring
    have hN : 0 < normSq (1 - 1 / 2 * Complex.exp (θ * Complex.I) : ℂ) :=
      normSq_pos.2 fun h => by
        rw [h, Complex.zero_re] at hre; linarith [Real.cos_le_one θ]
    refine ⟨?_, 1 / (2 * normSq (1 - 1 / 2 * Complex.exp (θ * Complex.I) : ℂ)), by positivity,
      ?_, ?_⟩
    · simp only [V, Complex.inv_re, hre]
      exact div_pos (by linarith [Real.cos_le_one θ]) hN
    · simp only [V, Complex.inv_im, him]
      field_simp
    · simp only [V, Complex.inv_re, hre]
      field_simp
  have hW : ∀ s θ : ℝ, 0 ≤ s → s ≤ 1 →
      ((1 - s : ℝ) : ℂ) * U θ + (s : ℂ) * V θ ∈ twicePuncturedPlane := fun s θ h0 h1 => by
    obtain ⟨hUre, k, hk, hUi, hUr⟩ := hU θ
    obtain ⟨hVre, l, hl', hVi, hVr⟩ := hV θ
    refine mem_twicePuncturedPlane.2 ⟨fun h => ?_, fun h => ?_⟩
    · have e := congrArg Complex.re h
      simp at e
      rcases h0.lt_or_eq with h' | h'
      · linarith [mul_pos h' hVre, mul_nonneg (show 0 ≤ 1 - s by linarith)
          (show 0 ≤ (U θ).re by linarith)]
      · subst h'; linarith
    · have e1 := congrArg Complex.re h
      have e2 := congrArg Complex.im h
      simp at e1 e2
      rw [hUi, hVi] at e2
      have hsin : Real.sin θ = 0 := by
        have : 0 < (1 - s) * k + s * l := by
          rcases h0.lt_or_eq with h | h
          · nlinarith
          · subst h; linarith
        by_contra hne
        exact mul_ne_zero this.ne' hne (by linarith)
      rcases sq_eq_one_iff.1 (show Real.cos θ ^ 2 = 1 by
        nlinarith [Real.sin_sq_add_cos_sq θ]) with hc | hc
      · have hu2 : (U θ).re = 2 := by
          simp [U, innerPoint, hc, hsin, abs_of_pos (show 0 < side by linarith),
            -Complex.ofReal_sin]
          rw [(stretch_spec 0).2]; norm_num
        have hv2 : (V θ).re = 2 := by
          simp [V, Complex.inv_re, normSq_apply, exp_mul_I_re_im θ, hc, hsin]; norm_num
        rw [hu2, hv2] at e1
        linarith
      · have hu2 : (U θ).re = 1 / 2 := by rw [hUr, hc]; simp
        have hv2 : (V θ).re = 2 / 3 := by
          simp [V, Complex.inv_re, normSq_apply, exp_mul_I_re_im θ, hc, hsin]; norm_num
        rw [hu2, hv2] at e1
        linarith
  refine homotopic_of_family
    (fun s t => (((1 - s : ℝ) : ℂ) * U (2 * Real.pi * t) + (s : ℂ) * V (2 * Real.pi * t))⁻¹)
    ?_ ?_ ?_ ?_ ?_ ?_
  · refine Continuous.inv₀ ?_ fun p => (mem_twicePuncturedPlane.1 (hW _ _ p.1.2.1 p.1.2.2)).1
    have hUc : Continuous U := continuous_innerPoint.comp (by fun_prop)
    have hVc : Continuous V := Continuous.inv₀ (by fun_prop) fun θ => by
      intro h
      have := (hV θ).1
      simp only [V, h, inv_zero, Complex.zero_re, lt_irrefl] at this
    exact ((by fun_prop : Continuous fun p : I × I => (((1 - p.1 : ℝ)) : ℂ)).mul
      (hUc.comp (by fun_prop))).add
      ((by fun_prop : Continuous fun p : I × I => (((p.1 : ℝ)) : ℂ)).mul (hVc.comp (by fun_prop)))
  · intro s t
    obtain ⟨h0, h1⟩ := mem_twicePuncturedPlane.1 (hW s (2 * Real.pi * t) s.2.1 s.2.2)
    exact mem_twicePuncturedPlane.2 ⟨inv_ne_zero h0, fun h => h1 (inv_eq_one.1 h)⟩
  · intro t
    show _ = (innerPoint (innerArg ⟨innerLoopVec (2 * Real.pi * t), innerLoopVec_mem _⟩))⁻¹
    simp only [sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero, U]
    congr 2
    apply Complex.ext <;> simp [innerArg, innerLoopVec, -Complex.ofReal_sin]
  · intro t
    rw [coe_pantsLoopOne]
    simp [V]
  · intro s
    have hu2 : U 0 = 2 := by
      have := (stretch_spec 0).2
      simp [U, innerPoint, abs_of_pos (show 0 < side by linarith)]
      rw [← Complex.ofReal_mul, this]; norm_num
    simp [hu2, V]
    norm_num
    ring
  · intro s
    have hu2 : U (2 * Real.pi) = 2 := by
      have := (stretch_spec 0).2
      simp [U, innerPoint, abs_of_pos (show 0 < side by linarith)]
      rw [← Complex.ofReal_mul, this]; norm_num
    simp [hu2, V, Complex.exp_two_pi_mul_I]
    norm_num
    ring

end Manifold3.TunnelOne
