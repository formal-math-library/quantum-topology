/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.BadArc.CornerChartExists
import Canon.Lemmas.Skein.MullerBasisProof.Corners.Recognition.SideLine
import Canon.Lemmas.Skein.MullerBasisProof.Corners.Recognition.Model

/-!
# Small round half-discs at a cusp on the boundary

A map which reads as the squeeze in the chart around the cusps reads as the identity after the
inverse of the squeeze.  So the points near a cusp on the boundary are the images of the small
half-disc under this composite: the half-circle of radius `r` is the arc of circles of radius `r`
in the corners of the fan, its ends are the points at the parameters `r` and `1 - r` of the two
boundary sides at the cusp, and the small half-disc without its centre is closed in the space.

## Main definitions and statements

* `Skein.MullerBasisProof.squeezeInv c w`: the point which the squeeze of scale `c` sends to `w`.
* `Surface.IdealRealization.cuspArc ψ c r t`: the half-circle of radius `r`, for `t ∈ [-1, 1]`.
* `Surface.IdealRealization.deepSet f k r`: the points nearer than `r` to the cusp.
-/

open scoped Manifold Topology
open Set Metric Complex Skein Skein.MullerBasisProof

noncomputable section

namespace Skein.MullerBasisProof

/-- The point of the half-plane which the squeeze of scale `c` sends to `w`. -/
def squeezeInv (c : ℝ) (w : ℂ) : EuclideanHalfSpace 2 :=
  halfPlanePt (Real.tan (w.re / c)) (Real.tan (w.im / c))

variable {c : ℝ} {w : ℂ}

private theorem div_mem (hc : 0 < c) {u : ℝ} (hu : |u| ≤ ‖w‖) (hw : ‖w‖ ≤ c / 2) :
    u / c ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := by
  obtain ⟨a, b⟩ := abs_le.1 (hu.trans hw)
  rw [mem_Icc, le_div_iff₀ hc, div_le_iff₀ hc]
  constructor <;> linarith

private theorem mem_Ioo_pi {u : ℝ} (hu : u ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) :
    u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
  ⟨by linarith [hu.1, Real.two_le_pi], by linarith [hu.2, Real.two_le_pi]⟩

private theorem squeezeInv_val_zero (hc : 0 < c) (h0 : 0 ≤ w.re) (hw : ‖w‖ ≤ c / 2) :
    (squeezeInv c w).1 0 = Real.tan (w.re / c) := by
  rw [squeezeInv, halfPlanePt_val_zero]
  exact max_eq_left (Real.tan_nonneg_of_nonneg_of_le_pi_div_two (div_nonneg h0 hc.le)
    (mem_Ioo_pi (div_mem hc (abs_re_le_norm w) hw)).2.le)

/-- The squeeze undoes its inverse. -/
theorem cuspSqueezeC_squeezeInv (hc : 0 < c) (h0 : 0 ≤ w.re) (hw : ‖w‖ ≤ c / 2) :
    cuspSqueezeC c (squeezeInv c w) = w := by
  refine Complex.ext ?_ ?_
  · show c * Real.arctan ((squeezeInv c w).1 0) = w.re
    rw [squeezeInv_val_zero hc h0 hw,
      Real.arctan_tan (mem_Ioo_pi (div_mem hc (abs_re_le_norm w) hw)).1
        (mem_Ioo_pi (div_mem hc (abs_re_le_norm w) hw)).2, mul_div_cancel₀ _ hc.ne']
  · show c * Real.arctan (Real.tan (w.im / c)) = w.im
    rw [Real.arctan_tan (mem_Ioo_pi (div_mem hc (abs_im_le_norm w) hw)).1
      (mem_Ioo_pi (div_mem hc (abs_im_le_norm w) hw)).2, mul_div_cancel₀ _ hc.ne']

theorem squeezeInv_eq_zero_iff (hc : 0 < c) (h0 : 0 ≤ w.re) (hw : ‖w‖ ≤ c / 2) :
    squeezeInv c w = 0 ↔ w = 0 := by
  rw [← cuspSqueezeC_eq_zero_iff hc.ne', cuspSqueezeC_squeezeInv hc h0 hw]

theorem squeezeInv_re_eq_zero_iff (hc : 0 < c) (h0 : 0 ≤ w.re) (hw : ‖w‖ ≤ c / 2) :
    (squeezeInv c w).1 0 = 0 ↔ w.re = 0 := by
  have e : c * Real.arctan ((squeezeInv c w).1 0) = w.re :=
    congrArg Complex.re (cuspSqueezeC_squeezeInv hc h0 hw)
  constructor
  · intro h
    rw [h, Real.arctan_zero, mul_zero] at e
    exact e.symm
  · intro h
    rw [h, mul_eq_zero, Real.arctan_eq_zero_iff] at e
    exact e.resolve_left hc.ne'

theorem squeezeInv_mem_standardHalfDisc (hc : 0 < c) (h0 : 0 ≤ w.re) (hw : ‖w‖ ≤ c / 2) :
    squeezeInv c w ∈ standardHalfDisc := by
  have key : ∀ u ∈ Icc (-(1 / 2) : ℝ) (1 / 2), |Real.tan u| ≤ 3 := fun u hu => by
    have h4 : (1 / 2 : ℝ) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := mem_Ioo_pi ⟨by norm_num, le_rfl⟩
    have hq := Real.pi_gt_three
    have h2 : Real.tan (1 / 2) ≤ 1 := by
      refine le_of_le_of_eq ?_ Real.tan_pi_div_four
      exact (Real.strictMonoOn_tan h4
        (show Real.pi / 4 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) from ⟨by linarith, by linarith⟩)
        (show (1 / 2 : ℝ) < Real.pi / 4 by linarith)).le
    have hm := mem_Ioo_pi hu
    refine abs_le.2 ⟨?_, ?_⟩
    · have := Real.strictMonoOn_tan.monotoneOn ⟨by linarith, by linarith⟩ hm hu.1
      rw [Real.tan_neg] at this
      linarith
    · linarith [Real.strictMonoOn_tan.monotoneOn hm h4 hu.2]
  intro i
  fin_cases i
  · show |(squeezeInv c w).1 0| ≤ 3
    rw [squeezeInv_val_zero hc h0 hw]
    exact key _ (div_mem hc (abs_re_le_norm w) hw)
  · exact key _ (div_mem hc (abs_im_le_norm w) hw)

theorem continuousOn_squeezeInv (hc : 0 < c) :
    ContinuousOn (squeezeInv c) {w | 0 ≤ w.re ∧ ‖w‖ ≤ c / 2} := by
  have h : ∀ g : ℂ → ℝ, Continuous g → (∀ w, |g w| ≤ ‖w‖) →
      ContinuousOn (fun w => Real.tan (g w / c)) {w | 0 ≤ w.re ∧ ‖w‖ ≤ c / 2} := fun g hg hle =>
    Real.continuousOn_tan_Ioo.comp (hg.div_const c).continuousOn
      fun w hw => mem_Ioo_pi (div_mem hc (hle w) hw.2)
  exact continuous_halfPlanePt.comp_continuousOn
    ((h _ continuous_re abs_re_le_norm).prodMk (h _ continuous_im abs_im_le_norm))

end Skein.MullerBasisProof

namespace Surface.IdealRealization

universe u v

variable {F : Type u} {E : Type v} {side : F → Fin 3 → E} [Finite F] [Nonempty F]
  [hs : Fact (SideLeTwo side)] {f : F} {i : Fin 3} {c : ℝ}
  {ψ : EuclideanHalfSpace 2 → IdealRealization side}

/-- The half-circle of radius `r` around the cusp of `ψ`, for `t ∈ [-1, 1]`. -/
def cuspArc (ψ : EuclideanHalfSpace 2 → IdealRealization side) (c r t : ℝ) :
    IdealRealization side :=
  ψ (squeezeInv c ((r : ℂ) * exp ((Real.pi / 2 * t : ℝ) * I)))

/-- The points nearer than `r` to the cusp of the vertex `k` of the triangle `f`. -/
def deepSet (f : F) (k : Fin 3) (r : ℝ) : Set (IdealRealization side) :=
  {z | z ∈ cuspDomain side ∧ ‖bCuspMapC hs.out z - bCuspCentre hs.out (Sum.inl f, k)‖ < r}

omit [Nonempty F] hs in
private theorem arc_point {r t : ℝ} (hr : 0 < r) (ht : t ∈ Icc (-1 : ℝ) 1) :
    0 ≤ ((r : ℂ) * exp ((Real.pi / 2 * t : ℝ) * I)).re ∧
      ‖(r : ℂ) * exp ((Real.pi / 2 * t : ℝ) * I)‖ = r ∧
      (r : ℂ) * exp ((Real.pi / 2 * t : ℝ) * I) ≠ 0 := by
  have hn : ‖(r : ℂ) * exp ((Real.pi / 2 * t : ℝ) * I)‖ = r := by
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
  refine ⟨?_, hn, fun h => ?_⟩
  · rw [re_ofReal_mul, exp_ofReal_mul_I_re]
    refine mul_nonneg hr.le (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩) <;>
      nlinarith [Real.pi_pos, ht.1, ht.2]
  · rw [h, norm_zero] at hn
    exact hr.ne hn

variable (hψ : IsCuspCorner f i c ψ) (hb : IsBoundarySide side f i) (hc : 0 < c)
  (hc' : c ≤ 1 / 16)

include hψ hc in
/-- Read in the chart, the composite of `ψ` and the inverse of the squeeze is a translation. -/
theorem chart_squeezeInv {w : ℂ} (h0 : 0 ≤ w.re) (hw : ‖w‖ ≤ c / 2) (hne : w ≠ 0) :
    ψ (squeezeInv c w) ∈ cuspDomain side ∧
      bCuspMapC hs.out (ψ (squeezeInv c w)) = bCuspCentre hs.out (Sum.inl f, i) + w := by
  obtain ⟨h1, h2⟩ := hψ _ (mt (squeezeInv_eq_zero_iff hc h0 hw).1 hne)
  rw [cuspSqueezeC_squeezeInv hc h0 hw] at h2
  exact ⟨h1, h2⟩

include hψ hc in
/-- A point of the chart is the image of its coordinate. -/
theorem eq_squeezeInv {z : IdealRealization side} (hz : z ∈ cuspDomain side) {w : ℂ}
    (h : bCuspMapC hs.out z = bCuspCentre hs.out (Sum.inl f, i) + w) (h0 : 0 ≤ w.re)
    (hw : ‖w‖ ≤ c / 2) (hne : w ≠ 0) : z = ψ (squeezeInv c w) := by
  obtain ⟨h1, h2⟩ := chart_squeezeInv hψ hc h0 hw hne
  exact injOn_bCuspMapC hs.out hz h1 (h.trans h2.symm)

include hψ hb hc in
/-- The half-circle is continuous. -/
theorem continuousOn_cuspArc {r : ℝ} (hr : 0 < r) (hr' : r ≤ c / 2) :
    ContinuousOn (cuspArc ψ c r) (Icc (-1) 1) := by
  refine (hψ.contMDiffOn hb hc.le).continuousOn.comp ((continuousOn_squeezeInv hc).comp
    (by fun_prop) fun t ht => ⟨(arc_point hr ht).1, (arc_point hr ht).2.1.trans_le hr'⟩)
    fun t ht => ?_
  obtain ⟨h0, hn, hne⟩ := arc_point hr ht
  exact mt (squeezeInv_eq_zero_iff hc h0 (hn.trans_le hr')).1 hne

include hψ hb hc hc' in
/-- The half-circle is at the distance `r` from the cusp, simple, and meets the boundary at its
two ends only. -/
theorem cuspArc_spec {r : ℝ} (hr : 0 < r) (hr' : r ≤ c / 2) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    cuspRadius side (cuspArc ψ c r t) = r ∧
      (cuspArc ψ c r t ∈ (𝓡∂ 2).boundary (IdealRealization side) ↔ |t| = 1) ∧
      ∀ t' ∈ Icc (-1 : ℝ) 1, cuspArc ψ c r t' = cuspArc ψ c r t → t' = t := by
  obtain ⟨h0, hn, hne⟩ := arc_point hr ht
  have hle := hn.trans_le hr'
  have hx := mt (squeezeInv_eq_zero_iff hc h0 hle).1 hne
  refine ⟨?_, ?_, fun t' ht' e => ?_⟩
  · rw [cuspArc, hψ.cuspRadius_eq hc hc' hx, cuspSqueezeC_squeezeInv hc h0 hle, hn]
  · rw [cuspArc, hψ.mem_boundary_iff hb hc hx, squeezeInv_re_eq_zero_iff hc h0 hle, re_ofReal_mul,
      exp_ofReal_mul_I_re, mul_eq_zero, or_iff_right hr.ne']
    constructor
    · intro h
      by_contra hne'
      have hlt : |t| < 1 := lt_of_le_of_ne (abs_le.2 ht) hne'
      obtain ⟨a, b⟩ := abs_lt.1 hlt
      refine (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne' h <;> nlinarith [Real.pi_pos]
    · intro h
      rcases abs_choice t with e | e <;> rw [e] at h
      · rw [h, mul_one, Real.cos_pi_div_two]
      · rw [show t = -1 by linarith, mul_neg, mul_one, Real.cos_neg, Real.cos_pi_div_two]
  · obtain ⟨h0', hn', hne'⟩ := arc_point hr ht'
    have hx' := mt (squeezeInv_eq_zero_iff hc h0' (hn'.trans_le hr')).1 hne'
    have e' := congrArg (cuspSqueezeC c) (hψ.injOn hc hx' hx e)
    rw [cuspSqueezeC_squeezeInv hc h0' (hn'.trans_le hr'), cuspSqueezeC_squeezeInv hc h0 hle] at e'
    have harg : ∀ s ∈ Icc (-1 : ℝ) 1,
        arg ((r : ℂ) * exp ((Real.pi / 2 * s : ℝ) * I)) = Real.pi / 2 * s := fun s hs' => by
      rw [arg_real_mul _ hr, arg_exp_mul_I, toIocMod_eq_self]
      constructor <;> nlinarith [Real.pi_pos, hs'.1, hs'.2]
    have := congrArg arg e'
    rw [harg t' ht', harg t ht] at this
    exact mul_left_cancel₀ (by positivity : Real.pi / 2 ≠ 0) this

/-! ### The fan of the cusp -/

section Fan

variable {c₀ : (F ⊕ F) × Fin 3} {n : ℕ} {a : ℕ → F} {k : ℕ → Fin 3}
  (h : IsBoundaryFan hs.out c₀ n a k) (hψ₀ : IsCuspCorner (a 0) (k 0) c ψ)

omit [Nonempty F] in
include h in
/-- The centre of the cusp of the fan. -/
theorem bCuspCentre_fan :
    bCuspCentre hs.out (Sum.inl (a 0), k 0) = bCuspCentre hs.out c₀ :=
  bCuspCentre_congr (h.base_eq 0 h.pos)

include h hψ₀ hc hc' in
/-- In the corner `j` of the fan the half-circle is the arc of the circle around the vertex. -/
theorem cuspArc_eq_mk {j : ℕ} (hj : j < n) {r : ℝ} (hr : 0 < r) (hr' : r ≤ c / 2) {s : ℝ}
    (hs' : s ∈ Icc (0 : ℝ) 1) :
    cuspArc ψ c r (2 * ((j + s) / n) - 1) =
      mk side (a j) ⟨fanPoint r (k j) s,
        fanPoint_mem_idealTriangle hr (by linarith) (k j) hs'⟩ := by
  have hn : (0 : ℝ) < n := by exact_mod_cast h.pos
  have hj1 : ((j : ℝ) + 1) ≤ n := by exact_mod_cast hj
  have h0 : (0 : ℝ) ≤ (j + s) / n := div_nonneg
      (by linarith [hs'.1, Nat.cast_nonneg (α := ℝ) j]) hn.le
  have h1 : (j + s) / n ≤ 1 := (div_le_one hn).2 (by linarith [hs'.2])
  obtain ⟨hre, hnorm, hne⟩ := arc_point (t := 2 * ((j + s) / n) - 1) hr
    ⟨by linarith, by linarith⟩
  refine (eq_squeezeInv hψ₀ hc ?_ ?_ hre (hnorm.trans_le hr') hne).symm
  · refine mk_mem_cuspDomain_iff.2 ⟨k j, ?_⟩
    rw [norm_cornerCoord_fanPoint hr.le]
    linarith
  · rw [h.bCuspMapC_mk_fanPoint hj hr (by linarith) hs', bCuspCentre_fan h]
    congr 3
    push_cast
    ring

include h hψ₀ hc hc' in
/-- The two ends of the half-circle. -/
theorem cuspArc_ends {r : ℝ} (hr : 0 < r) (hr' : r ≤ c / 2) :
    cuspArc ψ c r (-1) = sidePt side (a 0) (k 0) r ∧
      cuspArc ψ c r 1 = sidePt side (a (n - 1)) (k (n - 1) + 2) (1 - r) := by
  have hr4 : r < 1 / 4 := by linarith
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast h.pos.ne'
  constructor
  · have e := cuspArc_eq_mk hc hc' h hψ₀ h.pos hr hr' (s := 0) ⟨le_rfl, zero_le_one⟩
    rw [mk_fanPoint_zero _ _ hr hr4] at e
    simpa using e
  · have hj : n - 1 < n := Nat.sub_lt h.pos one_pos
    have e := cuspArc_eq_mk hc hc' h hψ₀ hj hr hr' (s := 1) ⟨zero_le_one, le_rfl⟩
    rw [mk_fanPoint_one _ _ hr hr4, Nat.cast_sub h.pos, Nat.cast_one, sub_add_cancel,
      div_self hn] at e
    norm_num at e
    exact e

end Fan

/-! ### The small half-disc -/

omit [Nonempty F] hs hc' in
private theorem scaled_mem {r : ℝ} (hr : 0 < r) (hr' : r ≤ c / 2) {z : ℂ} (hz : z ∈ innerPiece) :
    0 ≤ (((8 * r : ℝ) : ℂ) * z).re ∧ ‖((8 * r : ℝ) : ℂ) * z‖ ≤ c / 2 ∧
      ((8 * r : ℝ) : ℂ) * z ≠ 0 := by
  refine ⟨?_, ?_, mul_ne_zero (Complex.ofReal_ne_zero.2 (by positivity)) hz.1⟩
  · rw [re_ofReal_mul]
    exact mul_nonneg (by linarith) hz.2.1
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    nlinarith [hz.2.2]

include hψ hb hc hc' in
/-- The small half-disc without its centre, read through the inverse of the squeeze, is a closed
part of the space; exactly its points on the axis are boundary points, and every point nearer
than `r` to the cusp is one of its points. -/
theorem innerMap_spec {r : ℝ} (hr : 0 < r) (hr' : r ≤ c / 2) :
    Topology.IsClosedEmbedding
        (innerPiece.domRestrict fun z => ψ (squeezeInv c (((8 * r : ℝ) : ℂ) * z))) ∧
      (∀ z ∈ innerPiece, (ψ (squeezeInv c (((8 * r : ℝ) : ℂ) * z)) ∈
        (𝓡∂ 2).boundary (IdealRealization side) ↔ z.re = 0) ∧
        cuspRadius side (ψ (squeezeInv c (((8 * r : ℝ) : ℂ) * z))) = 8 * r * ‖z‖) := by
  refine ⟨?_, fun z hz => ?_⟩
  · have : T2Space (EuclideanHalfSpace 2) :=
      inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
    set D := standardHalfDisc \ ({0} : Set (EuclideanHalfSpace 2))
    set K : Set ℂ := {z | 0 ≤ z.re ∧ ‖z‖ ≤ 1 / 8} with hK
    have hKc : IsCompact K := (isCompact_closedBall (0 : ℂ) (1 / 8)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_re).inter
        (isClosed_le continuous_norm continuous_const))
      fun z hz => mem_closedBall_zero_iff.2 hz.2
    have hscaled : ∀ z ∈ K, 0 ≤ (((8 * r : ℝ) : ℂ) * z).re ∧
        ‖((8 * r : ℝ) : ℂ) * z‖ ≤ c / 2 := by
      rintro z ⟨h0, h1⟩
      refine ⟨by rw [re_ofReal_mul]; exact mul_nonneg (by linarith) h0, ?_⟩
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      nlinarith
    set m : ℂ → EuclideanHalfSpace 2 := fun z => squeezeInv c (((8 * r : ℝ) : ℂ) * z) with hm
    have hmc : ContinuousOn m K :=
      (continuousOn_squeezeInv hc).comp (by fun_prop) fun z hz => hscaled z hz
    have hmap : ∀ z ∈ innerPiece, m z ∈ D := fun z hz => by
      obtain ⟨h0, h1, h2⟩ := scaled_mem hr hr' hz
      exact ⟨squeezeInv_mem_standardHalfDisc hc h0 h1, mt (squeezeInv_eq_zero_iff hc h0 h1).1 h2⟩
    have hinner : innerPiece ⊆ K := fun z hz => hz.2
    have hminj : ∀ z ∈ innerPiece, ∀ z' ∈ innerPiece, m z = m z' → z = z' := by
      intro z hz z' hz' e
      obtain ⟨a0, a1, -⟩ := scaled_mem hr hr' hz
      obtain ⟨b0, b1, -⟩ := scaled_mem hr hr' hz'
      have e' := congrArg (cuspSqueezeC c) e
      rw [cuspSqueezeC_squeezeInv hc a0 a1, cuspSqueezeC_squeezeInv hc b0 b1] at e'
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by positivity)) e'
    let M : innerPiece → D := fun z => ⟨m z, hmap z z.2⟩
    have hM : Topology.IsClosedEmbedding M := by
      refine .of_continuous_injective_isClosedMap
        ((hmc.mono hinner).domRestrict.subtype_mk _)
        (fun z z' e => Subtype.ext (hminj z z.2 z' z'.2 (congrArg Subtype.val e))) fun C hC => ?_
      obtain ⟨L, hL, rfl⟩ := isClosed_induced_iff.1 hC
      have hLK : IsClosed (m '' (K ∩ L)) :=
        ((hKc.inter_right hL).image_of_continuousOn (hmc.mono inter_subset_left)).isClosed
      have e : M '' (Subtype.val ⁻¹' L) = Subtype.val ⁻¹' (m '' (K ∩ L)) := by
        ext x
        constructor
        · rintro ⟨z, hzL, rfl⟩
          exact ⟨z, ⟨hinner z.2, hzL⟩, rfl⟩
        · rintro ⟨z, ⟨hzK, hzL⟩, ex⟩
          have hz0 : z ≠ 0 := by
            rintro rfl
            refine x.2.2 (show x.1 = 0 from ?_)
            rw [← ex]
            exact (squeezeInv_eq_zero_iff hc (hscaled 0 hzK).1 (hscaled 0 hzK).2).2 (mul_zero _)
          exact ⟨⟨z, hz0, hzK⟩, hzL, Subtype.ext ex⟩
      rw [e]
      exact hLK.preimage continuous_subtype_val
    exact (hψ.isClosedEmbedding hb hc hc').comp hM
  · obtain ⟨h0, h1, h2⟩ := scaled_mem hr hr' hz
    have hx := mt (squeezeInv_eq_zero_iff hc h0 h1).1 h2
    refine ⟨?_, ?_⟩
    · rw [hψ.mem_boundary_iff hb hc hx, squeezeInv_re_eq_zero_iff hc h0 h1, re_ofReal_mul,
        mul_eq_zero, or_iff_right (by positivity : (8 * r : ℝ) ≠ 0)]
    · rw [hψ.cuspRadius_eq hc hc' hx, cuspSqueezeC_squeezeInv hc h0 h1, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]

end Surface.IdealRealization
