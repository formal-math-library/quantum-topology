/-
Charts along the ribbons of standard data that are the lanes near the boxes.
-/
import Canon.Lemmas.RibbonGraph.Surface.SquareTube
import Canon.Lemmas.RibbonGraph.Tail.Cross
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Recolour.Cores
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Recolour.Lanes

/-!
# Charts along ribbons

Along every ribbon of standard data there is a chart of space over the heights of a tube. It is
the lane of the leg at the top base at low heights and that of the leg at the bottom base at high
heights, its axis runs along the ribbon and its first coordinate vector there is the framing. The
charts are jointly injective near their axes and near the thick parts at low and high heights.

## Main definitions

* `StandardForms.SkeinBaseChange.tubeSkeleton`: the axis of a tube with its thick ends.
* `StandardForms.SkeinBaseChange.StandardBoxes.tubeBlend`: the chart along a ribbon.
* `StandardForms.SkeinBaseChange.StandardBoxes.IsTubeCharts`: what the charts satisfy.

## Main results

* `StandardForms.SkeinBaseChange.StandardBoxes.exists_tubeCharts`: the charts.
-/

open CategoryTheory MonoidalCategory Set Function Filter RibbonGraphB
open LatticeConjectures.Skein
open scoped ContDiff Topology

universe v u

noncomputable section

namespace StandardForms.SkeinBaseChange

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Shape C} {N : Set (ℝ × ℝ × ℝ)}

/-- The axis of a tube over its collared heights, and thick parts at its lowest and highest
heights. -/
def tubeSkeleton : Set (ℝ × ℝ × ℝ) :=
  Icc (-(1 / 2)) (1 / 2) ×ˢ (Icc (-(3 / 8)) (3 / 8) ×ˢ
      (Icc (-(1 / 64)) (9 / 32) ∪ Icc (23 / 32) (65 / 64))) ∪
    (fun z => ((0 : ℝ), (0 : ℝ), z)) '' Icc (-(1 / 64)) (65 / 64)

/-- The skeleton is compact. -/
theorem isCompact_tubeSkeleton : IsCompact tubeSkeleton :=
  (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.union isCompact_Icc))).union
    (isCompact_Icc.image (by fun_prop))

/-- The weight of the lane at the top base. -/
def lowWeight (z : ℝ) : ℝ :=
  1 - smoothStep (19 / 64) (20 / 64) z

/-- The weight of the lane at the bottom base. -/
def highWeight (z : ℝ) : ℝ :=
  smoothStep (44 / 64) (45 / 64) z

namespace StandardBoxes

variable (B : StandardBoxes S N)

/-- The chart along a ribbon: a tube around it, blended into the lanes at its two ends. -/
def tubeBlend (r : Fin S.graph.ribbons) (e : Bool) (σ : ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  lowWeight q.2.2 • B.laneMap (r, e) q + highWeight q.2.2 • B.laneMap (r, !e) q +
    (1 - lowWeight q.2.2 - highWeight q.2.2) • (S.strand r (σ q.2.2) +
      q.1 • S.framing r (σ q.2.2) +
      q.2.1 • cross3 (deriv (fun z => S.strand r (σ z)) q.2.2) (S.framing r (σ q.2.2)))

/-- The charts `Φ` along the ribbons, jointly injective on the open set `U`. -/
structure IsTubeCharts (e : Fin S.graph.ribbons → Bool) (σ : Fin S.graph.ribbons → ℝ → ℝ)
    (Φ : Fin S.graph.ribbons → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (U : Set (ℝ × ℝ × ℝ)) : Prop where
  top : ∀ r, (B.leg (r, e r)).top = true
  bottom : ∀ r, (B.leg (r, !e r)).top = false
  core : ∀ r, B.IsCore r (e r) (σ r)
  contDiff : ∀ r, ContDiff ℝ ∞ (Φ r)
  isOpen : IsOpen U
  subset : tubeSkeleton ⊆ U
  axis : ∀ r, ∀ z ∈ Icc (-(1 / 32) : ℝ) (131 / 128), Φ r (0, 0, z) = S.strand r (σ r z)
  fderiv_fst : ∀ r, ∀ z ∈ Icc (-(1 / 32) : ℝ) (131 / 128),
    fderiv ℝ (Φ r) (0, 0, z) (1, 0, 0) = S.framing r (σ r z)
  lower : ∀ r q, q.2.2 < 19 / 64 → Φ r q = B.laneMap (r, e r) q
  upper : ∀ r q, 45 / 64 < q.2.2 → Φ r q = B.laneMap (r, !e r) q
  det_pos : ∀ r, ∀ q ∈ U, 0 < det3 (fderiv ℝ (Φ r) q (1, 0, 0)) (fderiv ℝ (Φ r) q (0, 1, 0))
    (fderiv ℝ (Φ r) q (0, 0, 1))
  injective : ∀ r r', ∀ q ∈ U, ∀ q' ∈ U, Φ r q = Φ r' q' → r = r' ∧ q = q'
  mapsTo : ∀ r, MapsTo (Φ r) U N

/-- Low and high thick points lie in the domains of the lanes. -/
theorem mem_laneDomain_of_mem_thick {q : ℝ × ℝ × ℝ} (h1 : q.1 ∈ Icc (-(1 / 2) : ℝ) (1 / 2))
    (h2 : q.2.1 ∈ Icc (-(3 / 8) : ℝ) (3 / 8)) :
    (q.2.2 ∈ Icc (-(1 / 32) : ℝ) (5 / 16) → q ∈ laneDomain true) ∧
      (q.2.2 ∈ Icc (11 / 16 : ℝ) (131 / 128) → q ∈ laneDomain false) := by
  constructor <;> intro h <;>
    refine ⟨h1, ⟨by linarith [h2.1], by linarith [h2.2]⟩, ?_, ?_⟩ <;>
    simp [laneHeight, outward] <;> first
      | constructor <;> linarith [h.1, h.2]
      | linarith [h.1, h.2]

/-- The ribbon near the top base runs along the axis of the lane. -/
theorem IsCore.laneMap_lower {r : Fin S.graph.ribbons} {e : Bool} {σ : ℝ → ℝ}
    (h : B.IsCore r e σ) (he : (B.leg (r, e)).top = true) {z : ℝ}
    (hz : z ∈ Icc (-(1 / 32) : ℝ) (3 / 8)) :
    B.laneMap (r, e) (0, 0, z) = S.strand r (σ z) ∧
      fderiv ℝ (B.laneMap (r, e)) (0, 0, z) (1, 0, 0) = S.framing r (σ z) := by
  obtain ⟨hm, hh⟩ := h.lower z hz
  have hv : if (B.leg (r, e)).top then 17 / 36 < laneHeight (B.leg (r, e)).top z
      else laneHeight (B.leg (r, e)).top z < 5 / 18 := by
    simp [he, laneHeight, outward]
    linarith [hz.1]
  obtain ⟨h1, h2⟩ := B.laneMap_axis (r, e) hv
  have ht : laneHeight (B.leg (r, e)).top z = B.height (r, e) (σ z) := by
    rw [hh, he]; simp [laneHeight, outward]
  constructor
  · rw [h1, ht, B.strand_eq (r, e) _ hm]; rfl
  · rw [B.fderiv_laneMap, h2, ht, B.framing_eq (r, e) _ hm, mul_zero]; rfl

/-- The ribbon near the bottom base runs along the axis of the lane. -/
theorem IsCore.laneMap_upper {r : Fin S.graph.ribbons} {e : Bool} {σ : ℝ → ℝ}
    (h : B.IsCore r e σ) (he : (B.leg (r, !e)).top = false) {z : ℝ}
    (hz : z ∈ Icc (5 / 8 : ℝ) (131 / 128)) :
    B.laneMap (r, !e) (0, 0, z) = S.strand r (σ z) ∧
      fderiv ℝ (B.laneMap (r, !e)) (0, 0, z) (1, 0, 0) = S.framing r (σ z) := by
  obtain ⟨hm, hh⟩ := h.upper z ⟨hz.1, by linarith [hz.2]⟩
  have ht : laneHeight (B.leg (r, !e)).top z = B.height (r, !e) (σ z) := by
    rw [hh, he]; simp [laneHeight, outward]; ring
  have hv : if (B.leg (r, !e)).top then 17 / 36 < laneHeight (B.leg (r, !e)).top z
      else laneHeight (B.leg (r, !e)).top z < 5 / 18 := by
    simp only [he, laneHeight, outward, Bool.false_eq_true, if_false]
    have := hz.2
    norm_num
    nlinarith
  obtain ⟨h1, h2⟩ := B.laneMap_axis (r, !e) hv
  constructor
  · rw [h1, ht, B.strand_eq (r, !e) _ hm]; rfl
  · rw [B.fderiv_laneMap, h2, ht, B.framing_eq (r, !e) _ hm, mul_zero]; rfl

/-- A positive combination of two positively oriented triples is positively oriented. -/
private theorem det3_combo_pos {A V W c : ℝ × ℝ × ℝ} {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hV : 0 < t → 0 < det3 A V c) (hW : 0 < det3 A W c) :
    0 < det3 A (t • V + (1 - t) • W) c := by
  have h : det3 A (t • V + (1 - t) • W) c = t * det3 A V c + (1 - t) * det3 A W c := by
    simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [h]
  rcases h0.eq_or_lt with rfl | ht
  · simpa using hW
  · exact add_pos_of_pos_of_nonneg (mul_pos ht (hV ht)) (mul_nonneg (by linarith) hW.le)

/-- A lane keeps the orientation. -/
theorem det3_laneMap_pos (b : Fin S.graph.ribbons × Bool) (q : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ (B.laneMap b) q (1, 0, 0)) (fderiv ℝ (B.laneMap b) q (0, 1, 0))
      (fderiv ℝ (B.laneMap b) q (0, 0, 1)) := by
  simp only [B.fderiv_laneMap, mul_zero, mul_one]
  have hp := B.isBoxes.det_pos (B.leg b).coupon
    (1 / 2 + q.1, column (B.leg b) + laneWidth (B.leg b) * q.2.1,
      laneHeight (B.leg b).top q.2.2)
  rw [show ((0 : ℝ), laneWidth (B.leg b), (0 : ℝ)) =
    laneWidth (B.leg b) • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) by simp, map_smul]
  have := mul_pos (laneWidth_pos (B.leg b)) hp
  refine lt_of_lt_of_eq this ?_
  simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- The velocity of a smooth map along a straight line. -/
private theorem hasDerivAt_line {F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hF : ContDiff ℝ ∞ F)
    (q w : ℝ × ℝ × ℝ) : HasDerivAt (fun x : ℝ => F (q + x • w)) (fderiv ℝ F q w) 0 := by
  have h1 : HasDerivAt (fun x : ℝ => q + x • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add q
  exact (hF.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt_of_eq 0 h1 (by simp)

/-- The chart along a ribbon is smooth. -/
theorem contDiff_tubeBlend (hS : S.IsLoose) (r : Fin S.graph.ribbons) (e : Bool) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ ∞ σ) : ContDiff ℝ ∞ (B.tubeBlend r e σ) := by
  have hz : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.2 := contDiff_snd.comp contDiff_snd
  have hl : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => lowWeight q.2.2 :=
    contDiff_const.sub ((contDiff_smoothStep _ _).comp hz)
  have hh : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => highWeight q.2.2 :=
    (contDiff_smoothStep _ _).comp hz
  have hc : ContDiff ℝ ∞ fun z => S.strand r (σ z) := (hS.strand_contDiff r).comp hσ
  have hA := ((hS.framing_contDiff r).comp hσ).comp hz
  have hD := (contDiff_infty_iff_deriv.1 hc).2.comp hz
  have hX : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
      cross3 (deriv (fun z => S.strand r (σ z)) q.2.2) (S.framing r (σ q.2.2)) :=
    ((hD.snd.fst.mul hA.snd.snd).sub (hD.snd.snd.mul hA.snd.fst)).prodMk
      (((hD.snd.snd.mul hA.fst).sub (hD.fst.mul hA.snd.snd)).prodMk
        ((hD.fst.mul hA.snd.fst).sub (hD.snd.fst.mul hA.fst)))
  exact ((hl.smul (B.contDiff_laneMap _)).add (hh.smul (B.contDiff_laneMap _))).add
    (((contDiff_const.sub hl).sub hh).smul
      (((hc.comp hz).add (contDiff_fst.smul hA)).add ((contDiff_fst.comp contDiff_snd).smul hX)))

/-- Only one lane takes part in the chart at each height. -/
private theorem weight_cases (z : ℝ) :
    0 ≤ lowWeight z ∧ lowWeight z ≤ 1 ∧ 0 ≤ highWeight z ∧ highWeight z ≤ 1 ∧
      (20 / 64 ≤ z → lowWeight z = 0) ∧ (z ≤ 44 / 64 → highWeight z = 0) :=
  ⟨sub_nonneg.2 (smoothStep_le_one _ _ _), sub_le_self _ (smoothStep_nonneg _ _ _),
    smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _,
    fun h => by simp [lowWeight, smoothStep_of_ge (show (19 / 64 : ℝ) < 20 / 64 by norm_num) h],
    fun h => smoothStep_of_le (by norm_num) h⟩

/-- **The chart on the axis.** Along the axis the chart runs along the ribbon, its first
coordinate vector is the framing, and it keeps the orientation. -/
theorem tubeBlend_axis (hS : S.IsLoose) {r : Fin S.graph.ribbons} {e : Bool} {σ : ℝ → ℝ}
    (h : B.IsCore r e σ) (he : (B.leg (r, e)).top = true) (he' : (B.leg (r, !e)).top = false) :
    (∀ z ∈ Icc (-(1 / 32) : ℝ) (131 / 128), B.tubeBlend r e σ (0, 0, z) = S.strand r (σ z) ∧
      fderiv ℝ (B.tubeBlend r e σ) (0, 0, z) (1, 0, 0) = S.framing r (σ z)) ∧
    ∀ z ∈ Ioo (-(1 / 32) : ℝ) (131 / 128),
      0 < det3 (fderiv ℝ (B.tubeBlend r e σ) (0, 0, z) (1, 0, 0))
        (fderiv ℝ (B.tubeBlend r e σ) (0, 0, z) (0, 1, 0))
        (fderiv ℝ (B.tubeBlend r e σ) (0, 0, z) (0, 0, 1)) := by
  have hΦ := B.contDiff_tubeBlend hS r e h.contDiff
  set c : ℝ → ℝ × ℝ × ℝ := fun z => S.strand r (σ z) with hc
  have hcs : ContDiff ℝ ∞ c := (hS.strand_contDiff r).comp h.contDiff
  -- on the axis the lanes agree with the ribbon where they take part
  have hlow : ∀ z ∈ Icc (-(1 / 32) : ℝ) (131 / 128), lowWeight z ≠ 0 →
      z < 20 / 64 ∧ z ∈ Icc (-(1 / 32) : ℝ) (3 / 8) := fun z hz hne => by
    have hlt : z < 20 / 64 := not_le.1 fun hle => hne ((weight_cases z).2.2.2.2.1 hle)
    exact ⟨hlt, hz.1, by linarith⟩
  have hhigh : ∀ z ∈ Icc (-(1 / 32) : ℝ) (131 / 128), highWeight z ≠ 0 →
      44 / 64 < z ∧ z ∈ Icc (5 / 8 : ℝ) (131 / 128) := fun z hz hne => by
    have hlt : 44 / 64 < z := not_le.1 fun hle => hne ((weight_cases z).2.2.2.2.2 hle)
    exact ⟨hlt, by linarith, hz.2⟩
  have hval : ∀ z ∈ Icc (-(1 / 32) : ℝ) (131 / 128), B.tubeBlend r e σ (0, 0, z) = c z := by
    intro z hz
    have e1 : lowWeight z • B.laneMap (r, e) (0, 0, z) = lowWeight z • c z := by
      by_cases hne : lowWeight z = 0
      · simp [hne]
      · rw [(h.laneMap_lower B he (hlow z hz hne).2).1]
    have e2 : highWeight z • B.laneMap (r, !e) (0, 0, z) = highWeight z • c z := by
      by_cases hne : highWeight z = 0
      · simp [hne]
      · rw [(h.laneMap_upper B he' (hhigh z hz hne).2).1]
    simp only [tubeBlend, e1, e2, zero_smul, add_zero]
    module
  have hfst : ∀ z ∈ Icc (-(1 / 32) : ℝ) (131 / 128),
      fderiv ℝ (B.tubeBlend r e σ) (0, 0, z) (1, 0, 0) = S.framing r (σ z) := by
    intro z hz
    have e1 : lowWeight z • fderiv ℝ (B.laneMap (r, e)) (0, 0, z) (1, 0, 0) =
        lowWeight z • S.framing r (σ z) := by
      by_cases hne : lowWeight z = 0
      · simp [hne]
      · rw [(h.laneMap_lower B he (hlow z hz hne).2).2]
    have e2 : highWeight z • fderiv ℝ (B.laneMap (r, !e)) (0, 0, z) (1, 0, 0) =
        highWeight z • S.framing r (σ z) := by
      by_cases hne : highWeight z = 0
      · simp [hne]
      · rw [(h.laneMap_upper B he' (hhigh z hz hne).2).2]
    have hd := (((hasDerivAt_line (B.contDiff_laneMap (r, e)) (0, 0, z) (1, 0, 0)).const_smul
      (lowWeight z)).add ((hasDerivAt_line (B.contDiff_laneMap (r, !e)) (0, 0, z)
        (1, 0, 0)).const_smul (highWeight z))).add
      ((((hasDerivAt_id (0 : ℝ)).smul_const (S.framing r (σ z))).const_add (c z)).const_smul
        (1 - lowWeight z - highWeight z))
    refine ((hasDerivAt_line hΦ (0, 0, z) (1, 0, 0)).congr_of_eventuallyEq ?_).unique
      (hd.congr_deriv ?_)
    · exact Eventually.of_forall fun x => by simp [tubeBlend, hc]
    · rw [e1, e2, one_smul]; module
  refine ⟨fun z hz => ⟨hval z hz, hfst z hz⟩, fun z hz => ?_⟩
  have hz' := Ioo_subset_Icc_self hz
  set W := cross3 (deriv c z) (S.framing r (σ z)) with hW
  have hsnd : fderiv ℝ (B.tubeBlend r e σ) (0, 0, z) (0, 1, 0) =
      lowWeight z • fderiv ℝ (B.laneMap (r, e)) (0, 0, z) (0, 1, 0) +
        highWeight z • fderiv ℝ (B.laneMap (r, !e)) (0, 0, z) (0, 1, 0) +
        (1 - lowWeight z - highWeight z) • W := by
    have hd := (((hasDerivAt_line (B.contDiff_laneMap (r, e)) (0, 0, z) (0, 1, 0)).const_smul
      (lowWeight z)).add ((hasDerivAt_line (B.contDiff_laneMap (r, !e)) (0, 0, z)
        (0, 1, 0)).const_smul (highWeight z))).add
      ((((hasDerivAt_id (0 : ℝ)).smul_const W).const_add (c z)).const_smul
        (1 - lowWeight z - highWeight z))
    refine ((hasDerivAt_line hΦ (0, 0, z) (0, 1, 0)).congr_of_eventuallyEq ?_).unique
      (hd.congr_deriv (by rw [one_smul]))
    exact Eventually.of_forall fun x => by simp [tubeBlend, hc, hW]
  have hthd : fderiv ℝ (B.tubeBlend r e σ) (0, 0, z) (0, 0, 1) = deriv c z := by
    have hd : HasDerivAt (fun x : ℝ => c (z + x)) (deriv c z) 0 := by
      refine HasDerivAt.comp_const_add z 0 ?_
      rw [add_zero]
      exact (hcs.differentiable (by simp) z).hasDerivAt
    refine ((hasDerivAt_line hΦ (0, 0, z) (0, 0, 1)).congr_of_eventuallyEq ?_).unique hd
    filter_upwards [Ioo_mem_nhds (show -(1 / 32) - z < 0 by linarith [hz.1])
      (show 0 < 131 / 128 - z by linarith [hz.2])] with x hx
    rw [← hval (z + x) ⟨by linarith [hx.1], by linarith [hx.2]⟩]
    simp
  rw [hfst z hz', hsnd, hthd]
  have hWpos : 0 < det3 (S.framing r (σ z)) W (deriv c z) := by
    have hli : LinearIndependent ℝ ![deriv c z, S.framing r (σ z)] := by
      have hd := ((hS.strand_contDiff r).differentiable (by simp) _).hasDerivAt.scomp z
        (h.contDiff.differentiable (by simp) z).hasDerivAt
      rw [hc, show (fun z => S.strand r (σ z)) = S.strand r ∘ σ from rfl, hd.deriv,
        LinearIndependent.pair_iff]
      intro x y hxy
      obtain ⟨hx, hy⟩ := LinearIndependent.pair_iff.1
        (hS.framing_independent r (σ z) (Ioo_subset_Icc_self (h.mem z))) (x * deriv σ z) y
        (by rw [← smul_smul]; exact hxy)
      have hne : deriv σ z ≠ 0 := fun h0 => by
        have := h.deriv_pos z ⟨hz'.1, by linarith [hz'.2]⟩
        rw [h0, mul_zero] at this
        exact lt_irrefl _ this
      exact ⟨(mul_eq_zero.1 hx).resolve_right hne, hy⟩
    refine lt_of_lt_of_eq (det3_cross3_pos hli) ?_
    simp only [hW, det3]
    ring
  obtain ⟨hl0, hl1, hh0, hh1, hlz, hhz⟩ := weight_cases z
  have hlane : ∀ (b : Bool),
      (fun x => B.laneMap (r, b) (0, 0, x)) =ᶠ[𝓝 z] c →
      fderiv ℝ (B.laneMap (r, b)) (0, 0, z) (1, 0, 0) = S.framing r (σ z) →
      0 < det3 (S.framing r (σ z)) (fderiv ℝ (B.laneMap (r, b)) (0, 0, z) (0, 1, 0))
        (deriv c z) := fun b hev hA => by
    have hline : HasDerivAt (fun x => B.laneMap (r, b) (0, 0, x))
        (fderiv ℝ (B.laneMap (r, b)) (0, 0, z) (0, 0, 1)) z :=
      ((B.contDiff_laneMap (r, b)).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt z
        ((hasDerivAt_const z (0 : ℝ)).prodMk
          ((hasDerivAt_const z (0 : ℝ)).prodMk (hasDerivAt_id z)))
    have := B.det3_laneMap_pos (r, b) (0, 0, z)
    rwa [← hline.deriv, hev.deriv_eq, hA] at this
  by_cases hlo : z < 20 / 64
  · rw [hhz (by linarith), zero_smul, add_zero, sub_zero]
    refine det3_combo_pos hl0 hl1 (fun _ => hlane e ?_
      (h.laneMap_lower B he ⟨hz'.1, by linarith⟩).2) hWpos
    filter_upwards [Ioo_mem_nhds hz.1 (show z < 3 / 8 by linarith)] with x hx
    exact (h.laneMap_lower B he ⟨hx.1.le, hx.2.le⟩).1
  · rw [hlz (not_lt.1 hlo), zero_smul, zero_add, sub_zero]
    refine det3_combo_pos hh0 hh1 (fun hpos => ?_) hWpos
    obtain ⟨hhi, hzI⟩ := hhigh z hz' hpos.ne'
    refine hlane (!e) ?_ (h.laneMap_upper B he' hzI).2
    filter_upwards [Ioo_mem_nhds (show 5 / 8 < z by linarith) hz.2] with x hx
    exact (h.laneMap_upper B he' ⟨hx.1.le, hx.2.le⟩).1

/-- **Charts along the ribbons.** Coherent standard data have charts along their ribbons. -/
theorem exists_tubeCharts (hS : S.IsLoose) (hN : IsOpen N) (hSN : shapePoints S ⊆ N)
    (hc : IsCoherent S) : ∃ e σ Φ U, B.IsTubeCharts e σ Φ U := by
  have hends : ∀ r, ∃ e, (B.leg (r, e)).top = true ∧ (B.leg (r, !e)).top = false := fun r => by
    obtain ⟨e, c, c', h1, h2⟩ := hc r
    obtain ⟨i, hi⟩ := List.get_of_mem h1
    obtain ⟨j, hj⟩ := List.get_of_mem h2
    refine ⟨e, ?_, ?_⟩
    · rw [← hi]; exact congrArg RibbonGraphB.Leg.top (B.leg_legEnd ⟨c, true, i⟩)
    · rw [← hj]; exact congrArg RibbonGraphB.Leg.top (B.leg_legEnd ⟨c', false, j⟩)
  choose e he he' using hends
  choose σ hσ using fun r => B.exists_core r (e r) (he r) (he' r)
  set Φ : Fin S.graph.ribbons → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
    fun r => B.tubeBlend r (e r) (σ r) with hΦdef
  have hΦ : ∀ r, ContDiff ℝ ∞ (Φ r) := fun r => B.contDiff_tubeBlend hS r _ (hσ r).contDiff
  have hax := fun r => B.tubeBlend_axis hS (hσ r) (he r) (he' r)
  have hlower : ∀ r q, q.2.2 < 19 / 64 → Φ r q = B.laneMap (r, e r) q := fun r q hq => by
    simp [hΦdef, tubeBlend, lowWeight, highWeight,
      smoothStep_of_le (show (19 / 64 : ℝ) < 20 / 64 by norm_num) hq.le,
      smoothStep_of_le (show (44 / 64 : ℝ) < 45 / 64 by norm_num)
        (show q.2.2 ≤ 44 / 64 by linarith)]
  have hupper : ∀ r q, 45 / 64 < q.2.2 → Φ r q = B.laneMap (r, !e r) q := fun r q hq => by
    simp [hΦdef, tubeBlend, lowWeight, highWeight,
      smoothStep_of_ge (show (19 / 64 : ℝ) < 20 / 64 by norm_num)
        (show 20 / 64 ≤ q.2.2 by linarith),
      smoothStep_of_ge (show (44 / 64 : ℝ) < 45 / 64 by norm_num) hq.le]
  -- a point of the skeleton is a point of a lane or a point of the axis
  have hkind : ∀ r, ∀ q ∈ tubeSkeleton,
      (∃ b : Fin S.graph.ribbons × Bool, b.1 = r ∧ q ∈ laneDomain (B.leg b).top ∧
        Φ r q = B.laneMap b q ∧ 0 < det3 (fderiv ℝ (Φ r) q (1, 0, 0))
          (fderiv ℝ (Φ r) q (0, 1, 0)) (fderiv ℝ (Φ r) q (0, 0, 1))) ∨
      ∃ z ∈ Icc (-(1 / 64) : ℝ) (65 / 64), q = (0, 0, z) := by
    rintro r q (⟨h1, h2, h3⟩ | ⟨z, hz, rfl⟩)
    · refine .inl ?_
      rcases h3 with h3 | h3
      · refine ⟨(r, e r), rfl, ?_, hlower r q (by linarith [h3.2]), ?_⟩
        · rw [he]; exact (mem_laneDomain_of_mem_thick h1 h2).1
            ⟨by linarith [h3.1], by linarith [h3.2]⟩
        · have hev : Φ r =ᶠ[𝓝 q] B.laneMap (r, e r) := by
            filter_upwards [(isOpen_lt (continuous_snd.comp continuous_snd)
              continuous_const).mem_nhds (show q.2.2 < 19 / 64 by linarith [h3.2])] with p hp
            exact hlower r p hp
          rw [hev.fderiv_eq]
          exact B.det3_laneMap_pos _ _
      · refine ⟨(r, !e r), rfl, ?_, hupper r q (by linarith [h3.1]), ?_⟩
        · rw [he']; exact (mem_laneDomain_of_mem_thick h1 h2).2
            ⟨by linarith [h3.1], by linarith [h3.2]⟩
        · have hev : Φ r =ᶠ[𝓝 q] B.laneMap (r, !e r) := by
            filter_upwards [(isOpen_lt continuous_const
              (continuous_snd.comp continuous_snd)).mem_nhds
                (show 45 / 64 < q.2.2 by linarith [h3.1])] with p hp
            exact hupper r p hp
          rw [hev.fderiv_eq]
          exact B.det3_laneMap_pos _ _
    · exact .inr ⟨z, hz, rfl⟩
  have hdet : ∀ r, ∀ q ∈ tubeSkeleton, 0 < det3 (fderiv ℝ (Φ r) q (1, 0, 0))
      (fderiv ℝ (Φ r) q (0, 1, 0)) (fderiv ℝ (Φ r) q (0, 0, 1)) := fun r q hq => by
    rcases hkind r q hq with ⟨b, -, -, -, h⟩ | ⟨z, hz, rfl⟩
    · exact h
    · exact (hax r).2 z ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hval : ∀ r, ∀ z ∈ Icc (-(1 / 64) : ℝ) (65 / 64), Φ r (0, 0, z) = S.strand r (σ r z) :=
    fun r z hz => ((hax r).1 z ⟨by linarith [hz.1], by linarith [hz.2]⟩).1
  -- a lane meets an axis only on its own axis
  have hlaneaxis : ∀ b : Fin S.graph.ribbons × Bool, ∀ q ∈ laneDomain (B.leg b).top,
      Φ b.1 q = B.laneMap b q → ∀ r' z, z ∈ Icc (-(1 / 64) : ℝ)
        (65 / 64) → B.laneMap b q = S.strand r' (σ r' z) → q ∈ tubeSkeleton →
        b.1 = r' ∧ q = (0, 0, z) := by
    intro b q hq hΦb r' z hz heq hqK
    obtain ⟨rfl, hu, hv, -, -⟩ :=
      B.eq_of_laneMap_eq_strand (Ioo_subset_Icc_self ((hσ r').mem z)) hq heq
    have hqz : q.2.2 ∈ Icc (-(1 / 64) : ℝ) (65 / 64) := by
      rcases hqK with ⟨-, -, h | h⟩ | ⟨w, hw, rfl⟩
      · exact ⟨h.1, by linarith [h.2]⟩
      · exact ⟨by linarith [h.1], h.2⟩
      · exact hw
    have hq0 : q = (0, 0, q.2.2) := Prod.ext hu (Prod.ext hv rfl)
    refine ⟨rfl, ?_⟩
    rw [← hΦb, hq0, hval _ _ hqz] at heq
    rw [hq0]
    obtain ⟨-, h | ⟨-, h⟩⟩ := hS.strand_injective _ _ _ (Ioo_subset_Icc_self ((hσ b.1).mem _)) _
      (Ioo_subset_Icc_self ((hσ b.1).mem _)) heq
    · rw [(hσ b.1).injOn ⟨by linarith [hqz.1], by linarith [hqz.2]⟩
        ⟨by linarith [hz.1], by linarith [hz.2]⟩ h]
    · obtain ⟨a0, a1⟩ := (hσ b.1).mem q.2.2
      obtain ⟨b0, b1⟩ := (hσ b.1).mem z
      exact absurd h (abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩).ne
  have hinj : ∀ r r', ∀ q ∈ tubeSkeleton, ∀ q' ∈ tubeSkeleton,
      Φ r q = Φ r' q' → r = r' ∧ q = q' := by
    intro r r' q hq q' hq' heq
    rcases hkind r q hq with ⟨b, rfl, hb, hΦb, -⟩ | ⟨z, hz, rfl⟩
    · rcases hkind r' q' hq' with ⟨b', rfl, hb', hΦb', -⟩ | ⟨z', hz', rfl⟩
      · rw [hΦb, hΦb'] at heq
        obtain ⟨rfl, h⟩ := B.laneMap_injective hb hb' heq
        exact ⟨rfl, h⟩
      · rw [hval r' z' hz'] at heq
        exact hlaneaxis b q hb hΦb r' z' hz' (hΦb ▸ heq) hq
    · rcases hkind r' q' hq' with ⟨b', rfl, hb', hΦb', -⟩ | ⟨z', hz', rfl⟩
      · rw [hval r z hz, hΦb'] at heq
        obtain ⟨h1, h2⟩ := hlaneaxis b' q' hb' hΦb' r z hz heq.symm hq'
        exact ⟨h1.symm, h2.symm⟩
      · rw [hval r z hz, hval r' z' hz'] at heq
        obtain ⟨rfl, h | ⟨-, h⟩⟩ := hS.strand_injective _ _ _
          (Ioo_subset_Icc_self ((hσ r).mem z)) _ (Ioo_subset_Icc_self ((hσ r').mem z')) heq
        · rw [(hσ r).injOn ⟨by linarith [hz.1], by linarith [hz.2]⟩
            ⟨by linarith [hz'.1], by linarith [hz'.2]⟩ h]
          exact ⟨rfl, rfl⟩
        · obtain ⟨a0, a1⟩ := (hσ r).mem z
          obtain ⟨b0, b1⟩ := (hσ r).mem z'
          exact absurd h (abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩).ne
  have hmaps : ∀ r, ∀ q ∈ tubeSkeleton, Φ r q ∈ N := fun r q hq => by
    rcases hkind r q hq with ⟨b, -, -, h, -⟩ | ⟨z, hz, rfl⟩
    · rw [h]; exact B.range_subset _ (mem_range_self _)
    · rw [hval r z hz]
      exact hSN (.inl (mem_iUnion.2 ⟨r, _, Ioo_subset_Icc_self ((hσ r).mem z), rfl⟩))
  set W : Set (ℝ × ℝ × ℝ) := ⋂ r, ({q | 0 < det3 (fderiv ℝ (Φ r) q (1, 0, 0))
    (fderiv ℝ (Φ r) q (0, 1, 0)) (fderiv ℝ (Φ r) q (0, 0, 1))} ∩ Φ r ⁻¹' N) with hW
  have hWo : IsOpen W := isOpen_iInter_of_finite fun r => by
    refine (isOpen_lt continuous_const ?_).inter (hN.preimage (hΦ r).continuous)
    have h := (hΦ r).continuous_fderiv (by simp)
    have := h.clm_apply (continuous_const (y := ((1, 0, 0) : ℝ × ℝ × ℝ)))
    have := h.clm_apply (continuous_const (y := ((0, 1, 0) : ℝ × ℝ × ℝ)))
    have := h.clm_apply (continuous_const (y := ((0, 0, 1) : ℝ × ℝ × ℝ)))
    unfold det3
    fun_prop
  have hKW : tubeSkeleton ⊆ W := fun q hq => mem_iInter.2 fun r => ⟨hdet r q hq, hmaps r q hq⟩
  obtain ⟨T, hT, hKT, hTinj⟩ := InjOn.exists_isOpen_superset
    (f := fun p : Fin S.graph.ribbons × ℝ × ℝ × ℝ => Φ p.1 p.2) (s := univ ×ˢ tubeSkeleton)
    (fun p hp p' hp' h => Prod.ext (hinj _ _ _ hp.2 _ hp'.2 h).1 (hinj _ _ _ hp.2 _ hp'.2 h).2)
    (isCompact_univ.prod isCompact_tubeSkeleton)
    (fun p _ => by
      rw [continuousAt_prod_of_discrete_left]
      exact (hΦ p.1).continuous.continuousAt)
    (fun p hp => by
      obtain ⟨P, hxP, hPΦ, -⟩ := exists_localInverse_space (hΦ p.1) (hdet p.1 _ hp.2)
      refine ⟨{p.1} ×ˢ P.source, prod_mem_nhds (IsOpen.mem_nhds (isOpen_discrete _) rfl)
        (P.open_source.mem_nhds hxP), ?_⟩
      rintro ⟨c, w⟩ ⟨hc', hw⟩ ⟨c', w'⟩ ⟨hc'', hw'⟩ hh
      obtain rfl : c = p.1 := hc'
      obtain rfl : c' = p.1 := hc''
      exact congrArg _ (P.injOn hw hw' (by rw [hPΦ w hw, hPΦ w' hw']; exact hh)))
  refine ⟨e, σ, Φ, W ∩ ⋂ r, (fun q => (r, q)) ⁻¹' T,
    { top := he, bottom := he', core := hσ, contDiff := hΦ, lower := hlower, upper := hupper
      isOpen := hWo.inter (isOpen_iInter_of_finite fun r => hT.preimage (by fun_prop))
      subset := fun q hq => ⟨hKW hq, mem_iInter.2 fun r => hKT ⟨trivial, hq⟩⟩
      axis := fun r z hz => ((hax r).1 z hz).1
      fderiv_fst := fun r z hz => ((hax r).1 z hz).2
      det_pos := fun r q hq => (mem_iInter.1 hq.1 r).1
      injective := fun r r' q hq q' hq' h =>
        Prod.mk.inj (hTinj (mem_iInter.1 hq.2 r) (mem_iInter.1 hq'.2 r') h)
      mapsTo := fun r q hq => (mem_iInter.1 hq.1 r).2 }⟩

end StandardBoxes

end StandardForms.SkeinBaseChange

end
