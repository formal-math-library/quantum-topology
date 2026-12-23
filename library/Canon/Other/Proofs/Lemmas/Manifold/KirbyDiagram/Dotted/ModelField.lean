import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.Placement
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A field with one source and cancelling pairs over an unlink

On `ℝ⁴` the field is radial up to the radius `2` and fades out at the radius `3`; inside the unit
ball one cancelling pair of index one and two is added over each circle of the standard unlink.

## Main definitions

* `Canon.DottedModel.field k`: the field with `k` pairs;
* `Canon.DottedModel.flow k`: its flow.

## Main results

* `Canon.DottedModel.flow_place`: in the coordinates of a pair the flow is the pair's, below `2`;
* `Canon.DottedModel.flow_eq_smul`: off the pairs the flow is radial.
-/

noncomputable section

open Set Filter Real Metric
open scoped ContDiff Topology Manifold

namespace Canon.DottedBirth

variable (R : ℝ)

/-- Off the cylinder over the box the flow is vertical for all times. -/
theorem flow_of_outside {p : Space} (h : 5 ≤ p.2.1 ^ 2 ∨ R ^ 2 + 1 ≤ ‖p.2.2‖ ^ 2) (t : ℝ) :
    flow R t p = (p.1 + t, p.2.1, p.2.2) := by
  have e := eq_flow_of_hasDerivAt R (γ := fun t => ((p.1 + t, p.2.1, p.2.2) : Space)) (fun u => by
    rw [field_eq_vertical (p := (p.1 + u, p.2.1, p.2.2)) (cut_eq_zero (.inr h))]
    exact ((hasDerivAt_id u).const_add _).prodMk ((hasDerivAt_const _ _).prodMk
      (hasDerivAt_const _ _))) t
  simpa using e.symm

/-- An orbit starting in the cylinder over the box stays in it. -/
theorem flow_mem_cylinder {p : Space} (hz : p.2.1 ^ 2 ≤ 5) (hv : ‖p.2.2‖ ^ 2 ≤ R ^ 2 + 1) (t : ℝ) :
    (flow R t p).2.1 ^ 2 ≤ 5 ∧ ‖(flow R t p).2.2‖ ^ 2 ≤ R ^ 2 + 1 := by
  by_contra h
  simp only [not_and_or, not_le] at h
  have e := flow_of_outside R (h.imp le_of_lt le_of_lt) (-t)
  rw [← flow_add, neg_add_cancel, flow_zero] at e
  rw [e] at hz hv
  simp only at hz hv
  rcases h with h | h <;> linarith

/-- Backwards the height never passes both its value and the middle heights. -/
theorem height_le_max (p : Space) {t : ℝ} (ht : t ≤ 0) :
    (flow R t p).1 ≤ max p.1 3 := by
  by_contra! h
  obtain ⟨h1, h2⟩ := max_lt_iff.1 h
  have := height_add_le R p ht (by nlinarith) (by linarith)
  rw [flow_zero] at this
  linarith

end Canon.DottedBirth

namespace Canon.DottedModel

open DottedBirth (Space shiftWidth)

/-- The part of the pair's coordinates in which its field is not vertical. -/
def box : Set Space := {p | p.1 ^ 2 ≤ 5 ∧ p.2.1 ^ 2 ≤ 5 ∧ ‖p.2.2‖ ^ 2 ≤ pairRadius ^ 2 + 1}

theorem isCompact_box : IsCompact box := by
  refine (isCompact_closedBall (0 : Space) (pairRadius + 3)).of_isClosed_subset ?_ fun p hp => ?_
  · exact ((isClosed_le (f := fun p : Space => p.1 ^ 2) (by fun_prop) continuous_const).inter
      ((isClosed_le (f := fun p : Space => p.2.1 ^ 2) (by fun_prop) continuous_const).inter
        (isClosed_le (f := fun p : Space => ‖p.2.2‖ ^ 2) (by fun_prop) continuous_const)))
  obtain ⟨hy, hz, hv⟩ := hp
  have := pairRadius_pos
  simp only [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs]
  refine ⟨(abs_le_of_sq_le_sq (b := 3) (by linarith) (by norm_num)).trans (by linarith),
    (abs_le_of_sq_le_sq (b := 3) (by linarith) (by norm_num)).trans (by linarith), ?_⟩
  nlinarith [norm_nonneg p.2.2]

theorem box_subset_column : box ⊆ column := fun p hp => by
  have := shiftWidth_pos
  have := pairRadius_le_rim
  have := pairRadius_pos
  exact ⟨by nlinarith [hp.2.1], by nlinarith [hp.2.2, norm_nonneg p.2.2]⟩

/-- A point of the cylinder over the box is in the column. -/
theorem mem_column_of_cylinder {p : Space} (hz : p.2.1 ^ 2 ≤ 5)
    (hv : ‖p.2.2‖ ^ 2 ≤ pairRadius ^ 2 + 1) : p ∈ column := by
  have h := box_subset_column (show ((0, p.2.1, p.2.2) : Space) ∈ box from ⟨by norm_num, hz, hv⟩)
  exact ⟨h.1, h.2⟩

/-- The field of the `m`-th pair less the vertical one, placed in `ℝ⁴`. -/
def bump (m : ℕ) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) := by
  classical
  exact if x ∈ place m '' box then
    fderiv ℝ (place m) (unplace m x)
      (DottedBirth.field pairRadius (unplace m x) - (1, 0, 0)) else 0

/-- One up to the radius `2`, zero from the radius `3`. -/
def fadeOut (x : EuclideanSpace ℝ (Fin 4)) : ℝ := smoothTransition ((9 - ‖x‖ ^ 2) / 5)

/-- The field with `k` pairs. -/
def field (k : ℕ) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  fadeOut x • x + ∑ j : Fin k, bump j x

theorem fadeOut_eq_one {x : EuclideanSpace ℝ (Fin 4)} (h : ‖x‖ ≤ 2) : fadeOut x = 1 :=
  smoothTransition.one_of_one_le (by nlinarith [norm_nonneg x])

theorem fadeOut_eq_zero {x : EuclideanSpace ℝ (Fin 4)} (h : 3 ≤ ‖x‖) : fadeOut x = 0 :=
  smoothTransition.zero_of_nonpos (by nlinarith)

theorem fadeOut_pos {x : EuclideanSpace ℝ (Fin 4)} (h : ‖x‖ < 3) : 0 < fadeOut x :=
  smoothTransition.pos_of_pos (by nlinarith [norm_nonneg x])

theorem contDiff_fadeOut : ContDiff ℝ ∞ fadeOut :=
  smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)

theorem isClosed_image_box (m : ℕ) : IsClosed (place m '' box) :=
  (isCompact_box.image (contDiff_place m).continuous).isClosed

theorem bump_eq_zero {m : ℕ} {x : EuclideanSpace ℝ (Fin 4)} (h : x ∉ place m '' box) :
    bump m x = 0 := by
  simp [bump, h]

theorem bump_place (m : ℕ) (p : Space) :
    bump m (place m p) = fderiv ℝ (place m) p (DottedBirth.field pairRadius p - (1, 0, 0)) := by
  by_cases h : place m p ∈ place m '' box
  · simp [bump, h, unplace_place]
  rw [bump_eq_zero h]
  have : DottedBirth.cut pairRadius p = 0 := by
    refine DottedBirth.cut_eq_zero (by_contra fun hn => h ⟨p, ?_, rfl⟩)
    simp only [not_or, not_le] at hn
    exact ⟨hn.1.le, hn.2.1.le, hn.2.2.le⟩
  simp [DottedBirth.field_eq_vertical this]

theorem contDiff_bump (m : ℕ) : ContDiff ℝ ∞ (bump m) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ place m '' box
  · have hc : x ∈ chartSet := by
      obtain ⟨p, -, rfl⟩ := hx
      exact place_mem_chartSet m p
    refine ContDiffAt.congr_of_eventuallyEq (f := fun y => fderiv ℝ (place m) (unplace m y)
      (DottedBirth.field pairRadius (unplace m y) - (1, 0, 0))) ?_ ?_
    · exact (((contDiff_place m).fderiv_right (by simp)).contDiffAt.comp x
        (contDiffAt_unplace m hc)).clm_apply
          (((DottedBirth.contDiff_field _).contDiffAt.comp x (contDiffAt_unplace m hc)).sub
            contDiffAt_const)
    · filter_upwards [isOpen_chartSet.mem_nhds hc] with y hy
      have := bump_place m (unplace m y)
      rwa [place_unplace m hy] at this
  · exact contDiffAt_const.congr_of_eventuallyEq
      ((isClosed_image_box m).isOpen_compl.eventually_mem hx |>.mono fun y hy => bump_eq_zero hy)

theorem contDiff_field (k : ℕ) : ContDiff ℝ ∞ (field k) :=
  (contDiff_fadeOut.smul contDiff_id).add (ContDiff.sum fun j _ => contDiff_bump j)

theorem norm_le_of_mem_image_box {m : ℕ} {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ place m '' box) : ‖x‖ ≤ exp (-(3 / 4)) := by
  obtain ⟨p, hp, rfl⟩ := hx
  rw [norm_place, exp_le_exp]
  nlinarith [hp.1]

/-- Off all the pairs the field is radial. -/
theorem field_eq_radial {k : ℕ} {x : EuclideanSpace ℝ (Fin 4)}
    (h : ∀ j : Fin k, x ∉ place j '' box) : field k x = fadeOut x • x := by
  rw [field, Finset.sum_eq_zero fun j _ => bump_eq_zero (h j), add_zero]

theorem field_eq_radial_of_norm {k : ℕ} {x : EuclideanSpace ℝ (Fin 4)}
    (h : exp (-(3 / 4)) < ‖x‖) : field k x = fadeOut x • x :=
  field_eq_radial fun _ hx => (norm_le_of_mem_image_box hx).not_gt h

theorem hasCompactSupport_field (k : ℕ) : HasCompactSupport (field k) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 4)) 3) fun x hx => ?_
  rw [mem_closedBall_zero_iff]
  by_contra! h
  refine hx ?_
  rw [field_eq_radial_of_norm ((exp_le_one_iff.2 (by norm_num)).trans_lt (by linarith)),
    fadeOut_eq_zero h.le, zero_smul]

theorem fderiv_place_vertical (m : ℕ) (p : Space) :
    fderiv ℝ (place m) p (1, 0, 0) = place m p := by
  have h1 := ((contDiff_place m).differentiable (by simp) p).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => (t, p.2.1, p.2.2)) ((1, 0, 0) : Space) p.1 :=
    (hasDerivAt_id p.1).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_const _ _))
  have h2 : HasDerivAt (fun t : ℝ => place m (t, p.2.1, p.2.2)) (place m p) p.1 :=
    (((hasDerivAt_id p.1).sub_const 3).exp.smul_const
        (spherePart (plane m p.2.1 p.2.2))).congr_deriv
      (by simp [place])
  exact (HasFDerivAt.comp_hasDerivAt (l := place m) p.1 h1 hl).unique h2

/-- In the cylinder of a pair the field is the pair's, up to the radius `2`. -/
theorem field_place {k : ℕ} (j : Fin k) {p : Space} (hz : p.2.1 ^ 2 ≤ 5)
    (hv : ‖p.2.2‖ ^ 2 ≤ pairRadius ^ 2 + 1) (hy : p.1 ≤ 18 / 5) :
    field k (place j p) = fderiv ℝ (place j) p (DottedBirth.field pairRadius p) := by
  have hn : ‖place j p‖ ≤ 2 := by
    rw [norm_place]
    refine (exp_le_exp.2 (show p.1 - 3 ≤ log 2 by linarith [log_two_gt_d9])).trans_eq ?_
    exact exp_log two_pos
  rw [field, fadeOut_eq_one hn, one_smul, Finset.sum_eq_single j, bump_place, map_sub,
    fderiv_place_vertical, add_sub_cancel]
  · intro i _ hij
    refine bump_eq_zero fun ⟨q, hq, he⟩ => hij (Fin.ext ?_)
    exact eq_of_place_mem_column (box_subset_column hq) (mem_column_of_cylinder hz hv) he
  · simp

/-- The field is Lipschitz and bounded, so it has a smooth flow. -/
theorem exists_flow (k : ℕ) : ∃ φ : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4),
    IsFlowOf φ (field k) ∧ ∀ x t, HasDerivAt (fun u => φ u x) (field k (φ t x)) t := by
  obtain ⟨K, hK⟩ := ((contDiff_field k).of_le (by simp : (1 : ℕ∞ω) ≤ ∞))
    |>.lipschitzWith_of_hasCompactSupport (hasCompactSupport_field k) one_ne_zero
  obtain ⟨C, hC⟩ := (hasCompactSupport_field k).exists_bound_of_continuous
    (contDiff_field k).continuous
  obtain ⟨φ, hs, h0, hadd, hd⟩ := exists_smoothFlow (L := C.toNNReal) hK
    (fun x => (hC x).trans (le_coe_toNNReal _)) (contDiff_field k)
  refine ⟨φ, ⟨?_, h0, hadd, fun x t => (hd x t).hasFDerivAt.hasMFDerivAt⟩, hd⟩
  exact hs.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)

/-- The flow of the field. -/
def flow (k : ℕ) : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
  (exists_flow k).choose

theorem isFlowOf_flow (k : ℕ) : IsFlowOf (flow k) (field k) := (exists_flow k).choose_spec.1

theorem hasDerivAt_flow (k : ℕ) (x : EuclideanSpace ℝ (Fin 4)) (t : ℝ) :
    HasDerivAt (fun u => flow k u x) (field k (flow k t x)) t :=
  (exists_flow k).choose_spec.2 x t

theorem flow_zero (k : ℕ) (x : EuclideanSpace ℝ (Fin 4)) : flow k 0 x = x :=
  (isFlowOf_flow k).map_zero x

theorem flow_add (k : ℕ) (s t : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    flow k (s + t) x = flow k s (flow k t x) :=
  (isFlowOf_flow k).map_add s t x

/-- A curve with the field as velocity between two times is an orbit there. -/
theorem eqOn_flow {k : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin 4)} {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (hγ : ∀ t ∈ Icc a b, HasDerivAt γ (field k (γ t)) t) :
    EqOn (fun t => flow k t (γ 0)) γ (Icc a b) := by
  obtain ⟨K, hK⟩ := ((contDiff_field k).of_le (by simp : (1 : ℕ∞ω) ≤ ∞))
    |>.lipschitzWith_of_hasCompactSupport (hasCompactSupport_field k) one_ne_zero
  exact Canon.eqOn_flow hK (flow_zero k) (hasDerivAt_flow k) ha hb hγ

/-- In the cylinder of a pair the flow is the pair's, up to the radius `2`. -/
theorem flow_place {k : ℕ} (j : Fin k) {p : Space} {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (hz : p.2.1 ^ 2 ≤ 5) (hv : ‖p.2.2‖ ^ 2 ≤ pairRadius ^ 2 + 1)
    (hy : ∀ t ∈ Icc a b, (DottedBirth.flow pairRadius t p).1 ≤ 18 / 5) {t : ℝ} (ht : t ∈ Icc a b) :
    flow k t (place j p) = place j (DottedBirth.flow pairRadius t p) := by
  have h := eqOn_flow (k := k) (γ := fun t => place j (DottedBirth.flow pairRadius t p)) ha hb
    (fun u hu => ?_) ht
  · simpa [DottedBirth.flow_zero] using h
  obtain ⟨hz', hv'⟩ := DottedBirth.flow_mem_cylinder pairRadius hz hv u
  rw [field_place j hz' hv' (hy u hu)]
  exact ((contDiff_place j).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u
    (DottedBirth.hasDerivAt_flow pairRadius p u)

end Canon.DottedModel

end
