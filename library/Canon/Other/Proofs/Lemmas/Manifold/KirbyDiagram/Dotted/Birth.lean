import Canon.Other.Proofs.Lemmas.Analysis.SmoothFlow
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The birth of a cancelling pair of index one and two

On `ℝ × ℝ × ℂ`, with coordinates `(y, z, v)`, the field is vertical off a box and has two zeros, at
`y = 1` of index one and at `y = -1` of index two. Every orbit comes from one of them or from
`y = -∞`; those from the zero of index two stay in `z = 0` and start along `y = -1`.

## Main definitions

* `Canon.DottedBirth.field R`: the field;
* `Canon.DottedBirth.flow R`: its flow.

## Main results

* `Canon.DottedBirth.field_eq_zero_iff`: the two zeros;
* `Canon.DottedBirth.tendsto_atBot_trichotomy`: where orbits come from;
* `Canon.DottedBirth.tendsto_atTop_trichotomy`: where they go.
-/

noncomputable section

open Set Filter Real
open scoped ContDiff Topology

namespace Canon.DottedBirth

/-- Coordinates: height, normal and plane of the disc. -/
abbrev Space : Type := ℝ × ℝ × ℂ

/-- One on `y² ≤ 4`, `z² ≤ 4`, `‖v‖ ≤ R`, zero off a slightly larger box. -/
def cut (R : ℝ) (p : Space) : ℝ :=
  smoothTransition (5 - p.1 ^ 2) * smoothTransition (5 - p.2.1 ^ 2) *
    smoothTransition (R ^ 2 + 1 - Complex.normSq p.2.2)

/-- The field: `((y² - 1) / 2, -z, v)` in the box and vertical outside. -/
def field (R : ℝ) (p : Space) : Space :=
  (1 + cut R p * ((p.1 ^ 2 - 3) / 2), -(cut R p * p.2.1), cut R p • p.2.2)

variable {R : ℝ} {p : Space}

theorem cut_nonneg (p : Space) : 0 ≤ cut R p :=
  mul_nonneg (mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _))
    (smoothTransition.nonneg _)

theorem cut_le_one (p : Space) : cut R p ≤ 1 :=
  mul_le_one₀ (mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
    (smoothTransition.le_one _)) (smoothTransition.nonneg _) (smoothTransition.le_one _)

theorem cut_eq_one (hy : p.1 ^ 2 ≤ 4) (hz : p.2.1 ^ 2 ≤ 4) (hv : ‖p.2.2‖ ≤ R) : cut R p = 1 := by
  have hv' : Complex.normSq p.2.2 ≤ R ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hv 2
  simp [cut, smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 5 - p.1 ^ 2 by linarith),
    smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 5 - p.2.1 ^ 2 by linarith),
    smoothTransition.one_of_one_le (show (1 : ℝ) ≤ R ^ 2 + 1 - Complex.normSq p.2.2 by linarith)]

theorem cut_eq_zero (h : 5 ≤ p.1 ^ 2 ∨ 5 ≤ p.2.1 ^ 2 ∨ R ^ 2 + 1 ≤ ‖p.2.2‖ ^ 2) :
    cut R p = 0 := by
  rw [← Complex.normSq_eq_norm_sq] at h
  rcases h with h | h | h
  · simp [cut, smoothTransition.zero_of_nonpos (show 5 - p.1 ^ 2 ≤ 0 by linarith)]
  · simp [cut, smoothTransition.zero_of_nonpos (show 5 - p.2.1 ^ 2 ≤ 0 by linarith)]
  · simp [cut, smoothTransition.zero_of_nonpos
      (show R ^ 2 + 1 - Complex.normSq p.2.2 ≤ 0 by linarith)]

/-- Off the box the field is vertical. -/
theorem field_eq_vertical (h : cut R p = 0) : field R p = (1, 0, 0) := by
  simp [field, h]

/-- In the box the field is the product of a quadratic and a linear one. -/
theorem field_eq_of_cut_eq_one (h : cut R p = 1) :
    field R p = ((p.1 ^ 2 - 1) / 2, -p.2.1, p.2.2) := by
  simp only [field, h, one_mul, one_smul, Prod.mk.injEq, and_true]
  ring

/-- Where the height is large the orbits rise at speed at least one. -/
theorem one_le_field_fst (h : 3 ≤ p.1 ^ 2) : 1 ≤ (field R p).1 :=
  le_add_of_nonneg_right (mul_nonneg (cut_nonneg p) (by linarith))

/-- The zeros are the two points `(±1, 0, 0)`. -/
theorem field_eq_zero_iff (hR : 0 ≤ R) : field R p = 0 ↔ p = (1, 0, 0) ∨ p = (-1, 0, 0) := by
  constructor
  · intro h
    simp only [field, Prod.mk_eq_zero, neg_eq_zero, mul_eq_zero, smul_eq_zero] at h
    obtain ⟨hy, hz, hv⟩ := h
    have h3 : p.1 ^ 2 < 3 := by
      by_contra! h3
      nlinarith [mul_nonneg (cut_nonneg (R := R) p) (show 0 ≤ (p.1 ^ 2 - 3) / 2 by linarith)]
    have hne : cut R p ≠ 0 := fun h0 => by simp [h0] at hy
    have hz0 : p.2.1 = 0 := hz.resolve_left hne
    have hv0 : p.2.2 = 0 := hv.resolve_left hne
    rw [cut_eq_one (by linarith) (by simp [hz0]) (by simpa [hv0] using hR)] at hy
    rcases mul_eq_zero.1 (show (p.1 - 1) * (p.1 + 1) = 0 by linarith) with h1 | h1
    · exact .inl (Prod.ext (by simpa [sub_eq_zero] using h1) (Prod.ext hz0 hv0))
    · exact .inr (Prod.ext (by simpa [← eq_neg_iff_add_eq_zero] using h1) (Prod.ext hz0 hv0))
  · rintro (rfl | rfl) <;>
      rw [field_eq_of_cut_eq_one (cut_eq_one (by norm_num) (by norm_num) (by simpa using hR))] <;>
      simp

variable (R)

theorem contDiff_cut : ContDiff ℝ ∞ (cut R) := by
  have hn : ContDiff ℝ ∞ fun p : Space => Complex.normSq p.2.2 := by
    simp only [Complex.normSq_eq_norm_sq]
    exact contDiff_snd.snd.norm_sq ℝ
  have h1 : ContDiff ℝ ∞ fun p : Space => 5 - p.1 ^ 2 := contDiff_const.sub (contDiff_fst.pow 2)
  have h2 : ContDiff ℝ ∞ fun p : Space => 5 - p.2.1 ^ 2 :=
    contDiff_const.sub (contDiff_snd.fst.pow 2)
  exact ((smoothTransition.contDiff.comp h1).mul (smoothTransition.contDiff.comp h2)).mul
    (smoothTransition.contDiff.comp (contDiff_const.sub hn))

theorem contDiff_field : ContDiff ℝ ∞ (field R) :=
  (contDiff_const.add
      ((contDiff_cut R).mul (((contDiff_fst.pow 2).sub contDiff_const).div_const _))).prodMk
    (((contDiff_cut R).mul contDiff_snd.fst).neg.prodMk ((contDiff_cut R).smul contDiff_snd.snd))

theorem hasCompactSupport_sub_vertical :
    HasCompactSupport fun p => field R p - (1, 0, 0) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Space) (|R| + 3)) fun p hp => ?_
  rw [Function.mem_support, sub_ne_zero] at hp
  have h := mt (cut_eq_zero (R := R) (p := p)) fun h => hp (field_eq_vertical h)
  simp only [not_or, not_le] at h
  obtain ⟨hy, hz, hv⟩ := h
  simp only [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs]
  have h0 := abs_nonneg R
  refine ⟨?_, ?_, ?_⟩
  · exact (abs_le_of_sq_le_sq (b := 3) (by linarith) (by norm_num)).trans (by linarith)
  · exact (abs_le_of_sq_le_sq (b := 3) (by linarith) (by norm_num)).trans (by linarith)
  · refine (abs_norm p.2.2).symm.le.trans (abs_le_of_sq_le_sq ?_ (by linarith))
    nlinarith [sq_abs R]

/-- The field is Lipschitz and bounded, so it has a smooth flow. -/
theorem exists_flow : ∃ φ : ℝ → Space → Space,
    (∀ p, φ 0 p = p) ∧ (∀ s t p, φ (s + t) p = φ s (φ t p)) ∧ (∀ p t,
        HasDerivAt (fun u => φ u p) (field R (φ t p)) t) ∧
      ContDiff ℝ ∞ fun q : ℝ × Space => φ q.1 q.2 := by
  set g : Space → Space := fun p => field R p - (1, 0, 0) with hg
  have hg' : ContDiff ℝ ∞ g := (contDiff_field R).sub contDiff_const
  obtain ⟨K, hK⟩ := (hg'.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).lipschitzWith_of_hasCompactSupport
    (hasCompactSupport_sub_vertical R) one_ne_zero
  obtain ⟨C, hC⟩ := (hasCompactSupport_sub_vertical R).exists_bound_of_continuous hg'.continuous
  have hV : LipschitzWith K (field R) := LipschitzWith.of_dist_le_mul fun a b => by
    have := hK.dist_le_mul a b
    rwa [dist_sub_right] at this
  obtain ⟨φ, hs, h0, hadd, hd⟩ := exists_smoothFlow (L := (C + 1).toNNReal) hV (fun p => by
    refine le_trans ?_ (le_coe_toNNReal _)
    calc ‖field R p‖ = ‖g p + (1, 0, 0)‖ := by rw [hg, sub_add_cancel]
      _ ≤ ‖g p‖ + ‖((1, 0, 0) : Space)‖ := norm_add_le _ _
      _ ≤ C + 1 := add_le_add (hC p) (by simp [Prod.norm_def])) (contDiff_field R)
  exact ⟨φ, h0, hadd, hd, hs⟩

/-- The flow of the field. -/
def flow : ℝ → Space → Space := (exists_flow R).choose

theorem flow_zero (p : Space) : flow R 0 p = p := (exists_flow R).choose_spec.1 p

theorem flow_add (s t : ℝ) (p : Space) : flow R (s + t) p = flow R s (flow R t p) :=
  (exists_flow R).choose_spec.2.1 s t p

theorem hasDerivAt_flow (p : Space) (t : ℝ) :
    HasDerivAt (fun u => flow R u p) (field R (flow R t p)) t :=
  (exists_flow R).choose_spec.2.2.1 p t

theorem contDiff_flow : ContDiff ℝ ∞ fun q : ℝ × Space => flow R q.1 q.2 :=
  (exists_flow R).choose_spec.2.2.2

/-- A curve with the field as velocity is an orbit. -/
theorem eq_flow_of_hasDerivAt {γ : ℝ → Space} (hγ : ∀ t, HasDerivAt γ (field R (γ t)) t) (t : ℝ) :
    γ t = flow R t (γ 0) := by
  obtain ⟨K, hK⟩ := (((contDiff_field R).sub (contDiff_const (c := ((1, 0, 0) : Space)))).of_le
    (by simp : (1 : ℕ∞ω) ≤ ∞)).lipschitzWith_of_hasCompactSupport
      (hasCompactSupport_sub_vertical R) one_ne_zero
  have hV : LipschitzWith K (field R) := LipschitzWith.of_dist_le_mul fun a b => by
    simpa [dist_sub_right] using hK.dist_le_mul a b
  exact congrFun (integralCurve_unique hV hγ (hasDerivAt_flow R (γ 0)) (t₀ := 0)
    (flow_zero R (γ 0)).symm) t

/-- A linear map that keeps the field commutes with the flow. -/
theorem flow_map {A : Space →L[ℝ] Space} (hA : ∀ p, field R (A p) = A (field R p)) (t : ℝ)
    (p : Space) : flow R t (A p) = A (flow R t p) := by
  have h := eq_flow_of_hasDerivAt R (γ := fun t => A (flow R t p))
    (fun t => (hA _).symm ▸ A.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_flow R p t)) t
  simpa only [flow_zero] using h.symm

/-- Turning the plane of the disc and reversing the normal, or not. -/
def symmetry (s : ℝ) (c : ℂ) : Space →L[ℝ] Space :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap
    ((s • ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.mul ℝ ℂ c))

theorem symmetry_apply (s : ℝ) (c : ℂ) (p : Space) :
    symmetry s c p = (p.1, s * p.2.1, c * p.2.2) := rfl

/-- The flow commutes with turns of the plane and with the reversal of the normal. -/
theorem flow_symmetry {s : ℝ} {c : ℂ} (hs : s ^ 2 = 1) (hc : ‖c‖ = 1) (t : ℝ) (p : Space) :
    flow R t (symmetry s c p) = symmetry s c (flow R t p) := by
  refine flow_map R (fun q => ?_) t p
  have h : cut R (symmetry s c q) = cut R q := by
    simp [cut, symmetry_apply, mul_pow, hs, Complex.normSq_eq_norm_sq, hc]
  simp only [symmetry_apply] at h
  simp only [field, symmetry_apply, h, Prod.mk.injEq, true_and]
  exact ⟨by ring, (mul_smul_comm _ _ _).symm⟩

/-- The plane `z = 0` is kept by the flow. -/
theorem flow_normal_eq_zero {p : Space} (h : p.2.1 = 0) (t : ℝ) : (flow R t p).2.1 = 0 := by
  have e : symmetry (-1) 1 p = p := by
    simp [symmetry_apply, h]
    exact Prod.ext rfl (Prod.ext h.symm rfl)
  have := flow_symmetry R (s := -1) (c := 1) (by norm_num) norm_one t p
  rw [e, symmetry_apply] at this
  have h2 : (flow R t p).2.1 = -1 * (flow R t p).2.1 := congrArg (fun q : Space => q.2.1) this
  linarith

/-- The axis `v = 0` is kept by the flow. -/
theorem flow_plane_eq_zero {p : Space} (h : p.2.2 = 0) (t : ℝ) : (flow R t p).2.2 = 0 := by
  have e : symmetry 1 (-1) p = p := by
    simp [symmetry_apply, h]
    exact Prod.ext rfl (Prod.ext rfl h.symm)
  have := flow_symmetry R (s := 1) (c := -1) (by norm_num) (by simp) t p
  rw [e, symmetry_apply] at this
  have h2 : (flow R t p).2.2 = -1 * (flow R t p).2.2 := congrArg (fun q : Space => q.2.2) this
  simpa [eq_neg_iff_add_eq_zero, ← two_mul] using h2

theorem flow_normal_eq_zero_iff (p : Space) (t : ℝ) : (flow R t p).2.1 = 0 ↔ p.2.1 = 0 := by
  refine ⟨fun h => ?_, fun h => flow_normal_eq_zero R h t⟩
  have := flow_normal_eq_zero R h (-t)
  rwa [← flow_add, neg_add_cancel, flow_zero] at this

theorem flow_plane_eq_zero_iff (p : Space) (t : ℝ) : (flow R t p).2.2 = 0 ↔ p.2.2 = 0 := by
  refine ⟨fun h => ?_, fun h => flow_plane_eq_zero R h t⟩
  have := flow_plane_eq_zero R h (-t)
  rwa [← flow_add, neg_add_cancel, flow_zero] at this

theorem hasDerivAt_height (p : Space) (t : ℝ) : HasDerivAt (fun u => (flow R u p).1)
    (1 + cut R (flow R t p) * (((flow R t p).1 ^ 2 - 3) / 2)) t :=
  (hasDerivAt_flow R p t).fst

theorem hasDerivAt_normalSq (p : Space) (t : ℝ) : HasDerivAt (fun u => (flow R u p).2.1 ^ 2)
    (-2 * cut R (flow R t p) * (flow R t p).2.1 ^ 2) t := by
  have h : HasDerivAt (fun u => (flow R u p).2.1) (field R (flow R t p)).2.1 t :=
    (hasDerivAt_flow R p t).snd.fst
  exact (h.fun_pow 2).congr_deriv (by simp only [field]; push_cast; ring)

theorem hasDerivAt_planeSq (p : Space) (t : ℝ) : HasDerivAt (fun u => ‖(flow R u p).2.2‖ ^ 2)
    (2 * cut R (flow R t p) * ‖(flow R t p).2.2‖ ^ 2) t := by
  have h : HasDerivAt (fun u => (flow R u p).2.2) (field R (flow R t p)).2.2 t :=
    (hasDerivAt_flow R p t).snd.snd
  refine h.norm_sq.congr_deriv ?_
  simp only [field, inner_smul_right, real_inner_self_eq_norm_sq]
  ring

/-- Away from the middle heights the height grows at speed at least one. -/
theorem height_add_le (p : Space) {a b : ℝ} (hab : a ≤ b) (ha : 3 ≤ (flow R a p).1 ^ 2)
    (hpos : 0 ≤ (flow R a p).1) : (flow R a p).1 + (b - a) ≤ (flow R b p).1 := by
  have hc : ContinuousOn (fun u => -(flow R u p).1) (Icc a b) := fun u _ =>
    (hasDerivAt_height R p u).neg.continuousAt.continuousWithinAt
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨δ, hδ0, hδ1, hδ⟩ : ∃ δ, 0 < δ ∧ δ < 1 ∧ δ * (b - a) < ε :=
    ⟨min (1 / 2) (ε / (b - a + 1)), lt_min (by norm_num) (by positivity),
      (min_le_left _ _).trans_lt (by norm_num),
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)).trans_lt (by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith)⟩
  have key := image_le_of_deriv_right_lt_deriv_boundary hc
    (fun u _ => (hasDerivAt_height R p u).neg.hasDerivWithinAt)
    (B := fun u => -((flow R a p).1 + (1 - δ) * (u - a))) (B' := fun _ => -(1 - δ))
    (by simp) (fun u => ((((hasDerivAt_id u).sub_const a).const_mul _).const_add _).neg.congr_deriv
      (by simp))
    (fun u hu h => ?_) (right_mem_Icc.2 hab)
  · linarith [key]
  · have h2 : (flow R a p).1 ≤ (flow R u p).1 := by
      nlinarith [hu.1, neg_inj.1 h]
    have h3 : 3 ≤ (flow R u p).1 ^ 2 := ha.trans (pow_le_pow_left₀ hpos h2 2)
    linarith [one_le_field_fst (R := R) (p := flow R u p) h3,
      show (field R (flow R u p)).1 =
        1 + cut R (flow R u p) * (((flow R u p).1 ^ 2 - 3) / 2) from rfl]

/-- Far below, the height grows at speed at least one. -/
theorem height_le_add (p : Space) {a b : ℝ} (hab : a ≤ b) (hb : 3 ≤ (flow R b p).1 ^ 2)
    (hneg : (flow R b p).1 ≤ 0) : (flow R a p).1 ≤ (flow R b p).1 - (b - a) := by
  have hd : ∀ u, HasDerivAt (fun u => (flow R (-u) p).1)
      (-(1 + cut R (flow R (-u) p) * (((flow R (-u) p).1 ^ 2 - 3) / 2))) u := fun u =>
    ((hasDerivAt_height R p (-u)).comp u (hasDerivAt_neg u)).congr_deriv (by ring)
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨δ, hδ0, hδ1, hδ⟩ : ∃ δ, 0 < δ ∧ δ < 1 ∧ δ * (b - a) < ε :=
    ⟨min (1 / 2) (ε / (b - a + 1)), lt_min (by norm_num) (by positivity),
      (min_le_left _ _).trans_lt (by norm_num),
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)).trans_lt (by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith)⟩
  have key := image_le_of_deriv_right_lt_deriv_boundary
    (fun u _ => (hd u).continuousAt.continuousWithinAt)
    (fun u _ => (hd u).hasDerivWithinAt)
    (B := fun u => (flow R b p).1 + -(1 - δ) * (u + b)) (B' := fun _ => -(1 - δ))
    (by simp) (fun u => (((hasDerivAt_id u).add_const b).const_mul _).const_add _ |>.congr_deriv
      (by simp))
    (fun u hu h => ?_) (right_mem_Icc.2 (neg_le_neg hab))
  · simp only [neg_neg] at key
    linarith [key]
  · have h2 : (flow R (-u) p).1 ≤ (flow R b p).1 := by nlinarith [hu.1]
    have h3 : 3 ≤ (flow R (-u) p).1 ^ 2 := by nlinarith
    linarith [one_le_field_fst (R := R) (p := flow R (-u) p) h3,
      show (field R (flow R (-u) p)).1 =
        1 + cut R (flow R (-u) p) * (((flow R (-u) p).1 ^ 2 - 3) / 2) from rfl]

/-- Where the height and either logarithm add up, they grow at speed at least one. -/
theorem monotone_height_add_log_plane {p : Space} (hv : p.2.2 ≠ 0) : Monotone fun t =>
    (flow R t p).1 + 3 / 4 * log (‖(flow R t p).2.2‖ ^ 2) - t := by
  have hne : ∀ t, ‖(flow R t p).2.2‖ ^ 2 ≠ 0 := fun t =>
    pow_ne_zero 2 (norm_ne_zero_iff.2 (mt (flow_plane_eq_zero_iff R p t).1 hv))
  have hd : ∀ t, HasDerivAt (fun t => (flow R t p).1 +
      3 / 4 * log (‖(flow R t p).2.2‖ ^ 2) - t) (cut R (flow R t p) * ((flow R t p).1 ^ 2 / 2)) t :=
    fun t => (((hasDerivAt_height R p t).add
      (((hasDerivAt_planeSq R p t).log (hne t)).const_mul (3 / 4))).sub
        (hasDerivAt_id t)).congr_deriv (by rw [mul_div_cancel_right₀ _ (hne t)]; ring)
  refine monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt) fun t => ?_
  rw [(hd t).deriv]
  exact mul_nonneg (cut_nonneg _) (by positivity)

/-- The same along the normal. -/
theorem monotone_height_sub_log_normal {p : Space} (hz : p.2.1 ≠ 0) : Monotone fun t =>
    (flow R t p).1 - 3 / 4 * log ((flow R t p).2.1 ^ 2) - t := by
  have hne : ∀ t, (flow R t p).2.1 ^ 2 ≠ 0 := fun t =>
    pow_ne_zero 2 (mt (flow_normal_eq_zero_iff R p t).1 hz)
  have hd : ∀ t, HasDerivAt (fun t => (flow R t p).1 -
      3 / 4 * log ((flow R t p).2.1 ^ 2) - t) (cut R (flow R t p) * ((flow R t p).1 ^ 2 / 2)) t :=
    fun t => (((hasDerivAt_height R p t).sub
      (((hasDerivAt_normalSq R p t).log (hne t)).const_mul (3 / 4))).sub
        (hasDerivAt_id t)).congr_deriv (by rw [mul_div_cancel_right₀ _ (hne t)]; ring)
  refine monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt) fun t => ?_
  rw [(hd t).deriv]
  exact mul_nonneg (cut_nonneg _) (by positivity)


omit R in
/-- A solution of `y' = (y² - 1) / 2` that is bounded backwards comes from `1`, or is `-1`. -/
theorem tendsto_one_or_eq_neg_one {y : ℝ → ℝ} {t₁ : ℝ}
    (hd : ∀ t ≤ t₁, HasDerivAt y ((y t ^ 2 - 1) / 2) t) (hb : ∀ t ≤ t₁, y t ^ 2 ≤ 3) :
    Tendsto y atBot (𝓝 1) ∨ ∃ t₂, ∀ t ≤ t₂, y t = -1 := by
  by_cases h : ∃ t₂ ≤ t₁, y t₂ = -1
  · obtain ⟨t₂, ht₂, h₂⟩ := h
    refine .inr ⟨t₂, fun t ht => ?_⟩
    have hK : ∀ u ≤ t₁, HasDerivAt (fun u => (y u + 1) ^ 2 * exp (3 * u))
        ((y u + 1) ^ 2 * exp (3 * u) * (y u + 2)) u := fun u hu =>
      ((((hd u hu).add_const 1).fun_pow 2).mul
        (((hasDerivAt_id u).const_mul 3).exp)).congr_deriv (by simp; ring)
    have hm : MonotoneOn (fun u => (y u + 1) ^ 2 * exp (3 * u)) (Iic t₁) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic t₁)
        (fun u hu => (hK u hu).continuousAt.continuousWithinAt)
        (fun u hu => (hK u (interior_subset hu : u ∈ Iic t₁)).hasDerivWithinAt) fun u hu => ?_
      have : -2 ≤ y u := by nlinarith [hb u (interior_subset hu : u ∈ Iic t₁)]
      exact mul_nonneg (by positivity) (by linarith)
    have h0 := hm (show t ≤ t₁ from ht.trans ht₂) (show t₂ ≤ t₁ from ht₂) ht
    simp only [h₂, neg_add_cancel, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul] at h0
    have := (pow_eq_zero_iff two_ne_zero).1
      (le_antisymm (nonpos_of_mul_nonpos_left h0 (exp_pos _)) (sq_nonneg (y t + 1)))
    linarith
  · push Not at h
    have hne : ∀ u ≤ t₁, y u + 1 ≠ 0 := fun u hu h0 => h u hu (eq_neg_of_add_eq_zero_left h0)
    have hW : ∀ u ≤ t₁, HasDerivAt (fun u => (y u - 1) / (y u + 1) * exp (-u)) 0 u := fun u hu =>
      ((((hd u hu).sub_const 1).fun_div ((hd u hu).add_const 1) (hne u hu)).mul
        (hasDerivAt_neg u).exp).congr_deriv (by field_simp [hne u hu]; ring)
    set C : ℝ := (y t₁ - 1) / (y t₁ + 1) * exp (-t₁)
    have hC : ∀ u ≤ t₁, (y u - 1) / (y u + 1) = C * exp u := fun u hu => by
      have e : C = (y u - 1) / (y u + 1) * exp (-u) := constant_of_has_deriv_right_zero
        (fun w hw => (hW w hw.2).continuousAt.continuousWithinAt)
        (fun w hw => (hW w hw.2.le).hasDerivWithinAt) t₁ (right_mem_Icc.2 hu)
      rw [e, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
    have h0 : Tendsto (fun u => C * exp u) atBot (𝓝 0) := by
      simpa using tendsto_exp_atBot.const_mul C
    refine .inl
        ((by simpa [Pi.div_def] using ((h0.const_add 1).div (h0.const_sub 1) (by norm_num)) :
      Tendsto (fun u => (1 + C * exp u) / (1 - C * exp u)) atBot (𝓝 1)).congr' ?_)
    filter_upwards [eventually_le_atBot t₁] with u hu
    rw [← hC u hu]
    field_simp [hne u hu]
    ring

/-- An orbit that gets below the middle heights comes from `y = -∞`. -/
theorem tendsto_height_atBot_of_le (p : Space) {b : ℝ} (hb : 3 ≤ (flow R b p).1 ^ 2)
    (hneg : (flow R b p).1 ≤ 0) : Tendsto (fun t => (flow R t p).1) atBot atBot :=
  tendsto_atBot_mono' _ ((eventually_le_atBot b).mono fun a ha => height_le_add R p ha hb hneg)
    (tendsto_atBot_mono (fun a => le_of_eq (by simp only [id]; ring))
      (tendsto_atBot_add_const_left _ ((flow R b p).1 - b) tendsto_id))

/-- An orbit that gets above the middle heights goes to `y = ∞`. -/
theorem tendsto_height_atTop_of_le (p : Space) {a : ℝ} (ha : 3 ≤ (flow R a p).1 ^ 2)
    (hpos : 0 ≤ (flow R a p).1) : Tendsto (fun t => (flow R t p).1) atTop atTop :=
  tendsto_atTop_mono' _ ((eventually_ge_atTop a).mono fun b hb => height_add_le R p hb ha hpos)
    (tendsto_atTop_mono (fun b => le_of_eq (by simp only [id]; ring))
      (tendsto_atTop_add_const_left _ ((flow R a p).1 - a) tendsto_id))

/-- Backwards an orbit runs down, or its heights end in the middle band. -/
theorem tendsto_atBot_or_bounded (p : Space) : Tendsto (fun t => (flow R t p).1) atBot atBot ∨
    ∃ t₀, ∀ t ≤ t₀, (flow R t p).1 ^ 2 < 3 := by
  by_cases h : ∃ b, 3 ≤ (flow R b p).1 ^ 2 ∧ (flow R b p).1 ≤ 0
  · obtain ⟨b, hb, hneg⟩ := h
    exact .inl (tendsto_height_atBot_of_le R p hb hneg)
  push Not at h
  by_cases h' : ∀ a, ∃ b ≤ a, 3 ≤ (flow R b p).1 ^ 2
  · exfalso
    obtain ⟨b, hb0, hb⟩ := h' (min 0 (-(flow R 0 p).1))
    have := height_add_le R p (hb0.trans (min_le_left _ _)) hb (h b hb).le
    have h2 := hb0.trans (min_le_right _ _)
    nlinarith [h b hb]
  · push Not at h'
    exact .inr h'

/-- Forwards an orbit runs up, or its heights end in the middle band. -/
theorem tendsto_atTop_or_bounded (p : Space) : Tendsto (fun t => (flow R t p).1) atTop atTop ∨
    ∃ t₀, ∀ t, t₀ ≤ t → (flow R t p).1 ^ 2 < 3 := by
  by_cases h : ∃ b, 3 ≤ (flow R b p).1 ^ 2 ∧ 0 ≤ (flow R b p).1
  · obtain ⟨b, hb, hpos⟩ := h
    exact .inl (tendsto_height_atTop_of_le R p hb hpos)
  push Not at h
  by_cases h' : ∀ a, ∃ b, a ≤ b ∧ 3 ≤ (flow R b p).1 ^ 2
  · exfalso
    obtain ⟨b, hb0, hb⟩ := h' (max 0 (-(flow R 0 p).1))
    have := height_le_add R p ((le_max_left _ _).trans hb0) hb (h b hb).le
    have h2 := (le_max_right _ _).trans hb0
    nlinarith [h b hb]
  · push Not at h'
    exact .inr h'

omit R in
/-- A squared length whose logarithm falls below every bound tends to zero. -/
theorem tendsto_zero_of_log_le {l : Filter ℝ} {g c : ℝ → ℝ} (hg : ∀ t, 0 < g t)
    (hc : Tendsto c l atBot) (h : ∀ᶠ t in l, log (g t) ≤ c t) : Tendsto g l (𝓝 0) :=
  squeeze_zero' (Eventually.of_forall fun t => (hg t).le)
    (h.mono fun t ht => (exp_log (hg t)).symm.le.trans (exp_le_exp.2 ht))
    (tendsto_exp_atBot.comp hc)

omit R in
/-- A squared length whose logarithm rises above every bound becomes large. -/
theorem eventually_le_of_le_log {l : Filter ℝ} {g c : ℝ → ℝ} (hg : ∀ t, 0 < g t)
    (hc : Tendsto c l atTop) (h : ∀ᶠ t in l, c t ≤ log (g t)) (b : ℝ) : ∀ᶠ t in l, b ≤ g t := by
  filter_upwards [h, (tendsto_exp_atTop.comp hc).eventually_ge_atTop b] with t ht hb
  exact hb.trans ((exp_le_exp.2 ht).trans_eq (exp_log (hg t)))

/-- Where the field is vertical on a ray, the height is linear there. -/
theorem height_eq_of_vertical (p : Space) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, cut R (flow R t p) = 0) : (flow R b p).1 = (flow R a p).1 + (b - a) := by
  have := constant_of_has_deriv_right_zero (f := fun t => (flow R t p).1 - t)
    (fun t _ => ((hasDerivAt_height R p t).sub (hasDerivAt_id t)).continuousAt.continuousWithinAt)
    (fun t ht => (((hasDerivAt_height R p t).sub (hasDerivAt_id t)).congr_deriv
      (by rw [h t (Ico_subset_Icc_self ht)]; ring)).hasDerivWithinAt) b (right_mem_Icc.2 hab)
  linarith

/-- An orbit bounded in height backwards stays in `z = 0` and comes down to the axis `v = 0`. -/
theorem of_bounded_atBot (hR : 0 < R) (p : Space) {t₀ : ℝ}
    (h : ∀ t ≤ t₀, (flow R t p).1 ^ 2 < 3) : p.2.1 = 0 ∧
      Tendsto (fun t => (flow R t p).2.2) atBot (𝓝 0) ∧
        ∀ᶠ t in atBot, cut R (flow R t p) = 1 := by
  have hy : ∀ t ≤ t₀, -2 < (flow R t p).1 ∧ (flow R t p).1 < 2 := fun t ht =>
    ⟨by nlinarith [h t ht], by nlinarith [h t ht]⟩
  have hz : p.2.1 = 0 := by
    by_contra hz
    have hg : ∀ t, 0 < (flow R t p).2.1 ^ 2 := fun t =>
      sq_pos_of_ne_zero (mt (flow_normal_eq_zero_iff R p t).1 hz)
    have hc : Tendsto (fun t => 4 / 3 * (-2 - (flow R t₀ p).1 +
        3 / 4 * log ((flow R t₀ p).2.1 ^ 2) + t₀ + -t)) atBot atTop :=
      (tendsto_atTop_add_const_left _ _ tendsto_neg_atBot_atTop).const_mul_atTop (by norm_num)
    obtain ⟨t₁, ht₁⟩ := eventually_atBot.1 ((eventually_le_of_le_log hg hc
      ((eventually_le_atBot t₀).mono fun t ht => by
        have := monotone_height_sub_log_normal R hz ht
        simp only at this
        linarith [(hy t ht).1]) 5).and (eventually_le_atBot t₀))
    have e := height_eq_of_vertical R p (show t₁ - 4 ≤ t₁ by linarith) fun t ht =>
      cut_eq_zero (.inr (.inl (ht₁ t ht.2).1))
    have := (hy t₁ (ht₁ t₁ le_rfl).2).2
    linarith [(hy (t₁ - 4) (by linarith [(ht₁ t₁ le_rfl).2])).1]
  have hv : Tendsto (fun t => (flow R t p).2.2) atBot (𝓝 0) := by
    by_cases hv : p.2.2 = 0
    · simp [flow_plane_eq_zero R hv]
    have hg : ∀ t, 0 < ‖(flow R t p).2.2‖ ^ 2 := fun t =>
      pow_pos (norm_pos_iff.2 (mt (flow_plane_eq_zero_iff R p t).1 hv)) 2
    have hc : Tendsto (fun t => 4 / 3 * (2 + (flow R t₀ p).1 +
        3 / 4 * log (‖(flow R t₀ p).2.2‖ ^ 2) - t₀ + t)) atBot atBot :=
      (tendsto_atBot_add_const_left _ _ tendsto_id).const_mul_atBot (by norm_num)
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    have h2 := (tendsto_zero_of_log_le hg hc ((eventually_le_atBot t₀).mono fun t ht => by
      have := monotone_height_add_log_plane R hv ht
      simp only at this
      linarith [(hy t ht).1])).sqrt
    simpa using h2
  refine ⟨hz, hv, ?_⟩
  filter_upwards [eventually_le_atBot t₀,
    (tendsto_zero_iff_norm_tendsto_zero.1 hv).eventually (eventually_le_nhds hR)] with t ht hn
  exact cut_eq_one (by linarith [h t ht]) (by simp [flow_normal_eq_zero R hz t]) hn

/-- An orbit bounded in height forwards stays on the axis `v = 0` and comes down to `z = 0`. -/
theorem of_bounded_atTop (hR : 0 < R) (p : Space) {t₀ : ℝ}
    (h : ∀ t, t₀ ≤ t → (flow R t p).1 ^ 2 < 3) : p.2.2 = 0 ∧
      Tendsto (fun t => (flow R t p).2.1) atTop (𝓝 0) ∧
        ∀ᶠ t in atTop, cut R (flow R t p) = 1 := by
  have hy : ∀ t, t₀ ≤ t → -2 < (flow R t p).1 ∧ (flow R t p).1 < 2 := fun t ht =>
    ⟨by nlinarith [h t ht], by nlinarith [h t ht]⟩
  have hv : p.2.2 = 0 := by
    by_contra hv
    have hg : ∀ t, 0 < ‖(flow R t p).2.2‖ ^ 2 := fun t =>
      pow_pos (norm_pos_iff.2 (mt (flow_plane_eq_zero_iff R p t).1 hv)) 2
    have hc : Tendsto (fun t => 4 / 3 * (-2 + (flow R t₀ p).1 +
        3 / 4 * log (‖(flow R t₀ p).2.2‖ ^ 2) - t₀ + t)) atTop atTop :=
      (tendsto_atTop_add_const_left _ _ tendsto_id).const_mul_atTop (by norm_num)
    obtain ⟨t₁, ht₁⟩ := eventually_atTop.1 ((eventually_le_of_le_log hg hc
      ((eventually_ge_atTop t₀).mono fun t ht => by
        have := monotone_height_add_log_plane R hv ht
        simp only at this
        linarith [(hy t ht).2]) (R ^ 2 + 1)).and (eventually_ge_atTop t₀))
    have e := height_eq_of_vertical R p (show t₁ ≤ t₁ + 4 by linarith) fun t ht =>
      cut_eq_zero (.inr (.inr (ht₁ t ht.1).1))
    have := (hy t₁ (ht₁ t₁ le_rfl).2).1
    linarith [(hy (t₁ + 4) (by linarith [(ht₁ t₁ le_rfl).2])).2]
  have hz : Tendsto (fun t => (flow R t p).2.1) atTop (𝓝 0) := by
    by_cases hz : p.2.1 = 0
    · simp [flow_normal_eq_zero R hz]
    have hg : ∀ t, 0 < (flow R t p).2.1 ^ 2 := fun t =>
      sq_pos_of_ne_zero (mt (flow_normal_eq_zero_iff R p t).1 hz)
    have hc : Tendsto (fun t => 4 / 3 * (2 - (flow R t₀ p).1 +
        3 / 4 * log ((flow R t₀ p).2.1 ^ 2) + t₀ + -t)) atTop atBot :=
      (tendsto_atBot_add_const_left _ _ tendsto_neg_atTop_atBot).const_mul_atBot (by norm_num)
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    have h2 := (tendsto_zero_of_log_le hg hc ((eventually_ge_atTop t₀).mono fun t ht => by
      have := monotone_height_sub_log_normal R hz ht
      simp only at this
      linarith [(hy t ht).2])).sqrt
    simpa [Real.sqrt_sq_eq_abs] using h2
  refine ⟨hv, hz, ?_⟩
  filter_upwards [eventually_ge_atTop t₀,
    (tendsto_zero_iff_norm_tendsto_zero.1 hz).eventually (eventually_le_nhds zero_lt_two)]
    with t ht hn
  refine cut_eq_one (by linarith [h t ht]) ?_ (by simp [flow_plane_eq_zero R hv t, hR.le])
  nlinarith [norm_nonneg (flow R t p).2.1, Real.norm_eq_abs (flow R t p).2.1,
    sq_abs (flow R t p).2.1]

/-- Every orbit comes from `y = -∞`, from the saddle, or along `y = -1` from the zero of index
two. -/
theorem tendsto_atBot_trichotomy (hR : 0 < R) (p : Space) :
    Tendsto (fun t => (flow R t p).1) atBot atBot ∨
      Tendsto (fun t => flow R t p) atBot (𝓝 (1, 0, 0)) ∨
      (Tendsto (fun t => flow R t p) atBot (𝓝 (-1, 0, 0)) ∧ p.2.1 = 0 ∧
        ∀ᶠ t in atBot, (flow R t p).1 = -1 ∧ ‖(flow R t p).2.2‖ ≤ R) := by
  rcases tendsto_atBot_or_bounded R p with h | ⟨t₀, h⟩
  · exact .inl h
  obtain ⟨hz, hv, hc⟩ := of_bounded_atBot R hR p h
  have hz' : Tendsto (fun t => (flow R t p).2.1) atBot (𝓝 0) := by
    simp [flow_normal_eq_zero R hz]
  obtain ⟨t₁, ht₁⟩ := eventually_atBot.1 (hc.and (eventually_le_atBot t₀))
  rcases tendsto_one_or_eq_neg_one (y := fun t => (flow R t p).1) (t₁ := t₁)
    (fun t ht => (hasDerivAt_height R p t).congr_deriv (by rw [(ht₁ t ht).1]; ring))
    (fun t ht => (h t (ht₁ t ht).2).le) with hy | ⟨t₂, ht₂⟩
  · exact .inr (.inl (hy.prodMk_nhds (hz'.prodMk_nhds hv)))
  · refine .inr (.inr ⟨?_, hz, ?_⟩)
    · exact (tendsto_const_nhds.congr' ((eventually_le_atBot t₂).mono fun t ht =>
        (ht₂ t ht).symm)).prodMk_nhds (hz'.prodMk_nhds hv)
    · filter_upwards [eventually_le_atBot t₂,
        (tendsto_zero_iff_norm_tendsto_zero.1 hv).eventually (eventually_le_nhds hR)] with t ht hn
      exact ⟨ht₂ t ht, hn⟩

/-- Every orbit goes to `y = ∞`, or along the axis `v = 0` to one of the zeros. -/
theorem tendsto_atTop_trichotomy (hR : 0 < R) (p : Space) :
    Tendsto (fun t => (flow R t p).1) atTop atTop ∨
      p.2.2 = 0 ∧ ((∀ᶠ t in atTop, (flow R t p).1 = 1) ∧
          Tendsto (fun t => flow R t p) atTop (𝓝 (1, 0, 0)) ∨
        Tendsto (fun t => flow R t p) atTop (𝓝 (-1, 0, 0))) := by
  rcases tendsto_atTop_or_bounded R p with h | ⟨t₀, h⟩
  · exact .inl h
  obtain ⟨hv, hz, hc⟩ := of_bounded_atTop R hR p h
  refine .inr ⟨hv, ?_⟩
  have hv' : Tendsto (fun t => (flow R t p).2.2) atTop (𝓝 0) := by
    simp [flow_plane_eq_zero R hv]
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.1 (hc.and (eventually_ge_atTop t₀))
  rcases tendsto_one_or_eq_neg_one (y := fun t => -(flow R (-t) p).1) (t₁ := -t₁)
    (fun t ht => (((hasDerivAt_height R p (-t)).comp t (hasDerivAt_neg t)).neg).congr_deriv
      (by rw [(ht₁ (-t) (le_neg_of_le_neg ht)).1]; ring))
    (fun t ht => by simpa using (h (-t) (ht₁ (-t) (le_neg_of_le_neg ht)).2).le) with hy | ⟨t₂, ht₂⟩
  · have hy' : Tendsto (fun t => (flow R t p).1) atTop (𝓝 (-1)) := by
      simpa [Function.comp_def] using (hy.comp tendsto_neg_atTop_atBot).neg
    exact .inr (hy'.prodMk_nhds (hz.prodMk_nhds hv'))
  · have he : ∀ᶠ t in atTop, (flow R t p).1 = 1 := (eventually_ge_atTop (-t₂)).mono fun t ht => by
      simpa using ht₂ (-t) (by linarith)
    exact .inl ⟨he, (tendsto_const_nhds.congr' (he.mono fun t ht => ht.symm)).prodMk_nhds
      (hz.prodMk_nhds hv')⟩

end Canon.DottedBirth

end
