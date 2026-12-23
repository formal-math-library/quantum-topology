/-
A function on a surface with one simple zero and one simple pole in a given coordinate disc.
-/
import Canon.Lemmas.Topology.RectangleArgumentPrinciple

/-!
# A function with one zero and one pole

For a chart `φ`, a closed disc about `c` inside its image and two points `a`, `b` near `c`, the
function `pairFunction φ c r a b` is `(φ - a) / (φ - b)` near the disc and one far from it.  It is
continuous and has no zero off the two points, also jointly in `a` and `b`, and it lies in the
slit plane where `φ` is farther from `b` than `a` is.

## Main definitions

* `ChartPair.pairFunction`: the function.

## Main results

* `ChartPair.continuousOn_pairFunction`: joint continuity off the two points.
* `ChartPair.pairFunction_mem_slitPlane`: where it has a principal logarithm.
-/

noncomputable section

open Set Filter Topology Complex

namespace ChartPair

variable {S : Type*} [TopologicalSpace S] (φ : OpenPartialHomeomorph S ℂ) (c : ℂ) (r : ℝ)

open Classical in
/-- One far from the disc of radius `r` about `c`, the quotient `(φ - a) / (φ - b)` on the disc of
half the radius, and an interpolation by logarithms between. -/
def pairFunction (a b : ℂ) (w : S) : ℂ :=
  if w ∈ φ.source ∧ ‖φ w - c‖ < r then
    if ‖φ w - c‖ ≤ r / 2 then (φ w - a) / (φ w - b)
    else exp ((min 1 (2 * (r - ‖φ w - c‖) / r) : ℝ) * log ((φ w - a) / (φ w - b)))
  else 1

/-- The places where the pair function has no value other than zero or junk. -/
def IsPole (a b : ℂ) (w : S) : Prop :=
  w ∈ φ.source ∧ (φ w = a ∨ φ w = b)

variable {φ c r} {a b : ℂ}

/-- Far from the two points the quotient is near one. -/
theorem div_mem_ball {z : ℂ} (h : ‖a - b‖ < ‖z - b‖) : (z - a) / (z - b) ∈ Metric.ball (1 : ℂ) 1 := by
  have h0 : z - b ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt h)
  rw [Metric.mem_ball, dist_eq_norm, div_sub_one h0, norm_div, div_lt_one (norm_pos_iff.2 h0),
    show z - a - (z - b) = -(a - b) by ring, norm_neg]
  exact h

/-- On the ring between the two radii the quotient is near one. -/
theorem lt_norm_sub_of_ring (ha : ‖a - c‖ ≤ r / 8) (hb : ‖b - c‖ ≤ r / 8) (hr : 0 < r) {z : ℂ}
    (hz : r / 2 ≤ ‖z - c‖) : ‖a - b‖ < ‖z - b‖ := by
  have h1 : ‖a - b‖ ≤ ‖a - c‖ + ‖b - c‖ := by
    rw [show a - b = (a - c) - (b - c) by ring]; exact norm_sub_le _ _
  have h2 : ‖z - c‖ ≤ ‖z - b‖ + ‖b - c‖ := norm_sub_le_norm_sub_add_norm_sub z b c
  linarith

/-- On the small disc the function is the quotient. -/
theorem pairFunction_of_le (hr : 0 < r) {w : S} (hw : w ∈ φ.source) (h : ‖φ w - c‖ ≤ r / 2) :
    pairFunction φ c r a b w = (φ w - a) / (φ w - b) := by
  simp [pairFunction, hw, h, show ‖φ w - c‖ < r by linarith]

/-- **Slit plane.** Where the chart is farther from `b` than `a` is, also outside the chart, the
function is in the slit plane. -/
theorem pairFunction_mem_slitPlane {w : S}
    (h : w ∈ φ.source → ‖φ w - c‖ < r → ‖a - b‖ < ‖φ w - b‖) :
    pairFunction φ c r a b w ∈ slitPlane := by
  unfold pairFunction
  split_ifs with h1 h2
  · exact ball_one_subset_slitPlane (div_mem_ball (h h1.1 h1.2))
  · set q := (φ w - a) / (φ w - b) with hq
    set s : ℝ := min 1 (2 * (r - ‖φ w - c‖) / r) with hs
    have hqb := div_mem_ball (h h1.1 h1.2)
    have hre : 0 < q.re := by
      rw [Metric.mem_ball, dist_eq_norm] at hqb
      have h3 := (abs_re_le_norm (q - 1)).trans_lt hqb
      rw [sub_re, one_re, abs_lt] at h3
      linarith
    have hr : 0 < r := (norm_nonneg _).trans_lt h1.2
    have hs0 : 0 ≤ s := le_min zero_le_one (div_nonneg (by linarith [h1.2]) hr.le)
    have hs1 : s ≤ 1 := min_le_left _ _
    have harg : |(log q).im| < Real.pi / 2 := by
      rw [log_im, abs_arg_lt_pi_div_two_iff]
      exact Or.inl hre
    refine mem_slitPlane_iff.2 (Or.inl ?_)
    rw [exp_re]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
    have h4 : ((s : ℂ) * log q).im = s * (log q).im := by simp
    rw [h4]
    have h5 : |s * (log q).im| < Real.pi / 2 := by
      rw [abs_mul, abs_of_nonneg hs0]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hs1) harg
    exact abs_lt.1 h5
  · exact one_mem_slitPlane

/-- The function does not vanish off the two points. -/
theorem pairFunction_ne_zero {w : S} (h : ¬ IsPole φ a b w) : pairFunction φ c r a b w ≠ 0 := by
  unfold pairFunction
  split_ifs with h1 h2
  · exact div_ne_zero (sub_ne_zero.2 fun e => h ⟨h1.1, .inl e⟩)
      (sub_ne_zero.2 fun e => h ⟨h1.1, .inr e⟩)
  · exact exp_ne_zero _
  · exact one_ne_zero

variable [T2Space S]

/-- **Continuity.** The function is continuous in the two points and the place together, off the
two points. -/
theorem continuousOn_pairFunction (hr : 0 < r) (hc : Metric.closedBall c r ⊆ φ.target) :
    ContinuousOn (fun q : (ℂ × ℂ) × S => pairFunction φ c r q.1.1 q.1.2 q.2)
      {q | ‖q.1.1 - c‖ ≤ r / 8 ∧ ‖q.1.2 - c‖ ≤ r / 8 ∧ ¬ IsPole φ q.1.1 q.1.2 q.2} := by
  classical
  set T := {q : (ℂ × ℂ) × S | ‖q.1.1 - c‖ ≤ r / 8 ∧ ‖q.1.2 - c‖ ≤ r / 8 ∧
    ¬ IsPole φ q.1.1 q.1.2 q.2}
  -- the closed disc of the surface, its inner part and the ring
  set A : Set S := φ.symm '' Metric.closedBall c (r / 2)
  set M : Set S := φ.symm '' (Metric.closedBall c r ∩ {z | r / 2 ≤ ‖z - c‖})
  set D : Set S := φ.symm '' Metric.ball c r
  have hcl : Metric.closedBall c (r / 2) ⊆ φ.target :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hc
  have hA : IsClosed A := ((isCompact_closedBall c (r / 2)).image_of_continuousOn
    (φ.continuousOn_symm.mono hcl)).isClosed
  have hM : IsClosed M := (((isCompact_closedBall c r).inter_right
    (isClosed_le continuous_const (by fun_prop))).image_of_continuousOn
    (φ.continuousOn_symm.mono (inter_subset_left.trans hc))).isClosed
  have hD : IsOpen D := φ.symm.isOpen_image_of_subset_source Metric.isOpen_ball
    (Metric.ball_subset_closedBall.trans hc)
  have hmem : ∀ w, w ∈ φ.source → ∀ s : Set ℂ, s ⊆ φ.target → (w ∈ φ.symm '' s ↔ φ w ∈ s) :=
    fun w hw s hs => by
      refine ⟨?_, fun h => ⟨φ w, h, φ.left_inv hw⟩⟩
      rintro ⟨z, hz, rfl⟩
      rwa [φ.right_inv (hs hz)]
  have hsrcA : ∀ w ∈ A, w ∈ φ.source ∧ ‖φ w - c‖ ≤ r / 2 := by
    rintro _ ⟨z, hz, rfl⟩
    rw [φ.right_inv (hcl hz)]
    exact ⟨φ.map_target (hcl hz), mem_closedBall_iff_norm.1 hz⟩
  have hsrcM : ∀ w ∈ M, w ∈ φ.source ∧ ‖φ w - c‖ ≤ r ∧ r / 2 ≤ ‖φ w - c‖ := by
    rintro _ ⟨z, hz, rfl⟩
    rw [φ.right_inv (hc hz.1)]
    exact ⟨φ.map_target (hc hz.1), mem_closedBall_iff_norm.1 hz.1, hz.2⟩
  have hcover : ∀ w, w ∈ A ∨ w ∈ M ∨ w ∈ Dᶜ := fun w => by
    by_cases hw : w ∈ D
    · obtain ⟨z, hz, rfl⟩ := hw
      rw [Metric.mem_ball, dist_eq_norm] at hz
      by_cases h : ‖z - c‖ ≤ r / 2
      · exact .inl ⟨z, mem_closedBall_iff_norm.2 h, rfl⟩
      · exact .inr (.inl ⟨z, ⟨mem_closedBall_iff_norm.2 hz.le, (not_le.1 h).le⟩, rfl⟩)
    · exact .inr (.inr hw)
  have hcφ : ∀ s : Set S, (∀ w ∈ s, w ∈ φ.source) →
      ContinuousOn (fun q : (ℂ × ℂ) × S => φ q.2) (Prod.snd ⁻¹' s ∩ T) := fun s hs =>
    φ.continuousOn.comp continuous_snd.continuousOn fun q hq => hs _ hq.1
  have h1 : ContinuousOn (fun q : (ℂ × ℂ) × S => pairFunction φ c r q.1.1 q.1.2 q.2)
      (Prod.snd ⁻¹' A ∩ T) := by
    have hφA := hcφ A fun w hw => (hsrcA w hw).1
    refine ((hφA.sub (continuous_fst.comp continuous_fst).continuousOn).div
      (hφA.sub (continuous_snd.comp continuous_fst).continuousOn) fun q hq =>
        sub_ne_zero.2 fun e => hq.2.2.2 ⟨(hsrcA _ hq.1).1, .inr e⟩).congr fun q hq => ?_
    exact pairFunction_of_le hr (hsrcA _ hq.1).1 (hsrcA _ hq.1).2
  have h2 : ContinuousOn (fun q : (ℂ × ℂ) × S => pairFunction φ c r q.1.1 q.1.2 q.2)
      (Prod.snd ⁻¹' M ∩ T) := by
    have hlt : ∀ q ∈ (Prod.snd ⁻¹' M ∩ T : Set ((ℂ × ℂ) × S)),
        ‖q.1.1 - q.1.2‖ < ‖φ q.2 - q.1.2‖ := fun q hq =>
      lt_norm_sub_of_ring hq.2.1 hq.2.2.1 hr (hsrcM _ hq.1).2.2
    have hφM := hcφ M fun w hw => (hsrcM w hw).1
    have hQ : ContinuousOn (fun q : (ℂ × ℂ) × S => (φ q.2 - q.1.1) / (φ q.2 - q.1.2))
        (Prod.snd ⁻¹' M ∩ T) :=
      (hφM.sub (by fun_prop)).div (hφM.sub (by fun_prop)) fun q hq =>
        sub_ne_zero.2 fun e => hq.2.2.2 ⟨(hsrcM _ hq.1).1, .inr e⟩
    have hs : ContinuousOn
        (fun q : (ℂ × ℂ) × S => ((min 1 (2 * (r - ‖φ q.2 - c‖) / r) : ℝ) : ℂ))
        (Prod.snd ⁻¹' M ∩ T) :=
      (show Continuous fun z : ℂ => ((min 1 (2 * (r - ‖z - c‖) / r) : ℝ) : ℂ) by
        fun_prop).comp_continuousOn hφM
    refine (continuous_exp.comp_continuousOn (hs.mul (hQ.clog fun q hq =>
      ball_one_subset_slitPlane (div_mem_ball (hlt q hq))))).congr fun q hq => ?_
    obtain ⟨hws, hle, hge⟩ := hsrcM _ hq.1
    have hQ0 := slitPlane_ne_zero (ball_one_subset_slitPlane (div_mem_ball (hlt q hq)))
    show pairFunction φ c r q.1.1 q.1.2 q.2 = exp (_ * _)
    unfold pairFunction
    rcases hle.lt_or_eq with h | h
    · rcases hge.lt_or_eq with h' | h'
      · simp [hws, h, not_le.2 h']
      · have : 2 * (r - ‖φ q.2 - c‖) / r = 1 := by rw [← h']; field_simp; ring
        simp [hws, h, h'.ge, this, exp_log hQ0]
    · simp [h]
  have h3 : ContinuousOn (fun q : (ℂ × ℂ) × S => pairFunction φ c r q.1.1 q.1.2 q.2)
      (Prod.snd ⁻¹' Dᶜ ∩ T) := by
    refine (continuousOn_const (c := (1 : ℂ))).congr fun q hq => ?_
    refine if_neg fun h => hq.1 ((hmem _ h.1 _ (Metric.ball_subset_closedBall.trans hc)).2 ?_)
    rw [Metric.mem_ball, dist_eq_norm]
    exact h.2
  intro q hq
  have e : T = (Prod.snd ⁻¹' A ∩ T) ∪ ((Prod.snd ⁻¹' M ∩ T) ∪ (Prod.snd ⁻¹' Dᶜ ∩ T)) := by
    rw [← union_inter_distrib_right, ← union_inter_distrib_right, ← preimage_union,
      ← preimage_union]
    exact (inter_eq_right.2 fun q _ => hcover q.2).symm
  have hcont : ∀ {s : Set S}, IsClosed s →
      ContinuousOn (fun q : (ℂ × ℂ) × S => pairFunction φ c r q.1.1 q.1.2 q.2)
        (Prod.snd ⁻¹' s ∩ T) →
      ContinuousWithinAt (fun q : (ℂ × ℂ) × S => pairFunction φ c r q.1.1 q.1.2 q.2)
        (Prod.snd ⁻¹' s ∩ T) q := fun {s} hs hcs => by
    by_cases hq' : q.2 ∈ s
    · exact hcs q ⟨hq', hq⟩
    · exact continuousWithinAt_of_notMem_closure fun h =>
        hq' (closure_minimal inter_subset_left (hs.preimage continuous_snd) h)
  rw [e]
  exact (hcont hA h1).union ((hcont hM h2).union (hcont hD.isClosed_compl h3))

omit [T2Space S] in
/-- Near a zero the function is the quotient. -/
theorem pairFunction_eventuallyEq (hr : 0 < r) {w : S} (hw : w ∈ φ.source)
    (h : ‖φ w - c‖ < r / 2) :
    pairFunction φ c r a b =ᶠ[𝓝 w] fun w => (φ w - a) / (φ w - b) := by
  filter_upwards [φ.open_source.mem_nhds hw,
    (φ.continuousAt hw).preimage_mem_nhds ((isOpen_lt (by fun_prop) continuous_const :
      IsOpen {z : ℂ | ‖z - c‖ < r / 2}).mem_nhds h)] with x hx hxr
  exact pairFunction_of_le hr hx (le_of_lt hxr)

end ChartPair
