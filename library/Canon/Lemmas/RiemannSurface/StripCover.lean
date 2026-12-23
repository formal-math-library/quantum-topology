/-
Holomorphic maps of a compact surface with boundary to the strip as branched covers.
-/
import Canon.Lemmas.RiemannSurface.DiscBranchedCover
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Branched covers of the strip

Let `v` be a map of a compact Riemann surface with boundary, off finitely many punctures `P` and
`Q` on the boundary, to the strip `[0, 1] × ℝ`, holomorphic inside, taking the boundary to the
two lines and tending to `-∞` at `P` and to `+∞` at `Q`, and constant on no component, which is to
say that each component has a puncture in `P`.  Adding the ends of the strip turns it into a
branched cover of the closed disc, so `P`, `Q` and the fibres over the lines have all the same
number of points as a generic fibre, the ends are taken once near each puncture, and along the
boundary the height is strictly monotone.

## Main results

* `StripCover.IsProperStripMap`, `StripCover.IsStripMap`: the hypotheses.
* `StripCover.IsProperStripMap.isStripMap`: maps that are constant on no component.
* `StripCover.IsStripMap.exists_degree`.
* `StripCover.IsStripMap.exists_injOn_bot`, `StripCover.IsStripMap.exists_injOn_top`.
* `StripCover.IsStripMap.exists_boundary_extension`,
  `StripCover.IsStripMap.exists_strictMonoOn_boundary`.
-/

noncomputable section

open Complex Set Metric Filter Topology
open scoped Manifold ContDiff Real ComplexConjugate

namespace StripCover

open EuclideanHalfSpace DiscBranchedCover

/-- The map of the strip to the disc which takes `-∞` to `1` and `+∞` to `-1`. -/
def toDisc (w : ℂ) : ℂ := (exp (I * π * w) - I) / (exp (I * π * w) + I)

/-- The exponential of a point of the strip lies in the closed upper half-plane. -/
theorem im_exp_nonneg {w : ℂ} (hw : w.re ∈ Icc (0 : ℝ) 1) : 0 ≤ (exp (I * π * w)).im := by
  rw [exp_im]
  refine mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_mem_Icc ⟨?_, ?_⟩) <;>
    simp only [mul_im, mul_re, I_re, I_im, ofReal_re, ofReal_im] <;>
    nlinarith [Real.pi_pos, hw.1, hw.2]

/-- The denominator does not vanish on the strip. -/
theorem exp_add_I_ne_zero {w : ℂ} (hw : w.re ∈ Icc (0 : ℝ) 1) : exp (I * π * w) + I ≠ 0 :=
  fun h => by
    have := congrArg Complex.im h
    simp only [add_im, I_im, zero_im] at this
    linarith [im_exp_nonneg hw]

/-- The strip goes into the closed disc. -/
theorem norm_toDisc_le {w : ℂ} (hw : w.re ∈ Icc (0 : ℝ) 1) : ‖toDisc w‖ ≤ 1 := by
  have him := im_exp_nonneg hw
  rw [toDisc, norm_div, div_le_one (norm_pos_iff.2 (exp_add_I_ne_zero hw)),
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, sub_re, sub_im, add_re, add_im, I_re, I_im]
  nlinarith

/-- The two lines go to the circle. -/
theorem norm_toDisc_of_line {w : ℂ} (hw : w.re = 0 ∨ w.re = 1) : ‖toDisc w‖ = 1 := by
  have hmem : w.re ∈ Icc (0 : ℝ) 1 := by rcases hw with h | h <;> simp [h]
  have him : (exp (I * π * w)).im = 0 := by
    rw [exp_im]
    rcases hw with h | h <;> simp [h]
  rw [toDisc, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 (exp_add_I_ne_zero hmem)),
    Complex.norm_def, Complex.norm_def]
  congr 1
  simp [Complex.normSq_apply, him]

/-- The two ends are not taken. -/
theorem toDisc_ne {w : ℂ} (hw : w.re ∈ Icc (0 : ℝ) 1) : toDisc w ≠ 1 ∧ toDisc w ≠ -1 := by
  constructor <;> intro h <;> rw [toDisc, div_eq_iff (exp_add_I_ne_zero hw)] at h
  · have := congrArg Complex.im h
    simp at this
    linarith
  · exact exp_ne_zero (I * π * w) (by linear_combination h / 2)

/-- The map is injective on the strip. -/
theorem toDisc_inj {w w' : ℂ} (hw : w.re ∈ Icc (0 : ℝ) 1) (hw' : w'.re ∈ Icc (0 : ℝ) 1)
    (h : toDisc w = toDisc w') : w = w' := by
  rw [toDisc, toDisc, div_eq_div_iff (exp_add_I_ne_zero hw) (exp_add_I_ne_zero hw')] at h
  have h1 : exp (I * π * w) = exp (I * π * w') := by
    refine mul_left_cancel₀ I_ne_zero ?_
    linear_combination h / 2
  obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 h1
  have h2 : w = w' + 2 * m := by
    refine mul_left_cancel₀ (mul_ne_zero I_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)) ?_
    linear_combination hm
  have h3 : w.re = w'.re + 2 * m := by simpa using congrArg Complex.re h2
  have hlo : (-1 : ℤ) < m := by
    exact_mod_cast (show (-1 : ℝ) < m by linarith [hw.1, hw'.2])
  have hhi : m < 1 := by
    exact_mod_cast (show (m : ℝ) < 1 by linarith [hw.2, hw'.1])
  simp [h2, show m = 0 by omega]

/-- Far up in the strip the disc is near `-1`. -/
theorem tendsto_toDisc_atTop {α : Type*} {l : Filter α} {v : α → ℂ}
    (h : Tendsto (fun r => (v r).im) l atTop) : Tendsto (fun r => toDisc (v r)) l (𝓝 (-1)) := by
  have h1 : Tendsto (fun r => exp (I * π * v r)) l (𝓝 0) := by
    refine tendsto_exp_nhds_zero_iff.2 ?_
    refine Tendsto.congr (fun r => ?_) (h.const_mul_atTop_of_neg (neg_lt_zero.2 Real.pi_pos))
    simp
  have h2 : Tendsto (fun r => (exp (I * π * v r) - I) / (exp (I * π * v r) + I)) l
      (𝓝 ((0 - I) / (0 + I))) := (h1.sub_const I).div (h1.add_const I) (by simp)
  simp only [zero_sub, zero_add, neg_div, div_self I_ne_zero] at h2
  exact h2

/-- Far down in the strip the disc is near `1`. -/
theorem tendsto_toDisc_atBot {α : Type*} {l : Filter α} {v : α → ℂ}
    (h : Tendsto (fun r => (v r).im) l atBot) : Tendsto (fun r => toDisc (v r)) l (𝓝 1) := by
  have h1 : Tendsto (fun r => exp (-(I * π * v r))) l (𝓝 0) := by
    refine tendsto_exp_nhds_zero_iff.2 ?_
    refine Tendsto.congr (fun r => ?_) (h.const_mul_atBot Real.pi_pos)
    simp
  have h2 : Tendsto (fun r => (1 - I * exp (-(I * π * v r))) / (1 + I * exp (-(I * π * v r)))) l
      (𝓝 ((1 - I * 0) / (1 + I * 0))) :=
    ((h1.const_mul I).const_sub 1).div ((h1.const_mul I).const_add 1) (by simp)
  simp only [mul_zero, sub_zero, add_zero, div_one] at h2
  refine h2.congr fun r => ?_
  rw [toDisc, exp_neg]
  field_simp

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- On each component a map to the disc that is nowhere constant takes every value on the circle. -/
theorem _root_.DiscBranchedCover.IsDiscMap.exists_mem_component [CompactSpace X]
    [BorderedRiemannSurface X] {f : X → ℂ} (hf : IsDiscMap f) (hnc : IsNowhereConstant f) (q : X)
    {c : ℂ} (hc : ‖c‖ = 1) : ∃ r ∈ connectedComponent q, f r = c := by
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) X
  have hC : IsClopen (connectedComponent q) :=
    ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  obtain ⟨d, hd⟩ := hf.exists_degree_on hnc hC
  have h0 : 0 < (f ⁻¹' {f q} ∩ connectedComponent q).ncard :=
    (ncard_pos ((hf.finite_fibre hnc _).inter_of_left _)).2 ⟨q, rfl, mem_connectedComponent⟩
  have h1 := (hd c hc.le).2 fun r _ hr =>
    hf.isSimplePoint_of_mem_boundary hnc (hf.mem_boundary_of_norm_eq_one hnc (by rw [hr, hc]))
  obtain ⟨r, hr, hrq⟩ := (ncard_pos ((hf.finite_fibre hnc _).inter_of_left _)).1
    (h1 ▸ h0.trans_le (hd _ (hf.norm_le q)).1)
  exact ⟨r, hrq, hr⟩

/-- A map to the strip with punctures over the two ends, holomorphic inside and taking the
boundary to the lines; it may be constant on components. -/
structure IsProperStripMap (v : X → ℂ) (P Q : Set X) : Prop where
  /-- The punctures are finite in number. -/
  finite : (P ∪ Q).Finite
  /-- They are on the boundary. -/
  subset_boundary : P ∪ Q ⊆ (𝓡∂ 2).boundary X
  /-- The two ends are different. -/
  disjoint : Disjoint P Q
  /-- The map is continuous off the punctures. -/
  continuousOn : ContinuousOn v (P ∪ Q)ᶜ
  /-- It is holomorphic inside. -/
  holomorphic : ∀ e ∈ atlas (EuclideanHalfSpace 2) X,
    DifferentiableOn ℂ (v ∘ e.symm ∘ ofComplex) {z | 0 < z.im ∧ ofComplex z ∈ e.target}
  /-- It lies over the strip. -/
  strip : ∀ q ∉ P ∪ Q, (v q).re ∈ Icc (0 : ℝ) 1
  /-- The boundary lies over the two lines. -/
  boundary : ∀ q ∈ (𝓡∂ 2).boundary X, q ∉ P ∪ Q → (v q).re = 0 ∨ (v q).re = 1
  /-- It tends to the lower end at `P`. -/
  tendsto_bot : ∀ q ∈ P, Tendsto (fun r => (v r).im) (𝓝[≠] q) atBot
  /-- It tends to the upper end at `Q`. -/
  tendsto_top : ∀ q ∈ Q, Tendsto (fun r => (v r).im) (𝓝[≠] q) atTop

/-- Such a map that reaches the lower end on each component. -/
structure IsStripMap (v : X → ℂ) (P Q : Set X) : Prop where
  /-- The punctures are finite in number. -/
  finite : (P ∪ Q).Finite
  /-- They are on the boundary. -/
  subset_boundary : P ∪ Q ⊆ (𝓡∂ 2).boundary X
  /-- The two ends are different. -/
  disjoint : Disjoint P Q
  /-- The map is continuous off the punctures. -/
  continuousOn : ContinuousOn v (P ∪ Q)ᶜ
  /-- It is holomorphic inside. -/
  holomorphic : ∀ e ∈ atlas (EuclideanHalfSpace 2) X,
    DifferentiableOn ℂ (v ∘ e.symm ∘ ofComplex) {z | 0 < z.im ∧ ofComplex z ∈ e.target}
  /-- It lies over the strip. -/
  strip : ∀ q ∉ P ∪ Q, (v q).re ∈ Icc (0 : ℝ) 1
  /-- The boundary lies over the two lines. -/
  boundary : ∀ q ∈ (𝓡∂ 2).boundary X, q ∉ P ∪ Q → (v q).re = 0 ∨ (v q).re = 1
  /-- It tends to the lower end at `P`. -/
  tendsto_bot : ∀ q ∈ P, Tendsto (fun r => (v r).im) (𝓝[≠] q) atBot
  /-- It tends to the upper end at `Q`. -/
  tendsto_top : ∀ q ∈ Q, Tendsto (fun r => (v r).im) (𝓝[≠] q) atTop
  /-- Each component has a puncture at the lower end. -/
  meets : ∀ q, (connectedComponent q ∩ P).Nonempty

open Classical in
/-- The map completed by the ends of the strip, read in the disc. -/
def completion (v : X → ℂ) (P Q : Set X) (q : X) : ℂ :=
  if q ∈ P then 1 else if q ∈ Q then -1 else toDisc (v q)

namespace IsStripMap

variable {v : X → ℂ} {P Q : Set X}

omit [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- The completion at the lower end. -/
theorem completion_of_mem_bot {q : X} (hq : q ∈ P) : completion v P Q q = 1 := if_pos hq

/-- The completion off the punctures. -/
theorem completion_of_notMem {q : X} (hq : q ∉ P ∪ Q) : completion v P Q q = toDisc (v q) := by
  rw [completion, if_neg fun h => hq (.inl h), if_neg fun h => hq (.inr h)]

end IsStripMap

namespace IsProperStripMap

open IsStripMap (completion_of_mem_bot completion_of_notMem)

variable {v : X → ℂ} {P Q : Set X} (hv : IsProperStripMap v P Q)
include hv

/-- The completion at the upper end. -/
theorem completion_of_mem_top {q : X} (hq : q ∈ Q) : completion v P Q q = -1 := by
  rw [completion, if_neg (fun h => disjoint_left.1 hv.disjoint h hq), if_pos hq]

/-- Only the punctures at the lower end go to `1`. -/
theorem completion_eq_one_iff {q : X} : completion v P Q q = 1 ↔ q ∈ P := by
  refine ⟨fun h => ?_, completion_of_mem_bot⟩
  by_contra hP
  by_cases hQ : q ∈ Q
  · rw [hv.completion_of_mem_top hQ] at h
    norm_num at h
  · have hq : q ∉ P ∪ Q := fun h' => h'.elim hP hQ
    rw [completion_of_notMem hq] at h
    exact (toDisc_ne (hv.strip q hq)).1 h

/-- Only the punctures at the upper end go to `-1`. -/
theorem completion_eq_neg_one_iff {q : X} : completion v P Q q = -1 ↔ q ∈ Q := by
  refine ⟨fun h => ?_, hv.completion_of_mem_top⟩
  by_contra hQ
  by_cases hP : q ∈ P
  · rw [completion_of_mem_bot hP] at h
    norm_num at h
  · have hq : q ∉ P ∪ Q := fun h' => h'.elim hP hQ
    rw [completion_of_notMem hq] at h
    exact (toDisc_ne (hv.strip q hq)).2 h

/-- Over a point of the strip the completion has the fibre of the map. -/
theorem completion_fibre {w : ℂ} (hw : w.re ∈ Icc (0 : ℝ) 1) :
    completion v P Q ⁻¹' {toDisc w} = {q | q ∉ P ∪ Q ∧ v q = w} := by
  ext q
  simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq]
  refine ⟨fun h => ?_, fun h => by rw [completion_of_notMem h.1, h.2]⟩
  have hq : q ∉ P ∪ Q := by
    rintro (hP | hQ)
    · exact (toDisc_ne hw).1 (h.symm.trans (completion_of_mem_bot hP))
    · exact (toDisc_ne hw).2 (h.symm.trans (hv.completion_of_mem_top hQ))
  rw [completion_of_notMem hq] at h
  exact ⟨hq, toDisc_inj (hv.strip q hq) hw h⟩

variable [BorderedRiemannSurface X]

/-- The completion is continuous. -/
theorem continuous_completion : Continuous (completion v P Q) := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  have hopen : IsOpen (P ∪ Q)ᶜ := hv.finite.isClosed.isOpen_compl
  have hpunct : ∀ᶠ r in 𝓝[≠] q, r ∉ P ∪ Q :=
    hv.finite.eventually_cofinite_notMem.filter_mono (nhdsNE_le_cofinite q)
  by_cases hq : q ∈ P ∪ Q
  · rw [← continuousWithinAt_compl_self]
    rcases hq with hP | hQ
    · rw [ContinuousWithinAt, completion_of_mem_bot hP]
      refine (tendsto_toDisc_atBot (hv.tendsto_bot q hP)).congr' ?_
      filter_upwards [hpunct] with r hr
      exact (completion_of_notMem hr).symm
    · rw [ContinuousWithinAt, hv.completion_of_mem_top hQ]
      refine (tendsto_toDisc_atTop (hv.tendsto_top q hQ)).congr' ?_
      filter_upwards [hpunct] with r hr
      exact (completion_of_notMem hr).symm
  · have h1 : ContinuousAt toDisc (v q) := by
      refine ContinuousAt.div ?_ ?_ (exp_add_I_ne_zero (hv.strip q hq)) <;> fun_prop
    refine (h1.comp (hv.continuousOn.continuousAt (hopen.mem_nhds hq))).congr ?_
    filter_upwards [hopen.mem_nhds hq] with r hr
    exact (completion_of_notMem hr).symm

/-- The completion is a map to the closed disc, boundary to circle. -/
theorem isDiscMap : IsDiscMap (completion v P Q) where
  continuous := hv.continuous_completion
  holomorphic e he := by
    intro z hz
    have hnot : ∀ {w : ℂ}, 0 < w.im → ofComplex w ∈ e.target →
        e.symm (ofComplex w) ∉ P ∪ Q := fun {w} hi ht h => by
      have h1 := (coord_im_eq_zero_iff he (e.map_target ht)).2 (hv.subset_boundary h)
      rw [coord, e.right_inv ht, toComplex_ofComplex hi.le] at h1
      linarith
    have hd := hv.holomorphic e he z hz
    have h1 : DifferentiableAt ℂ toDisc (v (e.symm (ofComplex z))) := by
      refine DifferentiableAt.div ?_ ?_ (exp_add_I_ne_zero (hv.strip _ (hnot hz.1 hz.2))) <;>
        fun_prop
    exact (h1.comp_differentiableWithinAt (f := v ∘ e.symm ∘ ofComplex) z hd).congr
      (fun w hw => completion_of_notMem (hnot hw.1 hw.2)) (completion_of_notMem (hnot hz.1 hz.2))
  norm_le q := by
    by_cases hq : q ∈ P ∪ Q
    · rcases hq with h | h
      · simp [completion_of_mem_bot h]
      · simp [hv.completion_of_mem_top h]
    · rw [completion_of_notMem hq]
      exact norm_toDisc_le (hv.strip q hq)
  norm_boundary q hb := by
    by_cases hq : q ∈ P ∪ Q
    · rcases hq with h | h
      · simp [completion_of_mem_bot h]
      · simp [hv.completion_of_mem_top h]
    · rw [completion_of_notMem hq]
      exact norm_toDisc_of_line (hv.boundary q hb hq)

/-- If the map is constant on no component, then the completion is constant near no point. -/
theorem isNowhereConstant (h : ∀ q c, ∃ r ∈ connectedComponent q \ (P ∪ Q), v r ≠ c) :
    IsNowhereConstant (completion v P Q) := by
  refine hv.isDiscMap.isNowhereConstant fun q => ?_
  by_contra! hev
  obtain ⟨r, ⟨hr, hrP⟩, -⟩ := h q 0
  obtain ⟨s, ⟨hs, hsP⟩, hne⟩ := h q (v r)
  have heq := isPreconnected_connectedComponent.induction₂'
    (fun a b => completion v P Q a = completion v P Q b)
    (fun p hp => ((hev p hp).filter_mono nhdsWithin_le_nhds).mono fun _ e => ⟨e.symm, e⟩)
    (fun _ _ _ _ _ _ => Eq.trans) hs hr
  rw [completion_of_notMem hsP, completion_of_notMem hrP] at heq
  exact hne (toDisc_inj (hv.strip s hsP) (hv.strip r hrP) heq)

/-- **A map that is constant on no component** reaches the lower end on each of them. -/
theorem isStripMap [CompactSpace X]
    (h : ∀ q c, ∃ r ∈ connectedComponent q \ (P ∪ Q), v r ≠ c) : IsStripMap v P Q := by
  refine { hv with meets := fun q => ?_ }
  obtain ⟨r, hr, h1⟩ := hv.isDiscMap.exists_mem_component (hv.isNowhereConstant h) q norm_one
  exact ⟨r, hr, hv.completion_eq_one_iff.1 h1⟩

end IsProperStripMap

namespace IsStripMap

variable {v : X → ℂ} {P Q : Set X} (hv : IsStripMap v P Q)
include hv

/-- The map without the condition on the components. -/
theorem isProper : IsProperStripMap v P Q := { hv with }

/-- The completion at the upper end. -/
theorem completion_of_mem_top {q : X} (hq : q ∈ Q) : completion v P Q q = -1 :=
  hv.isProper.completion_of_mem_top hq

/-- Only the punctures at the lower end go to `1`. -/
theorem completion_eq_one_iff {q : X} : completion v P Q q = 1 ↔ q ∈ P :=
  hv.isProper.completion_eq_one_iff

/-- Only the punctures at the upper end go to `-1`. -/
theorem completion_eq_neg_one_iff {q : X} : completion v P Q q = -1 ↔ q ∈ Q :=
  hv.isProper.completion_eq_neg_one_iff

/-- Over a point of the strip the completion has the fibre of the map. -/
theorem completion_fibre {w : ℂ} (hw : w.re ∈ Icc (0 : ℝ) 1) :
    completion v P Q ⁻¹' {toDisc w} = {q | q ∉ P ∪ Q ∧ v q = w} :=
  hv.isProper.completion_fibre hw

variable [BorderedRiemannSurface X]

/-- The completion is continuous. -/
theorem continuous_completion : Continuous (completion v P Q) :=
  hv.isProper.continuous_completion

/-- The completion is a map to the closed disc, boundary to circle. -/
theorem isDiscMap : IsDiscMap (completion v P Q) :=
  hv.isProper.isDiscMap

omit [BorderedRiemannSurface X] hv in
/-- No point of a surface with boundary is isolated. -/
theorem neBot_punctured (q : X) : (𝓝[≠] q).NeBot := by
  set e := chartAt (EuclideanHalfSpace 2) q
  have hq : q ∈ e.source := mem_chart_source _ q
  refine mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_iff_nhds.2 fun N hN => ?_)
  obtain ⟨r, hr, h⟩ := exists_half_disc e hq hN
  have hz : coord e q + (r / 2 : ℝ) ∈ ball (coord e q) r := by
    rw [mem_ball_iff_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    linarith
  obtain ⟨hh, hN'⟩ := h _ hz (by simpa using coord_im_nonneg e q)
  refine ⟨_, hN', fun he => ?_⟩
  have := congrArg (coord e) (mem_singleton_iff.1 he)
  rw [coord_param e hh, add_eq_left, ofReal_eq_zero] at this
  linarith

omit [BorderedRiemannSurface X] hv in
/-- A map whose height tends to `-∞` at points of each component is constant on none. -/
theorem exists_ne_of_meets [T1Space X] (hfin : (P ∪ Q).Finite)
    (hbot : ∀ q ∈ P, Tendsto (fun r => (v r).im) (𝓝[≠] q) atBot)
    (hP : ∀ q, (connectedComponent q ∩ P).Nonempty) (q : X) (c : ℂ) :
    ∃ r ∈ connectedComponent q \ (P ∪ Q), v r ≠ c := by
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) X
  obtain ⟨p, hp, hpP⟩ := hP q
  have := neBot_punctured p
  obtain ⟨r, ⟨hr, hrP⟩, hrc⟩ := (((eventually_mem_set.2 (mem_nhdsWithin_of_mem_nhds
    (isOpen_connectedComponent.mem_nhds hp))).and (hfin.eventually_cofinite_notMem.filter_mono
      (nhdsNE_le_cofinite p))).and ((hbot p hpP).eventually_lt_atBot c.im)).exists
  exact ⟨r, ⟨hr, hrP⟩, fun h => hrc.ne (congrArg Complex.im h)⟩

/-- The completion is constant near no point. -/
theorem isNowhereConstant : IsNowhereConstant (completion v P Q) :=
  hv.isProper.isNowhereConstant (exists_ne_of_meets hv.finite hv.tendsto_bot hv.meets)

variable [CompactSpace X]

/-- Each component has a puncture at the upper end, too. -/
theorem meets_top (q : X) : (connectedComponent q ∩ Q).Nonempty := by
  obtain ⟨r, hr, h1⟩ := hv.isDiscMap.exists_mem_component hv.isNowhereConstant q
    (c := -1) (by simp)
  exact ⟨r, hr, hv.completion_eq_neg_one_iff.1 h1⟩

/-- **The degree of a map to the strip.** There are as many punctures at each end as points over
each point of the two lines and over all but finitely many points of the strip, and no point of
the strip has more preimages. -/
theorem exists_degree :
    ∃ d : ℕ, P.ncard = d ∧ Q.ncard = d ∧
      (∀ w : ℂ, w.re ∈ Icc (0 : ℝ) 1 → {q | q ∉ P ∪ Q ∧ v q = w}.Finite ∧
        {q | q ∉ P ∪ Q ∧ v q = w}.ncard ≤ d) ∧
      (∀ w : ℂ, w.re = 0 ∨ w.re = 1 → {q | q ∉ P ∪ Q ∧ v q = w}.ncard = d) ∧
      ∃ B : Set ℂ, B.Finite ∧ ∀ w : ℂ, w.re ∈ Icc (0 : ℝ) 1 → w ∉ B →
        {q | q ∉ P ∪ Q ∧ v q = w}.ncard = d := by
  have hf := hv.isDiscMap
  have hnc := hv.isNowhereConstant
  obtain ⟨d, hd⟩ := hf.exists_degree hnc
  have hcirc : ∀ c : ℂ, ‖c‖ = 1 → (completion v P Q ⁻¹' {c}).ncard = d := fun c hc =>
    (hd c hc.le).2 fun q hq =>
      hf.isSimplePoint_of_mem_boundary hnc (hf.mem_boundary_of_norm_eq_one hnc (by rw [hq, hc]))
  refine ⟨d, ?_, ?_, fun w hw => ?_, fun w hw => ?_, ?_⟩
  · rw [← hcirc 1 norm_one]
    exact congrArg Set.ncard (Set.ext fun q => hv.completion_eq_one_iff.symm)
  · rw [← hcirc (-1) (by simp)]
    exact congrArg Set.ncard (Set.ext fun q => hv.completion_eq_neg_one_iff.symm)
  · rw [← hv.completion_fibre hw]
    exact ⟨hf.finite_fibre hnc _, (hd _ (norm_toDisc_le hw)).1⟩
  · rw [← hv.completion_fibre (by rcases hw with h | h <;> simp [h])]
    exact hcirc _ (norm_toDisc_of_line hw)
  · refine ⟨v '' {q | ¬ IsSimplePoint (completion v P Q) q},
      (hf.finite_not_isSimplePoint hnc).image v, fun w hw hwB => ?_⟩
    rw [← hv.completion_fibre hw]
    refine (hd _ (norm_toDisc_le hw)).2 fun q hq => ?_
    by_contra hns
    have := (hv.completion_fibre hw).subset hq
    exact hwB ⟨q, hns, this.2⟩

omit [CompactSpace X]

/-- Inside, the map lies over the open strip. -/
theorem re_mem_Ioo {q : X} (hq : q ∉ (𝓡∂ 2).boundary X) : (v q).re ∈ Ioo (0 : ℝ) 1 := by
  have hq' : q ∉ P ∪ Q := fun h => hq (hv.subset_boundary h)
  have h := hv.strip q hq'
  refine ⟨h.1.lt_of_ne fun h0 => hq ?_, h.2.lt_of_ne fun h1 => hq ?_⟩ <;>
    refine hv.isDiscMap.mem_boundary_of_norm_eq_one hv.isNowhereConstant ?_ <;>
    rw [completion_of_notMem hq']
  · exact norm_toDisc_of_line (.inl h0.symm)
  · exact norm_toDisc_of_line (.inr h1)

/-- Near a puncture at the lower end the map is injective and takes every point far down. -/
theorem exists_injOn_bot {q : X} (hq : q ∈ P) {N : Set X} (hN : N ∈ 𝓝 q) :
    ∃ U ⊆ N, IsOpen U ∧ q ∈ U ∧ InjOn v (U \ {q}) ∧
      ∃ R : ℝ, ∀ w : ℂ, w.re ∈ Icc (0 : ℝ) 1 → w.im < R →
        ∃ p ∈ U \ {q}, p ∉ P ∪ Q ∧ v p = w := by
  obtain ⟨N', hN'sub, hN'o, hqN'⟩ := _root_.mem_nhds_iff.1 (inter_mem hN
    ((hv.finite.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
      (fun h : q ∈ (P ∪ Q) \ {q} => h.2 rfl)))
  obtain ⟨U, hU, hUo, hqU, hinj, hev⟩ := hv.isDiscMap.exists_injOn_of_mem_boundary
    hv.isNowhereConstant (hv.subset_boundary (.inl hq)) (hN'o.mem_nhds hqN')
  have hclean : ∀ p ∈ U \ {q}, p ∉ P ∪ Q := fun p hp h => (hN'sub (hU hp.1)).2 ⟨h, hp.2⟩
  refine ⟨U, fun p hp => (hN'sub (hU hp)).1, hUo, hqU, fun a ha b hb h => hinj ha.1 hb.1 ?_, ?_⟩
  · rw [completion_of_notMem (hclean a ha), completion_of_notMem (hclean b hb), h]
  · rw [completion_of_mem_bot hq] at hev
    have ht : Tendsto toDisc (comap Complex.im atBot) (𝓝 1) :=
      tendsto_toDisc_atBot (v := id) tendsto_comap
    obtain ⟨s, hs, hs'⟩ := mem_comap.1 (ht.eventually hev)
    obtain ⟨R, hR⟩ := mem_atBot_sets.1 hs
    refine ⟨R, fun w hw hwR => ?_⟩
    obtain ⟨p, hp, hpw⟩ := hs' (hR _ hwR.le) (norm_toDisc_le hw)
    have := (hv.completion_fibre hw).subset hpw
    exact ⟨p, ⟨hp, fun h => this.1 (.inl ((mem_singleton_iff.1 h).symm ▸ hq))⟩, this.1, this.2⟩

/-- Near a puncture at the upper end the map is injective and takes every point far up. -/
theorem exists_injOn_top {q : X} (hq : q ∈ Q) {N : Set X} (hN : N ∈ 𝓝 q) :
    ∃ U ⊆ N, IsOpen U ∧ q ∈ U ∧ InjOn v (U \ {q}) ∧
      ∃ R : ℝ, ∀ w : ℂ, w.re ∈ Icc (0 : ℝ) 1 → R < w.im →
        ∃ p ∈ U \ {q}, p ∉ P ∪ Q ∧ v p = w := by
  obtain ⟨N', hN'sub, hN'o, hqN'⟩ := _root_.mem_nhds_iff.1 (inter_mem hN
    ((hv.finite.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
      (fun h : q ∈ (P ∪ Q) \ {q} => h.2 rfl)))
  obtain ⟨U, hU, hUo, hqU, hinj, hev⟩ := hv.isDiscMap.exists_injOn_of_mem_boundary
    hv.isNowhereConstant (hv.subset_boundary (.inr hq)) (hN'o.mem_nhds hqN')
  have hclean : ∀ p ∈ U \ {q}, p ∉ P ∪ Q := fun p hp h => (hN'sub (hU hp.1)).2 ⟨h, hp.2⟩
  refine ⟨U, fun p hp => (hN'sub (hU hp)).1, hUo, hqU, fun a ha b hb h => hinj ha.1 hb.1 ?_, ?_⟩
  · rw [completion_of_notMem (hclean a ha), completion_of_notMem (hclean b hb), h]
  · rw [hv.completion_of_mem_top hq] at hev
    have ht : Tendsto toDisc (comap Complex.im atTop) (𝓝 (-1)) :=
      tendsto_toDisc_atTop (v := id) tendsto_comap
    obtain ⟨s, hs, hs'⟩ := mem_comap.1 (ht.eventually hev)
    obtain ⟨R, hR⟩ := mem_atTop_sets.1 hs
    refine ⟨R, fun w hw hwR => ?_⟩
    obtain ⟨p, hp, hpw⟩ := hs' (hR _ hwR.le) (norm_toDisc_le hw)
    have := (hv.completion_fibre hw).subset hpw
    exact ⟨p, ⟨hp, fun h => this.1 (.inr ((mem_singleton_iff.1 h).symm ▸ hq))⟩, this.1, this.2⟩

/-- **The reflection at a boundary point.** In a coordinate the map extends holomorphically across
the boundary, with derivative pointing along the line, upwards over `1` and downwards over `0`. -/
theorem exists_boundary_extension {e : OpenPartialHomeomorph X _}
    (he : e ∈ atlas (EuclideanHalfSpace 2) X) {q : X} (hq : q ∈ e.source)
    (hb : q ∈ (𝓡∂ 2).boundary X) (hq' : q ∉ P ∪ Q) :
    ∃ r > 0, ∃ V : ℂ → ℂ, ∃ a : ℝ, 0 < a ∧ DifferentiableOn ℂ V (ball (coord e q) r) ∧
      (∀ z ∈ ball (coord e q) r, 0 ≤ z.im →
        z ∈ half e ∧ param e z ∉ P ∪ Q ∧ V z = v (param e z)) ∧
      HasDerivAt V ((((2 * (v q).re - 1) * a : ℝ) : ℂ) * I) (coord e q) := by
  set b := (v q).re with hbdef
  have hb01 : b = 0 ∨ b = 1 := hv.boundary q hb hq'
  set σ : ℝ := 2 * b - 1 with hσ
  have hσ2 : σ * σ = 1 := by rcases hb01 with h | h <;> rw [hσ, h] <;> norm_num
  set x := coord e q with hxdef
  have hx : x.im = 0 := (coord_im_eq_zero_iff he hq).2 hb
  have hopen : IsOpen (P ∪ Q)ᶜ := hv.finite.isClosed.isOpen_compl
  have hcv := hv.continuousOn.continuousAt (hopen.mem_nhds hq')
  have hN : {p | p ∉ P ∪ Q ∧ |(v p).re - b| < 1} ∈ 𝓝 q :=
    inter_mem (hopen.mem_nhds hq') (((continuous_re.continuousAt.comp hcv).sub
      continuousAt_const).abs.eventually_lt continuousAt_const (by simp))
  obtain ⟨r, hr, h⟩ := exists_half_disc e hq hN
  -- the coordinate of the strip with the line through the point on the real axis
  set g : ℂ → ℂ := fun z => -((σ : ℂ) * I) * (v (param e z) - b) with hg
  have hgim : ∀ z, (g z).im = -σ * ((v (param e z)).re - b) := fun z => by simp [hg]
  have hsym : ∀ z ∈ ball x r, conj z ∈ ball x r := fun z hz => by
    rw [mem_ball_iff_norm] at hz ⊢
    rwa [← conj_eq_iff_im.2 hx, ← map_sub, norm_conj]
  have hgc : ContinuousOn g (ball x r ∩ {z | 0 ≤ z.im}) := fun z hz => by
    obtain ⟨hzh, hzp, -⟩ := h z hz.1 hz.2
    have h1 : ContinuousAt (fun z => v (param e z)) z :=
      (hv.continuousOn.continuousAt (hopen.mem_nhds hzp)).comp
        ((continuousOn_param e).continuousAt ((isOpen_preimage_target e).mem_nhds hzh.2))
    exact (continuousAt_const.mul (h1.sub continuousAt_const)).continuousWithinAt
  have hgd : ∀ z ∈ ball x r, 0 < z.im → DifferentiableAt ℂ g z := fun z hz hi => by
    have h1 : DifferentiableAt ℂ (fun z => v (param e z)) z :=
      (hv.holomorphic e he).differentiableAt (((isOpen_lt continuous_const continuous_im).inter
        (isOpen_preimage_target e)).mem_nhds ⟨hi, (h z hz hi.le).1.2⟩)
    exact (h1.sub_const _).const_mul _
  have hgr : ∀ z ∈ ball x r, z.im = 0 → (g z).im = 0 := fun z hz hi => by
    obtain ⟨hzh, hzp, hzb⟩ := h z hz hi.ge
    have hbz : param e z ∈ (𝓡∂ 2).boundary X :=
      (coord_im_eq_zero_iff he (param_mem_source e hzh)).1 (by rw [coord_param e hzh]; exact hi)
    have h2 : (v (param e z)).re = b := by
      rcases hv.boundary _ hbz hzp with h1 | h1 <;> rcases hb01 with h2 | h2 <;>
        simp only [h1, h2] at hzb ⊢ <;> norm_num at hzb
    rw [hgim, h2, sub_self, mul_zero]
  obtain ⟨F, hF, hFg, hFc⟩ :=
    RealLineReflection.exists_symmetric_extension isOpen_ball hsym hgc hgd hgr
  set V : ℂ → ℂ := fun z => b + (σ : ℂ) * I * F z with hV
  have hσc : (σ : ℂ) * σ = 1 := by exact_mod_cast hσ2
  have hVv : ∀ z ∈ ball x r, 0 ≤ z.im → V z = v (param e z) := fun z hz hi => by
    show (b : ℂ) + σ * I * F z = _
    rw [hFg ⟨hz, hi⟩, hg]
    linear_combination (v (param e z) - b) * hσc - (σ : ℂ) * σ * (v (param e z) - b) * I_sq
  have hFa : AnalyticAt ℂ F x := hF.analyticAt (ball_mem_nhds x hr)
  have hxr : x = ((x.re : ℝ) : ℂ) := Complex.ext rfl (by simp [hx])
  have hne : ¬ ∀ᶠ z in 𝓝 x, F z = F x := fun hev => hv.isNowhereConstant q <| by
    have hcs := (continuousOn_coord e).continuousAt (e.open_source.mem_nhds hq)
    filter_upwards [hcs.eventually hev, e.open_source.mem_nhds hq,
      hcs.eventually (ball_mem_nhds x hr), hopen.mem_nhds hq'] with s hs hss hsb hsp
    have h1 := hVv _ hsb (coord_im_nonneg e s)
    have h2 := hVv x (mem_ball_self hr) hx.ge
    simp only [hV] at h1 h2
    rw [hs, h2, param_coord e hss, param_coord e hq] at h1
    rw [completion_of_notMem hsp, completion_of_notMem hq', h1]
  obtain ⟨a, ha, hd⟩ := RealLineReflection.deriv_pos_of_mapsTo (x := x.re)
    (by rw [← hxr]; exact hFa)
    (by rw [← hxr, hFg ⟨mem_ball_self hr, hx.ge⟩]; exact hgr x (mem_ball_self hr) hx)
    (by
      rw [← hxr]
      filter_upwards [ball_mem_nhds x hr] with z hz hi
      rw [hFg ⟨hz, hi⟩, hgim]
      obtain ⟨-, hzp, -⟩ := h z hz hi
      have := hv.strip _ hzp
      rcases hb01 with h1 | h1 <;> rw [hσ, h1] <;> linarith [this.1, this.2])
    (by rwa [← hxr])
  rw [← hxr] at hd
  refine ⟨r, hr, V, a, ha, (hF.const_mul _).const_add _,
    fun z hz hi => ⟨(h z hz hi).1, (h z hz hi).2.1, hVv z hz hi⟩, ?_⟩
  have hd' := (hd.const_mul ((σ : ℂ) * I)).const_add (b : ℂ)
  rwa [show ((σ : ℂ) * I) * (a : ℂ) = ((σ * a : ℝ) : ℂ) * I by push_cast; ring] at hd'

/-- **Monotone heights.** Along the boundary near a point that is no puncture the height is
strictly increasing over the line `1` and strictly decreasing over the line `0`, for the
orientation with the surface on the left. -/
theorem exists_strictMonoOn_boundary {e : OpenPartialHomeomorph X _}
    (he : e ∈ atlas (EuclideanHalfSpace 2) X) {q : X} (hq : q ∈ e.source)
    (hb : q ∈ (𝓡∂ 2).boundary X) (hq' : q ∉ P ∪ Q) :
    ∃ δ > 0, StrictMonoOn
      (fun t : ℝ => (2 * (v q).re - 1) * (v (param e (coord e q + t))).im) (Ioo (-δ) δ) := by
  obtain ⟨r, hr, V, a, ha, hVd, hVv, hd⟩ := hv.exists_boundary_extension he hq hb hq'
  set σ : ℝ := 2 * (v q).re - 1 with hσ
  have hσ0 : σ * σ = 1 := by
    rcases hv.boundary q hb hq' with h | h <;> rw [hσ, h] <;> norm_num
  set x := coord e q with hxdef
  have hx : x.im = 0 := (coord_im_eq_zero_iff he hq).2 hb
  have hVa : AnalyticAt ℂ V x := hVd.analyticAt (ball_mem_nhds x hr)
  have hev : ∀ᶠ z in 𝓝 x, 0 < σ * (deriv V z).im := by
    refine (continuousAt_const.mul
      (continuous_im.continuousAt.comp hVa.deriv.continuousAt)).eventually_const_lt ?_
    show 0 < σ * (deriv V x).im
    rw [hd.deriv]
    simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, add_zero, mul_one]
    nlinarith
  obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhds_iff.1 (inter_mem (ball_mem_nhds x hr) hev)
  have hmem : ∀ t ∈ Ioo (-δ) δ, x + (t : ℂ) ∈ ball x δ := fun t ht => by
    rw [mem_ball_iff_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
    exact abs_lt.2 ht
  refine ⟨δ, hδ, StrictMonoOn.congr (f₁ := fun t : ℝ => σ * (V (x + t)).im) ?_ fun t ht => ?_⟩
  · have hder : ∀ t ∈ Ioo (-δ) δ, HasDerivAt (fun t : ℝ => σ * (V (x + t)).im)
        (σ * (deriv V (x + t)).im) t := fun t ht => by
      have h1 : HasDerivAt V (deriv V (x + t)) (x + t) :=
        (hVd.differentiableAt (isOpen_ball.mem_nhds (hδ' (hmem t ht)).1)).hasDerivAt
      exact ((imCLM.hasFDerivAt.comp_hasDerivAt t
        ((h1.comp_const_add x t).comp_ofReal))).const_mul σ
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun t ht => (hder t ht).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Ioo] at ht
    rw [(hder t ht).deriv]
    exact (hδ' (hmem t ht)).2
  · show σ * (V (x + t)).im = σ * (v (param e (x + t))).im
    rw [(hVv _ (hδ' (hmem t ht)).1 (by simp [hx])).2.2]

end IsStripMap

end StripCover
