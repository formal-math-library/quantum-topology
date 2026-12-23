/-
Families of functions on a four-manifold which give birth to a pair of handles.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Birth.FourModel
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Birth.Scaling
import Canon.Lemmas.Links5.Proofs.Cerf.MovingLevels

/-!
# Families of functions which give birth to a pair

In a chart the functions are `a (q₀³ / 3 + (1 - 2 s) q₀ - q₁² + q₂² + q₃²)`, and zero is a regular
value but for the birth at `s = 1 / 2`.  Smaller charts and shorter times give such a family again.
When the chart is large, the last function can be replaced by one that differs from the first in the
chart only.

## Main definitions

* `Links5.Cerf.IsBirthFamily`: these families.

## Main results

* `Links5.Cerf.IsBirthFamily.exists_rescale`: smaller charts and shorter times.
* `Links5.Cerf.IsBirthFamily.eqvGen_isProofIsotopy_inner`: the change in the chart only.
-/

open Set Filter Function Metric Manifold HandleCalculus HandleCalculus.Cerf
open HandleCalculus.BirthModel Canon
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Links5.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))} {a : ℝ}
  {f : ℝ → M → ℝ} {m : ℕ}

/-- The family `f s`, `s ∈ [0, 1]`, gives birth to a pair of critical points of the indices one and
two at the centre of the chart `φ` at the time `s = 1 / 2`, and zero is otherwise regular. -/
structure IsBirthFamily (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))) (a : ℝ)
    (f : ℝ → M → ℝ) : Prop where
  /-- The chart is smooth. -/
  mem_atlas : φ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M
  /-- The chart has a centre. -/
  zero_mem : 0 ∈ φ.target
  /-- The scale is positive. -/
  pos : 0 < a
  /-- The family is smooth. -/
  contMDiffOn : ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun p : M × ℝ => f p.2 p.1)
    (univ ×ˢ Icc (0 : ℝ) 1)
  /-- The functions in the chart. -/
  apply_symm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ φ.target,
    f s (φ.symm q) = a * (birthFlat q - 2 * s * q 0)
  /-- Zero is regular elsewhere. -/
  eq_center : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, f s x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (f s) x = 0 →
    x = φ.symm 0

omit [IsManifold (𝓡 4) ∞ M] in
/-- At a critical point the derivative vanishes in every chart. -/
theorem hasFDerivAt_symm_of_mfderiv_eq_zero (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M)
    {q : EuclideanSpace ℝ (Fin 4)} (hq : q ∈ φ.target) {h : M → ℝ}
    (hh : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) h (φ.symm q))
    (h0 : mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h (φ.symm q) = 0) :
    HasFDerivAt (fun q => h (φ.symm q)) (0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) q := by
  have hs := ((contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt
    (φ.open_target.mem_nhds hq)).mdifferentiableAt (by simp)
  have h1 := HasMFDerivAt.comp (g := h) (f := φ.symm) q hh.hasMFDerivAt hs.hasMFDerivAt
  rw [h0] at h1
  exact (h1.hasFDerivAt).congr_fderiv (ContinuousLinearMap.zero_comp _)

/-- The time which is one near the centre of a chart and zero outside it. -/
def innerTime (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))) : M → ℝ :=
  φ.source.indicator fun x => birthCutoff (φ x)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] in
/-- The times are in the unit interval. -/
theorem innerTime_mem_Icc (x : M) : innerTime φ x ∈ Icc (0 : ℝ) 1 := by
  by_cases hx : x ∈ φ.source
  · rw [innerTime, indicator_of_mem hx]
    exact cutoff_mem_Icc _
  · rw [innerTime, indicator_of_notMem hx]
    exact left_mem_Icc.2 zero_le_one

omit [IsManifold (𝓡 4) ∞ M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] in
/-- The time in the chart. -/
theorem innerTime_symm {q : EuclideanSpace ℝ (Fin 4)} (hq : q ∈ φ.target) :
    innerTime φ (φ.symm q) = birthCutoff q := by
  rw [innerTime, indicator_of_mem (φ.map_target hq), φ.right_inv hq]

omit [IsManifold (𝓡 4) ∞ M] in
/-- The time is smooth. -/
theorem contMDiff_innerTime [T2Space M] (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M)
    (hball : closedBall 0 46 ⊆ φ.target) : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (innerTime φ) :=
  (contMDiff_indicator_chart (n := 3) hφ (X := fun p => birthCutoff p.2)
    ((contDiff_cutoff (n := 3)).comp contDiff_snd).contDiffOn (isCompact_closedBall 0 46) hball
    fun _ p _ hp => cutoff_eq_zero (n := 3) (by
      rw [mem_closedBall_zero_iff, not_le] at hp
      nlinarith)).comp ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)

/-- A time between `u` and one is in the unit interval. -/
theorem add_one_sub_mul_mem {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    u + (1 - u) * v ∈ Icc (0 : ℝ) 1 :=
  ⟨add_nonneg hu.1 (mul_nonneg (sub_nonneg.2 hu.2) hv.1), by
    linarith [mul_le_mul_of_nonneg_left hv.2 (sub_nonneg.2 hu.2)]⟩

namespace IsBirthFamily

variable (h : IsBirthFamily φ a f)
include h

omit [IsManifold (𝓡 4) ∞ M] in
/-- Smooth changes of the time. -/
theorem contMDiff_comp {σ : ℝ × M → ℝ} (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ σ)
    (h01 : ∀ q, σ q ∈ Icc (0 : ℝ) 1) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => f (σ q) q.2 :=
  h.contMDiffOn.comp_contMDiff (contMDiff_snd.prodMk hσ) fun q => ⟨trivial, h01 q⟩

omit [IsManifold (𝓡 4) ∞ M] in
/-- The members are smooth. -/
theorem contMDiff {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (f s) :=
  (h.contMDiff_comp (σ := fun _ => s) contMDiff_const fun _ => hs).comp
    ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)

omit [IsManifold (𝓡 4) ∞ M] in
/-- Before and after the birth zero is a regular value. -/
theorem mfderiv_ne_zero {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s ≠ 1 / 2) {x : M}
    (hx : f s x = 0) : mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (f s) x ≠ 0 := fun h0 => by
  obtain rfl := h.eq_center s hs x hx h0
  have h1 := (hasFDerivAt_symm_of_mfderiv_eq_zero h.mem_atlas h.zero_mem
    ((h.contMDiff hs).mdifferentiableAt (by simp)) h0).congr_of_eventuallyEq
      (eventually_of_mem (φ.open_target.mem_nhds h.zero_mem)
        fun q hq => (h.apply_symm s hs q hq).symm)
  -- along the first axis the slope is not zero
  have h2 : HasDerivAt (fun t : ℝ => t • EuclideanSpace.single (0 : Fin 4) (1 : ℝ))
      (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).smul_const _).congr_deriv (one_smul _ _)
  have h3 := h1.comp_hasDerivAt_of_eq (0 : ℝ) h2 (zero_smul _ _).symm
  have h4 : HasDerivAt (fun t : ℝ => a * (t ^ 3 / 3 + t - 2 * s * t)) (a * (1 - 2 * s)) 0 := by
    have := ((((hasDerivAt_pow 3 (0 : ℝ)).div_const 3).add (hasDerivAt_id (0 : ℝ))).sub
      ((hasDerivAt_id (0 : ℝ)).const_mul (2 * s))).const_mul a
    exact this.congr_deriv (by simp)
  have h5 := h3.unique (h4.congr_of_eventuallyEq (Eventually.of_forall fun t => by
    simp [birthFlat]))
  have h6 : (1 : ℝ) - 2 * s = 0 :=
    (mul_eq_zero.1 (h5.symm.trans (zero_apply _))).resolve_left h.pos.ne'
  exact hs' (by linarith)

/-- Smaller charts and shorter times about the birth give such a family again. -/
theorem rescale {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) :
    IsBirthFamily (φ.transHomeomorph (scaleHomeomorph hd.ne')) (a * d ^ 6)
      fun t => f ((1 - d ^ 4) / 2 + d ^ 4 * t) := by
  have hd4 : 0 < d ^ 4 := by positivity
  have hd4' : d ^ 4 ≤ 1 := pow_le_one₀ hd.le hd1
  have hI : ∀ t ∈ Icc (0 : ℝ) 1, (1 - d ^ 4) / 2 + d ^ 4 * t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by nlinarith [mul_nonneg hd4.le ht.1], by nlinarith [mul_le_mul_of_nonneg_left ht.2 hd4.le]⟩
  have h0 : (φ.transHomeomorph (scaleHomeomorph hd.ne')).symm 0 = φ.symm 0 :=
    congrArg φ.symm (map_zero (scale (n := 3) d))
  refine ⟨transHomeomorph_mem_maximalAtlas_of_contDiff h.mem_atlas _ (scale d⁻¹).contDiff
    (scale d).contDiff, ?_, by have := h.pos; positivity, ?_, fun t ht q hq => ?_,
    fun t ht x hx hx' => (h.eq_center _ (hI t ht) x hx hx').trans h0.symm⟩
  · show scale (n := 3) d 0 ∈ φ.target
    rw [map_zero]
    exact h.zero_mem
  · exact h.contMDiffOn.comp (contMDiffOn_fst.prodMk (ContDiff.contMDiff (f := fun t : ℝ =>
      (1 - d ^ 4) / 2 + d ^ 4 * t) (by fun_prop) |>.comp_contMDiffOn contMDiffOn_snd))
      fun p hp => ⟨trivial, hI _ hp.2⟩
  · refine (h.apply_symm _ (hI t ht) (scale d q) hq).trans ?_
    have h1 : ∀ i : Fin 3, scale d q i.succ = d ^ 3 * q i.succ := fun i => rfl
    have h2 : scale d q 0 = d ^ 2 * q 0 := rfl
    have h3 := h1 0
    have h4 := h1 1
    have h5 := h1 2
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.isValue] at h3 h4
    have h5' : scale d q 3 = d ^ 3 * q 3 := h5
    simp only [birthFlat, h2, h3, h4, h5']
    ring

variable [T2Space M]

omit [IsManifold (𝓡 4) ∞ M] in
/-- Functions at times which depend on the point: `m` outside the chart, one near its centre. -/
theorem contMDiff_inner (hball : closedBall 0 46 ⊆ φ.target) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχI : ∀ u, χ u ∈ Icc (0 : ℝ) 1) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞
      fun z : ℝ × M => f (χ z.1 + (1 - χ z.1) * innerTime φ z.2) z.2 := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ fun z : ℝ × M => χ z.1 :=
    hχ.contMDiff.comp contMDiff_fst
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ fun z : ℝ × M => innerTime φ z.2 :=
    (contMDiff_innerTime h.mem_atlas hball).comp contMDiff_snd
  exact h.contMDiff_comp (h1.add ((contMDiff_const.sub h1).mul h2)) fun z =>
    add_one_sub_mul_mem (hχI z.1) (innerTime_mem_Icc z.2)

omit [IsManifold (𝓡 4) ∞ M] in
/-- Zero is a regular value of these functions. -/
theorem mfderiv_inner_ne_zero (hball : closedBall 0 46 ⊆ φ.target) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) {x : M} (hx : f (u + (1 - u) * innerTime φ x) x = 0) :
    mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (fun y => f (u + (1 - u) * innerTime φ y) y) x ≠ 0 := fun h0 => by
  have hσI : ∀ y, u + (1 - u) * innerTime φ y ∈ Icc (0 : ℝ) 1 := fun y =>
    add_one_sub_mul_mem hu (innerTime_mem_Icc y)
  have hs : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ fun y => f (u + (1 - u) * innerTime φ y) y :=
    (h.contMDiff_inner hball (χ := fun _ => u) contDiff_const fun _ => hu).comp
      ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)
  by_cases hxs : x ∈ φ.source
  · have hin : ∀ q ∈ φ.target, f (u + (1 - u) * innerTime φ (φ.symm q)) (φ.symm q) =
        a * height (morseSign 1) u q := fun q hq => by
      rw [h.apply_symm _ (hσI _) q hq, ← flat_morseSign_one]
      simp only [innerTime_symm hq, height, coeff, flat]
      rw [show cutoff q = birthCutoff q from rfl]
      ring
    obtain ⟨q, hq, rfl⟩ : ∃ q ∈ φ.target, φ.symm q = x :=
      ⟨φ x, φ.map_source hxs, φ.left_inv hxs⟩
    have h1 := (hasFDerivAt_symm_of_mfderiv_eq_zero h.mem_atlas hq
      (hs.mdifferentiableAt (by simp)) h0).congr_of_eventuallyEq
        (eventually_of_mem (φ.open_target.mem_nhds hq) fun q hq => (hin q hq).symm)
    have h2 : fderiv ℝ (height (morseSign (n := 3) 1) u) q = 0 := by
      have := (((contDiff_height (n := 3) (morseSign 1) u).differentiable
        (by simp) q).hasFDerivAt.const_mul a).unique h1
      exact (smul_eq_zero.1 this).resolve_left h.pos.ne'
    have h3 : ∃ v : ℝ, v ^ 2 = 1 ∧ q = axisPoint 3 v := by
      by_contra! hne
      have := fderiv_height_field_pos (n := 3) (morseSign_sq 1) hu (hne 1 (by norm_num))
        (hne (-1) (by norm_num))
      simp [h2] at this
    obtain ⟨v, hv, rfl⟩ := h3
    rw [hin _ hq, mul_eq_zero, or_iff_right h.pos.ne'] at hx
    have hn : ‖axisPoint 3 v‖ ^ 2 = 1 := by
      rw [norm_sq_eq]
      simp [transSq, hv]
    have hv0 : v * (1 / 3 - 1) = 0 := by
      rw [height, coeff, cutoff_eq_one (by rw [hn]; norm_num), axisPoint_apply_zero] at hx
      simp only [transForm, axisPoint_apply_succ] at hx
      simp at hx
      linear_combination hx - v / 3 * hv
    rcases mul_eq_zero.1 hv0 with h4 | h4
    · simp [h4] at hv
    · norm_num at h4
  · have hcl : IsClosed (φ.symm '' closedBall 0 46) :=
      ((isCompact_closedBall _ _).image_of_continuousOn
        (φ.continuousOn_symm.mono hball)).isClosed
    have hev : (fun y => f (u + (1 - u) * innerTime φ y) y) =ᶠ[𝓝 x] f u := by
      have hxc : x ∉ φ.symm '' closedBall 0 46 := by
        rintro ⟨q, hq, rfl⟩
        exact hxs (φ.map_target (hball hq))
      filter_upwards [hcl.isOpen_compl.mem_nhds hxc] with y hy
      have : innerTime φ y = 0 := by
        by_cases hys : y ∈ φ.source
        · rw [innerTime, indicator_of_mem hys]
          refine cutoff_eq_zero (n := 3) ?_
          have : ¬‖φ y‖ ≤ 46 := fun hle =>
            hy ⟨φ y, mem_closedBall_zero_iff.2 hle, φ.left_inv hys⟩
          rw [not_le] at this
          nlinarith
        · rw [innerTime, indicator_of_notMem hys]
      simp only [this, mul_zero, add_zero]
    rw [hev.mfderiv_eq] at h0
    exact hxs (h.eq_center _ hu x (hev.self_of_nhds.symm.trans hx) h0 ▸
      φ.map_target h.zero_mem)

variable [CompactSpace M]

/-- **The last function can be replaced by one which differs from the first in the chart only.** -/
theorem eqvGen_isProofIsotopy_inner (hball : closedBall 0 46 ⊆ φ.target)
    {T : Fin m → ℝ × ℂ → M} (hT : IsTubeSystem univ T)
    (hTf : ∀ i p, (∀ s ∈ Icc (0 : ℝ) 1, f s (T i p) = 0) ∨
      innerTime φ (T i p) = 1 ∧ f 1 (T i p) = 0) :
    Relation.EqvGen IsProofIsotopy ⟨fun x => f (innerTime φ x) x, m, T⟩ ⟨f 1, m, T⟩ := by
  have hχI : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have key := eqvGen_isProofIsotopy_of_family
    (h.contMDiff_inner hball Real.smoothTransition.contDiff hχI)
    (fun u x hx => h.mfderiv_inner_ne_zero hball (hχI u) hx) (T := fun _ => T)
    (fun i => (hT.contMDiff i).comp contMDiff_snd) fun u =>
      ⟨hT.contMDiff, hT.periodic, hT.mfderiv_injective, hT.injective, fun i p => ?_⟩
  · simpa using key
  · rcases hTf i p with h1 | ⟨h1, h2⟩
    · exact h1 _ (add_one_sub_mul_mem (hχI u) (innerTime_mem_Icc _))
    · refine Eq.trans ?_ h2
      show f (_ + (1 - _) * innerTime φ (T i p)) (T i p) = _
      rw [h1, mul_one, add_sub_cancel]

/-- Before the birth nothing changes. -/
theorem eqvGen_isProofIsotopy_before {s₀ : ℝ} (hs0 : 0 ≤ s₀) (hs1 : s₀ < 1 / 2)
    {T : Fin m → ℝ × ℂ → M} (hT : IsTubeSystem univ T)
    (hTf : ∀ i p, ∀ s ∈ Icc (0 : ℝ) 1, f s (T i p) = 0) :
    Relation.EqvGen IsProofIsotopy ⟨f 0, m, T⟩ ⟨f s₀, m, T⟩ := by
  have hI : ∀ u, s₀ * Real.smoothTransition u ∈ Icc (0 : ℝ) 1 ∧
      s₀ * Real.smoothTransition u ≠ 1 / 2 := fun u => by
    have h1 := mul_nonneg hs0 (Real.smoothTransition.nonneg u)
    have h2 := mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one u) hs0
    exact ⟨⟨h1, by linarith⟩, by linarith⟩
  have key := eqvGen_isProofIsotopy_of_family
    (H := fun z : ℝ × M => f (s₀ * Real.smoothTransition z.1) z.2)
    (h.contMDiff_comp (σ := fun z : ℝ × M => s₀ * Real.smoothTransition z.1)
      ((contDiff_const.mul Real.smoothTransition.contDiff).contMDiff.comp contMDiff_fst)
      fun z => (hI z.1).1)
    (fun u x hx => h.mfderiv_ne_zero (hI u).1 (hI u).2 hx) (T := fun _ => T)
    (fun i => (hT.contMDiff i).comp contMDiff_snd) fun u =>
      ⟨hT.contMDiff, hT.periodic, hT.mfderiv_injective, hT.injective,
        fun i p => hTf i p _ (hI u).1⟩
  simpa using key

end IsBirthFamily

end Links5.Cerf
