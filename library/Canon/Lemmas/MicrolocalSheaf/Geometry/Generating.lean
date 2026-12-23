/-
Small profiles generating a homogeneous family near the identity, cut off in the base.
-/
import Canon.Lemmas.MicrolocalSheaf.Geometry.Cutoff
import Canon.Lemmas.MicrolocalSheaf.Geometry.Fragment

/-!
# Cutting off a homogeneous family near the identity

A homogeneous family that is the identity at the parameters of a compact set is, near those
parameters, the family of a small profile over the region where a cut-off is one; the fragment
of the profile is the identity outside the support of the cut-off and over every point where the
family is.

## Main statements

* `MicrolocalSheaf.IsHomogeneousFamilyOn.generating_identity`: the differential of the profile.
* `MicrolocalSheaf.IsHomogeneousFamilyOn.exists_smallProfile`: the cut-off.
-/

open Filter Topology Set
open scoped ContDiff RealInnerProductSpace NNReal

noncomputable section

namespace MicrolocalSheaf

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

/-- The displacement from `x` to the base point of the transform of `(x, θ)` by `A` followed by
the transformation of the unit distance hypersurface. -/
def unitDisp (A : P × E × E → E × E) (q : P × E × E) : E :=
  (A q).1 + direction (A q).2 - q.2.1

/-- A multiple by a factor of size at most one keeps a Lipschitz constant. -/
theorem lipschitzWith_smul_of_abs_le_one {α F : Type*} [PseudoMetricSpace α]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {c : ℝ} (hc : |c| ≤ 1) {k : ℝ≥0} {f : α → F}
    (hf : LipschitzWith k f) : LipschitzWith k fun v => c • f v :=
  LipschitzWith.of_dist_le_mul fun v v' => by
    rw [dist_smul₀, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left dist_nonneg hc).trans (hf.dist_le_mul v v')

section Slice

variable [CompleteSpace E]

/-- The differential in the point gives the two gradients. -/
theorem inner_grad_eq_of_hasFDerivAt {χ : P × E × E → ℝ} {p : P} {v : E × E}
    (hχ : DifferentiableAt ℝ χ (p, v)) {L : E × E →L[ℝ] ℝ}
    (hL : HasFDerivAt (fun v => χ (p, v)) L v) (b c : E) :
    ⟪gradBase χ (p, v), b⟫ = L (b, 0) ∧ ⟪gradFib χ (p, v), c⟫ = L (0, c) := by
  rw [inner_gradBase, inner_gradFib,
    hL.unique (hχ.hasFDerivAt.comp v (hasFDerivAt_prodMk_right p v))]
  simp

/-- Both gradients vanish where the differential in the point does. -/
theorem grad_eq_zero_of_hasFDerivAt {χ : P × E × E → ℝ} {p : P} {v : E × E}
    (hχ : DifferentiableAt ℝ χ (p, v))
    (hL : HasFDerivAt (fun v => χ (p, v)) (0 : E × E →L[ℝ] ℝ) v) :
    gradBase χ (p, v) = 0 ∧ gradFib χ (p, v) = 0 :=
  ⟨ext_inner_right ℝ fun b => by simp [(inner_grad_eq_of_hasFDerivAt hχ hL b b).1],
    ext_inner_right ℝ fun b => by simp [(inner_grad_eq_of_hasFDerivAt hχ hL b b).2]⟩

end Slice

namespace IsHomogeneousFamilyOn

variable {A : P × E × E → E × E} {U : Set (P × E × E)}

/-- The unit displacement is smooth on the domain. -/
theorem contDiffAt_unitDisp (h : IsHomogeneousFamilyOn A U) {q : P × E × E} (hq : q ∈ U) :
    ContDiffAt ℝ ∞ (unitDisp A) q := by
  have hA : ContDiffAt ℝ ∞ A q := h.smooth.contDiffAt (h.isOpen.mem_nhds hq)
  exact ((contDiffAt_fst.comp q hA).add ((contDiffAt_direction (h.ne_zero q hq)).comp q
    (contDiffAt_snd.comp q hA))).sub (contDiffAt_fst.comp q contDiffAt_snd)

/-- The unit displacement depends only on the direction of the covector. -/
theorem unitDisp_smul (h : IsHomogeneousFamilyOn A U) {q : P × E × E} (hq : q ∈ U) {c : ℝ}
    (hc : 0 < c) : unitDisp A (q.1, q.2.1, c • q.2.2) = unitDisp A q := by
  simp only [unitDisp, h.map_smul q hq c hc, direction_smul hc]

/-- If the unit displacement, at covectors chosen by `Θ`, is a positive multiple of the second
variable, then the differential `L` of the square of its length gives back the value of the
family: `η · c + (η - θ) · b = (η · w / (2 ‖w‖ ^ 2)) (2 w · c - L (b, c))`. -/
theorem generating_identity (h : IsHomogeneousFamilyOn A U) {p : P} {Θ : E × E → E} {x w : E}
    (hΘ : DifferentiableAt ℝ Θ (x, w)) (hq : (p, x, Θ (x, w)) ∈ U)
    (hN : unitDisp A (p, x, Θ (x, w)) = w) (hw : w ≠ 0)
    (hpar : ∀ᶠ v in 𝓝 (x, w), ‖v.2‖ • unitDisp A (p, v.1, Θ v) =
      ‖unitDisp A (p, v.1, Θ v)‖ • v.2)
    {L : E × E →L[ℝ] ℝ}
    (hL : HasFDerivAt (fun v : E × E => ‖unitDisp A (p, v.1, Θ v)‖ ^ 2 - 1) L (x, w)) (b c : E) :
    ⟪(A (p, x, Θ (x, w))).2, c⟫ + ⟪(A (p, x, Θ (x, w))).2 - Θ (x, w), b⟫ =
      ⟪(A (p, x, Θ (x, w))).2, w⟫ / (2 * ‖w‖ ^ 2) * (2 * ⟪w, c⟫ - L (b, c)) := by
  set g : E × E → P × E × E := fun v => (p, v.1, Θ v) with hg
  have hgd : HasFDerivAt g ((0 : E × E →L[ℝ] P).prod
      ((ContinuousLinearMap.fst ℝ E E).prod (fderiv ℝ Θ (x, w)))) (x, w) :=
    (hasFDerivAt_const p (x, w)).prodMk (hasFDerivAt_fst.prodMk hΘ.hasFDerivAt)
  have hAd : HasFDerivAt A (fderiv ℝ A (g (x, w))) (g (x, w)) :=
    (h.differentiableAt hq).hasFDerivAt
  have hdir : HasFDerivAt (direction : E → E)
      (fderiv ℝ direction (A (g (x, w))).2) (A (g (x, w))).2 :=
    ((contDiffAt_direction (h.ne_zero _ hq)).differentiableAt (by simp)).hasFDerivAt
  have hAg := hAd.comp (x, w) hgd
  have hc := hdir.comp (x, w) hAg.snd
  have hNd : HasFDerivAt (fun v => unitDisp A (g v)) _ (x, w) :=
    (hAg.fst.add hc).sub hasFDerivAt_fst
  set DN := fderiv ℝ (fun v => unitDisp A (g v)) (x, w) with hDN
  -- pairing with the value of the family
  have h1 : ⟪(A (g (x, w))).2, DN (b, c)⟫ = ⟪Θ (x, w), b⟫ - ⟪(A (g (x, w))).2, b⟫ := by
    rw [hDN, hNd.fderiv]
    simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_add, Pi.add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.prod_apply, zero_apply, inner_sub_right, inner_add_right]
    rw [h.inner_fderiv _ hq, inner_fderiv_direction (h.ne_zero (g (x, w)) hq)]
    simp [hg]
  -- the displacement stays parallel to the second variable
  have hN' : HasFDerivAt (fun v => unitDisp A (g v)) DN (x, w) := hNd.differentiableAt.hasFDerivAt
  have hNn : DifferentiableAt ℝ (fun v => ‖unitDisp A (g v)‖) (x, w) :=
    hNd.differentiableAt.norm ℝ (by rw [hg]; simpa [hN] using hw)
  have hwn : DifferentiableAt ℝ (fun v : E × E => ‖v.2‖) (x, w) :=
    differentiableAt_snd.norm ℝ hw
  have hpd := ((hwn.hasFDerivAt.smul hN').sub
    (hNn.hasFDerivAt.smul (hasFDerivAt_snd (𝕜 := ℝ) (p := (x, w))))).unique
      ((hasFDerivAt_const (0 : E) (x, w)).congr_of_eventuallyEq
        (hpar.mono fun v hv => sub_eq_zero.2 hv))
  have h2 := congrArg (fun T : E × E →L[ℝ] E => T (b, c)) hpd
  simp only [hg, FunLike.coe_sub, Pi.sub_apply, FunLike.coe_add, Pi.add_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_snd', zero_apply, hN] at h2
  obtain ⟨μ, h3⟩ : ∃ μ : ℝ, DN (b, c) = c + μ • w := by
    have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
    refine ⟨(fderiv ℝ (fun v => ‖unitDisp A (p, v.1, Θ v)‖) (x, w) (b, c) -
      fderiv ℝ (fun v : E × E => ‖v.2‖) (x, w) (b, c)) / ‖w‖, ?_⟩
    refine smul_right_injective E hn ?_
    simp only [smul_add, smul_smul, mul_div_cancel₀ _ hn]
    rw [sub_eq_zero] at h2
    rw [sub_smul]
    linear_combination (norm := module) h2
  -- the differential of the square of the length
  have h4 : L (b, c) = 2 * ⟪w, DN (b, c)⟫ := by
    have h5 := hL.unique (hN'.norm_sq.sub_const 1)
    rw [h5]
    simp [hg, hN, innerSL_apply_apply]
  rw [h3, inner_add_right, real_inner_smul_right] at h1 h4
  rw [real_inner_self_eq_norm_sq] at h4
  rw [h4, inner_sub_left]
  have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hw)
  simp only [hg] at h1
  field_simp
  linear_combination ‖w‖ ^ 2 * h1

/-- The cut-off of a family that is the identity at the parameters of a compact set: a small
profile whose fragment is the family over the region where `φ` is one, for parameters near that
set, and the identity outside the support of `φ` and wherever the family is the identity. -/
theorem exists_smallProfile [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]
    (h : IsHomogeneousFamilyOn A U) {Ω Z : Set P} {V : Set E} (hΩ : IsOpen Ω) (hV : IsOpen V)
    (hU : ∀ p ∈ Ω, ∀ x ∈ V, ∀ ξ : E, ξ ≠ 0 → (p, x, ξ) ∈ U) (hZ : IsCompact Z) (hZΩ : Z ⊆ Ω)
    (hid : ∀ p ∈ Z, ∀ x ∈ V, ∀ ξ : E, ξ ≠ 0 → A (p, x, ξ) = (x, ξ)) {φ : E → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφV : tsupport φ ⊆ V) :
    ∃ (W : Set P) (χ : P × E × E → ℝ), IsOpen W ∧ Z ⊆ W ∧ W ⊆ Ω ∧ IsSmallProfile χ ∧
      (∀ p x, x ∉ tsupport φ → ∀ w, χ (p, x, w) = 0) ∧
      (∀ p ∈ Z, ∀ x w, χ (p, x, w) = 0) ∧
      (∀ p x, x ∉ tsupport φ → ∀ ξ : E, ξ ≠ 0 → fragment χ (p, x, ξ) = (x, ξ)) ∧
      (∀ p ∈ Z, ∀ x, ∀ ξ : E, ξ ≠ 0 → fragment χ (p, x, ξ) = (x, ξ)) ∧
      (∀ p ∈ W, ∀ x, (∀ᶠ y in 𝓝 x, φ y = 1) → ∀ ξ : E, ξ ≠ 0 →
        fragment χ (p, x, ξ) = A (p, x, ξ)) ∧
      ∀ p ∈ W, ∀ x ∈ V, (∀ ξ : E, ξ ≠ 0 → A (p, x, ξ) = (x, ξ)) → ∀ ξ : E, ξ ≠ 0 →
        fragment χ (p, x, ξ) = (x, ξ) := by
  -- the two auxiliary cut-offs
  obtain ⟨φ', hφ', hφ'c, hφ'V, hφ'1, -⟩ :=
    exists_cutoff_eq_one_nhdsSet hφc hV hφV
  obtain ⟨κ, hκ, hκc, hκ0, hκ1, -⟩ := exists_cutoff_eq_one_nhdsSet
    ((isCompact_closedBall (0 : E) (3 / 2)).diff (Metric.isOpen_ball (x := (0 : E)) (ε := 1 / 2)))
    isOpen_ne (show Metric.closedBall (0 : E) (3 / 2) \ Metric.ball 0 (1 / 2) ⊆ {θ | θ ≠ 0} from
      fun θ hθ h0 => hθ.2 (by simp [show θ = 0 from h0]))
  have hκ0' : ∀ θ ∈ tsupport κ, θ ≠ 0 := fun θ hθ => hκ0 hθ
  have hann : ∀ θ : E, 1 / 2 ≤ ‖θ‖ → ‖θ‖ ≤ 3 / 2 → ∀ᶠ θ' in 𝓝 θ, κ θ' = 1 := fun θ h1 h2 =>
    hκ1.filter_mono (nhds_le_nhdsSet (show θ ∈ Metric.closedBall (0 : E) (3 / 2) \ Metric.ball 0 (1 / 2)
      from ⟨by simpa using h2, by simpa using h1⟩))
  -- the region where the unit displacement is usable
  set O : Set (P × E × E) := U ∩ (fun q => ⟪(A q).2, unitDisp A q⟫) ⁻¹' Ioi 0 with hO
  have hOopen : IsOpen O :=
    (((continuous_snd.comp_continuousOn h.smooth.continuousOn)).inner
      (fun q hq => (h.contDiffAt_unitDisp hq).continuousAt.continuousWithinAt)).isOpen_inter_preimage
        h.isOpen isOpen_Ioi
  have hsubO : Z ×ˢ (tsupport φ' ×ˢ tsupport κ) ⊆ O := by
    rintro ⟨p, x, θ⟩ ⟨hp, hx, hθ⟩
    have hA := hid p hp x (hφ'V hx) θ (hκ0' θ hθ)
    refine ⟨hU p (hZΩ hp) x (hφ'V hx) θ (hκ0' θ hθ), ?_⟩
    simp only [mem_preimage, mem_Ioi, unitDisp, hA, add_sub_cancel_left]
    rw [direction, real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hκ0' θ hθ)), one_mul]
    exact norm_pos_iff.2 (hκ0' θ hθ)
  obtain ⟨N₀', S₀, hN₀', -, hZN₀', hS₀, hNS₀⟩ :=
    generalized_tube_lemma hZ (hφ'c.prod hκc) hOopen hsubO
  set N₀ : Set P := N₀' ∩ Ω with hN₀def
  have hN₀ : IsOpen N₀ := hN₀'.inter hΩ
  have hmemO : ∀ p ∈ N₀, ∀ x ∈ tsupport φ', ∀ θ ∈ tsupport κ, (p, x, θ) ∈ O :=
    fun p hp x hx θ hθ => hNS₀ (mk_mem_prod hp.1 (hS₀ (mk_mem_prod hx hθ)))
  have hne : ∀ q ∈ O, unitDisp A q ≠ 0 := fun q hq h0 => by
    have h1 : 0 < ⟪(A q).2, unitDisp A q⟫ := hq.2
    simp [h0] at h1
  -- the defect of the direction
  set D : P × E × E → E := fun q =>
    (φ' q.2.1 * κ q.2.2) • (‖q.2.2‖ • direction (unitDisp A q) - q.2.2) with hD
  have hD0 : ∀ p, ∀ v ∉ tsupport φ' ×ˢ tsupport κ, D (p, v) = 0 := fun p v hv => by
    rcases not_and_or.1 hv with h1 | h1
    · simp [hD, image_eq_zero_of_notMem_tsupport h1]
    · simp [hD, image_eq_zero_of_notMem_tsupport h1]
  have hDs : ContDiffOn ℝ ∞ D (N₀ ×ˢ univ) := fun q hq => by
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hv : q.2 ∈ tsupport φ' ×ˢ tsupport κ
    · have hqO : q ∈ O := hmemO q.1 hq.1 q.2.1 hv.1 q.2.2 hv.2
      have h2 : ContDiffAt ℝ ∞ (fun q : P × E × E => q.2.2) q :=
        contDiffAt_snd.comp q contDiffAt_snd
      exact ((hφ'.contDiffAt.comp q (contDiffAt_fst.comp q contDiffAt_snd)).mul
        (hκ.contDiffAt.comp q h2)).smul ((((contDiffAt_norm ℝ (hκ0' _ hv.2)).comp q h2).smul
          ((contDiffAt_direction (hne q hqO)).comp q (h.contDiffAt_unitDisp hqO.1))).sub h2)
    · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
      filter_upwards [(((isClosed_tsupport φ').prod (isClosed_tsupport κ)).isOpen_compl.preimage
        continuous_snd).mem_nhds hv] with r hr
      exact hD0 r.1 r.2 hr
  have hDZ : ∀ p ∈ Z, ∀ v, D (p, v) = 0 := fun p hp v => by
    by_cases hv : v ∈ tsupport φ' ×ˢ tsupport κ
    · have hA := hid p hp v.1 (hφ'V hv.1) v.2 (hκ0' _ hv.2)
      simp [hD, unitDisp, hA, direction, norm_smul, hκ0' _ hv.2]
    · exact hD0 p v hv
  obtain ⟨N₁, hN₁, hZN₁, hN₁₀, hDsmall⟩ := exists_open_forall_le_lipschitzWith hN₀ hDs
    (hφ'c.prod hκc) (fun p _ => hD0 p) hZ (subset_inter hZN₀' hZΩ) hDZ
    (ε := 1 / 8) (by norm_num)
  -- the covector chosen for a direction
  set T : P × E × E → E → E := fun q y => q.2.2 - D (q.1, q.2.1, y) with hT
  have hTL : ∀ q : P × E × E, q.1 ∈ N₁ → LipschitzWith (1 / 8) (T q) := fun q hq => by
    refine LipschitzWith.of_dist_le_mul fun y y' => ?_
    have h1 := (hDsmall q.1 hq).2.dist_le_mul (q.2.1, y) (q.2.1, y')
    simpa [hT, dist_eq_norm, norm_sub_rev] using h1
  set Θ : P × E × E → E := fun q => Classical.epsilon fun y => T q y = y with hΘdef
  have hfix : ∀ q : P × E × E, q.1 ∈ N₁ → T q (Θ q) = Θ q ∧ ∀ y, T q y = y → y = Θ q := by
    intro q hq
    have hc : ContractingWith (1 / 8) (T q) := ⟨by norm_num, hTL q hq⟩
    have hex : ∃ y, T q y = y := ⟨_, hc.fixedPoint_isFixedPt⟩
    exact ⟨Classical.epsilon_spec hex, fun y hy =>
      (hc.fixedPoint_unique hy).trans (hc.fixedPoint_unique (Classical.epsilon_spec hex)).symm⟩
  have hΘs : ContDiffOn ℝ ∞ Θ (N₁ ×ˢ univ) := by
    refine contDiffOn_of_eq_of_lipschitz (k := 1 / 8) (hN₁.prod isOpen_univ) (T := T)
      (by norm_num) ?_ (fun q hq => hTL q hq.1) fun q hq => (hfix q hq.1).1
    refine ((contDiff_snd.comp (contDiff_snd.comp contDiff_fst)).contDiffOn).sub
      (hDs.comp (by fun_prop) fun v hv => ⟨hN₁₀ hv.1.1, mem_univ _⟩)
  -- what the choice gives
  have hgen : ∀ p ∈ N₁, ∀ x ∈ tsupport φ, ∀ w : E, w ≠ 0 →
      (p, x, Θ (p, x, direction w)) ∈ O ∧
        direction (unitDisp A (p, x, Θ (p, x, direction w))) = direction w := by
    intro p hp x hx w hw
    set y := Θ (p, x, direction w) with hy
    have hyT : direction w - D (p, x, y) = y := (hfix (p, x, direction w) hp).1
    have hyD : ‖D (p, x, y)‖ ≤ 1 / 8 := by simpa using (hDsmall p hp).1 (x, y)
    have hyn := abs_norm_sub_norm_le (direction w) y
    rw [norm_direction hw, show direction w - y = D (p, x, y) by
      linear_combination (norm := module) hyT, abs_le] at hyn
    have hκy : κ y = 1 := (hann y (by linarith [hyn.2]) (by linarith [hyn.1])).self_of_nhds
    have hφx : φ' x = 1 := hφ'1.self_of_nhdsSet x hx
    have hqO : (p, x, y) ∈ O := hmemO p (hN₁₀ hp) x
      (subset_tsupport _ (by simp [hφx])) y (subset_tsupport _ (by simp [hκy]))
    refine ⟨hqO, ?_⟩
    simp only [hD, hφx, hκy, mul_one, one_smul] at hyT
    have h1 : direction w = ‖y‖ • direction (unitDisp A (p, x, y)) := by
      linear_combination (norm := module) hyT
    have h2 : ‖y‖ = 1 := by
      have := congrArg (‖·‖) h1
      simpa [norm_direction hw, norm_smul, norm_direction (hne _ hqO)] using this.symm
    rw [h1, h2, one_smul]
  -- the profile before the cut-off in the parameter
  set M₀ : P × E × E → ℝ := fun q =>
    ‖unitDisp A (q.1, q.2.1, Θ (q.1, q.2.1, direction q.2.2))‖ ^ 2 - 1 with hM₀
  set M : P × E × E → ℝ := fun q => φ q.2.1 * κ q.2.2 * M₀ q with hM
  have hM0 : ∀ p, ∀ v ∉ tsupport φ ×ˢ tsupport κ, M (p, v) = 0 := fun p v hv => by
    rcases not_and_or.1 hv with h1 | h1
    · simp [hM, image_eq_zero_of_notMem_tsupport h1]
    · simp [hM, image_eq_zero_of_notMem_tsupport h1]
  have hΘd : ∀ q : P × E × E, q.1 ∈ N₁ → q.2.2 ≠ 0 →
      ContDiffAt ℝ ∞ (fun q => Θ (q.1, q.2.1, direction q.2.2)) q := fun q hp hw => by
    have h1 : ContDiffAt ℝ ∞ Θ (q.1, q.2.1, direction q.2.2) :=
      hΘs.contDiffAt ((hN₁.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩)
    refine ContDiffAt.comp (g := Θ) (f := fun q : P × E × E => (q.1, q.2.1, direction q.2.2))
      q h1 ?_
    exact contDiffAt_fst.prodMk ((contDiffAt_fst.comp q contDiffAt_snd).prodMk
      ((contDiffAt_direction hw).comp q (contDiffAt_snd.comp q contDiffAt_snd)))
  have hM₀d : ∀ q : P × E × E, q.1 ∈ N₁ → q.2.1 ∈ tsupport φ → q.2.2 ≠ 0 →
      ContDiffAt ℝ ∞ M₀ q := fun q hp hx hw => by
    refine ((ContDiffAt.comp (g := unitDisp A) (f := fun q : P × E × E =>
      (q.1, q.2.1, Θ (q.1, q.2.1, direction q.2.2))) q
        (h.contDiffAt_unitDisp (hgen q.1 hp q.2.1 hx q.2.2 hw).1.1) ?_).norm_sq ℝ).sub
      contDiffAt_const
    exact contDiffAt_fst.prodMk ((contDiffAt_fst.comp q contDiffAt_snd).prodMk (hΘd q hp hw))
  have hMs : ContDiffOn ℝ ∞ M (N₁ ×ˢ univ) := fun q hq => by
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hv : q.2 ∈ tsupport φ ×ˢ tsupport κ
    · exact ((hφ.contDiffAt.comp q (contDiffAt_fst.comp q contDiffAt_snd)).mul
        (hκ.contDiffAt.comp q (contDiffAt_snd.comp q contDiffAt_snd))).mul
          (hM₀d q hq.1 hv.1 (hκ0' _ hv.2))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(((isClosed_tsupport φ).prod (isClosed_tsupport κ)).isOpen_compl.preimage
        continuous_snd).mem_nhds hv] with r hr
      exact hM0 r.1 r.2 hr
  have hMd : ∀ p ∈ N₁, ∀ v, DifferentiableAt ℝ M (p, v) := fun p hp v =>
    (hMs.contDiffAt ((hN₁.prod isOpen_univ).mem_nhds ⟨hp, mem_univ v⟩)).differentiableAt (by simp)
  have hMZ : ∀ p ∈ Z, ∀ v, M (p, v) = 0 := fun p hp v => by
    by_cases hv : v ∈ tsupport φ ×ˢ tsupport κ
    · obtain ⟨hqO, -⟩ := hgen p (hZN₁ hp) v.1 hv.1 v.2 (hκ0' _ hv.2)
      have hA := hid p hp v.1 (hφV hv.1) _ (h.subset hqO.1)
      have h0 : M₀ (p, v) = 0 := by
        simp only [hM₀, unitDisp, hA, add_sub_cancel_left]
        rw [norm_direction (h.subset hqO.1)]
        norm_num
      simp [hM, h0]
    · exact hM0 p v hv
  have hgrad : ∀ i : (E × E →L[ℝ] ℝ) → E, ContDiff ℝ ∞ i → i 0 = 0 →
      ∃ N, IsOpen N ∧ Z ⊆ N ∧ N ⊆ N₁ ∧ ∀ p ∈ N,
        LipschitzWith (1 / 100) fun v => i ((fderiv ℝ M (p, v)).comp (.inr ℝ P (E × E))) := by
    intro i hi hi0
    set G : P × E × E → E := fun q => i ((fderiv ℝ M q).comp (.inr ℝ P (E × E))) with hG
    have hGs : ContDiffOn ℝ ∞ G (N₁ ×ˢ univ) := hi.comp_contDiffOn
      (g := i) (f := fun q => (fderiv ℝ M q).comp (.inr ℝ P (E × E)))
      ((hMs.fderiv_of_isOpen (hN₁.prod isOpen_univ) (m := ∞) (by simp)).clm_comp contDiffOn_const)
    have hslice : ∀ p ∈ N₁, ∀ v, (fun u => M (p, u)) =ᶠ[𝓝 v] (fun _ => 0) → G (p, v) = 0 := by
      intro p hp v hv
      simp only [hG]
      rw [((hMd p hp v).hasFDerivAt.comp v (hasFDerivAt_prodMk_right p v)).unique
        ((hasFDerivAt_const (0 : ℝ) v).congr_of_eventuallyEq hv), hi0]
    obtain ⟨N, hN, hZN, hNN₁, hN'⟩ := exists_open_forall_le_lipschitzWith hN₁ hGs (hφc.prod hκc)
      (fun p hp v hv => hslice p hp v (by
        filter_upwards [((isClosed_tsupport φ).prod (isClosed_tsupport κ)).isOpen_compl.mem_nhds hv]
          with u hu
        exact hM0 p u hu))
      hZ hZN₁ (fun p hp v => hslice p (hZN₁ hp) v (Eventually.of_forall fun u => hMZ p hp u))
      (ε := 1 / 100) (by norm_num)
    exact ⟨N, hN, hZN, hNN₁, fun p hp => (hN' p hp).2⟩
  obtain ⟨N₂, hN₂, hZN₂, hN₂₁, hMsmall⟩ := exists_open_forall_le_lipschitzWith hN₁ hMs
    (hφc.prod hκc) (fun p _ => hM0 p) hZ hZN₁ hMZ (ε := 1 / 100) (by norm_num)
  obtain ⟨N₃, hN₃, hZN₃, -, hB⟩ := hgrad
    (fun l => (InnerProductSpace.toDual ℝ E).symm (l.comp (.inl ℝ E E)))
    ((InnerProductSpace.toDual ℝ E).symm.contDiff.comp (contDiff_id.clm_comp contDiff_const))
    (by simp)
  obtain ⟨N₄, hN₄, hZN₄, -, hF⟩ := hgrad
    (fun l => (InnerProductSpace.toDual ℝ E).symm (l.comp (.inr ℝ E E)))
    ((InnerProductSpace.toDual ℝ E).symm.contDiff.comp (contDiff_id.clm_comp contDiff_const))
    (by simp)
  -- the cut-off in the parameter
  set N₅ : Set P := N₂ ∩ (N₃ ∩ N₄) with hN₅
  obtain ⟨β, hβ, -, hβN, hβ1, hβI⟩ := exists_cutoff_eq_one_nhdsSet hZ
    (hN₂.inter (hN₃.inter hN₄)) (subset_inter hZN₂ (subset_inter hZN₃ hZN₄))
  obtain ⟨N₆, hN₆, hZN₆, hN₆1⟩ := mem_nhdsSet_iff_exists.1 hβ1
  set χ : P × E × E → ℝ := fun q => β q.1 * M q with hχ
  have hχs : ContDiff ℝ ∞ χ := contDiff_iff_contDiffAt.2 fun q => by
    by_cases hp : q.1 ∈ tsupport β
    · exact (hβ.contDiffAt.comp q contDiffAt_fst).mul (hMs.contDiffAt
        ((hN₁.prod isOpen_univ).mem_nhds ⟨hN₂₁ (hβN hp).1, mem_univ _⟩))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [((isClosed_tsupport β).isOpen_compl.preimage continuous_fst).mem_nhds hp]
        with r hr
      simp [hχ, image_eq_zero_of_notMem_tsupport hr]
  have hχd : Differentiable ℝ χ := hχs.differentiable (by simp)
  have hscale : ∀ p ∈ tsupport β, ∀ v,
      gradBase χ (p, v) = β p • gradBase M (p, v) ∧ gradFib χ (p, v) = β p • gradFib M (p, v) := by
    intro p hp v
    have hl : HasFDerivAt (fun u => χ (p, u))
        (β p • (fderiv ℝ M (p, v)).comp (.inr ℝ P (E × E))) v :=
      ((hMd p (hN₂₁ (hβN hp).1) v).hasFDerivAt.comp v
        (hasFDerivAt_prodMk_right p v)).const_mul (β p)
    constructor <;> refine ext_inner_right ℝ fun b => ?_
    · rw [(inner_grad_eq_of_hasFDerivAt (hχd _) hl b b).1, real_inner_smul_left, inner_gradBase]
      simp
    · rw [(inner_grad_eq_of_hasFDerivAt (hχd _) hl b b).2, real_inner_smul_left, inner_gradFib]
      simp
  have hzero : ∀ p ∉ tsupport β, ∀ v, gradBase χ (p, v) = 0 ∧ gradFib χ (p, v) = 0 :=
    fun p hp v => grad_eq_zero_of_hasFDerivAt (hχd _) ((hasFDerivAt_const (0 : ℝ) v).congr_of_eventuallyEq
      (Eventually.of_forall fun u => by simp [hχ, image_eq_zero_of_notMem_tsupport hp]))
  have habs : ∀ p, |β p| ≤ 1 := fun p => abs_le.2 ⟨by linarith [(hβI p).1], (hβI p).2⟩
  have hsmall : IsSmallProfile χ := by
    refine ⟨hχs, fun q => ?_, fun p => ?_, fun p => ?_, fun p => ?_⟩
    · by_cases hp : q.1 ∈ tsupport β
      · have h1 : |M q| ≤ 1 / 100 := by simpa using (hMsmall q.1 (hβN hp).1).1 q.2
        rw [hχ]; simp only [abs_mul]
        nlinarith [habs q.1, abs_nonneg (β q.1), abs_nonneg (M q)]
      · simp [hχ, image_eq_zero_of_notMem_tsupport hp]
    · by_cases hp : p ∈ tsupport β
      · exact lipschitzWith_smul_of_abs_le_one (habs p) (f := fun v => M (p, v))
          (hMsmall p (hβN hp).1).2
      · simpa [hχ, image_eq_zero_of_notMem_tsupport hp] using
          (LipschitzWith.const (0 : ℝ)).weaken (K' := 1 / 100) bot_le
    · by_cases hp : p ∈ tsupport β
      · rw [show (fun v => gradBase χ (p, v)) = fun v => β p • gradBase M (p, v) from
          funext fun v => (hscale p hp v).1]
        exact lipschitzWith_smul_of_abs_le_one (habs p) (f := fun v => gradBase M (p, v))
          (hB p (hβN hp).2.1)
      · rw [show (fun v => gradBase χ (p, v)) = fun _ => 0 from funext fun v => (hzero p hp v).1]
        exact (LipschitzWith.const (0 : E)).weaken bot_le
    · by_cases hp : p ∈ tsupport β
      · rw [show (fun v => gradFib χ (p, v)) = fun v => β p • gradFib M (p, v) from
          funext fun v => (hscale p hp v).2]
        exact lipschitzWith_smul_of_abs_le_one (habs p) (f := fun v => gradFib M (p, v))
          (hF p (hβN hp).2.2)
      · rw [show (fun v => gradFib χ (p, v)) = fun _ => 0 from funext fun v => (hzero p hp v).2]
        exact (LipschitzWith.const (0 : E)).weaken bot_le
  have hχoff : ∀ p x, x ∉ tsupport φ → ∀ w, χ (p, x, w) = 0 := fun p x hx w => by
    simp [hχ, hM, image_eq_zero_of_notMem_tsupport hx]
  have hχZ : ∀ p ∈ Z, ∀ x w, χ (p, x, w) = 0 := fun p hp x w => by simp [hχ, hMZ p hp (x, w)]
  have hstill : ∀ p x (ξ : E), ξ ≠ 0 →
      (fun v => χ (p, v)) =ᶠ[𝓝 (x, direction ξ)] (fun _ => 0) →
        fragment χ (p, x, ξ) = (x, ξ) := fun p x ξ hξ h0 => by
    obtain ⟨hb, hf⟩ := grad_eq_zero_of_hasFDerivAt (hχd _)
      ((hasFDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq h0)
    exact hsmall.fragment_eq_self hξ h0.self_of_nhds hb hf
  have hoff : ∀ p x, x ∉ tsupport φ → ∀ ξ : E, ξ ≠ 0 → fragment χ (p, x, ξ) = (x, ξ) :=
    fun p x hx ξ hξ => hstill p x ξ hξ <| by
      filter_upwards [((isClosed_tsupport φ).isOpen_compl.preimage continuous_fst).mem_nhds
        (show (x, direction ξ).1 ∈ (tsupport φ)ᶜ from hx)] with v hv
      exact hχoff p v.1 hv v.2
  -- what holds over the support, for parameters near `Z`
  have hlocal : ∀ p ∈ N₆ ∩ N₅, ∀ x ∈ tsupport φ, ∀ θ : E, ‖θ‖ = 1 →
      (p, x, θ) ∈ O ∧ unitDisp A (p, x, θ) ≠ 0 ∧
        Θ (p, x, direction (unitDisp A (p, x, θ))) = θ := by
    intro p hp x hx θ hθ
    have hκθ : κ θ = 1 := (hann θ (by rw [hθ]; norm_num) (by rw [hθ]; norm_num)).self_of_nhds
    have hφx : φ' x = 1 := hφ'1.self_of_nhdsSet x hx
    have hqO : (p, x, θ) ∈ O := hmemO p (hN₁₀ (hN₂₁ hp.2.1)) x
      (subset_tsupport _ (by simp [hφx])) θ (subset_tsupport _ (by simp [hκθ]))
    refine ⟨hqO, hne _ hqO,
      ((hfix (p, x, direction (unitDisp A (p, x, θ))) (hN₂₁ hp.2.1)).2 θ ?_).symm⟩
    simp [hT, hD, hφx, hκθ, hθ]
  have hkey : ∀ p ∈ N₆ ∩ N₅, ∀ x ∈ tsupport φ, ∀ θ : E, ‖θ‖ = 1 → ∀ w, unitDisp A (p, x, θ) = w →
      HasFDerivAt (fun v => M₀ (p, v)) (fderiv ℝ (fun v => M₀ (p, v)) (x, w)) (x, w) ∧
        ((∀ᶠ y in 𝓝 x, y ∈ tsupport φ) ∨ (A (p, x, θ)) = (x, θ) → ∀ b c,
          ⟪(A (p, x, θ)).2, c⟫ + ⟪(A (p, x, θ)).2 - θ, b⟫ =
            ⟪(A (p, x, θ)).2, w⟫ / (2 * ‖w‖ ^ 2) *
              (2 * ⟪w, c⟫ - fderiv ℝ (fun v => M₀ (p, v)) (x, w) (b, c))) := by
    intro p hp x hx θ hθ w hw
    obtain ⟨hqO, hw0, hΘθ⟩ := hlocal p hp x hx θ hθ
    rw [hw] at hw0 hΘθ
    have hpN : p ∈ N₁ := hN₂₁ hp.2.1
    have hd : DifferentiableAt ℝ (fun v => M₀ (p, v)) (x, w) :=
      ((hM₀d (p, x, w) hpN hx hw0).differentiableAt (by simp)).comp (x, w)
        ((differentiableAt_const p).prodMk differentiableAt_id)
    refine ⟨hd.hasFDerivAt, fun _ b c => ?_⟩
    have hΘv : DifferentiableAt ℝ (fun v : E × E => Θ (p, v.1, direction v.2)) (x, w) :=
      ((hΘd (p, x, w) hpN hw0).differentiableAt (by simp)).comp (x, w)
        ((differentiableAt_const p).prodMk differentiableAt_id)
    -- near `x` the fixed point equation still makes the displacement parallel
    have hpar : ∀ᶠ v in 𝓝 (x, w), ‖v.2‖ • unitDisp A (p, v.1, Θ (p, v.1, direction v.2)) =
        ‖unitDisp A (p, v.1, Θ (p, v.1, direction v.2))‖ • v.2 := by
      have hy : ∀ᶠ v in 𝓝 (x, w), κ (Θ (p, v.1, direction v.2)) = 1 :=
        hΘv.continuousAt.eventually (hΘθ.symm ▸ hann θ (by rw [hθ]; norm_num)
          (by rw [hθ]; norm_num))
      have hx1 : ∀ᶠ y in 𝓝 x, φ' y = 1 := hφ'1.filter_mono (nhds_le_nhdsSet hx)
      have hx' : ∀ᶠ v in 𝓝 (x, w), φ' v.1 = 1 := (continuous_fst.continuousAt (x := (x, w))).eventually hx1
      filter_upwards [hy, hx', (isOpen_ne.preimage continuous_snd).mem_nhds
        (show (x, w).2 ≠ 0 from hw0)] with v hκv hφv hv0
      set y := Θ (p, v.1, direction v.2) with hy'
      have hyT : direction v.2 - D (p, v.1, y) = y := (hfix (p, v.1, direction v.2) hpN).1
      have hqO' : (p, v.1, y) ∈ O := hmemO p (hN₁₀ hpN) v.1
        (subset_tsupport _ (by simp [hφv])) y (subset_tsupport _ (by simp [hκv]))
      simp only [hD, hφv, hκv, mul_one, one_smul] at hyT
      have h1 : direction v.2 = ‖y‖ • direction (unitDisp A (p, v.1, y)) := by
        linear_combination (norm := module) hyT
      have h2 : ‖y‖ = 1 := by
        have := congrArg (‖·‖) h1
        simpa [norm_direction hv0, norm_smul, norm_direction (hne _ hqO')] using this.symm
      rw [h2, one_smul] at h1
      conv_lhs => arg 2; rw [← norm_smul_direction (unitDisp A (p, v.1, y)), ← h1]
      rw [smul_smul, mul_comm, ← smul_smul, norm_smul_direction]
    have := h.generating_identity (p := p) (Θ := fun v => Θ (p, v.1, direction v.2)) hΘv
      (by simpa [hΘθ] using hqO.1) (by simpa [hΘθ] using hw) hw0 hpar hd.hasFDerivAt b c
    simpa [hΘθ] using this
  refine ⟨N₆ ∩ N₅, χ, hN₆.inter (hN₂.inter (hN₃.inter hN₄)),
    subset_inter hZN₆ (subset_inter hZN₂ (subset_inter hZN₃ hZN₄)),
    fun p hp => (hN₁₀ (hN₂₁ hp.2.1)).2, hsmall, hχoff, hχZ, hoff,
    fun p hp x ξ hξ => hstill p x ξ hξ (Eventually.of_forall fun v => hχZ p hp v.1 v.2),
    fun p hp x hx ξ hξ => ?_, fun p hp x hxV hA ξ hξ => ?_⟩
  · -- where the cut-off is one
    set θ := direction ξ with hθ
    have hθ1 : ‖θ‖ = 1 := norm_direction hξ
    have hxφ : φ x = 1 := hx.self_of_nhds
    have hxs : x ∈ tsupport φ := subset_tsupport _ (by simp [hxφ])
    obtain ⟨hqO, hw0, hΘθ⟩ := hlocal p hp x hxs θ hθ1
    set w := unitDisp A (p, x, θ) with hw
    obtain ⟨hd, hid'⟩ := hkey p hp x hxs θ hθ1 w rfl
    have hβp : β p = 1 := hN₆1 hp.1
    have hκw : ∀ᶠ y in 𝓝 w, κ y = 1 := by
      have h1 := (hMsmall p hp.2.1).1 (x, direction w)
      have hκd : κ (direction w) = 1 :=
        (hann _ (by rw [norm_direction hw0]; norm_num)
          (by rw [norm_direction hw0]; norm_num)).self_of_nhds
      have hdd : direction (direction w) = direction w := by
        rw [direction, norm_direction hw0, inv_one, one_smul]
      simp only [hM, hM₀, hxφ, hκd, hdd, hΘθ, ← hw, one_mul, Real.norm_eq_abs,
        NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at h1
      rw [abs_le] at h1
      exact hann w (by nlinarith [norm_nonneg w]) (by nlinarith [norm_nonneg w])
    have hev : (fun v => χ (p, v)) =ᶠ[𝓝 (x, w)] fun v => M₀ (p, v) := by
      filter_upwards [continuous_fst.continuousAt.eventually hx,
        continuous_snd.continuousAt.eventually hκw] with v hv1 hv2
      simp [hχ, hM, hβp, hv1, hv2]
    have hχl := hd.congr_of_eventuallyEq hev
    have hval : χ (p, x, w) = ‖w‖ ^ 2 - 1 := by
      refine hev.self_of_nhds.trans ?_
      simp [hM₀, hΘθ, ← hw]
    have hid'' := hid' (Or.inl (hx.mono fun y hy => subset_tsupport _ (by simp [hy])))
    set η := (A (p, x, θ)).2 with hη
    set l := ⟪η, w⟫ / (2 * ‖w‖ ^ 2) with hl
    have hlpos : 0 < l := div_pos hqO.2 (by positivity)
    have hF : η = l • ((2 : ℝ) • w - gradFib χ (p, x, w)) := ext_inner_right ℝ fun c => by
      rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left,
        (inner_grad_eq_of_hasFDerivAt (hχd _) hχl c c).2]
      have := hid'' 0 c
      simpa using this
    have hB' : η - θ = -(l • gradBase χ (p, x, w)) := ext_inner_right ℝ fun b => by
      rw [inner_neg_left, real_inner_smul_left, (inner_grad_eq_of_hasFDerivAt (hχd _) hχl b b).1]
      have := hid'' b 0
      simpa using this
    have hT' : Transforms χ p (x, θ) ((A (p, x, θ)).1 + direction η, η) := by
      have hz : (A (p, x, θ)).1 + direction η - x = w := rfl
      refine ⟨l, hlpos, ?_, ?_, ?_⟩
      all_goals simp only [hz]
      · rw [hval]; ring
      · linear_combination (norm := module) hF - hB'
      · exact hF
    have h1 := hsmall.fragment_eq_of_transforms (norm_ne_zero_iff.1 (by rw [hθ1]; norm_num)) hT'
    have hpU : (p, x, θ) ∈ U := hqO.1
    have hξe : ξ = ‖ξ‖ • θ := (norm_smul_direction ξ).symm
    rw [hξe, hsmall.isHomogeneousFamilyOn_fragment.map_smul (p, x, θ) (h.subset hpU) _
        (norm_pos_iff.2 hξ), h.map_smul (p, x, θ) hpU _ (norm_pos_iff.2 hξ), h1]
  · -- where the family is the identity
    by_cases hxs : x ∈ tsupport φ
    swap
    · exact hoff p x hxs ξ hξ
    set θ := direction ξ with hθ
    have hθ1 : ‖θ‖ = 1 := norm_direction hξ
    have hθ0 : θ ≠ 0 := norm_ne_zero_iff.1 (by rw [hθ1]; norm_num)
    have hAθ : A (p, x, θ) = (x, θ) := hA θ hθ0
    obtain ⟨hqO, hw0, hΘθ⟩ := hlocal p hp x hxs θ hθ1
    have hdθ : direction θ = θ := by rw [direction, hθ1, inv_one, one_smul]
    have hw : unitDisp A (p, x, θ) = θ := by simp [unitDisp, hAθ, hdθ]
    rw [hw, hdθ] at hΘθ
    obtain ⟨hd, hid'⟩ := hkey p hp x hxs θ hθ1 θ hw
    have hL : fderiv ℝ (fun v => M₀ (p, v)) (x, θ) = 0 := ContinuousLinearMap.ext fun v => by
      have := hid' (Or.inr hAθ) v.1 v.2
      rw [hAθ] at this
      simp only [sub_self, inner_zero_left, add_zero, Prod.mk.eta, real_inner_self_eq_norm_sq,
        hθ1] at this
      rw [zero_apply]
      linarith
    have hM₀0 : M₀ (p, x, θ) = 0 := by simp [hM₀, hdθ, hΘθ, hw, hθ1]
    have hφκ : DifferentiableAt ℝ (fun v : E × E => β p * (φ v.1 * κ v.2)) (x, θ) :=
      ((((hφ.differentiable (by simp)).differentiableAt.comp _ differentiableAt_fst).mul
        ((hκ.differentiable (by simp)).differentiableAt.comp _ differentiableAt_snd))).const_mul _
    have hχl : HasFDerivAt (fun v => χ (p, v)) (0 : E × E →L[ℝ] ℝ) (x, θ) := by
      have h1 := hφκ.hasFDerivAt.mul hd
      rw [hL, hM₀0] at h1
      simp only [smul_zero, zero_smul, add_zero] at h1
      exact h1.congr_of_eventuallyEq (Eventually.of_forall fun v => by simp [hχ, hM]; ring)
    obtain ⟨hb, hf⟩ := grad_eq_zero_of_hasFDerivAt (hχd _) hχl
    exact hsmall.fragment_eq_self hξ (by simp [hχ, hM, ← hθ, hM₀0]) (hθ ▸ hb) (hθ ▸ hf)

end IsHomogeneousFamilyOn

end MicrolocalSheaf
