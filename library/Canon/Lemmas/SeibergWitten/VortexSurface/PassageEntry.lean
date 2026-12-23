/-
An entry of the action on monopole Floer homology near a rigid trajectory that passes a point.
-/
import Canon.Lemmas.EmbeddedContact.Ends.PlaneFactors
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.ActionEntries
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.FamilyClocks
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.SpinorMeans
import Canon.Lemmas.SeibergWitten.VortexSurface.PassageLimits
import Canon.Lemmas.SeibergWitten.VortexSurface.StaticNumber

/-!
# An entry of the action

A rigid trajectory for an exact one-form leads from the label `(x, k + 1)` to the label `(x, k)`,
and near a point `p` a component of its spinor vanishes once at the time zero.  The action on
monopole Floer homology for near regular data counts the trajectories on which a section near this
component vanishes.  Instead of this section one may use the components at the points near `p`, and
then the means of the curvature which say at which of these points a component vanishes.  There is
one trajectory for given means, so the entry of the action is a unit.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.PassageLine.clock`: the means as a complex number.
* `FurtherProofs.MonopoleKnot.SliceDatum.PassageLine.region`: where they may vanish.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.PassageLine.eventually_eq_clockEntries`: an entry of the
  action is the number of trajectories with given means.
* `FurtherProofs.MonopoleKnot.SliceDatum.PassageLine.eventually_isUnit_integralCut`
-/

open EmbeddedContact.Ends Filter Manifold MeasureTheory MonopoleFloer Relation Set SeibergWitten
open SeibergWitten.VortexSurface
open scoped ComplexConjugate ContDiff Manifold Quaternion Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

/-- A function that turns once stays one if it is multiplied by phases. -/
private theorem hasWinding_mul {f : ℝ → ℂ} {N : ℝ} {k : ℤ} (hf : HasWinding f N k) {θ : ℝ → ℝ}
    (hθ : Continuous θ) (hN : θ N = θ 0) {c : ℂ} (hc : c ≠ 0) :
    HasWinding (fun t => Complex.exp (θ t * Complex.I) * f t * c) N k := by
  obtain ⟨h0, φ, hφ, h1, h2⟩ := hf
  refine ⟨fun t => mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (h0 t)) hc, fun t => φ t +
    θ t / (2 * Real.pi) + c.arg / (2 * Real.pi), by fun_prop, fun t => ?_, by
      beta_reduce
      rw [hN]
      linear_combination h2⟩
  beta_reduce
  have h3 : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have h4 : (2 * Real.pi * (φ t + θ t / (2 * Real.pi) + c.arg / (2 * Real.pi) : ℝ) *
      Complex.I : ℂ) = 2 * Real.pi * φ t * Complex.I + θ t * Complex.I + c.arg * Complex.I := by
    push_cast
    field_simp
  rw [h4, Complex.exp_add, Complex.exp_add, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I]
  conv_lhs => rw [h1 t, ← Complex.norm_mul_exp_arg_mul_I c]
  push_cast
  ring

/-- Numbers near the same number. -/
private theorem re_mul_conj_pos {f c d : ℂ} (hc : c ≠ 0) (hf : ‖f - c‖ ≤ 3 / 4 * ‖c‖)
    (hd : ‖d - c‖ ≤ 1 / 8 * ‖c‖) : 0 < (f * conj d).re := by
  have h0 : 0 < ‖c‖ := norm_pos_iff.2 hc
  have h1 : f * conj d = c * conj c + (f - c) * conj c + f * conj (d - c) := by
    rw [map_sub]
    ring
  have h2 : ‖f‖ ≤ 7 / 4 * ‖c‖ := by
    have := norm_le_norm_sub_add f c
    linarith
  have h3 := (abs_le.1 ((Complex.abs_re_le_norm ((f - c) * conj c)).trans_eq
    ((norm_mul _ _).trans (by rw [RCLike.norm_conj])))).1
  have h4 := (abs_le.1 ((Complex.abs_re_le_norm (f * conj (d - c))).trans_eq
    ((norm_mul _ _).trans (by rw [RCLike.norm_conj])))).1
  have h5 : (c * conj c).re = ‖c‖ ^ 2 := by
    rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [h1, Complex.add_re, Complex.add_re, h5]
  nlinarith [mul_le_mul_of_nonneg_right hf h0.le, mul_le_mul h2 hd (norm_nonneg _) (by positivity)]

variable {D : SliceDatum}

/-- **Functions near the components** of spinors have the same limits, up to characters. -/
private theorem HasPathLimit.tendsto_character_mul {z : ℕ → ℝ → MonopoleFloer.Field D.Slice}
    {γ : ℕ → D.Slice → ℂ} {v : ℝ → MonopoleFloer.Field D.Slice} (h : D.HasPathLimit z γ v)
    {P : PhaseAtlas D.frame} {l : Fin P.card} {ψ : ℍ[ℝ]} {y : ℕ → D.Slice} {y₀ : D.Slice}
    (hy : Tendsto y atTop (𝓝 y₀)) (hl : P.weight l y₀ ≠ 0) {f : ℕ → ℂ} {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (hf : ∀ n, ‖f n - D.phaseComponent P l ψ (z n 0) (y n)‖ ≤ δ n) :
    Tendsto (fun n => P.character (γ n) * f n) atTop (𝓝 (D.phaseComponent P l ψ (v 0) y₀)) := by
  refine (tendsto_character_mul_phaseComponent h.isSmoothFamily h.isSmoothFamily_limit
    h.mem_gaugeGroup h.tendsToPath P ψ hy hl).congr_dist
      (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hδ)
  rw [dist_comm, dist_eq_norm, ← mul_sub, norm_mul, P.norm_character (h.mem_gaugeGroup n), one_mul]
  exact hf n

/-- The values of sections near a component of the spinors at `p` have the same limit. -/
private theorem HasPathLimit.tendsto_section {z : ℕ → ℝ → MonopoleFloer.Field D.Slice}
    {γ : ℕ → D.Slice → ℂ} {v : ℝ → MonopoleFloer.Field D.Slice} (h : D.HasPathLimit z γ v)
    {P : PhaseAtlas D.frame} {l : Fin P.card} {p : D.Slice} (hl : P.weight l p ≠ 0) {ψ : ℍ[ℝ]}
    {τ : ℕ → BlownUp D.Slice → ℂ} {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hτ : ∀ n c, IsConfiguration D.frame c → ‖τ n c -
      spinorInner (direction D.isLocalFrameOn D.field p) (c.spinor p) ψ‖ ≤ δ n)
    (h0 : ∀ n, (z n 0).2 ≠ 0) :
    Tendsto (fun n => P.character (γ n) * (√(∫ y, ‖(z n 0).2 y‖ ^ 2 ∂frameVolume D.frame) *
      P.factor l (z n 0).1 p * τ n (blowUp D.frame (z n 0)))) atTop
        (𝓝 (D.phaseComponent P l ψ (v 0) p)) := by
  refine h.tendsto_character_mul (y := fun _ => p) tendsto_const_nhds hl (δ := fun n =>
    √(∫ y, ‖(z n 0).2 y‖ ^ 2 ∂frameVolume D.frame) * δ n) (by
      simpa using (tendsto_integral_norm_sq_spinor h.isSmoothFamily h.isSmoothFamily_limit
        h.mem_gaugeGroup h.tendsToPath).sqrt.mul hδ) fun n => ?_
  have h4 := isSmoothField_slice (h.isSmoothFamily n) 0
  obtain ⟨h5, h6⟩ := isConfiguration_blowUp D.isLocalFrameOn h4 (h0 n)
  have h7 := hτ n _ h5
  change 0 < √(∫ y, ‖(z n 0).2 y‖ ^ 2 ∂frameVolume D.frame) at h6
  simp only [blowUp, BlownUp.spinor_mk, Pi.smul_apply, spinorInner_smul_left] at h7 ⊢
  set r := √(∫ y, ‖(z n 0).2 y‖ ^ 2 ∂frameVolume D.frame)
  have h8 : ‖P.factor l (z n 0).1 p‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_left h7 h6.le)
  have h9 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h6.ne'
  set t := spinorInner (direction D.isLocalFrameOn D.field p) ((z n 0).2 p) ψ
  have h10 : r * P.factor l (z n 0).1 p * τ n ⟨(z n 0).1, r, r⁻¹ • (z n 0).2⟩ -
      D.phaseComponent P l ψ (z n 0) p = P.factor l (z n 0).1 p *
        (r * (τ n ⟨(z n 0).1, r, r⁻¹ • (z n 0).2⟩ - (r⁻¹ : ℝ) * t)) := by
    rw [phaseComponent]
    push_cast
    field_simp
    rfl
  rw [h10, norm_mul, norm_mul, h8, one_mul, Complex.norm_of_nonneg h6.le]

/-- The components with phases vanish where the components do. -/
private theorem phaseComponent_eq_zero {P : PhaseAtlas D.frame} {l : Fin P.card} {ψ : ℍ[ℝ]}
    {c : MonopoleFloer.Field D.Slice} {y : D.Slice} :
    D.phaseComponent P l ψ c y = 0 ↔ D.component ψ c y = 0 :=
  mul_eq_zero.trans (or_iff_right (Complex.exp_ne_zero _))

namespace PassageLine

variable {J : Type*} {A : J → ℝ}
  {lab : GradedLabel (fun l : J × ℕ => A l.1 + l.2) → Set (MonopoleFloer.Field D.Slice)} {E : ℝ}
  {p : D.Slice} {ψ : ℍ[ℝ]} {x : J} {k : ℕ} {ξ : D.Slice → Fin 3 → ℝ}
  (S : D.PassageLine lab E p ψ ξ x k)

/-- **A factor for the components** of the rigid trajectory: near `p` they turn once. -/
private theorem exists_factor (P : PhaseAtlas D.frame) {i j : Fin P.card}
    (hi : ∀ c, ‖c‖ ≤ S.outer → P.weight i (S.point c) ≠ 0) (hj : P.weight j S.other ≠ 0) :
    ∃ u : ℂ → ℂ, ContDiff ℝ ∞ u ∧ (∀ c, u c ≠ 0) ∧ u 0 = 1 ∧
      ∀ {v : ℝ → MonopoleFloer.Field D.Slice}, IsSmoothFamily v →
        (∃ g ∈ gaugeGroup D.Slice, ∀ t, gaugeField D.isLocalFrameOn D.field g (v t) = S.path t) →
        ∀ c, S.inner ≤ ‖c‖ → ‖c‖ ≤ S.outer → 0 < (u c * (D.phaseComponent P i ψ (v 0) (S.point c) *
          conj (D.phaseComponent P j S.unit (v 0) S.other)) * conj c).re := by
  have hs := S.isLabelledFlow.isFlowOn.1
  have hs0 := isSmoothField_slice hs 0
  have h0 {i : Fin P.card} {ψ : ℍ[ℝ]} {c : MonopoleFloer.Field D.Slice} {y : D.Slice} :
      D.phaseComponent P i ψ c y = 0 ↔ D.component ψ c y = 0 :=
    mul_eq_zero.trans (or_iff_right (Complex.exp_ne_zero _))
  have h1 : D.phaseComponent P j S.unit (S.path 0) S.other ≠ 0 :=
    h0.not.2 (S.exists_eq S.isLabelledFlow rfl rfl rfl S.level_lt.le).1
  have h1' : conj (D.phaseComponent P j S.unit (S.path 0) S.other) ≠ 0 := (map_ne_zero _).2 h1
  have h2 (c : ℂ) (hc : S.inner ≤ ‖c‖) (hc' : ‖c‖ ≤ S.outer) :
      D.phaseComponent P i ψ (S.path 0) (S.point c) ≠ 0 := h0.not.2 fun h => by
    simpa using (S.lt_of_eq_zero S.isLabelledFlow rfl rfl rfl c hc' h).2 hc
  have hc := ((P.isSmoothing_phase i).contMDiff D.isLocalFrameOn hs0.1).continuous.comp
    S.continuous_point
  have h3 := hasWinding_mul S.hasWinding (θ := fun t => P.phase i (S.path 0).1
    (S.point (S.outer * Complex.exp (2 * Real.pi * t * Complex.I))) / 2)
    ((hc.comp (by fun_prop)).div_const 2) (by simp) h1'
  obtain ⟨u, hu, hu0, hu1, h3⟩ := exists_contDiff_re_pos S.inner_pos S.inner_lt
    (H := fun c => D.phaseComponent P i ψ (S.path 0) (S.point c) *
      conj (D.phaseComponent P j S.unit (S.path 0) S.other))
    (((continuous_phaseComponent_apply P i ψ hs0).comp S.continuous_point).mul
      continuous_const).continuousOn
    (fun c hc hc' => mul_ne_zero (h2 c hc hc') h1') h3
  refine ⟨u, hu, hu0, hu1, fun {v} hv ⟨g, hg, hgv⟩ c hc hc' => ?_⟩
  have hv0 := isSmoothField_slice hv 0
  have h4 := h3 c hc hc'
  have h5 : P.character g * conj (P.character g) = 1 := by
    rw [Complex.mul_conj', P.norm_character hg]
    norm_num
  rwa [← hgv 0, phaseComponent_gaugeField ψ hv0 hg (hi c hc'),
    phaseComponent_gaugeField S.unit hv0 hg hj, map_mul, mul_mul_mul_comm, h5, one_mul] at h4

/-- The two means that distinguish the trajectories, less those of the rigid one. -/
abbrev clock (v : ℝ × D.Slice → PairSpace) : ℂ :=
  ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).trans Complex.equivRealProdCLM.symm) fun i =>
    curvatureMean D.isLocalFrameOn D.field (S.weight i.castSucc).1 (S.test i.castSucc)
      (D.pathEquiv.symm v).2 -
        curvatureMean D.isLocalFrameOn D.field (S.weight i.castSucc).1 (S.test i.castSucc) S.path

/-- The number that is negative where the last mean is large. -/
abbrev region (v : ℝ × D.Slice → PairSpace) : ℝ :=
  S.level - D.curvatureMeans S.weight S.test (D.pathEquiv.symm v).2 2

theorem region_pathEquiv (z : ℝ → MonopoleFloer.Field D.Slice) :
    S.region (D.pathEquiv (0, z)) = S.level - D.curvatureMeans S.weight S.test z 2 := by
  simp only [region, Equiv.symm_apply_apply]

/-- The means are conditions. -/
private theorem isCondition_mean (l : Fin 3) : D.spinc.theory.IsCondition fun (_ : Unit) v =>
    D.curvatureMeans S.weight S.test (D.pathEquiv.symm v).2 l :=
  D.isCondition_curvatureMean (S.weight l).2.1.continuous (S.weight l).2.2 (S.contMDiff_test l)

theorem isCondition_region : D.spinc.theory.IsCondition fun _ : Unit => S.region :=
  (S.isCondition_mean 2).comp (f := fun y : Unit × ℝ => S.level - y.2) (by fun_prop)

theorem isPathCondition_region : D.IsPathCondition fun z => S.region (D.pathEquiv (0, z)) := by
  simp only [region_pathEquiv]
  exact fun z z₀ γ h1 h2 h3 =>
    (isPathCondition_curvatureMeans (S.contMDiff_test 2) z z₀ γ h1 h2 h3).const_sub _

variable {S} {Q : ℕ → (ℝ → MonopoleFloer.Field D.Slice) → Prop} (hQ : S.FollowsLimits Q)
include hQ

/-- What is known of the limits in the region of the rigid trajectory. -/
private theorem FollowsLimits.eventually_of_le {Φ : ℕ → (ℝ → MonopoleFloer.Field D.Slice) → Prop}
    (hΦ : let T := D.curvatureMeans S.weight S.test
      ∀ {χ z γ v}, StrictMono χ → D.HasPathLimit z γ v → (∀ n, Q (χ n) (z n)) →
        D.component S.unit (v 0) S.other ≠ 0 → (T v 0 = T S.path 0 → T v 1 = T S.path 1 →
          ∃ g ∈ gaugeGroup D.Slice, ∀ t, gaugeField D.isLocalFrameOn D.field g (v t) = S.path t) →
        (∀ c, ‖c‖ ≤ S.outer → D.component ψ (v 0) (S.point c) = 0 → S.level < T v 2 ∧
          (S.inner ≤ ‖c‖ → 0 < c.re * (T v 0 - T S.path 0) + c.im * (T v 1 - T S.path 1))) →
        ∃ n, Φ (χ n) (z n)) :
    ∀ᶠ n in atTop, ∀ z, Q n z → S.level ≤ D.curvatureMeans S.weight S.test z 2 → Φ n z := by
  have hT {z : ℕ → ℝ → MonopoleFloer.Field D.Slice} {γ v} (hzv : D.HasPathLimit z γ v)
      (hz : ∀ n, S.level ≤ D.curvatureMeans S.weight S.test (z n) 2) :
      S.level ≤ D.curvatureMeans S.weight S.test v 2 :=
    ge_of_tendsto' (hzv.tendsto_curvatureMeans S.weight (S.contMDiff_test 2)) hz
  refine hQ (fun _ z => S.level ≤ D.curvatureMeans S.weight S.test z 2) Φ
    (fun χ z γ v _ hzv hz => .inr (hT hzv hz)) fun χ z γ l m v hχ hzv hz hv hl hm hlm => ?_
  have h3 := S.exists_eq hv hl hm hlm (hT hzv fun n => (hz n).1)
  exact hΦ hχ hzv (fun n => (hz n).2) h3.1 h3.2 (S.lt_of_eq_zero hv hl hm hlm)

variable {P : PhaseAtlas D.frame} {i j : Fin P.card}
  (hi : ∀ c, ‖c‖ ≤ S.outer → P.weight i (S.point c) ≠ 0) {τ : ℕ → BlownUp D.Slice → ℂ} {δ : ℕ → ℝ}
  (hδ : Tendsto δ atTop (𝓝 0)) (hτ : ∀ n c, IsConfiguration D.frame c → ‖τ n c -
    spinorInner (direction D.isLocalFrameOn D.field p) (c.spinor p) ψ‖ ≤ δ n)

omit hQ in
include hi in
/-- The weight does not vanish at `p`. -/
private theorem weight_ne_zero : P.weight i p ≠ 0 := by
  simpa [S.point_zero] using hi 0 (by simpa using (S.inner_pos.trans S.inner_lt).le)

include hi hδ hτ in
/-- The last mean is large on trajectories on which the section vanishes. -/
private theorem FollowsLimits.eventually_level_lt : ∀ᶠ n in atTop, ∀ z, Q n z →
    (z 0).2 ≠ 0 ∧ τ n (blowUp D.frame (z 0)) = 0 →
      S.level < D.curvatureMeans S.weight S.test z 2 := by
  have h0 {χ : ℕ → ℕ} {z γ v} (hχ : StrictMono χ) (hzv : D.HasPathLimit z γ v)
      (hz : ∀ n, (z n 0).2 ≠ 0 ∧ τ (χ n) (blowUp D.frame (z n 0)) = 0) :
      ‖(0 : ℂ)‖ ≤ S.outer ∧ D.component ψ (v 0) (S.point 0) = 0 := by
    refine ⟨by simpa using (S.inner_pos.trans S.inner_lt).le, ?_⟩
    have h1 := hzv.tendsto_section (weight_ne_zero hi) (hδ.comp hχ.tendsto_atTop)
      (τ := fun n => τ (χ n)) (fun n => hτ (χ n)) fun n => (hz n).1
    simp only [(hz _).2, mul_zero] at h1
    rw [S.point_zero]
    exact phaseComponent_eq_zero.1 (tendsto_nhds_unique h1 tendsto_const_nhds)
  refine hQ (fun n z => (z 0).2 ≠ 0 ∧ τ n (blowUp D.frame (z 0)) = 0) _
    (fun χ z γ v hχ hzv hz => .inl ⟨0, h0 hχ hzv hz⟩) fun χ z γ l m v hχ hzv hz hv hl hm hlm => ?_
  obtain ⟨h1, h2⟩ := h0 hχ hzv fun n => (hz n).1
  exact ((hzv.tendsto_curvatureMeans S.weight (S.contMDiff_test 2)).eventually_const_lt
    (S.lt_of_eq_zero hv hl hm hlm 0 h1 h2).1).exists

omit hQ in
/-- The errors of late functions tend to zero. -/
private theorem tendsto_one_div {χ : ℕ → ℕ} (hχ : StrictMono χ) :
    Tendsto (fun n => 1 / ((χ n : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.comp hχ.tendsto_atTop

variable (hj : P.weight j S.other ≠ 0) {G : ℕ → MonopoleFloer.Field D.Slice → ℂ}
  (hG : ∀ n z, Q n z →
    ‖G n (z 0) - D.phaseComponent P j S.unit (z 0) S.other‖ ≤ 1 / ((n : ℝ) + 1))
  {H : ℕ → ℂ → MonopoleFloer.Field D.Slice → ℂ} (hH : ∀ n z, Q n z → ∀ c, ‖c‖ ≤ S.outer →
    ‖H n c (z 0) - D.phaseComponent P i ψ (z 0) (S.point c)‖ ≤ 1 / ((n : ℝ) + 1))

include hj hG in
/-- The component at the second point does not vanish. -/
private theorem FollowsLimits.eventually_ne_zero : ∀ᶠ n in atTop, ∀ z, Q n z →
    S.level ≤ D.curvatureMeans S.weight S.test z 2 → G n (z 0) ≠ 0 :=
  hQ.eventually_of_le fun {χ z γ v} hχ hzv hz h1 _ _ => by
    obtain ⟨n, hn⟩ := ((hzv.tendsto_character_mul (y := fun _ => S.other) tendsto_const_nhds hj
      (tendsto_one_div hχ) fun n => hG _ _ (hz n)).eventually_ne
        (phaseComponent_eq_zero.not.2 h1)).exists
    exact ⟨n, right_ne_zero_of_mul hn⟩

include hi hH in
/-- The last mean is large on trajectories on which a component near `p` vanishes, and the other
means say where it vanishes. -/
private theorem FollowsLimits.eventually_lt_of_eq_zero : ∀ᶠ n in atTop, ∀ z, Q n z →
    let T := D.curvatureMeans S.weight S.test z
    S.level ≤ T 2 → ∀ c, ‖c‖ ≤ S.outer → H n c (z 0) = 0 → S.level < T 2 ∧ (S.inner ≤ ‖c‖ →
      0 < c.re * (T 0 - D.curvatureMeans S.weight S.test S.path 0) +
        c.im * (T 1 - D.curvatureMeans S.weight S.test S.path 1)) := by
  refine hQ.eventually_of_le fun {χ z γ v} hχ hzv hz _ _ h3 => ?_
  by_contra! h4
  choose c hcR hc0 hc1 using h4
  obtain ⟨c₀, hc₀, θ, hθ, hcθ⟩ := (isCompact_closedBall (0 : ℂ) S.outer).tendsto_subseq
    fun n => mem_closedBall_zero_iff.2 (hcR n)
  have hzv' := hzv.comp hθ
  have h5 := hzv'.tendsto_character_mul ((S.continuous_point.tendsto c₀).comp hcθ)
    (hi c₀ (mem_closedBall_zero_iff.1 hc₀)) (tendsto_one_div (hχ.comp hθ))
    fun n => hH _ _ (hz (θ n)) _ (hcR (θ n))
  have h6 (l : Fin 3) := hzv'.tendsto_curvatureMeans S.weight (S.contMDiff_test l)
  have h7 : D.component ψ (v 0) (S.point c₀) = 0 :=
    phaseComponent_eq_zero.1 (tendsto_nhds_unique h5 (by
      simp only [Function.comp_apply, hc0, mul_zero]
      exact tendsto_const_nhds))
  obtain ⟨h8, h9⟩ := h3 c₀ (mem_closedBall_zero_iff.1 hc₀) h7
  by_cases h10 : S.inner ≤ ‖c₀‖
  · have h11 := (((Complex.continuous_re.tendsto c₀).comp hcθ).mul ((h6 0).sub_const
      (D.curvatureMeans S.weight S.test S.path 0))).add (((Complex.continuous_im.tendsto c₀).comp
        hcθ).mul ((h6 1).sub_const (D.curvatureMeans S.weight S.test S.path 1)))
    obtain ⟨n, h12, h13⟩ := (((h6 2).eventually_const_lt h8).and
      (h11.eventually_const_lt (h9 h10))).exists
    exact (hc1 (θ n) h12).2.not_gt h13
  · obtain ⟨n, h12, h13⟩ := (((h6 2).eventually_const_lt h8).and
      (hcθ.norm.eventually_lt_const (not_le.1 h10))).exists
    exact (hc1 (θ n) h12).1.not_gt h13

include hi hδ hτ hH in
/-- Functions near the section and near the component at `p` have the same direction on the border
of the region. -/
private theorem FollowsLimits.eventually_re_pos {f : ℕ → MonopoleFloer.Field D.Slice → ℂ}
    (hf : ∀ n z, Q n z → (z 0).2 ≠ 0 ∧
      ‖(P.factor i (z 0).1 p)⁻¹ * f n (z 0) - τ n (blowUp D.frame (z 0))‖ ≤
        3 / 4 * ‖τ n (blowUp D.frame (z 0))‖) : ∀ᶠ n in atTop, ∀ z, Q n z →
    S.level ≤ D.curvatureMeans S.weight S.test z 2 →
      D.curvatureMeans S.weight S.test z 2 = S.level → 0 < (f n (z 0) * conj (H n 0 (z 0))).re := by
  have hp := weight_ne_zero hi
  refine hQ.eventually_of_le fun {χ z γ v} hχ hzv hz h1 _ h2 => ?_
  by_contra! h3
  have h0 : ‖(0 : ℂ)‖ ≤ S.outer := by simpa using (S.inner_pos.trans S.inner_lt).le
  have h4 : D.phaseComponent P i ψ (v 0) p ≠ 0 := fun h4 =>
    (h2 0 h0 (by rwa [S.point_zero, ← phaseComponent_eq_zero])).1.ne' (tendsto_nhds_unique
      (hzv.tendsto_curvatureMeans S.weight (S.contMDiff_test 2)) (by simp [(h3 _).1]))
  have h5 := hzv.tendsto_section hp (hδ.comp hχ.tendsto_atTop) (τ := fun n => τ (χ n))
    (fun n => hτ (χ n)) fun n => (hf _ _ (hz n)).1
  have h6 := hzv.tendsto_character_mul (y := fun _ => p) tendsto_const_nhds hp (tendsto_one_div hχ)
    fun n => S.point_zero ▸ hH _ _ (hz n) 0 h0
  obtain ⟨n, h7, h8⟩ := (((h6.sub h5).norm.eventually_lt (h5.norm.const_mul (1 / 8))
    (by simpa using h4)).and (h5.eventually_ne h4)).exists
  have h9 := (hf _ _ (hz n)).2
  have h10 : ‖P.factor i (z n 0).1 p‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have h11 : P.factor i (z n 0).1 p ≠ 0 := Complex.exp_ne_zero _
  set ρ := √(∫ y, ‖(z n 0).2 y‖ ^ 2 ∂frameVolume D.frame)
  have h12 : 0 ≤ ρ := Real.sqrt_nonneg _
  have h13 := P.norm_character (hzv.mem_gaugeGroup n)
  have h14 := re_mul_conj_pos h8 (f := P.character (γ n) * (ρ * f (χ n) (z n 0))) ?_ h7.le
  · rw [map_mul, mul_mul_mul_comm, Complex.mul_conj', h13, Complex.ofReal_one, one_pow, one_mul,
      mul_assoc, Complex.re_ofReal_mul] at h14
    exact (h3 n).2.not_gt (pos_of_mul_pos_right h14 h12)
  · have h15 (y : ℂ) : ‖P.character (γ n) * (ρ * P.factor i (z n 0).1 p * y)‖ = ρ * ‖y‖ := by
      rw [norm_mul, norm_mul, norm_mul, h10, h13, Complex.norm_of_nonneg h12, one_mul, mul_one]
    have h16 : P.character (γ n) * (ρ * f (χ n) (z n 0)) = P.character (γ n) *
        (ρ * P.factor i (z n 0).1 p * ((P.factor i (z n 0).1 p)⁻¹ * f (χ n) (z n 0))) := by
      field_simp
    rw [h16, ← mul_sub, ← mul_sub, h15, h15, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h9 h12

include hi hj hG hH in
/-- Trajectories for which the means are near those of the rigid trajectory are near it. -/
private theorem FollowsLimits.eventually_of_norm_le {u : ℂ → ℂ} (hu : Continuous u)
    (hpos : ∀ {v : ℝ → MonopoleFloer.Field D.Slice}, IsSmoothFamily v →
      (∃ g ∈ gaugeGroup D.Slice, ∀ t, gaugeField D.isLocalFrameOn D.field g (v t) = S.path t) →
      ∀ c, S.inner ≤ ‖c‖ → ‖c‖ ≤ S.outer → 0 < (u c * (D.phaseComponent P i ψ (v 0) (S.point c) *
        conj (D.phaseComponent P j S.unit (v 0) S.other)) * conj c).re) :
    ∀ᶠ n in atTop, ∀ z, Q n z → let T := D.curvatureMeans S.weight S.test
      S.level ≤ T z 2 → ‖(⟨T z 0 - T S.path 0, T z 1 - T S.path 1⟩ : ℂ)‖ ≤ 1 / ((n : ℝ) + 1) →
        1 / ((n : ℝ) + 1) ≤ T z 2 - S.level ∧ ∀ c, S.inner ≤ ‖c‖ → ‖c‖ ≤ S.outer →
          0 < (u c * (H n c (z 0) * conj (G n (z 0))) * conj c).re := by
  let T := D.curvatureMeans S.weight S.test
  refine hQ.eventually_of_le fun {χ z γ v} hχ hzv hz _ h2 _ => ?_
  by_contra! h4
  have h6 (l : Fin 3) := hzv.tendsto_curvatureMeans S.weight (S.contMDiff_test l)
  have h7 : Tendsto (fun n => (⟨T (z n) 0 - T S.path 0, T (z n) 1 - T S.path 1⟩ : ℂ)) atTop
      (𝓝 ⟨T v 0 - T S.path 0, T v 1 - T S.path 1⟩) :=
    (Complex.equivRealProdCLM.symm.continuous.tendsto _).comp
      (((h6 0).sub_const (T S.path 0)).prodMk_nhds ((h6 1).sub_const (T S.path 1)))
  have h8 := tendsto_nhds_unique h7 (squeeze_zero_norm (fun n => (h4 n).1) (tendsto_one_div hχ))
  obtain ⟨g₀, hg₀, hgv⟩ := h2 (sub_eq_zero.1 (congrArg Complex.re h8))
    (sub_eq_zero.1 (congrArg Complex.im h8))
  have h9 : S.level < T v 2 := S.level_lt.trans_eq <| (congrArg (T · 2) (funext hgv)).symm.trans
    (curvatureMean_gaugeField D.contMDiff_field D.field_ne_zero hg₀ _ _ hzv.isSmoothFamily_limit)
  have h10 := (tendsto_one_div hχ).eventually_lt ((h6 2).sub_const S.level) (sub_pos.2 h9)
  have h11 (n : ℕ) : ∃ c, ‖c‖ ≤ S.outer ∧ (1 / ((χ n : ℝ) + 1) < T (z n) 2 - S.level →
      S.inner ≤ ‖c‖ ∧
        (u c * (H (χ n) c (z n 0) * conj (G (χ n) (z n 0))) * conj c).re ≤ 0) := by
    by_cases h : 1 / ((χ n : ℝ) + 1) < T (z n) 2 - S.level
    · obtain ⟨c, h12, h13, h14⟩ := (h4 n).2 h.le
      exact ⟨c, h13, fun _ => ⟨h12, h14⟩⟩
    · exact ⟨0, by simpa using (S.inner_pos.trans S.inner_lt).le, fun h' => (h h').elim⟩
  choose c hcR hc1 using h11
  obtain ⟨c₀, hc₀, θ, hθ, hcθ⟩ := (isCompact_closedBall (0 : ℂ) S.outer).tendsto_subseq
    fun n => mem_closedBall_zero_iff.2 (hcR n)
  rw [mem_closedBall_zero_iff] at hc₀
  have h12 := hθ.tendsto_atTop.eventually h10
  have hzv' := hzv.comp hθ
  have h13 := hzv'.tendsto_character_mul ((S.continuous_point.tendsto c₀).comp hcθ) (hi c₀ hc₀)
    (tendsto_one_div (hχ.comp hθ)) fun n => hH _ _ (hz (θ n)) _ (hcR (θ n))
  have h14 := hzv'.tendsto_character_mul (y := fun _ => S.other) tendsto_const_nhds hj
    (tendsto_one_div (hχ.comp hθ)) fun n => hG _ _ (hz (θ n))
  have h15 := (Complex.continuous_re.tendsto _).comp ((((hu.tendsto c₀).comp hcθ).mul
    (h13.mul ((Complex.continuous_conj.tendsto _).comp h14))).mul
      ((Complex.continuous_conj.tendsto _).comp hcθ))
  obtain ⟨n, h16, h17⟩ := (h12.and (h15.eventually_const_lt (hpos hzv.isSmoothFamily_limit
    ⟨g₀, hg₀, hgv⟩ c₀ (ge_of_tendsto hcθ.norm (h12.mono fun n hn => (hc1 (θ n) hn).1)) hc₀))).exists
  refine (hc1 (θ n) h16).2.not_gt (h17.trans_eq ?_)
  simp only [Function.comp_apply]
  rw [map_mul, mul_mul_mul_comm, Complex.mul_conj', P.norm_character (hzv.mem_gaugeGroup _),
    Complex.ofReal_one, one_pow, one_mul]

omit hQ in
/-- **An entry of the action** is the number of trajectories with the same means. -/
theorem eventually_eq_clockEntries (S : D.PassageLine lab E p ψ ξ x k)
    {w : ℝ → D.Slice → Fin 3 → ℝ} {κ : ℝ} {b : ℝ → ℝ} {a η : ℝ}
    (h : D.IsClusterLabelling lab w κ b a η E) {t : ℝ} (ht : t ∈ Icc 0 1)
    (hξ : w t = exactForm D.isLocalFrameOn ξ) {c : D.Slice → Fin 3 → ℝ}
    (hc : D.perturbation = fun _ => (c, 0)) (hk : A x + (k + 1) ≤ a) {q}
    (hq : D.TendsToForm q (w t)) (hκ : 0 < κ) (hη : 2 * η ≤ 1) (hE : 5 * ((a + 4) / κ) + 2 ≤ E)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ X : D.LabelledDatum lab a, X.perturbation = q n →
      ∀ τ : {τ // IsGenericSection D.isLocalFrameOn D.field X.perturbation p τ},
        (∀ c, IsConfiguration D.frame c → ‖τ.1 c -
          spinorInner (direction D.isLocalFrameOn D.field p) (c.spinor p) ψ‖ ≤ δ n) →
        ∀ g g', X.label g = (x, k + 1) → X.label g' = (x, k) →
          IsUnit (X.counted.clockEntries S.clock S.region g g') ∧
            X.counted.clockEntries S.clock S.region g g' =
              InstantonKnot.frameSign Complex.basisOneI * integralCut X.orientation τ g g' := by
  by_contra hnot
  obtain ⟨φ, hφ, hn⟩ := extraction_of_frequently_atTop (not_eventually.1 hnot)
  push Not at hn
  choose X hX τ hτ g g' hg hg' hun using hn
  have hφ' := hφ.tendsto_atTop
  have hQ := S.followsLimits h ht hξ hc hk hq hκ hη hE hφ hX hg hg'
  -- the functions
  obtain ⟨P, i, hi⟩ := S.exists_weight_ne_zero
  have hp := weight_ne_zero hi
  obtain ⟨j, hj⟩ := P.exists_weight_ne_zero S.other
  obtain ⟨u, hu, hu0, hu1, hpos⟩ := exists_factor S P hi hj
  choose f hf hfτ hcount using fun n => CountedDatum.exists_clockEntries_eq_integralCut
    (N := (X n).counted) P (isBasepointFactor_inv_factor (D := (X n).toChange.datum) P hp) (τ n)
  choose m r F hF hFc using fun n : ℕ => (X n).isRegular.exists_sum_near P S.continuous_point hi ψ 2
    (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  choose V hV G hG hGc using fun n : ℕ => exists_norm_sub_phaseComponent_le
    (D := (X n).toChange.datum) (P := P) S.unit (X n).isRegular 2 hj
      (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  let H (n : ℕ) (c : ℂ) (y : MonopoleFloer.Field D.Slice) : ℂ := ∑ l, r n l c * F n l y
  have hon {n z} (hz : (X n).toChange.datum.IsTrajectoryOfIndex (g n) (g' n) 2 z) :
      (X n).toChange.datum.IsOnTrajectory 2 (z 0) := by
    obtain ⟨x, y, hx, hy, hxy, h2⟩ := hz
    exact ⟨x, y, z, hx.isGenerator, hy.isGenerator, hxy, h2.le, rfl⟩
  let T := D.curvatureMeans S.weight S.test
  -- the clocks
  have hBz := S.region_pathEquiv
  have hCz (z : ℝ → MonopoleFloer.Field D.Slice) :
      S.clock (D.pathEquiv (0, z)) = ⟨T z 0 - T S.path 0, T z 1 - T S.path 1⟩ := by
    simp only [clock, Equiv.symm_apply_apply]
    rfl
  have hB := S.isCondition_region
  have hC : D.spinc.theory.IsCondition fun _ : Unit => S.clock :=
    ((S.isCondition_mean 0).prodMk (S.isCondition_mean 1)).comp (f := fun y : Unit × ℝ × ℝ =>
      Complex.equivRealProdCLM.symm (y.2.1 - T S.path 0, y.2.2 - T S.path 1)) (by fun_prop)
  obtain ⟨_, _, _, _, R, ε, hε, hqR⟩ := id hq
  have hstat := S.isRigidLine.eventually_clockEntries_eq R
    ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).trans Complex.equivRealProdCLM.symm) (hε.comp hφ')
    (c := fun n => (X n).toChange) (fun n y => by rw [hX n, hqR, hξ]; rfl)
    (hr := fun n => (X n).isRegular) (d := fun n => (X n).orientation)
    (fun ρ hρ => (hφ'.eventually (S.eventually_isNearPair h ht hξ hc hk hq hρ)).mono
      fun n hn => (hn (X n) (hX n) _ _ (hg n) (hg' n)).2.2) hB
    S.isPathCondition_region
    (by simpa only [hBz] using S.isOnlyIn h ht hξ hc hk hκ hη hE R)
    ((hBz _).trans_lt (sub_neg.2 S.level_lt))
  -- one of the data
  have hGc' (n z) (hz : (X n).toChange.datum.IsTrajectoryOfIndex (g n) (g' n) 2 z) :=
    hGc n (hon hz) _ (mem_of_mem_nhds (hV n))
  have hHc (n z) (hz : (X n).toChange.datum.IsTrajectoryOfIndex (g n) (g' n) 2 z) c
      (hc : ‖c‖ ≤ S.outer) : ‖H n c (z 0) - D.phaseComponent P i ψ (z 0) (S.point c)‖ ≤ _ :=
    hFc n (hon hz) c hc
  obtain ⟨n, ⟨hreg, σ, hσ⟩, hN, hτ0, hG0, hfh, hhc, hcδ⟩ := (hstat.and
    ((S.eventually_two_le h ht hξ hc hk hq hκ hη hE hφ hX hg hg').and
      ((hQ.eventually_level_lt hi (hδ.comp hφ') fun n => hτ n).and
        ((hQ.eventually_ne_zero hj hGc').and ((hQ.eventually_re_pos hi (hδ.comp hφ')
          (fun n => hτ n) hHc fun n z hz => ⟨(hon hz).isSmoothField.2, hfτ n (hon hz)⟩).and
            ((hQ.eventually_lt_of_eq_zero hi hHc).and
              (hQ.eventually_of_norm_le hi hj hGc' hHc hu.continuous hpos))))))).exists
  have hbase := isBasepointFactor_inv_factor (D := (X n).toChange.datum) P hp
  have hslice (z : ℝ → MonopoleFloer.Field D.Slice) : D.neck.slice (D.pathEquiv (0, z)) 0 = z 0 :=
    slice_pathEquiv ..
  obtain ⟨h1, h2⟩ := hcount n hB (hG n) (s := g n) (t := g' n) fun {z} hz =>
    ⟨fun hb => hG0 z hz (sub_neg.1 ((hBz z).symm.trans_lt hb)).le, fun h0 =>
      (hBz z).trans_lt (sub_neg.2 (hτ0 z hz ⟨(hon hz).isSmoothField.2, h0⟩))⟩
  -- the family of conditions
  let Z (c : ℂ) (v : ℝ × D.Slice → PairSpace) : ℂ :=
    u c * (H n c (D.neck.slice v 0) * conj (G n (D.neck.slice v 0)))
  have hZ (c : ℂ) (z : ℝ → MonopoleFloer.Field D.Slice) :
      Z c (D.pathEquiv (0, z)) = u c * (H n c (z 0) * conj (G n (z 0))) := by
    simp only [Z, hslice]
  have hZc : D.spinc.theory.IsCondition Z := by
    have h3 (t : Finset (Fin (m n))) : D.spinc.theory.IsCondition fun (c : ℂ) v =>
        ∑ l ∈ t, u c * (r n l c * (F n l (D.neck.slice v 0) * conj (G n (D.neck.slice v 0)))) := by
      classical
      induction t using Finset.induction_on with
      | empty => simpa using D.spinc.theory.isCondition_of_contDiff (contDiff_const (c := (0 : ℂ)))
      | insert l t hl ih =>
        simp only [Finset.sum_insert hl]
        exact ((isCondition_mul_conj hbase (hF n l).2 (hG n) ℂ).prodMk ih).comp
          (f := fun y : ℂ × ℂ × ℂ => u y.1 * (r n l y.1 * y.2.1) + y.2.2)
          (((hu.comp contDiff_fst).mul ((Complex.ofRealCLM.contDiff.comp
            ((hF n l).1.comp contDiff_fst)).mul (by fun_prop))).add (by fun_prop))
    simpa only [Z, H, Finset.sum_mul, Finset.mul_sum, mul_assoc] using h3 Finset.univ
  have h4 {z} (hz : (X n).toChange.datum.IsTrajectoryOfIndex (g n) (g' n) 2 z)
      (hb : S.region (D.pathEquiv (0, z)) = 0) : 0 < (f n (D.neck.slice (D.pathEquiv (0, z)) 0) *
        conj (G n (D.neck.slice (D.pathEquiv (0, z)) 0)) * conj (Z 0 (D.pathEquiv (0, z)))).re := by
    rw [hBz, sub_eq_zero] at hb
    rw [hZ, hslice, hu1, one_mul, map_mul, mul_mul_mul_comm, ← map_mul, Complex.mul_conj',
      ← Complex.ofReal_pow, Complex.conj_ofReal, Complex.re_mul_ofReal]
    exact mul_pos (hfh z hz hb.le hb.symm) (pow_pos (norm_pos_iff.2 (hG0 z hz hb.le)) 2)
  have h5 {z} (hz : (X n).toChange.datum.IsTrajectoryOfIndex (g n) (g' n) 2 z)
      (hb : S.region (D.pathEquiv (0, z)) ≤ 0) (c : ℂ) (hc : ‖c‖ ≤ S.outer)
      (h0 : Z c (D.pathEquiv (0, z)) = 0) : S.region (D.pathEquiv (0, z)) < 0 ∧
        (S.inner ≤ ‖c‖ → 0 < (c * conj (S.clock (D.pathEquiv (0, z)))).re) := by
    rw [hBz, sub_nonpos] at hb
    rw [hZ, mul_eq_zero_iff_left (hu0 c),
      mul_eq_zero_iff_right ((map_ne_zero _).2 (hG0 z hz hb))] at h0
    obtain ⟨h6, h7⟩ := hhc z hz hb c hc h0
    refine ⟨(hBz z).trans_lt (sub_neg.2 h6), fun hc' => (h7 hc').trans_eq ?_⟩
    rw [hCz, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have h6 {z} (hz : (X n).toChange.datum.IsTrajectoryOfIndex (g n) (g' n) 2 z)
      (hb : S.region (D.pathEquiv (0, z)) ≤ 0)
      (hc : ‖S.clock (D.pathEquiv (0, z))‖ ≤ 1 / ((n : ℝ) + 1)) :
      S.region (D.pathEquiv (0, z)) ≤ -(1 / ((n : ℝ) + 1)) ∧ ∀ c, S.inner ≤ ‖c‖ → ‖c‖ ≤ S.outer →
        0 < (Z c (D.pathEquiv (0, z)) * conj c).re := by
    rw [hBz] at hb ⊢
    rw [hCz] at hc
    obtain ⟨h7, h8⟩ := hcδ z hz (sub_nonpos.1 hb) hc
    exact ⟨by linarith, fun c hc hc' => (hZ c z).symm ▸ h8 c hc hc'⟩
  have h7 := CountedDatum.clockEntries_eq_of_family (N := (X n).counted) hB (s := g n) (t := g' n)
    (isCondition_mul_conj hbase (hf n) (hG n) Unit) hC hZc
    (fun ha hc hz hb => hN ha hc hz (sub_nonpos.1 ((hBz _).symm.trans_le hb)))
    S.inner_pos S.inner_lt (Nat.one_div_pos_of_nat (n := n)) (Nat.one_div_pos_of_nat (n := n))
    h4 h5 h6 fun hz hb => ⟨h1 hz hb, hreg hz hb⟩
  exact hun n (hσ.symm ▸ σ.isUnit) (h7.symm.trans h2)

omit hQ in
/-- **An entry of the action** is a unit for late data. -/
theorem eventually_isUnit_integralCut (S : D.PassageLine lab E p ψ ξ x k)
    {w : ℝ → D.Slice → Fin 3 → ℝ} {κ : ℝ} {b : ℝ → ℝ} {a η : ℝ}
    (h : D.IsClusterLabelling lab w κ b a η E) {t : ℝ} (ht : t ∈ Icc 0 1)
    (hξ : w t = exactForm D.isLocalFrameOn ξ) {c : D.Slice → Fin 3 → ℝ}
    (hc : D.perturbation = fun _ => (c, 0)) (hk : A x + (k + 1) ≤ a) {q}
    (hq : D.TendsToForm q (w t)) (hκ : 0 < κ) (hη : 2 * η ≤ 1) (hE : 5 * ((a + 4) / κ) + 2 ≤ E)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ X : D.LabelledDatum lab a, X.perturbation = q n →
      ∀ τ : {τ // IsGenericSection D.isLocalFrameOn D.field X.perturbation p τ},
        (∀ c, IsConfiguration D.frame c → ‖τ.1 c -
          spinorInner (direction D.isLocalFrameOn D.field p) (c.spinor p) ψ‖ ≤ δ n) →
        ∀ g g', X.label g = (x, k + 1) → X.label g' = (x, k) →
          IsUnit (integralCut X.orientation τ g g') :=
  (S.eventually_eq_clockEntries h ht hξ hc hk hq hκ hη hE hδ).mono fun _ hn X hX τ hτ g g' hg hg' =>
    let ⟨h1, h2⟩ := hn X hX τ hτ g g' hg hg'
    isUnit_of_mul_isUnit_right (h2 ▸ h1)

end PassageLine

end FurtherProofs.MonopoleKnot.SliceDatum
