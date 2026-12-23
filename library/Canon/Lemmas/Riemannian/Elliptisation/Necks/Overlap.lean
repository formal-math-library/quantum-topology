/-
Overlapping necks: the scales agree and the spheres of one are graphs in the other.
-/
import Canon.Lemmas.Riemannian.Elliptisation.Necks.Radial
import Canon.Lemmas.Riemannian.Elliptisation.Necks.Transition

/-!
# Overlapping necks

If two necks share a point, not too near their ends, and both are good enough, then the scales
are nearly equal and the spheres of one near that point lie in the other, as graphs of nearly
constant functions over its middle sphere.

* `Riemannian.Surgery.exists_overlap`: the sphere through the common point.
* `Riemannian.Surgery.exists_band_overlap`: the spheres of a band.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace

set_option maxSynthPendingDepth 6

noncomputable section

namespace Riemannian.Surgery

open Coord (Space)

universe u

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The logarithm of the radius, through `Riemannian.Neck.logScale`. -/
theorem logScale_eq (z : E) : Neck.logScale z = Real.log 2 / 2 - Real.log ‖z‖ := by
  rw [Neck.logScale, Real.log_pow]
  push_cast
  ring

/-- Continuation along an arc: if a map of a real interval lifts through an injective map `φ` and
the lifts move at most at speed `s` in the logarithm of the radius, the whole of it lifts. -/
theorem exists_lift_of_speed {M : Type*} [TopologicalSpace M] [T2Space M] {φ : E → M} {U : Set E}
    {c : ℝ → M} {T σ s : ℝ} (hT : 0 ≤ T) (hs : 0 ≤ s) (hU : ∀ z, |Real.log ‖z‖ - σ| ≤ s * T →
      z ≠ 0 → z ∈ U) (hU0 : ∀ z ∈ U, z ≠ 0) (hφ : ContinuousOn φ U)
    (hc : ContinuousOn c (Icc 0 T))
    (hstart : ∃ z ∈ U, φ z = c 0 ∧ Real.log ‖z‖ = σ)
    (hstep : ∀ t ∈ Ico 0 T, ∀ z ∈ U, φ z = c t → ∃ δ > 0, ∀ t' ∈ Ioo t (t + δ), t' ≤ T →
      ∃ z' ∈ U, φ z' = c t' ∧ |Real.log ‖z'‖ - Real.log ‖z‖| ≤ s * (t' - t)) :
    ∀ t ∈ Icc 0 T, ∃ z ∈ U, φ z = c t ∧ |Real.log ‖z‖ - σ| ≤ s * T := by
  set K : Set E := {z | Real.exp (σ - s * T) ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp (σ + s * T)} with hK
  have hKc : IsCompact K := (isCompact_closedBall (0 : E) (Real.exp (σ + s * T))).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    fun z hz => mem_closedBall_zero_iff.2 hz.2
  have hmemK : ∀ z, z ≠ 0 → (z ∈ K ↔ |Real.log ‖z‖ - σ| ≤ s * T) := fun z hz => by
    have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
    rw [abs_le, neg_le_sub_iff_le_add, sub_le_iff_le_add', hK, mem_ofPred_eq,
      ← Real.le_log_iff_exp_le hz', ← Real.log_le_iff_le_exp hz']
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hK0 : ∀ z ∈ K, z ≠ 0 := fun z hz => norm_pos_iff.1 ((Real.exp_pos _).trans_le hz.1)
  have hKU : K ⊆ U := fun z hz => hU z ((hmemK z (hK0 z hz)).1 hz) (hK0 z hz)
  let C : Set (ℝ × E) := (Icc 0 T ×ˢ K) ∩
    (fun p => ((φ p.2, c p.1), |Real.log ‖p.2‖ - σ| - s * p.1)) ⁻¹' (diagonal M ×ˢ Iic 0)
  have hCc : IsCompact C := by
    refine (isCompact_Icc.prod hKc).of_isClosed_subset ?_ inter_subset_left
    refine ContinuousOn.preimage_isClosed_of_isClosed ?_ (isClosed_Icc.prod hKc.isClosed)
      (isClosed_diagonal.prod isClosed_Iic)
    refine ((hφ.comp continuousOn_snd fun p hp => hKU hp.2).prodMk
      (hc.comp continuousOn_fst fun p hp => hp.1)).prodMk (ContinuousOn.sub ?_ (by fun_prop))
    exact ((continuous_norm.comp continuous_snd).continuousOn.log fun p hp =>
      norm_ne_zero_iff.2 (hK0 _ hp.2)).sub continuousOn_const |>.abs
  set S := Prod.fst '' C with hS
  have hmem : ∀ t z, t ∈ Icc 0 T → z ∈ U → φ z = c t → |Real.log ‖z‖ - σ| ≤ s * t → t ∈ S :=
    fun t z ht hz h1 h2 => ⟨(t, z), ⟨⟨ht, (hmemK z (hU0 z hz)).2
      (h2.trans (mul_le_mul_of_nonneg_left ht.2 hs))⟩, h1,
      show |Real.log ‖z‖ - σ| - s * t ≤ 0 by linarith⟩, rfl⟩
  have hall : Icc 0 T ⊆ S := by
    refine ((hCc.image continuous_fst).isClosed.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin
      ?_ ?_
    · obtain ⟨z, hz, hz0, hzσ⟩ := hstart
      exact hmem 0 z (left_mem_Icc.2 hT) hz hz0 (by simp [hzσ])
    rintro t ⟨⟨⟨t, z⟩, ⟨⟨-, hzK⟩, hzt, hzs⟩, rfl⟩, ht⟩
    obtain ⟨δ, hδ, hd⟩ := hstep t ht z (hKU hzK) hzt
    filter_upwards [Ioo_mem_nhdsGT (show t < min (t + δ) T from lt_min (by linarith) ht.2)]
      with t' ht'
    have ht'T : t' ≤ T := (ht'.2.trans_le (min_le_right _ _)).le
    obtain ⟨z', hz', hzt', hzs'⟩ := hd t' ⟨ht'.1, ht'.2.trans_le (min_le_left _ _)⟩ ht'T
    refine hmem t' z' ⟨ht.1.trans ht'.1.le, ht'T⟩ hz' hzt' ?_
    have hzs₀ : |Real.log ‖z‖ - σ| - s * t ≤ 0 := hzs
    calc |Real.log ‖z'‖ - σ| ≤ |Real.log ‖z'‖ - Real.log ‖z‖| + |Real.log ‖z‖ - σ| :=
          abs_sub_le _ _ _
      _ ≤ s * t' := by linarith
  intro t ht
  obtain ⟨⟨t', z⟩, ⟨⟨-, hzK⟩, hzt, -⟩, rfl⟩ := hall ht
  exact ⟨z, hKU hzK, hzt, (hmemK z (hK0 z hzK)).1 hzK⟩

/-- Continuation along a curve: if a curve in a second neck starts in a first, and its transition to
the first moves at most at speed `s` in the logarithm of the radius, it stays in the first. -/
theorem IsNeck.exists_lift_along {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
    {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
      (fun x : M => TangentSpace (𝓡 3) x)} {ε Q Q' : ℝ} {φ ψ : Space 3 → M} (hA : IsNeck g ε Q φ)
    (hB : IsNeck g ε Q' ψ) (hε : ε < 2) {γ γ' : ℝ → E} {T s : ℝ} {x : E} (hT : 0 ≤ T) (hs : 0 ≤ s)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt γ (γ' t) t) (hγU : ∀ t ∈ Icc 0 T, γ t ∈ shell 3 ε⁻¹)
    (hx : x ∈ shell 3 ε⁻¹) (hx0 : φ x = ψ (γ 0)) (hroom : |Real.log ‖x‖| + s * T < ε⁻¹)
    (hspeed : ∀ t ∈ Icc 0 T, ψ (γ t) ∈ φ '' shell 3 ε⁻¹ →
      |⟪invFunOn φ (shell 3 ε⁻¹) (ψ (γ t)),
          fderiv ℝ (invFunOn φ (shell 3 ε⁻¹) ∘ ψ) (γ t) (γ' t)⟫ /
        ‖invFunOn φ (shell 3 ε⁻¹) (ψ (γ t))‖ ^ 2| ≤ s) :
    ∀ t ∈ Icc 0 T, ψ (γ t) ∈ φ '' shell 3 ε⁻¹ ∧
      |Real.log ‖invFunOn φ (shell 3 ε⁻¹) (ψ (γ t))‖ - Real.log ‖x‖| ≤ s * T := by
  set U := shell 3 ε⁻¹
  set τ : E → E := invFunOn φ U ∘ ψ with hτdef
  have hband : ∀ z : E, |Real.log ‖z‖ - Real.log ‖x‖| ≤ s * T → z ≠ 0 → z ∈ U := fun z hz hz0 => by
    have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz0
    obtain ⟨h₁, h₂⟩ := abs_le.1 hz
    obtain ⟨h₃, h₄⟩ := abs_lt.1 (show |Real.log ‖x‖| < ε⁻¹ - s * T by linarith)
    exact ⟨(Real.lt_log_iff_exp_lt hz').1 (by linarith),
      (Real.log_lt_iff_lt_exp hz').1 (by linarith)⟩
  have hτ : ∀ w, ∀ r, φ w = ψ r → w ∈ U → τ r = w := fun w r h hw => by
    rw [hτdef, comp_apply, ← h]
    exact hA.injOn.leftInvOn_invFunOn hw
  have hstep : ∀ t ∈ Ico 0 T, ∀ w ∈ U, φ w = (ψ ∘ γ) t → ∃ δ > 0, ∀ t' ∈ Ioo t (t + δ),
      t' ≤ T → ∃ z' ∈ U, φ z' = (ψ ∘ γ) t' ∧
        |Real.log ‖z'‖ - Real.log ‖w‖| ≤ s * (t' - t) := by
    intro t ht w hw hwt
    have htI : t ∈ Icc 0 T := Ico_subset_Icc_self ht
    have hev := (hd t htI).continuousAt.eventually
      (hA.transition hB hε (hγU t htI) ⟨w, hw, hwt⟩).2
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨δ, hδ, fun t' ht' ht'T => ?_⟩
    have hgood : ∀ r ∈ Icc t t', r ∈ Icc 0 T ∧ τ (γ r) ∈ U ∧ φ (τ (γ r)) = ψ (γ r) := fun r hr => by
      have := hball (y := r) (by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hr.1])]; linarith [hr.2, ht'.2])
      exact ⟨⟨ht.1.trans hr.1, hr.2.trans ht'T⟩, this.2.1, this.2.2⟩
    obtain ⟨-, h1, h2⟩ := hgood t' (right_mem_Icc.2 ht'.1.le)
    refine ⟨τ (γ t'), h1, h2, ?_⟩
    have hbound := (convex_Icc t t').norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r => Neck.logScale (τ (γ r)))
      (f' := fun r => fderiv ℝ Neck.logScale (τ (γ r)) (fderiv ℝ τ (γ r) (γ' r))) (C := s)
      (fun r hr => ?_) (fun r hr => ?_) (left_mem_Icc.2 ht'.1.le) (right_mem_Icc.2 ht'.1.le)
    · rw [← hτ w (γ t) hwt hw, abs_sub_comm]
      rw [Real.norm_eq_abs, logScale_eq, logScale_eq, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [ht'.1] : (0 : ℝ) ≤ t' - t)] at hbound
      convert hbound using 2
      ring
    · obtain ⟨hrI, hrU, hrφ⟩ := hgood r hr
      have hc := (hA.transition hB hε (hγU r hrI) ⟨_, hrU, hrφ⟩).1
      exact ((Neck.hasFDerivAt_logScale (ne_zero_of_mem_shell hrU)).differentiableAt.hasFDerivAt
        |>.comp_hasDerivAt r ((hc.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r
          (hd r hrI))).hasDerivWithinAt
    · obtain ⟨hrI, hrU, hrφ⟩ := hgood r hr
      rw [Neck.fderiv_logScale (ne_zero_of_mem_shell hrU), neg_mul, norm_neg, Real.norm_eq_abs,
        inv_mul_eq_div]
      exact hspeed r hrI ⟨_, hrU, hrφ⟩
  intro t ht
  obtain ⟨w, hwU, hw, hwσ⟩ := exists_lift_of_speed (φ := φ) (U := U) (c := ψ ∘ γ)
    (σ := Real.log ‖x‖) hT hs hband (fun z hz => ne_zero_of_mem_shell hz)
    hA.contMDiffOn.continuousOn
    (hB.contMDiffOn.continuousOn.comp (fun t ht => (hd t ht).continuousAt.continuousWithinAt) hγU)
    ⟨x, hx, hx0, rfl⟩ hstep t ht
  refine ⟨⟨w, hwU, hw⟩, ?_⟩
  rw [show invFunOn φ U (ψ (γ t)) = w from hτ w (γ t) hw hwU]
  exact hwσ

/-- The transition of good necks nearly preserves the metric and the axis. -/
theorem exists_transition_bounds {θ : ℝ} (hθ : 0 < θ) :
    ∃ ε₀ > 0, ε₀ < 2 ∧ ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace (Space 3) M]
      [IsManifold (𝓡 3) ∞ M] {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
        (fun x : M => TangentSpace (𝓡 3) x)} {ε Q Q' : ℝ} {φ ψ : Space 3 → M},
      ε ≤ ε₀ → IsNeck g ε Q φ → IsNeck g ε Q' ψ → ∀ w ∈ shell 3 ε⁻¹, ψ w ∈ φ '' shell 3 ε⁻¹ →
      |Q' / Q - 1| ≤ θ ∧ ∀ u : Space 3,
        |(‖fderiv ℝ (invFunOn φ (shell 3 ε⁻¹) ∘ ψ) w u‖ /
            ‖invFunOn φ (shell 3 ε⁻¹) (ψ w)‖) ^ 2 - (‖u‖ / ‖w‖) ^ 2| ≤ θ * (‖u‖ / ‖w‖) ^ 2 ∧
        |(⟪invFunOn φ (shell 3 ε⁻¹) (ψ w), fderiv ℝ (invFunOn φ (shell 3 ε⁻¹) ∘ ψ) w u⟫ /
            ‖invFunOn φ (shell 3 ε⁻¹) (ψ w)‖ ^ 2) ^ 2 - (⟪w, u⟫ / ‖w‖ ^ 2) ^ 2| ≤
          θ * (‖u‖ / ‖w‖) ^ 2 := by
  obtain ⟨ε₁, hε₁, htr⟩ := Neck.exists_transition_close hθ
  refine ⟨min ε₁ (1 / 2), lt_min hε₁ (by norm_num), by linarith [min_le_right ε₁ (1 / 2)], ?_⟩
  intro M _ _ _ g ε Q Q' φ ψ hεε hA hB w hw hm
  have hε : ε ≤ 1 / 2 := hεε.trans (min_le_right _ _)
  obtain ⟨hc, hev⟩ := hA.transition hB (by linarith) hw hm
  exact htr _ _ _ _ ((hA.isNearCylinder hε).mono (hεε.trans (min_le_left _ _)))
    ((hB.isNearCylinder hε).mono (hεε.trans (min_le_left _ _))) _ w (Q' / Q) hw
    hev.self_of_nhds.2.1 hc (div_pos hB.scale_pos hA.scale_pos)
    (hA.transition_pullback hB (by linarith) hw hm)

/-- **Overlapping necks.** If the point `ψ y` of a good neck is the point `φ x` of another, at
distance more than `η` from its ends, then the scales agree up to `η` and the sphere of the first
through the point is the graph in the other of a function within `η` of `log |x|`. -/
theorem exists_overlap {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ > 0, ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace (Space 3) M]
      [IsManifold (𝓡 3) ∞ M] (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
        (fun x : M => TangentSpace (𝓡 3) x)) (ε Q Q' : ℝ) (φ ψ : Space 3 → M),
      ε ≤ ε₀ → IsNeck g ε Q φ → IsNeck g ε Q' ψ → ∀ x y : Space 3, x ∈ shell 3 ε⁻¹ →
      y ∈ shell 3 ε⁻¹ → φ x = ψ y → |Real.log ‖x‖| + η < ε⁻¹ →
      |Q' / Q - 1| ≤ η ∧ ∃ u : sphere (0 : Space 3) 1 → ℝ, Continuous u ∧
        (∀ θ, |u θ - Real.log ‖x‖| ≤ η) ∧
        range (fun θ : sphere (0 : Space 3) 1 => φ (Real.exp (u θ) • (θ : Space 3))) =
          ψ '' sphere (0 : Space 3) ‖y‖ := by
  set s := η / 4 with hs
  set θ := min (min (1 / 4) η) (s ^ 2) with hθ'
  have hθ : 0 < θ := lt_min (lt_min (by norm_num) hη) (by positivity)
  have hθ₁ : θ ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hθ₂ : θ ≤ η := (min_le_left _ _).trans (min_le_right _ _)
  have hθ₃ : θ ≤ s ^ 2 := min_le_right _ _
  obtain ⟨ε₁, hε₁, hε₁2, hbd⟩ := exists_transition_bounds.{u} hθ
  refine ⟨ε₁, hε₁, ?_⟩
  intro M _ _ _ _ g ε Q Q' φ ψ hεε hA hB x y hx hy hxy hroom
  have hε : ε < 2 := hεε.trans_lt hε₁2
  set U := shell 3 ε⁻¹ with hU
  set r := ‖y‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 (ne_zero_of_mem_shell hy)
  refine ⟨(hbd hεε hA hB y hy ⟨x, hx, hxy⟩).1.trans hθ₂, ?_⟩
  have hsπ : s * Real.pi ≤ η := by nlinarith [Real.pi_le_four]
  have hsr : ∀ w : E, ‖w‖ = r → w ∈ U := fun w hw => by
    rw [hU, shell, mem_ofPred_eq, hw, hr]; exact hy
  -- the sphere stays in the neck
  have hsphere : ∀ w : E, ‖w‖ = r →
      ψ w ∈ φ '' U ∧ |Real.log ‖invFunOn φ U (ψ w)‖ - Real.log ‖x‖| ≤ η := by
    intro w hw
    have hun : ∀ v : E, ‖v‖ = r → ‖r⁻¹ • v‖ = 1 := fun v hv => by
      rw [norm_smul, hv, norm_inv, Real.norm_of_nonneg hr0.le, inv_mul_cancel₀ hr0.ne']
    obtain ⟨e, T, he, hye, hT, hz⟩ := Neck.exists_cos_sin_eq (hun y rfl) (hun w hw)
    set y₁ := r⁻¹ • y with hy₁
    have hy₁n : ‖y₁‖ = 1 := hun y rfl
    set γ : ℝ → E := fun t => r • (Real.cos t • y₁ + Real.sin t • e) with hγ
    set γ' : ℝ → E := fun t => r • (-Real.sin t • y₁ + Real.cos t • e) with hγ'
    have h1 : ∀ a b : ℝ, ‖a • y₁ + b • e‖ ^ 2 = a ^ 2 + b ^ 2 := fun a b => by
      rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hye, norm_smul a y₁,
        norm_smul b e, hy₁n, he]
      simp
    have hn : ∀ t, ‖γ t‖ = r ∧ ‖γ' t‖ = r ∧ ⟪γ t, γ' t⟫ = 0 := fun t => by
      refine ⟨?_, ?_, ?_⟩
      · rw [hγ, norm_smul, Real.norm_of_nonneg hr0.le, mul_right_eq_self₀]
        left
        rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, h1, Real.cos_sq_add_sin_sq]
      · rw [hγ', norm_smul, Real.norm_of_nonneg hr0.le, mul_right_eq_self₀]
        left
        rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, h1, neg_sq,
          Real.sin_sq_add_cos_sq]
      · simp only [hγ, hγ', inner_add_left, inner_add_right, real_inner_smul_left,
          real_inner_smul_right, real_inner_self_eq_norm_sq, hy₁n, he, hye,
          real_inner_comm y₁ e]
        ring
    have hγd : ∀ t, HasDerivAt γ (γ' t) t := fun t =>
      (((Real.hasDerivAt_cos t).smul_const y₁).add
        ((Real.hasDerivAt_sin t).smul_const e)).const_smul r
    have hγT : γ T = w := by
      rw [hγ]; dsimp only; rw [← hz, smul_inv_smul₀ hr0.ne']
    have hγ0 : γ 0 = y := by simp [hγ, hy₁, smul_inv_smul₀ hr0.ne']
    obtain ⟨h, h'⟩ := hA.exists_lift_along hB hε (γ := γ) (γ' := γ') (T := T) (s := s) hT.1
      (by positivity) (fun t _ => hγd t) (fun t _ => hsr _ (hn t).1) hx (by rw [hγ0, hxy])
      (by linarith [mul_le_mul_of_nonneg_left hT.2 (show 0 ≤ s by positivity)])
      (fun t _ hm => by
        have hb := ((hbd hεε hA hB (γ t) (hsr _ (hn t).1) hm).2 (γ' t)).2
        rw [(hn t).2.2, (hn t).2.1, (hn t).1, div_self hr0.ne'] at hb
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
          zero_div, one_pow, mul_one, abs_pow, sq_abs] at hb
        exact abs_le_of_sq_le_sq' (hb.trans hθ₃) (by positivity) |> abs_le.2) T ⟨hT.1, le_rfl⟩
    rw [hγT] at h h'
    exact ⟨h, h'.trans ((mul_le_mul_of_nonneg_left hT.2 (by positivity)).trans hsπ)⟩
  set τ : E → E := fun z => invFunOn φ U (ψ (r • z)) with hτ
  have hrz : ∀ z : E, ‖z‖ = 1 → ‖r • z‖ = r := fun z hz => by
    rw [norm_smul, hz, Real.norm_of_nonneg hr0.le, mul_one]
  have hτU : ∀ z : E, ‖z‖ = 1 → τ z ∈ U ∧ φ (τ z) = ψ (r • z) ∧
      ContDiffAt ℝ ∞ (invFunOn φ U ∘ ψ) (r • z) := fun z hz => by
    obtain ⟨hc, hev⟩ := hA.transition hB hε (hsr _ (hrz z hz)) (hsphere _ (hrz z hz)).1
    exact ⟨hev.self_of_nhds.2.1, hev.self_of_nhds.2.2, hc⟩
  obtain ⟨u, hu, hrange⟩ := Neck.exists_radial_graph (τ := τ)
    (fun z hz => ContDiffAt.comp (g := invFunOn φ U ∘ ψ) (f := fun z : E => r • z) z
      (hτU z hz).2.2 (contDiffAt_id.const_smul r))
    (fun z hz => ne_zero_of_mem_shell (hτU z hz).1) fun z v hz hzv a hav => by
      obtain ⟨h1, h2⟩ := (hbd hεε hA hB _ (hsr _ (hrz z hz)) (hsphere _ (hrz z hz)).1).2 (r • v)
      have hd : fderiv ℝ τ z v = fderiv ℝ (invFunOn φ U ∘ ψ) (r • z) (r • v) := by
        have := fderiv_comp (g := invFunOn φ U ∘ ψ) (f := fun z : E => r • z) z
          ((hτU z hz).2.2.differentiableAt (by simp)) (by fun_prop)
        rw [show τ = (invFunOn φ U ∘ ψ) ∘ fun z : E => r • z from rfl, this,
          ContinuousLinearMap.comp_apply, fderiv_fun_const_smul (by fun_prop), fderiv_fun_id]
        rfl
      rw [← hd, hav, show invFunOn φ U (ψ (r • z)) = τ z from rfl] at h1 h2
      have hn : (0 : ℝ) < ‖τ z‖ := norm_pos_iff.2 (ne_zero_of_mem_shell (hτU z hz).1)
      rw [norm_smul, mul_div_assoc, div_self hn.ne', mul_one, Real.norm_eq_abs, sq_abs,
        norm_smul, hrz z hz, Real.norm_of_nonneg hr0.le, mul_div_cancel_left₀ _ hr0.ne'] at h1
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, mul_div_assoc,
        div_self (pow_pos hn 2).ne', mul_one, real_inner_smul_left, real_inner_smul_right, hzv,
        norm_smul r v, hrz z hz, Real.norm_of_nonneg hr0.le,
        mul_div_cancel_left₀ _ hr0.ne'] at h2
      simp only [mul_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sub_zero, abs_pow, sq_abs] at h2
      have : ‖v‖ ^ 2 = 0 := by nlinarith [abs_le.1 h1, sq_nonneg ‖v‖]
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  refine ⟨u, hu, fun p => ?_, ?_⟩
  · obtain ⟨z, hz, hzp⟩ := hrange.le (mem_range_self p)
    have hn := congrArg (fun v => Real.log ‖v‖) hzp
    simp only [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      mem_sphere_zero_iff_norm.1 p.2, mul_one, Real.log_exp] at hn
    rw [← hn]
    exact (hsphere _ (hrz z (mem_sphere_zero_iff_norm.1 hz))).2
  · rw [range_comp' φ (fun θ : sphere (0 : E) 1 => Real.exp (u θ) • (θ : E)), hrange, image_image]
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz1 := mem_sphere_zero_iff_norm.1 hz
      exact ⟨r • z, mem_sphere_zero_iff_norm.2 (hrz z hz1), (hτU z hz1).2.1.symm⟩
    · rintro ⟨w, hw, rfl⟩
      have hw' := mem_sphere_zero_iff_norm.1 hw
      have h1 : ‖r⁻¹ • w‖ = 1 := by
        rw [norm_smul, hw', norm_inv, Real.norm_of_nonneg hr0.le, inv_mul_cancel₀ hr0.ne']
      refine ⟨r⁻¹ • w, mem_sphere_zero_iff_norm.2 h1, ?_⟩
      show φ (τ (r⁻¹ • w)) = ψ w
      rw [(hτU _ h1).2.1, smul_inv_smul₀ hr0.ne']

/-- **Bands in overlapping necks.** If two good necks share a point within axial distance `L` of
both middles, then the part of the second within `L` of its middle lies in the first, and each
sphere there is the graph of a function that varies by at most `η`. -/
theorem exists_band_overlap {L η : ℝ} (hL : 0 ≤ L) (hη : 0 < η) :
    ∃ ε₀ > 0, ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace (Space 3) M]
      [IsManifold (𝓡 3) ∞ M] (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
        (fun x : M => TangentSpace (𝓡 3) x)) (ε Q Q' : ℝ) (φ ψ : Space 3 → M),
      ε ≤ ε₀ → IsNeck g ε Q φ → IsNeck g ε Q' ψ → ∀ x y : Space 3, x ≠ 0 → y ≠ 0 →
      |Real.log ‖x‖| ≤ L → |Real.log ‖y‖| ≤ L → φ x = ψ y →
      |Q' / Q - 1| ≤ η ∧
      (∀ z : Space 3, z ≠ 0 → |Real.log ‖z‖| ≤ L → ψ z ∈ φ '' shell 3 ε⁻¹) ∧
      ∀ r, 0 < r → |Real.log r| ≤ L → ∃ u : sphere (0 : Space 3) 1 → ℝ, Continuous u ∧
        (∀ θ, |u θ| ≤ 5 * L + η) ∧ (∀ θ θ', |u θ - u θ'| ≤ η) ∧
        range (fun θ : sphere (0 : Space 3) 1 => φ (Real.exp (u θ) • (θ : Space 3))) =
          ψ '' sphere (0 : Space 3) r := by
  set η₁ := min (η / 2) (1 / 2)
  have hη₁ : 0 < η₁ := lt_min (by positivity) (by norm_num)
  have hη₁η : η₁ ≤ η / 2 := min_le_left _ _
  have hη₁1 : η₁ ≤ 1 / 2 := min_le_right _ _
  obtain ⟨ε₁, hε₁, hov⟩ := exists_overlap.{u} hη₁
  obtain ⟨ε₂, hε₂, hε₂2, hbd⟩ := exists_transition_bounds.{u} (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨min (min ε₁ ε₂) (1 / (5 * L + 1)), lt_min (lt_min hε₁ hε₂) (by positivity), ?_⟩
  intro M _ _ _ _ g ε Q Q' φ ψ hεε hA hB x y hx0 hy0 hxL hyL hxy
  have hεA : ε ≤ ε₁ := hεε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεB : ε ≤ ε₂ := hεε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hinv : 5 * L + 1 ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hA.quality_pos]
    simpa [one_div] using hεε.trans (min_le_right _ _)
  have hband : ∀ z : E, z ≠ 0 → |Real.log ‖z‖| ≤ 5 * L → z ∈ shell 3 ε⁻¹ := fun z hz hzL => by
    have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
    obtain ⟨h₁, h₂⟩ := abs_le.1 hzL
    exact ⟨(Real.lt_log_iff_exp_lt hz').1 (by linarith),
      (Real.log_lt_iff_lt_exp hz').1 (by linarith)⟩
  have hx : x ∈ shell 3 ε⁻¹ := hband x hx0 (by linarith)
  have hy : y ∈ shell 3 ε⁻¹ := hband y hy0 (by linarith)
  have hgr : ∀ r, 0 < r → |Real.log r| ≤ L → ∃ u : sphere (0 : Space 3) 1 → ℝ, Continuous u ∧
      (∀ θ, |u θ| ≤ 5 * L + η) ∧ (∀ θ θ', |u θ - u θ'| ≤ η) ∧
      (∀ θ, |u θ| < ε⁻¹) ∧
      range (fun θ : sphere (0 : Space 3) 1 => φ (Real.exp (u θ) • (θ : Space 3))) =
        ψ '' sphere (0 : Space 3) r := by
    intro r hr hrL
    have hyn : 0 < ‖y‖ := norm_pos_iff.2 hy0
    set k := Real.log r - Real.log ‖y‖ with hk
    have hkL : |k| ≤ 2 * L := by
      obtain ⟨h₁, h₂⟩ := abs_le.1 hrL
      obtain ⟨h₃, h₄⟩ := abs_le.1 hyL
      exact abs_le.2 ⟨by linarith, by linarith⟩
    set γ : ℝ → E := fun t => Real.exp (t * k) • y with hγ
    set γ' : ℝ → E := fun t => (Real.exp (t * k) * k) • y with hγ'
    have hn : ∀ t, ‖γ t‖ = Real.exp (t * k) * ‖y‖ := fun t => by
      rw [hγ, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hγd : ∀ t, HasDerivAt γ (γ' t) t := fun t => by
      simpa [hγ, hγ'] using (((hasDerivAt_id t).mul_const k).exp).smul_const y
    have hγU : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ shell 3 ε⁻¹ := fun t ht => by
      refine hband _ (smul_ne_zero (Real.exp_pos _).ne' hy0) ?_
      rw [hn, Real.log_mul (Real.exp_pos _).ne' hyn.ne', Real.log_exp]
      calc |t * k + Real.log ‖y‖| ≤ |t * k| + |Real.log ‖y‖| := abs_add_le _ _
        _ ≤ 1 * (2 * L) + L := by
          rw [abs_mul, abs_of_nonneg ht.1]
          gcongr
          exact ht.2
        _ ≤ 5 * L := by linarith
    obtain ⟨hm, hd⟩ := hA.exists_lift_along hB (hεB.trans_lt hε₂2) (γ := γ) (γ' := γ') (T := 1)
      (s := 2 * |k|) zero_le_one (by positivity) (fun t _ => hγd t) hγU hx
      (by simp [hγ, hxy]) (by linarith) (fun t ht hm => by
        have hb := ((hbd hεB hA hB (γ t) (hγU t ht) hm).2 (γ' t)).2
        have e1 : ⟪γ t, γ' t⟫ / ‖γ t‖ ^ 2 = k := by
          rw [hn, hγ, hγ']
          simp only [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
          field_simp
        have e2 : (‖γ' t‖ / ‖γ t‖) ^ 2 = k ^ 2 := by
          rw [hn, hγ', norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          field_simp
          rw [sq_abs]
        rw [e1, e2] at hb
        refine abs_le.2 (abs_le_of_sq_le_sq' ?_ (by positivity))
        rw [mul_pow, sq_abs]
        linarith [(abs_le.1 hb).2, sq_nonneg k]) 1 (right_mem_Icc.2 zero_le_one)
    have hγ1 : ‖γ 1‖ = r := by
      rw [hn, one_mul, hk, Real.exp_sub, Real.exp_log hr, Real.exp_log hyn,
        div_mul_cancel₀ _ hyn.ne']
    obtain ⟨x₁, hx₁, hxy₁⟩ := hm
    rw [← hxy₁, hA.injOn.leftInvOn_invFunOn hx₁] at hd
    have hx₁L : |Real.log ‖x₁‖| ≤ 5 * L := by
      obtain ⟨h₁, h₂⟩ := abs_le.1 hd
      obtain ⟨h₃, h₄⟩ := abs_le.1 hxL
      exact abs_le.2 ⟨by linarith, by linarith⟩
    obtain ⟨-, u, hu, hclose, hrange⟩ := hov g ε Q Q' φ ψ hεA hA hB x₁ (γ 1) hx₁
      (hγU 1 (right_mem_Icc.2 zero_le_one)) hxy₁ (by linarith)
    have hub : ∀ θ, |u θ| ≤ 5 * L + η₁ := fun θ => by
      have := abs_sub_abs_le_abs_sub (u θ) (Real.log ‖x₁‖)
      linarith [hclose θ]
    refine ⟨u, hu, fun θ => (hub θ).trans (by linarith), fun θ θ' => ?_,
      fun θ => lt_of_le_of_lt (hub θ) (by linarith), hγ1 ▸ hrange⟩
    calc |u θ - u θ'| ≤ |u θ - Real.log ‖x₁‖| + |Real.log ‖x₁‖ - u θ'| := abs_sub_le _ _ _
      _ ≤ η := by rw [abs_sub_comm (Real.log ‖x₁‖)]; linarith [hclose θ, hclose θ']
  obtain ⟨hQ, -⟩ := hov g ε Q Q' φ ψ hεA hA hB x y hx hy hxy (by linarith)
  refine ⟨hQ.trans (by linarith), fun z hz hzL => ?_, fun r hr hrL => ?_⟩
  · obtain ⟨u, -, -, -, hu, hrange⟩ := hgr ‖z‖ (norm_pos_iff.2 hz) hzL
    obtain ⟨θ, hθ⟩ := hrange.symm.le ⟨z, mem_sphere_zero_iff_norm.2 rfl, rfl⟩
    refine ⟨Real.exp (u θ) • (θ : E), ?_, hθ⟩
    obtain ⟨h₁, h₂⟩ := abs_lt.1 (hu θ)
    rw [shell, mem_ofPred_eq, norm_smul, mem_sphere_zero_iff_norm.1 θ.2, mul_one,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact ⟨Real.exp_lt_exp.2 h₁, Real.exp_lt_exp.2 h₂⟩
  · obtain ⟨u, h1, h2, h3, -, h4⟩ := hgr r hr hrL
    exact ⟨u, h1, h2, h3, h4⟩

end Riemannian.Surgery
