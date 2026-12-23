/-
Plane fields with a regular zero.
-/
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Module.Determinant

/-!
# Joining plane fields with a regular zero

Two vector fields of the plane with a zero at `0`, whose derivatives there have determinants of one
sign, are joined near `0` by fields with no other zero.

## Main result

* `Manifold3.exists_joining_field`: the fields between two given ones.
-/

open Set Filter Topology Metric
open scoped ComplexConjugate

noncomputable section

namespace Manifold3

/-- A real linear map of the plane is `a z + b \bar z`, and its determinant is `|a|² - |b|²`. -/
theorem exists_eq_mul_add_mul_conj (L : ℂ →L[ℝ] ℂ) :
    ∃ p : ℂ × ℂ, (∀ z, L z = p.1 * z + p.2 * conj z) ∧ L.det = ‖p.1‖ ^ 2 - ‖p.2‖ ^ 2 := by
  refine ⟨((L 1 - Complex.I * L Complex.I) / 2, (L 1 + Complex.I * L Complex.I) / 2),
    fun z => ?_, ?_⟩
  · have h : L z = z.re * L 1 + z.im * L Complex.I := by
      conv_lhs => rw [← Complex.re_add_im z, ← mul_one (z.re : ℂ), ← Complex.real_smul,
        ← Complex.real_smul, map_add, map_smul, map_smul]
      rfl
    rw [h]
    apply Complex.ext <;> simp <;> ring
  · rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp [LinearMap.toMatrix_apply, Complex.normSq_apply]
    ring

/-- Two pairs of complex numbers, the first larger than the second, are joined by such pairs. -/
theorem joinedIn_norm_lt {p q : ℂ × ℂ} (hp : ‖p.2‖ < ‖p.1‖) (hq : ‖q.2‖ < ‖q.1‖) :
    JoinedIn {r : ℂ × ℂ | ‖r.2‖ < ‖r.1‖} p q := by
  have h1 : ∀ r : ℂ × ℂ, ‖r.2‖ < ‖r.1‖ → JoinedIn {r : ℂ × ℂ | ‖r.2‖ < ‖r.1‖} r (r.1, 0) := by
    rintro r hr
    refine JoinedIn.of_segment_subset ?_
    rintro _ ⟨a, b, ha, hb, hab, rfl⟩
    have h2 : a • r.1 + b • r.1 = r.1 := by rw [← add_smul, hab, one_smul]
    have h3 : a * ‖r.2‖ ≤ ‖r.2‖ := mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    change ‖a • r.2 + b • (0 : ℂ)‖ < ‖a • r.1 + b • r.1‖
    rw [h2, smul_zero, add_zero, norm_smul, Real.norm_of_nonneg ha]
    exact h3.trans_lt hr
  have h2 : IsPathConnected ({0}ᶜ : Set ℂ) :=
    isPathConnected_compl_singleton_of_one_lt_rank
      (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) 0
  have h3 := (h2.image (f := fun z : ℂ => (z, (0 : ℂ))) (by fun_prop)).joinedIn (p.1, 0)
    ⟨p.1, norm_pos_iff.1 ((norm_nonneg _).trans_lt hp), rfl⟩ (q.1, 0)
    ⟨q.1, norm_pos_iff.1 ((norm_nonneg _).trans_lt hq), rfl⟩
  refine ((h1 p hp).trans (h3.mono ?_)).trans (h1 q hq).symm
  rintro _ ⟨z, hz, rfl⟩
  simpa using hz

/-- The coefficients of two linear maps with determinants of one sign are joined by those of
invertible maps. -/
theorem exists_invertible_path {p q : ℂ × ℂ}
    (h : 0 < (‖p.1‖ ^ 2 - ‖p.2‖ ^ 2) * (‖q.1‖ ^ 2 - ‖q.2‖ ^ 2)) :
    ∃ γ : ℝ → ℂ × ℂ, Continuous γ ∧ γ 0 = p ∧ γ 1 = q ∧ ∀ t, ‖(γ t).1‖ ≠ ‖(γ t).2‖ := by
  have key : ∀ p q : ℂ × ℂ, ‖p.2‖ < ‖p.1‖ → ‖q.2‖ < ‖q.1‖ →
      ∃ γ : ℝ → ℂ × ℂ, Continuous γ ∧ γ 0 = p ∧ γ 1 = q ∧ ∀ t, ‖(γ t).2‖ < ‖(γ t).1‖ := by
    intro p q hp hq
    have h1 := joinedIn_norm_lt hp hq
    exact ⟨h1.somePath.extend, h1.somePath.continuous_extend, h1.somePath.extend_zero,
      h1.somePath.extend_one, fun t => h1.somePath_mem _⟩
  rcases mul_pos_iff.1 h with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · obtain ⟨γ, hγ, h0, h1, h2⟩ := key p q
      (lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (sub_pos.1 hp))
      (lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (sub_pos.1 hq))
    exact ⟨γ, hγ, h0, h1, fun t => (h2 t).ne'⟩
  · obtain ⟨γ, hγ, h0, h1, h2⟩ := key p.swap q.swap
      (lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (sub_neg.1 hp))
      (lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (sub_neg.1 hq))
    exact ⟨fun t => (γ t).swap, continuous_swap.comp hγ, by simp [h0], by simp [h1],
      fun t => (h2 t).ne⟩

/-- **Joining two fields.**  Two plane fields with a zero at `0`, whose derivatives there have
determinants of one sign, are joined near `0` by fields without other zeros. -/
theorem exists_joining_field {F₀ F₁ : ℂ → ℂ} {L₀ L₁ : ℂ →L[ℝ] ℂ} (h₀ : F₀ 0 = 0) (h₁ : F₁ 0 = 0)
    (hd₀ : HasFDerivAt F₀ L₀ 0) (hd₁ : HasFDerivAt F₁ L₁ 0) (hL : 0 < L₀.det * L₁.det)
    (hc₀ : ∀ᶠ z in 𝓝 0, ContinuousAt F₀ z) (hc₁ : ∀ᶠ z in 𝓝 0, ContinuousAt F₁ z) :
    ∃ δ > 0, ∃ F : ℝ → ℂ → ℂ, ContinuousOn (fun q : ℝ × ℂ => F q.1 q.2) (Icc 0 1 ×ˢ ball 0 δ) ∧
      (∀ z ∈ ball (0 : ℂ) δ, F 0 z = F₀ z ∧ F 1 z = F₁ z) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ ball (0 : ℂ) δ, F t z = 0 ↔ z = 0 := by
  obtain ⟨p, hp, hp'⟩ := exists_eq_mul_add_mul_conj L₀
  obtain ⟨q, hq, hq'⟩ := exists_eq_mul_add_mul_conj L₁
  obtain ⟨γ, hγ, hγ0, hγ1, hγn⟩ := exists_invertible_path (hp' ▸ hq' ▸ hL)
  -- the linear maps of the path are uniformly invertible
  obtain ⟨ε, hε, hεγ⟩ : ∃ ε > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℂ,
      ε * ‖z‖ ≤ ‖(γ t).1 * z + (γ t).2 * conj z‖ := by
    obtain ⟨t, -, ht⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn
      (nonempty_Icc.2 zero_le_one) (f := fun t => |‖(γ t).1‖ - ‖(γ t).2‖|) (by fun_prop)
    refine ⟨|‖(γ t).1‖ - ‖(γ t).2‖|, abs_pos.2 (sub_ne_zero.2 (hγn t)), fun s hs z => ?_⟩
    calc |‖(γ t).1‖ - ‖(γ t).2‖| * ‖z‖ ≤ |‖(γ s).1‖ - ‖(γ s).2‖| * ‖z‖ :=
          mul_le_mul_of_nonneg_right (ht hs) (norm_nonneg z)
      _ = |‖(γ s).1 * z‖ - ‖-((γ s).2 * conj z)‖| := by
          rw [norm_neg, norm_mul, norm_mul, RCLike.norm_conj, ← sub_mul, abs_mul, abs_norm]
      _ ≤ ‖(γ s).1 * z - -((γ s).2 * conj z)‖ := abs_norm_sub_norm_le _ _
      _ = _ := by rw [sub_neg_eq_add]
  have hr₀ := hd₀.isLittleO.def (half_pos hε)
  have hr₁ := hd₁.isLittleO.def (half_pos hε)
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff_ball.1 (hr₀.and (hr₁.and (hc₀.and hc₁)))
  refine ⟨δ, hδ, fun t z => (γ t).1 * z + (γ t).2 * conj z + ((1 - t : ℝ) * (F₀ z - L₀ z) +
    (t : ℝ) * (F₁ z - L₁ z)), ?_, fun z hz => ⟨?_, ?_⟩, fun t ht z hz => ⟨fun h0 => ?_, ?_⟩⟩
  · have h2 : ∀ {F : ℂ → ℂ}, (∀ z ∈ ball (0 : ℂ) δ, ContinuousAt F z) →
        ContinuousOn (fun q : ℝ × ℂ => F q.2) (Icc 0 1 ×ˢ ball 0 δ) := fun hF =>
      ContinuousOn.comp (fun z hz => (hF z hz).continuousWithinAt) continuousOn_snd fun q hq => hq.2
    have h3 : Continuous fun q : ℝ × ℂ => (γ q.1).1 * q.2 + (γ q.1).2 * conj q.2 :=
      ((hγ.comp continuous_fst).fst.mul continuous_snd).add
        ((hγ.comp continuous_fst).snd.mul (Complex.continuous_conj.comp continuous_snd))
    have h4 : Continuous fun q : ℝ × ℂ => ((1 - q.1 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)
    have h5 : Continuous fun q : ℝ × ℂ => (q.1 : ℂ) :=
      Complex.continuous_ofReal.comp continuous_fst
    exact h3.continuousOn.add ((h4.continuousOn.mul ((h2 fun z hz => (h z hz).2.2.1).sub
      (L₀.continuous.comp continuous_snd).continuousOn)).add (h5.continuousOn.mul
        ((h2 fun z hz => (h z hz).2.2.2).sub (L₁.continuous.comp continuous_snd).continuousOn)))
  · simp [hγ0, hp]
  · simp [hγ1, hq]
  · by_contra hz0
    have h2 := hεγ t ht z
    obtain ⟨h3, h4, -⟩ := h z hz
    rw [h₀, sub_zero, sub_zero] at h3
    rw [h₁, sub_zero, sub_zero] at h4
    have h5 : ‖((1 - t : ℝ) : ℂ) * (F₀ z - L₀ z) + ((t : ℝ) : ℂ) * (F₁ z - L₁ z)‖ ≤
        (1 - t) * (ε / 2 * ‖z‖) + t * (ε / 2 * ‖z‖) := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.2])]
        exact mul_le_mul_of_nonneg_left h3 (by linarith [ht.2])
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        exact mul_le_mul_of_nonneg_left h4 ht.1
    rw [eq_neg_of_add_eq_zero_left h0, norm_neg] at h2
    have h6 := mul_pos hε (norm_pos_iff.2 hz0)
    linarith
  · rintro rfl
    simp [h₀, h₁]

end Manifold3
