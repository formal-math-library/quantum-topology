/-
Fibre motions with a given germ along the zero section.
-/
import Canon.Lemmas.Sutured.Decomposition.FibreShift
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Fibre motions with a given germ

A function on the product of a compact surface with the line that vanishes on the zero section
and increases along the fibres there is, up to a constant factor, the new fibre coordinate of a
fibre motion near the zero section.

## Main results

* `Sutured.IsFibreMotion.exists_symm`: the inverse motion.
* `Sutured.IsFibreMotion.exists_of_germ`: the motion.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Topology

noncomputable section

namespace Sutured

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The derivative along the fibres of a smooth function is continuous. -/
theorem continuous_deriv_fibre [IsManifold (𝓡∂ 2) ∞ S] {η : S × ℝ → ℝ}
    (hη : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ η) :
    Continuous fun p : S × ℝ => deriv (fun s => η (p.1, s)) p.2 := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  have hf : ContMDiffAt (((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (uncurry fun (p : S × ℝ) s => η (p.1, s)) (q, q.2) :=
    (hη.comp ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd)).contMDiffAt
  have h := ContMDiffAt.mfderiv_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (m := ∞)
    (fun (p : S × ℝ) s => η (p.1, s)) Prod.snd id (fun _ => (1 : ℝ)) (x₀ := q) hf
    contMDiffAt_snd contMDiffAt_id contMDiffAt_const (by simp)
  simp only [inTangentCoordinates_model_space, mfderiv_eq_fderiv, id_eq] at h
  exact h.continuousAt

namespace IsFibreMotion

variable [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] {φ : ℝ → S × ℝ → ℝ}

/-- The inverse of a fibre motion is a fibre motion. -/
theorem exists_symm (h : IsFibreMotion φ) :
    ∃ ψ : ℝ → S × ℝ → ℝ, IsFibreMotion ψ ∧ (∀ u x t, φ u (x, ψ u (x, t)) = t) ∧
      ∀ u x t, ψ u (x, φ u (x, t)) = t := by
  obtain ⟨ψ, hψ, hφψ, hψφ⟩ := h.exists_inverse
  refine ⟨ψ, ⟨hψ, fun p => ?_, fun u x t => ?_, fun u x t ht => ?_⟩, hφψ, hψφ⟩
  · exact (h.zero (p.1, ψ 0 p)).symm.trans (hφψ 0 p.1 p.2)
  · have hd : DifferentiableAt ℝ (fun s => ψ u (x, s)) t :=
      ((hψ.comp (contMDiff_const.prodMk (contMDiff_const.prodMk contMDiff_id))).contDiff
        |>.differentiable (by simp)) t
    have hc := ((h.contDiff_fibre u x).differentiable (by simp) _).hasDerivAt.comp t hd.hasDerivAt
    have hid : ((fun s => φ u (x, s)) ∘ fun s => ψ u (x, s)) = id := funext (hφψ u x)
    rw [hid] at hc
    have h1 := hc.unique (hasDerivAt_id t)
    exact pos_of_mul_pos_right (h1.symm ▸ one_pos) (h.deriv_pos u x _).le
  · conv_lhs => rw [← h.eq_self u x t ht]
    exact hψφ u x t

/-- A function that vanishes on the zero section and increases along the fibres there is, up to a
constant factor, the fibre coordinate after a fibre motion, near the zero section. -/
theorem exists_of_germ {η : S × ℝ → ℝ} (hη : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ η)
    (h0 : ∀ x, η (x, 0) = 0) (hd : ∀ x, 0 < deriv (fun s => η (x, s)) 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ℝ → S × ℝ → ℝ, IsFibreMotion φ ∧ (∀ x, φ 1 (x, 0) = 0) ∧
      ∃ K c, 0 < c ∧
        ∀ x r, |r| < c → |φ 1 (x, r)| < ε ∧ K * η (x, φ 1 (x, r)) = r := by
  set E : S × ℝ → ℝ := fun p => deriv (fun s => η (p.1, s)) p.2
  have hEc : Continuous E := continuous_deriv_fibre hη
  have hE0c : Continuous fun x : S => E (x, 0) :=
    hEc.comp (continuous_id.prodMk continuous_const)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hE0c.continuousOn
  set K := (|C| + 1)⁻¹
  have hK : 0 < K := by positivity
  have hE0 : ∀ x, 0 < K * E (x, 0) ∧ K * E (x, 0) < 1 := fun x => by
    refine ⟨mul_pos hK (hd x), ?_⟩
    rw [inv_mul_lt_iff₀ (by positivity), mul_one]
    exact lt_of_le_of_lt ((le_abs_self _).trans ((hC x (mem_univ x)).trans (le_abs_self C)))
      (lt_add_one _)
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x ∈ (univ : Set S), 0 < K * E (x, s) ∧ K * E (x, s) < 1 := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ => ?_
    refine (continuous_const.mul (hEc.comp continuous_swap)).continuousAt.eventually
      ((isOpen_Ioo (a := (0 : ℝ)) (b := 1)).mem_nhds ?_)
    exact hE0 x
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set δ := min (δ₀ / 2) (min ε (1 / 2))
  have hδ : 0 < δ := lt_min (half_pos hδ₀) (lt_min hε one_half_pos)
  have hδε : δ ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have hδ1 : δ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hE : ∀ x s, |s| ≤ δ → 0 < K * E (x, s) ∧ K * E (x, s) < 1 := fun x s hs =>
    hball (by
      rw [Real.dist_eq, sub_zero]
      linarith [min_le_left (δ₀ / 2) (min ε (1 / 2))]) x (mem_univ x)
  -- the cut off
  set d := 3 * δ ^ 2 / 4 with hd'
  have hdpos : 0 < d := by positivity
  let χ : ℝ → ℝ := fun s => Real.smoothTransition ((δ ^ 2 - s ^ 2) / d)
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const d)
  have hχ0 : ∀ s, δ ≤ |s| → χ s = 0 := fun s hs =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by nlinarith [sq_abs s, abs_nonneg s]) hdpos.le)
  have hχ1 : ∀ s, |s| ≤ δ / 2 → χ s = 1 := fun s hs =>
    Real.smoothTransition.one_of_one_le (by
      rw [le_div_iff₀ hdpos, hd']
      nlinarith [sq_abs s, abs_nonneg s])
  have hχd : ∀ s, ∃ a, 0 ≤ a ∧ deriv χ s = -(a * s) := fun s => by
    have hq : HasDerivAt (fun r : ℝ => (δ ^ 2 - r ^ 2) / d) (-(2 * s) / d) s := by
      simpa using ((hasDerivAt_pow 2 s).const_sub (δ ^ 2)).div_const d
    have hs : HasDerivAt χ _ s :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp s hq
    refine ⟨deriv Real.smoothTransition ((δ ^ 2 - s ^ 2) / d) * (2 / d),
      mul_nonneg Real.smoothTransition.monotone.deriv_nonneg (by positivity), ?_⟩
    rw [hs.deriv]
    ring
  have hζd : ∀ x s, HasDerivAt (fun r => K * η (x, r) - r) (K * E (x, s) - 1) s := fun x s => by
    refine HasDerivAt.sub (HasDerivAt.const_mul K ?_) (hasDerivAt_id s)
    exact ((hη.comp (contMDiff_const.prodMk contMDiff_id)).contDiff.differentiable
      (by simp) s).hasDerivAt
  have hζs : ∀ x s, |s| ≤ δ → s * (K * η (x, s) - s) ≤ 0 := fun x s hs => by
    have hanti : StrictAntiOn (fun r => K * η (x, r) - r) (Icc (-δ) δ) :=
      strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (fun r _ => (hζd x r).continuousAt.continuousWithinAt) fun r hr => by
          rw [(hζd x r).deriv]
          linarith [(hE x r (abs_le.2 ((interior_subset hr : r ∈ Icc (-δ) δ) : -δ ≤ r ∧ r ≤ δ))).2]
    have h00 : K * η (x, 0) - 0 = 0 := by rw [h0, mul_zero, sub_zero]
    have h0m : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ.le⟩
    rcases le_total 0 s with h | h
    · exact mul_nonpos_of_nonneg_of_nonpos h
        ((hanti.antitoneOn h0m (abs_le.1 hs) h).trans h00.le)
    · exact mul_nonpos_of_nonpos_of_nonneg h
        (h00.ge.trans (hanti.antitoneOn (abs_le.1 hs) h0m h))
  -- the motion with the new coordinate
  let ψ : ℝ → S × ℝ → ℝ := fun u p =>
    p.2 + Real.smoothTransition u * (χ p.2 * (K * η p - p.2))
  have hψs : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
      fun a : ℝ × S × ℝ => ψ a.1 a.2 :=
    (contMDiff_snd.comp contMDiff_snd).add
      (((Real.smoothTransition.contDiff (n := ⊤)).contMDiff.comp contMDiff_fst).mul
        ((hχ.contMDiff.comp (contMDiff_snd.comp contMDiff_snd)).mul
          ((contMDiff_const.mul (hη.comp contMDiff_snd)).sub (contMDiff_snd.comp contMDiff_snd))))
  have hψ : IsFibreMotion ψ := by
    refine ⟨hψs, fun p => by simp [ψ, Real.smoothTransition.zero], fun u x t => ?_,
      fun u x t ht => by simp [ψ, hχ0 t (by linarith)]⟩
    have hder : HasDerivAt (fun s => ψ u (x, s)) (1 + Real.smoothTransition u *
        (deriv χ t * (K * η (x, t) - t) + χ t * (K * E (x, t) - 1))) t :=
      (hasDerivAt_id t).add (((hχ.differentiable (by simp) t).hasDerivAt.mul
        (hζd x t)).const_mul _)
    rw [hder.deriv]
    have hu0 := Real.smoothTransition.nonneg u
    have hu1 := Real.smoothTransition.le_one u
    have hχb : 0 ≤ χ t ∧ χ t ≤ 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    by_cases ht : |t| < δ
    · obtain ⟨a, ha, hχt⟩ := hχd t
      have h1 : 0 ≤ deriv χ t * (K * η (x, t) - t) := by
        rw [hχt]
        nlinarith [mul_nonpos_of_nonneg_of_nonpos ha (hζs x t ht.le)]
      obtain ⟨h2, h3⟩ := hE x t ht.le
      have h4 : Real.smoothTransition u * χ t * (1 - K * E (x, t)) ≤ 1 - K * E (x, t) :=
        mul_le_of_le_one_left (by linarith) (mul_le_one₀ hu1 hχb.1 hχb.2)
      nlinarith [mul_nonneg hu0 h1]
    · have hmin : IsLocalMin χ t := Eventually.of_forall fun r =>
        (hχ0 t (not_lt.1 ht)).le.trans (Real.smoothTransition.nonneg _)
      simp [hmin.deriv_eq_zero, hχ0 t (not_lt.1 ht)]
  obtain ⟨φ, hφ, hψφ, hφψ⟩ := hψ.exists_symm
  have hφ0 : ∀ x, φ 1 (x, 0) = 0 := fun x => by
    have h : ψ 1 (x, 0) = 0 := by simp [ψ, h0]
    conv_lhs => rw [← h]
    exact hφψ 1 x 0
  have hsmall : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ x ∈ (univ : Set S), |φ 1 (x, r)| < δ / 2 := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ => ?_
    have hc : Continuous fun a : ℝ × S => |φ 1 (a.2, a.1)| :=
      (hφ.contMDiff.continuous.comp
        (continuous_const.prodMk (continuous_snd.prodMk continuous_fst))).abs
    refine hc.continuousAt.eventually (gt_mem_nhds ?_)
    show |φ 1 (x, 0)| < δ / 2
    rw [hφ0, abs_zero]
    exact half_pos hδ
  obtain ⟨c, hc, hball'⟩ := Metric.eventually_nhds_iff.1 hsmall
  refine ⟨φ, hφ, hφ0, K, c, hc, fun x r hr => ?_⟩
  have h := hball' (by rwa [Real.dist_eq, sub_zero]) x (mem_univ x)
  refine ⟨by linarith, ?_⟩
  have h1 := hψφ 1 x r
  simp only [ψ, Real.smoothTransition.one, one_mul, hχ1 _ h.le] at h1
  linarith

end IsFibreMotion

end Sutured
