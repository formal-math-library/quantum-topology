import Canon.Other.Proofs.Lemmas.Knot.Seifert.SurfaceOfCharts
import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# A Seifert surface from a level set in space

Where a compact part `0 ≤ h` of a regular level `g = 0` in space has a knot as its transversal
edge, the component of the knot in it is a Seifert surface of the knot: the normal is the
normalised gradient of `g` or its negative, as the knot is directed.

## Main results

* `Canon.SeifertSurface.exists_of_level`
-/

noncomputable section

open scoped ContDiff RealInnerProductSpace Topology Matrix
open Set Filter Function

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The cross product of two orthogonal non-zero vectors is non-zero. -/
private theorem cross_ne_zero_of_inner_eq_zero {a v : E3} (ha : a ≠ 0) (hv : v ≠ 0)
    (h : ⟪a, v⟫ = 0) : WithLp.toLp 2 (WithLp.ofLp a ⨯₃ WithLp.ofLp v) ≠ (0 : E3) := fun e => by
  have e0 : WithLp.ofLp a ⨯₃ WithLp.ofLp v = 0 := by simpa using congrArg WithLp.ofLp e
  have hi : ∀ p q : E3, ⟪p, q⟫ = WithLp.ofLp p ⬝ᵥ WithLp.ofLp q := fun p q => by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have key := cross_dot_cross a.ofLp v.ofLp a.ofLp v.ofLp
  rw [e0, zero_dotProduct, ← hi, ← hi, ← hi, ← hi, real_inner_comm a v, h, mul_zero, sub_zero]
    at key
  rcases mul_eq_zero.1 key.symm with h' | h'
  exacts [ha (inner_self_eq_zero.1 h'), hv (inner_self_eq_zero.1 h')]

/-- The component of a knot in a compact part of a regular level of which it is the transversal
edge is a Seifert surface of the knot. -/
theorem SeifertSurface.exists_of_level {J : Knot} {g h : E3 → ℝ} (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) (hS : IsCompact {x | 0 ≤ h x ∧ g x = 0})
    (hJ : J.1.image = {x | h x = 0 ∧ g x = 0})
    (hreg : ∀ x, 0 ≤ h x → g x = 0 → fderiv ℝ g x ≠ 0)
    (htr : ∀ x, h x = 0 → g x = 0 → Surjective fun v => (fderiv ℝ h x v, fderiv ℝ g x v))
    (t₀ : ℝ) :
    ∃ F : SeifertSurface J.1,
      F.carrier = connectedComponentIn {x | 0 ≤ h x ∧ g x = 0} (J.curve t₀) := by
  set S := {x | 0 ≤ h x ∧ g x = 0}
  have hgr : ∀ x v, ⟪gradient g x, v⟫ = fderiv ℝ g x v := fun x v =>
    InnerProductSpace.toDual_symm_apply
  have hgc : Continuous (gradient g) :=
    (InnerProductSpace.toDual ℝ E3).symm.continuous.comp (hg.continuous_fderiv (by simp))
  have hne : ∀ x ∈ S, gradient g x ≠ 0 := fun x hx e => hreg x hx.1 hx.2
    (ContinuousLinearMap.ext fun v => by rw [← hgr, e, inner_zero_left]; rfl)
  set c := J.curve
  have hc : ContDiff ℝ ∞ c := J.contDiff_curve
  have hmem : ∀ t, h (c t) = 0 ∧ g (c t) = 0 := fun t =>
    hJ.le (show c t ∈ J.1.image from Knot.image_eq_range J ▸ ⟨t, rfl⟩)
  -- along the knot the inner direction of the level set is non-zero on the height
  set u : ℝ → E3 := fun t =>
    WithLp.toLp 2 (WithLp.ofLp (gradient g (c t)) ⨯₃ WithLp.ofLp (deriv c t))
  have huc : Continuous u := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    have h1 : Continuous fun t => gradient g (c t) := hgc.comp hc.continuous
    have h2 : Continuous (deriv c) := hc.continuous_deriv (by simp)
    fin_cases i <;> simp [cross_apply] <;> fun_prop
  have hD : ∀ t, fderiv ℝ h (c t) (u t) ≠ 0 := fun t e => by
    have hvg : fderiv ℝ g (c t) (deriv c t) = 0 :=
      ((hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        (hc.differentiable (by simp) t).hasDerivAt).unique
        ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (.of_forall fun s => (hmem s).2))
    have hvh : fderiv ℝ h (c t) (deriv c t) = 0 :=
      ((hh.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        (hc.differentiable (by simp) t).hasDerivAt).unique
        ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (.of_forall fun s => (hmem s).1))
    have hug : fderiv ℝ g (c t) (u t) = 0 := by
      rw [← hgr, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      exact dot_self_cross _ _
    have huv : ⟪deriv c t, u t⟫ = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      exact dot_cross_self _ _
    let P : E3 →ₗ[ℝ] ℝ × ℝ := ((fderiv ℝ h (c t)).prod (fderiv ℝ g (c t))).toLinearMap
    have hP : Module.finrank ℝ (LinearMap.ker P) = 1 := by
      have h1 := P.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.2 (htr _ (hmem t).1 (hmem t).2), finrank_top,
        Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin] at h1
      omega
    have hv : deriv c t ≠ 0 := J.deriv_curve_ne_zero t
    obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one hP
      (x := ⟨deriv c t, LinearMap.mem_ker.2 (Prod.ext hvh hvg)⟩)
      (fun h0 => hv (congrArg Subtype.val h0)) ⟨u t, LinearMap.mem_ker.2 (Prod.ext e hug)⟩
    replace ha : a • deriv c t = u t := congrArg Subtype.val ha
    rw [← ha, inner_smul_right, mul_eq_zero, inner_self_eq_zero] at huv
    rw [huv.resolve_right hv, zero_smul] at ha
    exact cross_ne_zero_of_inner_eq_zero (hne _ ⟨(hmem t).1.ge, (hmem t).2⟩) hv
      ((hgr _ _).trans hvg) ha.symm
  have hDc : Continuous fun t => fderiv ℝ h (c t) (u t) :=
    ((hh.continuous_fderiv (by simp)).comp hc.continuous).clm_apply huc
  obtain ⟨σ, hσ, hpos⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ ∀ t, 0 < σ * fderiv ℝ h (c t) (u t) := by
    by_cases h0 : 0 < fderiv ℝ h (c 0) (u 0)
    · refine ⟨1, one_pow 2, fun t => ?_⟩
      rw [one_mul]
      by_contra ht
      obtain ⟨s, hs⟩ := intermediate_value_univ t 0 hDc ⟨not_lt.1 ht, h0.le⟩
      exact hD s hs
    · refine ⟨-1, neg_one_sq, fun t => ?_⟩
      rw [neg_one_mul, neg_pos]
      by_contra ht
      obtain ⟨s, hs⟩ := intermediate_value_univ 0 t hDc ⟨not_lt.1 h0, not_lt.1 ht⟩
      exact hD s hs
  set N : E3 → E3 := fun x => (σ * ‖gradient g x‖⁻¹) • gradient g x
  have hσ' : |σ| = 1 := by nlinarith [sq_abs σ, abs_nonneg σ]
  have hN1 : ∀ x ∈ S, ‖N x‖ = 1 := fun x hx => by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, hσ', abs_of_nonneg (by positivity), one_mul,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne x hx))]
  have hf : ∀ x v, fderiv ℝ (fun y => σ * g y) x v = σ * ⟪gradient g x, v⟫ := fun x v => by
    rw [fderiv_const_mul (hg.differentiable (by simp) x), hgr]; rfl
  have hN : ∀ x ∈ S, 0 < fderiv ℝ (fun y => σ * g y) x (N x) ∧
      ∀ v, ⟪N x, v⟫ = 0 → fderiv ℝ (fun y => σ * g y) x v = 0 := fun x hx => by
    have hn := norm_pos_iff.2 (hne x hx)
    refine ⟨?_, fun v hv => ?_⟩
    · rw [hf, inner_smul_right, real_inner_self_eq_norm_sq, ← mul_assoc, ← mul_assoc, ← sq, hσ,
        one_mul]
      positivity
    · rw [inner_smul_left, mul_eq_zero] at hv
      rcases hv with hv | hv
      · simp [show σ ≠ 0 from fun e => by simp [e] at hσ, hn.ne'] at hv
      · rw [hf, hv, mul_zero]
  have hσ0 : σ ≠ 0 := fun e => by simp [e] at hσ
  refine (SeifertSurface.exists_of_charts (N := N) hS
    (hJ.le.trans fun x hx => ⟨hx.1.ge, hx.2⟩)
    (((continuousOn_const.mul ((continuous_norm.comp hgc).continuousOn.inv₀ fun x hx =>
      norm_ne_zero_iff.2 (hne x hx))).smul hgc.continuousOn)) hN1
    (fun x hx hxJ => ⟨{y | 0 < h y}, isOpen_lt continuous_const hh.continuous,
      hx.1.lt_of_ne fun e => hxJ (hJ.ge ⟨e.symm, hx.2⟩), fun y => σ * g y,
      (contDiff_const.mul hg).contDiffOn, ?_, hN x hx⟩)
    (fun t => ⟨univ, isOpen_univ, mem_univ _, fun y => σ * g y, h,
      (contDiff_const.mul hg).contDiffOn, hh.contDiffOn, ?_, (hmem t).1,
      (hN _ ⟨(hmem t).1.ge, (hmem t).2⟩).1, (hN _ ⟨(hmem t).1.ge, (hmem t).2⟩).2, ?_⟩) t₀).imp
      fun F hF => hF.1
  · ext y
    exact ⟨fun ⟨⟨_, hy⟩, hp⟩ => ⟨hp, mul_eq_zero_of_right σ hy⟩,
      fun ⟨hp, hy⟩ => ⟨⟨hp.le, (mul_eq_zero.1 hy).resolve_left hσ0⟩, hp⟩⟩
  · ext y
    exact ⟨fun ⟨⟨hp, hy⟩, hu⟩ => ⟨hu, mul_eq_zero_of_right σ hy, hp⟩,
      fun ⟨hu, hy, hp⟩ => ⟨⟨hp, (mul_eq_zero.1 hy).resolve_left hσ0⟩, hu⟩⟩
  · show 0 < fderiv ℝ h (c t) (WithLp.toLp 2 (WithLp.ofLp (N (c t)) ⨯₃ WithLp.ofLp (deriv c t)))
    rw [WithLp.ofLp_smul, map_smul, LinearMap.smul_apply, WithLp.toLp_smul, map_smul, smul_eq_mul,
      mul_comm σ, mul_assoc]
    exact mul_pos (inv_pos.2 (norm_pos_iff.2 (hne _ ⟨(hmem t).1.ge, (hmem t).2⟩))) (hpos t)

end Canon

end
