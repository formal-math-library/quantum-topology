import Canon.Other.Proofs.Knot.Diagram.Projection
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Coordinates along two transversal branches

Near a point where two smooth plane curves cross transversally there are coordinates in which the
first curve is the horizontal axis and the second the vertical one, each with its parameter.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Canon

/-- Smooth coordinates in which two transversal curves are the axes, parametrised by their
parameters. -/
theorem exists_branch_coordinates {p q : ℝ → ℝ × ℝ} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    {a b : ℝ} (hab : p a = q b) (hdet : Link.planeCross (deriv p a) (deriv q b) ≠ 0) :
    ∃ U ∈ 𝓝 (p a), ∃ u v : ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ u U ∧ ContDiffOn ℝ ∞ v U ∧
      (∀ᶠ s in 𝓝 a, u (p s) = s ∧ v (p s) = b) ∧ ∀ᶠ t in 𝓝 b, u (q t) = a ∧ v (q t) = t := by
  let G : ℝ × ℝ → ℝ × ℝ := fun w => p w.1 + q w.2 - q b
  have hG : ContDiff ℝ ∞ G :=
    ((hp.comp contDiff_fst).add (hq.comp contDiff_snd)).sub contDiff_const
  let M : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ := fun w =>
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (deriv p w.1) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv q w.2)
  have hGd : ∀ w, HasFDerivAt G (M w) w := fun w => by
    have h₁ := (hp.differentiable (by simp) w.1).hasDerivAt.hasFDerivAt.comp w
      (hasFDerivAt_fst (p := w))
    have h₂ := (hq.differentiable (by simp) w.2).hasDerivAt.hasFDerivAt.comp w
      (hasFDerivAt_snd (p := w))
    refine ((h₁.add h₂).sub_const (q b)).congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
    simp [M]
  have hinj : ∀ w, Link.planeCross (deriv p w.1) (deriv q w.2) ≠ 0 →
      Function.Injective (M w) := fun w hw => by
    refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    simp only [M, Prod.ext_iff, add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at hx
    obtain ⟨h₁, h₂⟩ := hx
    simp only [Link.planeCross] at hw
    refine Prod.ext ((mul_eq_zero.1 ?_).resolve_left hw) ((mul_eq_zero.1 ?_).resolve_left hw)
    · linear_combination (deriv q w.2).2 * h₁ - (deriv q w.2).1 * h₂
    · linear_combination (deriv p w.1).1 * h₂ - (deriv p w.1).2 * h₁
  let f' : ∀ w : ℝ × ℝ, Link.planeCross (deriv p w.1) (deriv q w.2) ≠ 0 →
      (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
    fun w hw => (LinearEquiv.ofInjectiveEndo (M w).toLinearMap (hinj w hw)).toContinuousLinearEquiv
  have hf' : ∀ w hw, HasFDerivAt G (f' w hw : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) w := fun w hw =>
    (hGd w).congr_fderiv (ContinuousLinearMap.ext fun x => rfl)
  set g := hG.contDiffAt.toOpenPartialHomeomorph G (hf' (a, b) hdet) (by simp)
  have hsrc : (a, b) ∈ g.source :=
    hG.contDiffAt.mem_toOpenPartialHomeomorph_source (hf' (a, b) hdet) (by simp)
  have htgt : G (a, b) ∈ g.target :=
    hG.contDiffAt.image_mem_toOpenPartialHomeomorph_target (hf' (a, b) hdet) (by simp)
  have hGa : G (a, b) = p a := by simp [G]
  set V := g.target ∩ g.symm ⁻¹' {w | Link.planeCross (deriv p w.1) (deriv q w.2) ≠ 0}
  have hcont : Continuous fun w : ℝ × ℝ => Link.planeCross (deriv p w.1) (deriv q w.2) := by
    have h₁ : Continuous fun w : ℝ × ℝ => deriv p w.1 :=
      (hp.continuous_deriv (by simp)).comp continuous_fst
    have h₂ : Continuous fun w : ℝ × ℝ => deriv q w.2 :=
      (hq.continuous_deriv (by simp)).comp continuous_snd
    simp only [Link.planeCross]
    fun_prop
  have hleft : g.symm (G (a, b)) = (a, b) := g.left_inv hsrc
  have hV : V ∈ 𝓝 (p a) := by
    refine (g.isOpen_inter_preimage_symm (isOpen_ne_fun hcont continuous_const)).mem_nhds
      ⟨hGa ▸ htgt, ?_⟩
    show Link.planeCross (deriv p (g.symm (p a)).1) (deriv q (g.symm (p a)).2) ≠ 0
    rwa [← hGa, hleft]
  have hs : ContDiffOn ℝ ∞ g.symm V := fun y hy =>
    (g.contDiffAt_symm hy.1 (hf' _ hy.2) hG.contDiffAt).contDiffWithinAt
  refine ⟨V, hV, fun y => (g.symm y).1, fun y => (g.symm y).2, hs.fst, hs.snd, ?_, ?_⟩
  · filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (g.open_source.mem_nhds hsrc)] with s hs'
    have h : g.symm (G (s, b)) = (s, b) := g.left_inv hs'
    simp only [G, add_sub_cancel_right] at h
    simp [h]
  · filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (g.open_source.mem_nhds hsrc)] with t ht'
    have h : g.symm (G (a, t)) = (a, t) := g.left_inv ht'
    simp only [G, hab, add_sub_cancel_left] at h
    simp [h]

end Canon
