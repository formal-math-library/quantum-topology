/-
The end of a smooth isotopy of the plane.
-/
import Canon.Lemmas.PlanarDomain.Diffeo.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Complex.Basic

/-!
# The end of a smooth isotopy of the plane

The map at the time `1` of a smooth isotopy of the plane with a smooth inverse which starts at
the identity is an orientation-preserving diffeomorphism: the determinant of the derivative does
not vanish and is `1` at the time `0`.

## Main results

* `PlaneDiffeo.exists_isOrientedDiffeo_of_isotopy`: that diffeomorphism.
-/

open Set
open scoped ContDiff

noncomputable section

namespace PlaneDiffeo

/-- The end of a smooth isotopy of the plane which starts at the identity, with a smooth inverse,
is an orientation-preserving diffeomorphism. -/
theorem exists_isOrientedDiffeo_of_isotopy {Φ Ψ : ℝ × ℂ → ℂ} (hΦ : ContDiff ℝ ∞ Φ)
    (hΨ : ContDiff ℝ ∞ Ψ) (hinv : ∀ s z, Ψ (s, Φ (s, z)) = z ∧ Φ (s, Ψ (s, z)) = z)
    (h0 : ∀ z, Φ (0, z) = z) :
    ∃ F : ℂ ≃ₜ ℂ, IsOrientedDiffeo F ∧ ∀ z, F z = Φ (1, z) := by
  have hΦs : ∀ s, ContDiff ℝ ∞ fun z => Φ (s, z) := fun s =>
    hΦ.comp (contDiff_const.prodMk contDiff_id)
  have hΨs : ∀ s, ContDiff ℝ ∞ fun z => Ψ (s, z) := fun s =>
    hΨ.comp (contDiff_const.prodMk contDiff_id)
  have hne : ∀ s z, (fderiv ℝ (fun z => Φ (s, z)) z).det ≠ 0 := fun s z h0' => by
    have hc : (fderiv ℝ (fun w => Ψ (s, w)) (Φ (s, z))).comp (fderiv ℝ (fun w => Φ (s, w)) z) =
        ContinuousLinearMap.id ℝ ℂ := by
      rw [← fderiv_comp z ((hΨs s).differentiable (by simp) _) ((hΦs s).differentiable (by simp) _),
        show ((fun w => Ψ (s, w)) ∘ fun w => Φ (s, w)) = id from funext fun w => (hinv s w).1]
      exact fderiv_id
    have hd := congrArg ContinuousLinearMap.det hc
    rw [show ((fderiv ℝ (fun w => Ψ (s, w)) (Φ (s, z))).comp
      (fderiv ℝ (fun w => Φ (s, w)) z)).det = (fderiv ℝ (fun w => Ψ (s, w)) (Φ (s, z))).det *
        (fderiv ℝ (fun w => Φ (s, w)) z).det from LinearMap.det_comp _ _, h0', mul_zero] at hd
    exact zero_ne_one (hd.trans LinearMap.det_id)
  have hpos : ∀ s z, 0 < (fderiv ℝ (fun z => Φ (s, z)) z).det := fun s z => by
    have hcont : Continuous fun t : ℝ => (fderiv ℝ (fun z => Φ (t, z)) z).det := by
      have e : (fun t : ℝ => (fderiv ℝ (fun z => Φ (t, z)) z).det) = fun t : ℝ =>
          ((fderiv ℝ Φ (t, z)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)).det := funext fun t => by
        rw [← ((hΦ.differentiable (by simp) (t, z)).hasFDerivAt.comp z
          (hasFDerivAt_prodMk_right t z)).fderiv]
        rfl
      rw [e]
      exact ContinuousLinearMap.continuous_det.comp
        (((hΦ.continuous_fderiv (by simp)).comp (continuous_id.prodMk continuous_const)).clm_comp
          continuous_const)
    by_contra hneg
    have h1 : (fderiv ℝ (fun z => Φ (0, z)) z).det = 1 := by
      rw [show (fun z => Φ (0, z)) = id from funext h0, fderiv_id]
      exact LinearMap.det_id
    obtain ⟨t, -, ht⟩ := intermediate_value_uIcc (a := s) (b := 0) hcont.continuousOn
      (show (0 : ℝ) ∈ uIcc _ _ from mem_uIcc.2 (Or.inl ⟨not_lt.1 hneg, h1.ge.trans' zero_le_one⟩))
    exact hne t z ht
  let F : ℂ ≃ₜ ℂ :=
    { toFun := fun z => Φ (1, z), invFun := fun z => Ψ (1, z)
      left_inv := fun z => (hinv 1 z).1, right_inv := fun z => (hinv 1 z).2
      continuous_toFun := (hΦs 1).continuous, continuous_invFun := (hΨs 1).continuous }
  exact ⟨F, ⟨hΦs 1, hΨs 1, hpos 1⟩, fun _ => rfl⟩

end PlaneDiffeo
