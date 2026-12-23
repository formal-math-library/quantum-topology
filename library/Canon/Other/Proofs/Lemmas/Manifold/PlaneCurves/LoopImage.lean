import Canon.Other.Proofs.Lemmas.Manifold.Link.Motion
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.Loop
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Images of loops under injective immersions of the plane

An injective smooth immersion of the plane carries loops to loops; in particular translations,
nonzero scalings and the maps of a motion do.
-/

noncomputable section

open scoped ContDiff Manifold

namespace Canon.PlaneCurves

/-- An injective immersion of the plane carries loops to loops. -/
lemma IsLoop.comp_immersion {c : ℝ → ℂ} (h : IsLoop c) {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hinj : Function.Injective f) (himm : ∀ z, Function.Injective (fderiv ℝ f z)) :
    IsLoop (f ∘ c) where
  contDiff := hf.comp h.contDiff
  periodic t := congrArg f (h.periodic t)
  inj s t he := h.inj s t (hinj he)
  deriv_ne t h0 := by
    rw [fderiv_comp_deriv (x := t) ((hf.differentiable (by simp)) (c t))
      ((h.contDiff.differentiable (by simp)) t)] at h0
    exact h.deriv_ne t (himm (c t) (h0.trans (map_zero _).symm))

/-- A loop scaled and translated is a loop. -/
lemma IsLoop.affine {c : ℝ → ℂ} (h : IsLoop c) (a : ℂ) {r : ℝ} (hr : r ≠ 0) :
    IsLoop fun t => a + r • c t := by
  refine h.comp_immersion (f := fun z => a + r • z)
    (contDiff_const.add (contDiff_id.const_smul r))
    (fun x y e => smul_right_injective ℂ hr (add_left_cancel e)) fun z => ?_
  have hd : HasFDerivAt (fun z : ℂ => a + r • z) (r • ContinuousLinearMap.id ℝ ℂ) z :=
    ((hasFDerivAt_id z).const_smul r).const_add a
  rw [hd.fderiv]
  exact fun x y e => smul_right_injective ℂ hr (by simpa using e)

/-- A map of a motion of the plane is an injective immersion. -/
lemma injective_fderiv_motion (T : LinkMotion 𝓘(ℝ, ℂ) ℂ) (s : ℝ) (z : ℂ) :
    Function.Injective (fderiv ℝ (T.toFun s) z) := by
  have h1 : Differentiable ℝ (T.toFun s) :=
    (T.contMDiff_toFun_apply s).contDiff.differentiable (by simp)
  have h2 : Differentiable ℝ (T.invFun s) :=
    (T.contMDiff_invFun_apply s).contDiff.differentiable (by simp)
  have hc := fderiv_comp z (h2 (T.toFun s z)) (h1 z)
  rw [show T.invFun s ∘ T.toFun s = id from funext (T.left_inv s), fderiv_id] at hc
  intro x y e
  have hx := DFunLike.congr_fun hc x
  have hy := DFunLike.congr_fun hc y
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hx hy
  rw [hx, hy, e]

/-- A motion carries loops to loops. -/
lemma IsLoop.motion {c : ℝ → ℂ} (h : IsLoop c) (T : LinkMotion 𝓘(ℝ, ℂ) ℂ) (s : ℝ) :
    IsLoop fun t => T.toFun s (c t) :=
  h.comp_immersion (T.contMDiff_toFun_apply s).contDiff
    (Function.LeftInverse.injective (T.left_inv s)) (injective_fderiv_motion T s)

end Canon.PlaneCurves

end
