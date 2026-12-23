/-
A 1-handlebody with one handle is the product of a circle and a ball.
-/
import Canon.HandleCalculus.OneHandlebody
import Canon.Lemmas.HandleCalculus.OneHandlebody.Homotopy
import Canon.Lemmas.Manifold.ConnectedSum.Interior
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.ImmersionFactor
import Canon.Lemmas.Manifold.SphereCurve
import Canon.Manifold.Models.ClosedBallOrientation
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# One handle: the product of a circle and a 3-ball

The map which wraps a circle of balls onto the model with one handle has a smooth left inverse
near the model, so every 1-handlebody with one handle is diffeomorphic to `S¹ × B³`.

## Main results

* `HandleCalculus.OneHandlebody.nonempty_diffeomorph_circle_prod_ball`.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.OneHandlebody

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W]

/-- **With one handle a 1-handlebody is `S¹ × B³`**, up to diffeomorphism. -/
theorem nonempty_diffeomorph_circle_prod_ball (h : IsOneHandlebody 1 W) :
    Nonempty (W ≃ₘ⟮𝓡∂ 4, (𝓡 1).prod (𝓡∂ 3)⟯ Circle × Manifold.ClosedBall 3) := by
  obtain ⟨ι, hι, hr⟩ := h
  let g : Circle × Manifold.ClosedBall 3 → EuclideanSpace ℝ (Fin 4) :=
    fun p => wrap (p.1, ⟨p.2.val, mem_closedBall_zero_iff.2 p.2.norm_val_le⟩)
  have hgc : Continuous g := continuous_wrap.comp
    (continuous_fst.prodMk ((Manifold.ClosedBall.continuous_val.comp continuous_snd).subtype_mk _))
  have hgi : Function.Injective g := fun p q hpq => by
    have := Prod.ext_iff.1 (injective_wrap hpq)
    exact Prod.ext this.1 (Manifold.ClosedBall.ext (congrArg Subtype.val this.2 :))
  have hgr : range g = Trisection.model 1 := by
    rw [← range_wrap]
    refine Subset.antisymm (fun _ ⟨p, hp⟩ => ⟨_, hp⟩) ?_
    rintro _ ⟨⟨u, v⟩, rfl⟩
    exact ⟨(u, Manifold.ClosedBall.mk v.1 (mem_closedBall_zero_iff.1 v.2)), rfl⟩
  let e : W ≃ₜ Circle × Manifold.ClosedBall 3 :=
    (hι.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (hr.trans hgr.symm))).trans
      (hgc.isClosedEmbedding hgi).isEmbedding.toHomeomorph.symm
  have he : ∀ x, g (e x) = ι x := fun x =>
    congrArg Subtype.val
      ((hgc.isClosedEmbedding hgi).isEmbedding.toHomeomorph.apply_symm_apply
        (Homeomorph.setCongr (hr.trans hgr.symm) (hι.isEmbedding.toHomeomorph x)))
  -- the coordinates of the product, read off a point of the model
  let t : EuclideanSpace ℝ (Fin 4) → ℝ := fun q => q 0 ^ 2 + q 1 ^ 2
  let U : EuclideanSpace ℝ (Fin 4) → ℂ := fun q =>
    ((√(t q))⁻¹ * q 0 : ℝ) + ((√(t q))⁻¹ * q 1 : ℝ) * Complex.I
  let V : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 3) := fun q =>
    !₂[9 / 4 * (t q - 5 / 9), 9 / 4 * q 2, 9 / 4 * q 3]
  have hL : ∀ p, t (g p) ≠ 0 ∧ U (g p) = (p.1 : ℂ) ∧ V (g p) = p.2.val := fun p => by
    obtain ⟨u, v⟩ := p
    have hv := (wrap_radius_pos ⟨v.val, mem_closedBall_zero_iff.2 v.norm_val_le⟩).2
    have ht : t (g (u, v)) = 5 / 9 + 4 / 9 * v.val 0 := by
      simp only [t, g, wrap, Matrix.cons_val, mul_pow, Real.sq_sqrt hv.le]
      rw [← mul_add, circle_sq_add_sq, mul_one]
    refine ⟨ht ▸ hv.ne', ?_, ?_⟩
    · simp only [U, ht]
      have hs : √(5 / 9 + 4 / 9 * v.val 0) ≠ 0 := (Real.sqrt_pos.2 hv).ne'
      apply Complex.ext <;> simp [g, wrap, inv_mul_cancel_left₀ hs]
    · ext i
      simp only [V, ht]
      fin_cases i <;> simp [g, wrap] <;> ring
  have ht : ∀ q, ContDiffAt ℝ ∞ t q := fun q => by fun_prop
  have hLs : ∀ x, ContDiffAt ℝ ∞ U (ι x) ∧ ContDiffAt ℝ ∞ V (ι x) := fun x => by
    have h0 : t (ι x) ≠ 0 := he x ▸ (hL (e x)).1
    have hs : √(t (ι x)) ≠ 0 :=
      (Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) h0.symm)).ne'
    have hr := ((ht _).sqrt h0).inv hs
    exact ⟨(Complex.ofRealCLM.contDiff.contDiffAt.comp _ (hr.mul (by fun_prop))).add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ (hr.mul (by fun_prop))).mul contDiffAt_const),
      contDiffAt_piLp' 2 fun i => by fin_cases i <;> simp [V] <;> fun_prop⟩
  have hU : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℂ) ∞ fun x => ((e x).1 : ℂ) := fun x =>
    ((hLs x).1.contMDiffAt.comp x (hι.contMDiff x)).congr_of_eventuallyEq
      (.of_forall fun y => ((congrArg U (he y)).symm.trans (hL (e y)).2.1).symm)
  have hV : ContMDiff (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ fun x => (e x).2.val := fun x =>
    ((hLs x).2.contMDiffAt.comp x (hι.contMDiff x)).congr_of_eventuallyEq
      (.of_forall fun y => ((congrArg V (he y)).symm.trans (hL (e y)).2.2).symm)
  -- the wrapping map is smooth
  have hg : ContMDiff ((𝓡 1).prod (𝓡∂ 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ g := by
    let G : ℂ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4) := fun p =>
      !₂[√(5 / 9 + 4 / 9 * p.2 0) * p.1.re, √(5 / 9 + 4 / 9 * p.2 0) * p.1.im, 4 / 9 * p.2 1,
        4 / 9 * p.2 2]
    intro p
    have hp := (wrap_radius_pos ⟨p.2.val, mem_closedBall_zero_iff.2 p.2.norm_val_le⟩).2
    have hG : ContDiffAt ℝ ∞ G ((p.1 : ℂ), p.2.val) := by
      refine contDiffAt_piLp' 2 fun i => ?_
      have hr : ContDiffAt ℝ ∞ (fun p : ℂ × EuclideanSpace ℝ (Fin 3) => √(5 / 9 + 4 / 9 * p.2 0))
          ((p.1 : ℂ), p.2.val) := ContDiffAt.sqrt (by fun_prop) hp.ne'
      have hre : ContDiff ℝ ∞ fun p : ℂ × EuclideanSpace ℝ (Fin 3) => p.1.re :=
        Complex.reCLM.contDiff.comp contDiff_fst
      have him : ContDiff ℝ ∞ fun p : ℂ × EuclideanSpace ℝ (Fin 3) => p.1.im :=
        Complex.imCLM.contDiff.comp contDiff_fst
      fin_cases i <;> simp [G]
      · exact hr.mul hre.contDiffAt
      · exact hr.mul him.contDiffAt
      · fun_prop
      · fun_prop
    exact hG.contMDiffAt.comp (f := fun p : Circle × Manifold.ClosedBall 3 =>
      ((p.1 : ℂ), p.2.val)) p
      (((Manifold.contMDiff_circle_coe _).comp p contMDiffAt_fst).prodMk_space
        ((Manifold.ClosedBall.contMDiff_val _).comp p contMDiffAt_snd))
  have := finrank_real_complex_fact'
  refine ⟨⟨e.toEquiv, fun x => ?_, fun p => ?_⟩⟩
  · exact (Manifold.contMDiffAt_of_comp_eq_of_injective_mfderiv (Φ := fun y => (e y).1)
        Manifold.contMDiff_circle_coe hU (continuous_fst.comp e.continuous) (fun _ => rfl)
        (Manifold.injective_mfderiv_coe_sphere (E := ℂ) (m := 1) _)).prodMk
      (Manifold.contMDiffAt_of_comp_eq_of_injective_mfderiv (Φ := fun y => (e y).2)
        Manifold.ClosedBall.contMDiff_val hV (continuous_snd.comp e.continuous) (fun _ => rfl)
        (Manifold.ClosedBall.injective_mfderiv_val _))
  · exact Manifold.contMDiffAt_of_comp_eq_of_injective_mfderiv hι.contMDiff hg e.symm.continuous
      (fun q => (he (e.symm q)).symm.trans (congrArg g (e.apply_symm_apply q)))
      (Manifold.IsImmersionAt.mfderiv_injective (k := ∞) (by simp)
        (hι.isImmersion.isImmersionAt _))

end HandleCalculus.OneHandlebody

end
