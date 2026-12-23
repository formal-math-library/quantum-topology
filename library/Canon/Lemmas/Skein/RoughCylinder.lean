import Canon.Lemmas.Analysis.MulAbs
import Canon.Lemmas.Skein.CylinderBands
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A round cylinder that is only once continuously differentiable

The round cylinder with its width coordinate `t` replaced by `t + t |t|` is a periodic, immersed
and injective band, but it is not smooth along its core.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

/-- The round cylinder with width coordinate `t + t |t|`. -/
def roughCylinder (p : ℝ × ℝ) : (ℝ × ℝ) × ℝ := (unitCircleCurve p.1, p.2 + p.2 * |p.2|)

theorem hasDerivAt_add_mul_abs (t : ℝ) :
    HasDerivAt (fun x : ℝ => x + x * |x|) (1 + 2 * |t|) t :=
  (hasDerivAt_id t).add (Real.hasDerivAt_mul_abs t)

theorem strictMono_add_mul_abs : StrictMono fun x : ℝ => x + x * |x| :=
  strictMono_of_deriv_pos fun t => by
    rw [(hasDerivAt_add_mul_abs t).deriv]
    positivity

/-- The rough cylinder is not smooth. -/
theorem not_contMDiff_roughCylinder :
    ¬ ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ roughCylinder := fun h => by
  have h1 : ContDiff ℝ ∞ fun t : ℝ => (roughCylinder (0, t)).2 :=
    contMDiff_iff_contDiff.1 ((contMDiff_snd.comp h).comp
      (contMDiff_iff_contDiff.2 (contDiff_const.prodMk contDiff_id)))
  refine Real.not_contDiff_two_mul_abs ?_
  convert (h1.of_le (WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞))))).sub contDiff_id using 2
  · rfl
  simp [roughCylinder]

theorem contMDiff_one_roughCylinder :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 1 roughCylinder :=
  ContMDiff.prodMk
    (contMDiff_iff_contDiff.2
      ((contDiff_unitCircleCurve.of_le (by exact_mod_cast le_top)).comp contDiff_fst))
    (contMDiff_iff_contDiff.2
      (contDiff_snd.add (Real.contDiff_one_mul_abs.comp contDiff_snd)))

theorem roughCylinder_add_one (s t : ℝ) : roughCylinder (s + 1, t) = roughCylinder (s, t) := by
  simp only [roughCylinder, unitCircleCurve_add_one s]

theorem mfderiv_roughCylinder_injective (p : ℝ × ℝ) :
    Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) roughCylinder p) := by
  have hκ : HasFDerivAt (fun q : ℝ × ℝ => (q.1, q.2 + q.2 * |q.2|))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((1 + 2 * |p.2|) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).prodMk
      ((hasDerivAt_add_mul_abs p.2).comp_hasFDerivAt (h₂ := fun x : ℝ => x + x * |x|) p
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)))
  have hfun : roughCylinder =
      verticalBand unitCircleCurve (fun _ => 0) 1 ∘ fun q : ℝ × ℝ => (q.1, q.2 + q.2 * |q.2|) := by
    funext q
    simp [roughCylinder, verticalBand]
  have hγ : MDifferentiable 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) unitCircleCurve :=
    (contMDiff_iff_contDiff.2 contDiff_unitCircleCurve).mdifferentiable (by simp)
  have hv := (contMDiff_verticalBand (contMDiff_iff_contDiff.2 contDiff_unitCircleCurve)
    (h := fun _ => (0 : ℝ)) contDiff_const 1).mdifferentiableAt
      (x := (p.1, p.2 + p.2 * |p.2|)) (by simp)
  rw [hfun, mfderiv_comp p hv hκ.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hκ.fderiv]
  refine (mfderiv_verticalBand_injective one_ne_zero (hγ _) (differentiableAt_const _)
    (mfderiv_unitCircleCurve_ne_zero _)).comp ?_
  intro x y hxy
  obtain ⟨h1, h2⟩ := Prod.mk.inj hxy
  have h2' : (1 + 2 * |p.2|) * x.2 = (1 + 2 * |p.2|) * y.2 := h2
  exact Prod.ext h1 (mul_left_cancel₀ (by positivity) h2')

theorem roughCylinder_eq_iff {p q : ℝ × ℝ} (h : roughCylinder p = roughCylinder q) :
    p.2 = q.2 ∧ unitCircleCurve p.1 = unitCircleCurve q.1 :=
  ⟨strictMono_add_mul_abs.injective (Prod.mk.inj h).2, (Prod.mk.inj h).1⟩

end Skein
