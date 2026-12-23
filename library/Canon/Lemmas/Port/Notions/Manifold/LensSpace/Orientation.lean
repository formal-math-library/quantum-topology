import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Canon.Lemmas.Port.Manifold.Descent
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Canon.Lemmas.Port.Notions.Manifold.StandardOrientation
import Mathlib.RingTheory.Complex

/-!
# The orientations of the open solid torus and of lens spaces

The open solid torus is oriented by its universal cover `(t, z) ↦ (exp (it), z)` and the standard
orientation of `ℝ × ℂ`. The change of torus in a lens space preserves this orientation, so the
lens space is oriented in such a way that both tori are included with their orientations.
-/

noncomputable section

open Module Set Filter
open scoped Manifold Topology ContDiff

namespace Port

namespace SolidTorus

/-- The standard frame `(1, 0), (0, 1), (0, i)` of `ℝ × ℂ`. -/
def coverBasis : Basis (Fin 3) ℝ (ℝ × ℂ) :=
  .ofEquivFun
    { toFun := fun x ↦ ![x.1, x.2.re, x.2.im]
      map_add' := fun x y ↦ by funext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by funext i; fin_cases i <;> simp
      invFun := fun v ↦ (v 0, ⟨v 1, v 2⟩)
      left_inv := fun x ↦ by simp
      right_inv := fun v ↦ by funext i; fin_cases i <;> simp }

theorem finrank_cover : finrank ℝ (ℝ × ℂ) = 3 := by simp [Complex.finrank_real_complex]

/-- The universal cover of the open solid torus. -/
def cover (x : ℝ × ℂ) : Circle × ℂ := (Circle.exp x.1, x.2)

theorem contMDiff_cover : ContMDiff 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ cover :=
  (contMDiff_circleExp.comp contDiff_fst.contMDiff).prodMk contDiff_snd.contMDiff

theorem finrank_torus : finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℂ) = 3 := by
  simp [Complex.finrank_real_complex]

theorem bijective_differential_cover (x : ℝ × ℂ) :
    Function.Bijective (differential 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) cover x) := by
  suffices h : Function.Injective (differential 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) cover x) from
    ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (differential 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) cover x).toLinearMap)
      (finrank_cover.trans finrank_torus.symm)).1 h⟩
  have : Fact (finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun c : Circle ↦ (c : ℂ)) :=
    contMDiff_coe_sphere (n := 1)
  have hP : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞
      (fun y : Circle × ℂ ↦ ((y.1 : ℂ), y.2)) :=
    (hcoe.comp contMDiff_fst).prodMk_space contMDiff_snd
  have hd : HasFDerivAt (fun y : ℝ × ℂ ↦ (((cover y).1 : ℂ), (cover y).2))
      (((Complex.exp (x.1 * Complex.I) * Complex.I) •
        (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℂ))).prod
          (ContinuousLinearMap.snd ℝ ℝ ℂ)) x := by
    have h1 := (((Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℂ)).hasFDerivAt
      (x := x)).mul_const Complex.I).cexp
    simpa [cover, Circle.coe_exp, smul_smul] using h1.prodMk hasFDerivAt_snd
  have hc := mfderiv_comp x (hP.mdifferentiableAt (by simp))
    (contMDiff_cover.mdifferentiableAt (by simp) (x := x))
  rw [Function.comp_def, hd.hasMFDerivAt.mfderiv] at hc
  intro v w hvw
  have h : ∀ u : ℝ × ℂ, (((Complex.exp (x.1 * Complex.I) * Complex.I) •
      (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℂ))).prod
        (ContinuousLinearMap.snd ℝ ℝ ℂ)) u = 0 → u = 0 := by
    intro u hu
    simpa [Prod.ext_iff, Complex.exp_ne_zero] using hu
  rw [← sub_eq_zero]
  refine h _ ?_
  rw [map_sub, sub_eq_zero]
  refine (congrArg (fun f ↦ f v) hc).trans (Eq.trans ?_ (congrArg (fun f ↦ f w) hc).symm)
  exact congrArg (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ)
    (fun y : Circle × ℂ ↦ ((y.1 : ℂ), y.2)) (cover x)) hvw

end SolidTorus

namespace LensGluing

open SolidTorus

/-- Logarithmic polar coordinates `(t, log r + iφ) ↦ (t, r exp (iφ))` on the cover. -/
def polar (x : ℝ × ℂ) : ℝ × ℂ := (x.1, Complex.exp x.2)

end LensGluing

end Port
