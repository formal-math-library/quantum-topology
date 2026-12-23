import Canon.Other.Proofs.Lemmas.Manifold.FlatTorus.Quot
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.ThreeTorus
import Canon.Other.Proofs.Lemmas.Manifold.Torus.Translation
import Canon.Other.Proofs.Skein.Torus.Orientation
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The product of two circles as a closed oriented surface

The flat torus, whose charts go to the plane, is diffeomorphic to the product of two circles. It
carries the orientation that makes the diffeomorphism preserve orientations, and so turns the
standard oriented torus into a closed oriented surface.
-/

noncomputable section

open Set Filter Module
open scoped Manifold ContDiff Topology Real

namespace Canon.FlatTorus

/-- The diffeomorphism of the flat torus sends the class of `a` to the angles `2π a`. -/
lemma circleProdHomeomorph_quot (a : EuclideanSpace ℝ (Fin 2)) :
    circleProdHomeomorph (quot a) = (Circle.exp (2 * π * a 0), Circle.exp (2 * π * a 1)) := by
  refine Prod.ext ?_ ?_
  · show AddCircle.homeomorphCircle one_ne_zero ((a 0 : ℝ) : UnitAddCircle) = _
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]
  · show AddCircle.homeomorphCircle one_ne_zero ((a 1 : ℝ) : UnitAddCircle) = _
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]

/-- The inverse diffeomorphism recovers the class from the angles. -/
lemma circleProdHomeomorph_symm_exp (a : EuclideanSpace ℝ (Fin 2)) :
    circleProdHomeomorph.symm (Circle.exp (2 * π * a 0), Circle.exp (2 * π * a 1)) = quot a := by
  rw [← circleProdHomeomorph_quot, Homeomorph.symm_apply_apply]

/-- The map to the product of circles is smooth. -/
lemma contMDiff_circleProdHomeomorph :
    ContMDiff (𝓡 2) ((𝓡 1).prod (𝓡 1)) ∞ circleProdHomeomorph := fun x => by
  obtain ⟨y, rfl⟩ := isOpenQuotientMap_quot.surjective x
  rw [← (TorusTranslation.isLocalDiffeomorph_quot y).contMDiffAt_comp_iff_o,
    show circleProdHomeomorph ∘ quot = fun a => (Circle.exp (2 * π * a 0),
      Circle.exp (2 * π * a 1)) from funext circleProdHomeomorph_quot]
  exact ((contMDiff_circleExp.comp (contDiff_const.mul
    ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff)).contMDiff).prodMk
    (contMDiff_circleExp.comp (contDiff_const.mul
      ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff)).contMDiff)).contMDiffAt

/-- Near a point of the circle the angle from it is smooth. -/
lemma contMDiffAt_arg_div (u : Circle) :
    ContMDiffAt (𝓡 1) 𝓘(ℝ) ∞ (fun w : Circle => Complex.arg ((w / u : Circle) : ℂ)) u := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have h1 : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun w : Circle => (w : ℂ) * ((u⁻¹ : Circle) : ℂ)) :=
    (contDiff_id.mul contDiff_const).contMDiff.comp contMDiff_coe_sphere
  have h2 : ContDiffAt ℝ ∞ Complex.arg ((u : ℂ) * ((u⁻¹ : Circle) : ℂ)) := by
    have hlog : ContDiffAt ℝ ∞ Complex.log ((u : ℂ) * ((u⁻¹ : Circle) : ℂ)) :=
      (Complex.contDiffAt_log (by rw [← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
                                  exact Complex.one_mem_slitPlane)).restrict_scalars ℝ
    exact (Complex.imCLM.contDiff.contDiffAt.comp _ hlog).congr_of_eventuallyEq
      (.of_forall fun z => (Complex.log_im z).symm)
  refine (h2.contMDiffAt.comp u h1.contMDiffAt).congr_of_eventuallyEq (.of_forall fun w => ?_)
  simp [div_eq_mul_inv]

/-- The inverse map is smooth. -/
lemma contMDiff_circleProdHomeomorph_symm :
    ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ circleProdHomeomorph.symm := fun z => by
  let ψ : Torus → EuclideanSpace ℝ (Fin 2) := fun w =>
    !₂[(Complex.arg (z.1 : ℂ) + Complex.arg ((w.1 / z.1 : Circle) : ℂ)) / (2 * π),
      (Complex.arg (z.2 : ℂ) + Complex.arg ((w.2 / z.2 : Circle) : ℂ)) / (2 * π)]
  have hψ : ContMDiffAt ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ ψ z := by
    refine (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin 2 => ℝ)).symm.contDiff.contMDiff.contMDiffAt.comp z
        (contMDiffAt_pi_space.2 fun i => ?_)
    fin_cases i
    · exact (contMDiffAt_const.add ((contMDiffAt_arg_div z.1).comp z contMDiffAt_fst)).div_const _
    · exact (contMDiffAt_const.add ((contMDiffAt_arg_div z.2).comp z contMDiffAt_snd)).div_const _
  refine (contMDiff_quot.contMDiffAt.comp z hψ).congr_of_eventuallyEq (.of_forall fun w => ?_)
  rw [Function.comp_apply, ← circleProdHomeomorph_symm_exp]
  congr 1
  have key : ∀ u v : Circle, Circle.exp (Complex.arg (u : ℂ) +
      Complex.arg ((v / u : Circle) : ℂ)) = v := fun u v => by
    rw [Circle.exp_add, Circle.exp_arg, Circle.exp_arg, mul_div_cancel]
  refine Prod.ext ?_ ?_ <;> dsimp [ψ] <;>
    simp only [mul_div_cancel₀ _ (by positivity : (2 * π) ≠ 0)] <;> exact (key _ _).symm

/-- The diffeomorphism of the flat torus with the product of two circles. -/
def torusDiffeomorph : Space 2 ≃ₘ⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ Torus where
  toEquiv := circleProdHomeomorph.toEquiv
  contMDiff_toFun := contMDiff_circleProdHomeomorph
  contMDiff_invFun := contMDiff_circleProdHomeomorph_symm

/-- The differential of the diffeomorphism is bijective. -/
lemma bijective_differential_torusDiffeomorph (x : Space 2) :
    Function.Bijective (differential (𝓡 2) ((𝓡 1).prod (𝓡 1)) torusDiffeomorph x) :=
  bijective_differential (torusDiffeomorph.isLocalDiffeomorph x) (by simp)

/-- The standard oriented torus as a closed oriented surface, on the flat torus. -/
abbrev orientedTorus : ClosedOrientedManifold 2 where
  carrier := Space 2
  orientation := Skein.Torus.orientation.comap torusDiffeomorph
    (torusDiffeomorph.contMDiff.of_le (by simp)) bijective_differential_torusDiffeomorph

/-- The standard torus is identified with the closed surface preserving orientations. -/
lemma isOrientationPreserving_torusDiffeomorph_symm :
    IsOrientationPreserving Skein.Torus.orientation orientedTorus.orientation
      torusDiffeomorph.symm := fun z =>
  PreservesOrientationAt.of_comp_left (g := torusDiffeomorph)
    (ManifoldOrientation.isOrientationPreserving_comap Skein.Torus.orientation torusDiffeomorph
      (torusDiffeomorph.contMDiff.of_le (by simp)) bijective_differential_torusDiffeomorph _)
    (by rw [show (torusDiffeomorph : Space 2 → Torus) ∘ torusDiffeomorph.symm = id from
          funext torusDiffeomorph.apply_symm_apply]
        exact isOrientationPreserving_id _ z)
    (torusDiffeomorph.contMDiff.mdifferentiableAt (by simp))
    (torusDiffeomorph.symm.contMDiff.mdifferentiableAt (by simp))

end Canon.FlatTorus

end
